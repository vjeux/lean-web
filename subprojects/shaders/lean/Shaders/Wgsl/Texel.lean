import Raster.Real.Elementary
import Shaders.Wgsl.Gen.Types
import Shaders.Wgsl.Join

/-!
# Texels

The channels of a texel as they are stored and as a shader sees them (WGSL §6.6.1). A channel is an integer here that is in the order of the numbers which its bits stand
for, so that what it can be instead are the integers between two others.
-/

namespace Shaders.Wgsl

open Raster.Real

/-! ## Channels -/

/-- What a channel has, and the least and the greatest that it can have instead: the stored integer itself, or for a floating point number the bits behind its sign, which are negated if it is
negative. -/
structure Code where
  value : Int
  low : Int
  high : Int
deriving DecidableEq, Repr, Inhabited

def Code.point (n : Int) : Code := ⟨n, n, n⟩

/-- The linear number that a number between 0 and 1 of sRGB stands for (Khronos Data Format Specification, 13.3.1, “sRGB EOTF”): “R'/12.92, R' ≤ 0.04045; ((R' + 0.055)/1.055)^2.4, R' > 0.04045”. The power is no
rational number: these are bounds of it, much closer than a texel can tell. -/
def fromSRGB (x : Dyadic) : Interval :=
  let precision := 60
  let low := quotient precision (x * 100) 1292
  if x * 100000 ≤ 4045 then low
  else (Interval.pow precision (quotient precision (x * 1000 + 55) 1055) (quotient precision 24 10)).getD low

/-- The linear numbers that a quotient with this denominator stands for, which is between two bounds itself. -/
def linearOver (d : Nat) (x : Dyadic) : Interval := let i := quotient 64 x (d : Dyadic); ⟨(fromSRGB i.low).low, (fromSRGB i.high).high⟩

/-- `linearOver` for all whole numbers from 0 to a denominator. Each takes a power between bounds, and a texture has the same few again and again. -/
structure LinearTable where
  denominator : Nat
  all : Thunk (Array Interval)
  areOf : ∀ (n : Nat) (h : n < all.get.size), all.get[n] = linearOver denominator (n : Dyadic)

def LinearTable.of (denominator : Nat) : LinearTable where
  denominator
  all := .mk fun _ => .ofFn fun (n : Fin (denominator + 1)) => linearOver denominator (n.val : Dyadic)
  areOf n h := by simp only [Thunk.get, Array.getElem_ofFn]

/-- The denominators of colors: that of bytes, and in the blocks of BC1 those of 5 and 6 bits, which are two or three times as great between two colors. -/
def linearTables : List LinearTable := [255, 31, 62, 93, 63, 126, 189].map .of

def linearOverKnown (d : Nat) (x : Dyadic) : Interval :=
  let n := (floor x).toNat
  match linearTables.find? (·.denominator = d) with
  | none => linearOver d x
  | some t => if h : n < t.all.get.size then if x = (n : Dyadic) then t.all.get[n] else linearOver d x else linearOver d x

/-- spec 067 FR8: compiled code takes from the tables what the formulae give. -/
@[csimp] theorem linearOver_eq : @linearOver = @linearOverKnown := by
  funext d x
  unfold linearOverKnown
  simp only
  split
  · rfl
  · next t ht =>
    have hd : t.denominator = d := by simpa using List.find?_some ht
    split
    · split
      · next h e => rw [t.areOf, hd, ← e]
      · rfl
    · rfl

/-- The other way round (13.3.2, “sRGB EOTF⁻¹”): “R × 12.92, R ≤ 0.0031308; 1.055 × R^(1/2.4) − 0.055, R > 0.0031308”. -/
def toSRGB (x : Dyadic) : Interval :=
  let precision := 60
  let low := quotient precision (x * 1292) 100
  if x * 10000000 ≤ 31308 then low
  else match Interval.pow precision (.point x) (quotient precision 10 24) with
    | some r => ⟨(quotient precision (r.low * 1055 - 55) 1000).low, (quotient precision (r.high * 1055 - 55) 1000).high⟩
    | none => low

/-- The format of a floating point channel. One without a sign bit is as one that is never negative: “11-bit floating point value: 5 bits of biased exponent, 6 bits of fraction v”. -/
def Stored.format? : Stored → Option Format
  | .float e f | .unsignedFloat e f => some ⟨e, f⟩
  | .integer _ _ => none

namespace ChannelLayout

/-- The row of the table for a channel format. -/
def of? (format : ChannelFormat) : Option ChannelLayout := Gen.channelFormats.find? (·.format = format)

/-- “Interpretation of stored bits”, as an integer in the order of the numbers. -/
def codeOf (c : ChannelLayout) (bits : Nat) : Int :=
  let half := 2 ^ (c.bits - 1)
  match c.stored with
  | .integer low _ => if low < 0 ∧ bits ≥ half then (bits : Int) - 2 ^ c.bits else bits
  | .float _ _ => if bits ≥ half then -((bits : Int) - half) else bits
  | .unsignedFloat _ _ => bits

/-- The bits that such an integer stands for. -/
def bitsOf (c : ChannelLayout) (code : Int) : Nat := match c.stored with
  | .float _ _ => if code < 0 then 2 ^ (c.bits - 1) + code.natAbs else code.toNat
  | _ => (code % 2 ^ c.bits).toNat

/-- Any bits of a channel. -/
def any (c : ChannelLayout) (value : Int := 0) : Code := match c.stored with
  | .integer low high => ⟨value, low, high⟩
  | .float _ _ => ⟨value, -(2 ^ (c.bits - 1) - 1), 2 ^ (c.bits - 1) - 1⟩
  | .unsignedFloat _ _ => ⟨value, 0, 2 ^ c.bits - 1⟩

/-- The number that a channel stands for before it is converted, and none for an infinity or a NaN. -/
def number? (c : ChannelLayout) (code : Int) : Option Dyadic := match c.stored.format? with
  | none => some (code : Dyadic)
  | some f => f.ofBits (c.bitsOf code)

/-- “The second last column specifies the conversion from the stored channel bits to the value used in the shader. This is also known as the channel transfer function, or CTF.” A quotient that
is no number of `f32` is one of its two neighbors, as after a conversion. Reading (`docs/spec-issues/wgsl-slips.md`): the least number of `8snorm` and that of `16snorm` give -1. -/
def load (c : ChannelLayout) (code : Code) : Approx :=
  if c.type.isInteger then .int code.value code.low code.high
  else
    let exact (n : Int) : Option Interval := (c.number? n).map fun v => match c.loaded with
      | .over n => quotient 64 (greatest v (-(n : Dyadic))) (n : Dyadic)
      | .overSRGB n => linearOver n v
      | .itself => .point v
    let range := do return (← exact code.low).hull (← exact code.high)
    match exact code.value with
    | some i => .float (roundNearest binary32 i.middle) (range.bind (roundedRange binary32)) none
    | none => .float (if c.bitsOf code.value % 2 ^ ((c.stored.format?.map (·.fractionBits)).getD 0) = 0 then .infinity (code.value < 0) else .nan none) none none

/-- What the last column makes of a number, before it becomes bits. -/
private def limit (c : ChannelLayout) (x : Dyadic) : Dyadic := match c.written with
  | .within low high => greatest (low : Dyadic) (least (high : Dyadic) x)
  | .atMost n => least x (n : Dyadic)
  | .atLeast n => greatest x (n : Dyadic)
  | .quantized | .itself => x

/-- “The third column specifies the conversion from the shader value to the stored channel bits. This is also known as the inverse channel transfer function, or ICTF.” Of a number between two
that can be stored, the text does not say which one it becomes: the nearest is taken, and both are allowed. -/
def store (c : ChannelLayout) (x : Approx) : Code := match c.stored, x with
  | .integer _ _, .int n low high =>
    let of (n : Int) : Int := match c.written with
      | .within a b => max a (min b n)
      | .atMost a => min a n
      | _ => n
    ⟨of n, of low, of high⟩
  | .integer _ _, .float v range _ =>
    let of (x : Dyadic) : Interval := match c.loaded with
      | .over n => .point (c.limit x * (n : Dyadic))
      | .overSRGB n => let i := toSRGB (c.limit x); ⟨i.low * (n : Dyadic), i.high * (n : Dyadic)⟩
      | .itself => .point (c.limit x)
    let value : Int := match v with
      | .finite x => roundEven (of x).middle
      | .infinity isNegative => floor (of (if isNegative then -1 else 1)).low
      | .nan _ => 0
    match v, range with
    | .finite _, some i => ⟨value, floor (of i.low).low, ceil (of i.high).high⟩
    -- Any value: “max(0, min(1, T))” is between 0 and 1 all the same.
    | _, _ => ⟨value, floor (of (-1)).low, ceil (of 1).high⟩
  | stored, .float v range _ => match stored.format? with
    | none => c.any
    | some f =>
      let code (x : Dyadic) : Int := c.codeOf (f.bitsOf x)
      -- Beyond the greatest number of a channel there is only the infinity.
      let infinity : Int := (2 ^ f.exponentBits - 1) * 2 ^ f.fractionBits
      let above (x : Dyadic) : Int := let y := f.up x; if y > f.greatest then infinity else if y < -f.greatest then -infinity else code y
      let below (x : Dyadic) : Int := let y := f.down x; if y < -f.greatest then -infinity else if y > f.greatest then code f.greatest else code y
      match v, range with
      | .finite x, some i =>
        let value := code (greatest (-f.greatest) (least f.greatest (f.nearest (c.limit x))))
        let low := c.limit i.low
        let high := c.limit i.high
        -- “quantizeToF16(T)” is any value where T is beyond the finite numbers of `binary16`, and may flush what is subnormal (§15.7.4.1).
        if c.written = .quantized then
          if abs low > f.greatest ∨ abs high > f.greatest then c.any value
          else let r := flushed f ⟨f.down low, f.up high⟩; ⟨value, code r.low, code r.high⟩
        else ⟨value, below low, above high⟩
      | .finite x, none => c.any (code (greatest (-f.greatest) (least f.greatest (f.nearest (c.limit x)))))
      -- A channel without a sign has no infinity below 0.
      | .infinity isNegative, _ => c.any (if !isNegative then infinity else if stored matches .unsignedFloat _ _ then 0 else -infinity)
      | .nan _, _ => c.any
  | _, _ => c.any

end ChannelLayout

/-! ## Texel formats -/

/-- The format of a channel in a texel format. -/
def ChannelFormats.of (formats : ChannelFormats) (channel : Char) : Option ChannelFormat := match formats with
  | .all f => some f
  | .each formats => (formats.find? fun (letters, _) => letters.contains channel).map (·.2)

/-- “A texel format is characterized by: channels: Each channel contains a scalar. A texel format has up to four channels: r, g, b, and a, normally corresponding to the concepts of red, green,
blue, and alpha channels. channel format: The number of bits in the channel, and how those bits are interpreted.” -/
structure TexelFormatLayout where
  /-- “Channels in memory order”, each with its first bit. -/
  channels : List (Char × Nat × ChannelLayout)
  /-- “Corresponding shader value”: the type of the components, and what each of them is. -/
  value : Scalar × List Channel
  bits : Nat
deriving Repr, Inhabited

namespace TexelFormatLayout

/-- Channels that lie behind each other. -/
def of (order : List (Char × ChannelFormat)) (value : Scalar × List Channel) : TexelFormatLayout :=
  let (channels, bits) := order.foldl (init := (([] : List (Char × Nat × ChannelLayout)), 0)) fun (all, first) (letter, format) =>
    match ChannelLayout.of? format with
    | some c => (all ++ [(letter, first, c)], first + c.bits)
    | none => (all, first)
  { channels, value, bits }

/-- The formats that a storage texture can have: “The texel formats listed in the Texel Formats for Storage Textures table correspond to the WebGPU plain color formats which support the WebGPU
STORAGE_BINDING usage with at least one access mode.” “Each texel format in WGSL corresponds to a WebGPU GPUTextureFormat with the same name.” -/
def ofFormat (format : TexelFormat) : TexelFormatLayout := match Gen.texelFormats.find? (·.format = format) with
  | some row => .of (row.order.filterMap fun c => (row.channels.of c).map (c, ·)) row.value
  | none => { channels := [], value := (.f32, []), bits := 0 }

/-- A format whose only channel is a depth (§6.6.6) or a stencil value. -/
def ofAspect (format : ChannelFormat) : TexelFormatLayout :=
  .of [('r', format)] (((ChannelLayout.of? format).map (·.type)).getD .f32, [.channel 'r', .constant 0, .constant 0, .constant 1])

/-- The format whose name has `-srgb` behind this one's (WebGPU §6.3): the numbers of its colors are those of sRGB. The alpha is none of them. -/
def withSRGB (l : TexelFormatLayout) : TexelFormatLayout := { l with channels := l.channels.map fun (letter, first, c) => (letter, first, match letter, c.loaded with
  | 'a', _ => c
  | _, .over n => { c with loaded := .overSRGB n }
  | _, _ => c) }

end TexelFormatLayout

/-- §6.6: “A texel is a scalar or vector used as the smallest independently accessible element of a texture.” It is here as its bytes are, the first one last, or as its channels are, in their order
in memory, where a shader wrote it, or as a shader sees it, where the format has its texels in blocks. -/
inductive Texel where
  | bits (n : Nat)
  | codes (all : List Code)
  | numbers (all : List Approx)
deriving DecidableEq, Repr, Inhabited

namespace TexelFormatLayout

/-- The channels of a texel. -/
def codes (l : TexelFormatLayout) : Texel → List Code
  | .bits n => l.channels.map fun (_, first, c) => .point (c.codeOf (n >>> first % 2 ^ c.bits))
  | .codes all => all
  | .numbers _ => []

/-- The bits of a texel. -/
def bitsOf (l : TexelFormatLayout) : Texel → Nat
  | .bits n => n
  | .codes all => (l.channels.zip all).foldl (fun sum ((_, first, c), code) => sum ||| c.bitsOf code.value <<< first) 0
  | .numbers _ => 0

/-- A constant of a texel format in the type that a shader sees. -/
private def constant (s : Scalar) (n : Nat) : Approx := if s.isInteger then .ofInt n else .ofFloat (n : Dyadic)

/-- What a shader sees of a texel, as four components. “When reading the texel, the channel transfer function is applied component-wise: If the texel format has no green channel, then the second
component of the shader value is 0. If the texel format has no blue channel, then the third component of the shader value is 0. If the texel format has no alpha channel, then the fourth component of
the shader value is 1.” -/
def read (l : TexelFormatLayout) (texel : Texel) : List Approx := match texel with
  | .numbers all => all
  | _ =>
    let all := (l.channels.zip (l.codes texel)).map fun ((letter, _, c), code) => (letter, c.load code)
    l.value.2.map fun
      | .channel letter => (all.lookup letter).getD (.any l.value.1)
      | .constant n => constant l.value.1 n

/-- “When writing the texel, the inverse channel transfer function is applied component-wise and shader value components for missing channels are ignored.” -/
def write (l : TexelFormatLayout) (value : List Approx) : Texel := .codes (l.channels.map fun (letter, _, c) => match (['r', 'g', 'b', 'a'].zip value).lookup letter with
  | some x => c.store x
  | none => c.any)

/-- What any texel of a format can be. -/
def extent (l : TexelFormatLayout) : List Approx := l.read (.codes (l.channels.map fun (_, _, c) => c.any))

/-- Whether some bits can be those of a texel. -/
def allows (l : TexelFormatLayout) (texel : Texel) (bits : Nat) : Bool := (l.channels.zip (l.codes texel)).all fun ((_, first, c), code) =>
  let own := c.codeOf (bits >>> first % 2 ^ c.bits)
  code.low ≤ own ∧ own ≤ code.high

end TexelFormatLayout

end Shaders.Wgsl
