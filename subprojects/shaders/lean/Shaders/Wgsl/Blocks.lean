import Shaders.DataFormat.Astc
import Shaders.DataFormat.Bc
import Shaders.DataFormat.Bptc
import Shaders.DataFormat.Etc
import Shaders.DataFormat.Pvrtc
import Shaders.DataFormat.SharedExponent
import Shaders.Once
import Shaders.Wgsl.Texel

/-!
# Formats whose texels stand in blocks

What a shader reads of a texture in a compressed format, or in the one with a shared exponent: the numbers that the Khronos Data Format Specification gives for the texels of a block, as `f32`.
-/

namespace Shaders.Wgsl

open Raster.Real

/-- How a format has its texels in blocks. -/
structure Blocks where
  width : Nat
  height : Nat
  /-- How many bytes a block has. -/
  bytes : Nat
  /-- The texels of a block, along its rows. -/
  decode : Nat → DataFormat.Texels
  /-- Whether red, green and blue are numbers of sRGB. -/
  isSRGB : Bool := false

/-- The formats by the names that WebGPU gives them (§26.1.2, §26.1.3): the compressed ones, and the one with a shared exponent. WebGL's extensions have two more, BC1 without an alpha and ETC1, whose names here are
made like those. -/
def Blocks.named? (format : String) : Option Blocks :=
  let isSRGB := format.endsWith "-srgb"
  let own := if isSRGB then (format.dropEnd 5).toString else format
  let of (bytes : Nat) (decode : Nat → DataFormat.Texels) : Option Blocks := some { width := 4, height := 4, bytes, decode, isSRGB }
  match own, isSRGB with
  -- The colors, whose formats have a second name each for numbers of sRGB.
  | "bc1-rgba-unorm", _ => of 8 (DataFormat.bc1 true)
  | "bc1-rgb-unorm", _ => of 8 (DataFormat.bc1 false)
  | "bc2-rgba-unorm", _ => of 16 DataFormat.bc2
  | "bc3-rgba-unorm", _ => of 16 DataFormat.bc3
  | "bc7-rgba-unorm", _ => of 16 DataFormat.bc7
  | "etc2-rgb8unorm", _ => of 8 (DataFormat.etc2 false)
  | "etc2-rgb8a1unorm", _ => of 8 (DataFormat.etc2 true)
  | "etc2-rgba8unorm", _ => of 16 DataFormat.etc2WithAlpha
  -- Those that have none.
  | "rgb9e5ufloat", false => some { width := 1, height := 1, bytes := 4, decode := fun n => #[DataFormat.rgb9e5 n] }
  | "etc1-rgb8unorm", false => of 8 DataFormat.etc1
  | "bc4-r-unorm", false => of 8 (DataFormat.bc4 false)
  | "bc4-r-snorm", false => of 8 (DataFormat.bc4 true)
  | "bc5-rg-unorm", false => of 16 (DataFormat.bc5 false)
  | "bc5-rg-snorm", false => of 16 (DataFormat.bc5 true)
  | "bc6h-rgb-ufloat", false => of 16 (DataFormat.bc6h false)
  | "bc6h-rgb-float", false => of 16 (DataFormat.bc6h true)
  | "eac-r11unorm", false => of 8 (DataFormat.eacR11 false)
  | "eac-r11snorm", false => of 8 (DataFormat.eacR11 true)
  | "eac-rg11unorm", false => of 16 (DataFormat.eacRG11 false)
  | "eac-rg11snorm", false => of 16 (DataFormat.eacRG11 true)
  | _, _ => (DataFormat.Gen.footprints.find? fun (width, height) => own = s!"astc-{width}x{height}-unorm").map fun (width, height) =>
    { width, height, bytes := 16, decode := DataFormat.Astc.decode width height isSRGB, isSRGB }

/-- A decoded number as a shader sees it: rounded to `f32` as after a conversion, and where the text leaves a choice everything between both. A color of sRGB is linear in the shader: “The result is
sRGB-encoded values between 0.0 and 1.0. The further conversion from an sRGB encoded component cs to a linear component cl is done according to the formulae” (Khronos Data Format Specification, §22.2). -/
def ofComponent (isSRGB : Bool) : DataFormat.Component → Approx
  | .either this other => match ofComponent isSRGB this, ofComponent isSRGB other with
    | .float v (some a) _, .float _ (some b) _ => .float v (some (a.hull b)) none
    | .float v _ _, _ => .float v none none
    | x, _ => x
  | .anything this => match ofComponent isSRGB this with
    | .float v _ _ => .float v none none
    | x => x
  | .over n d => of (quotient 64 (n : Dyadic) (d : Dyadic))
  | .scaled n e => of (.point (Raster.Real.scaled n e))
  | .half bits => match binary16.ofBits bits with
    | some x => of (.point x)
    | none => .float (if bits % 2 ^ 10 = 0 then .infinity (bits ≥ 2 ^ 15) else .nan none) none none
  -- “In general, the implementation may extend the value to any number of bits that is convenient for further processing, e.g., 32 bits. In these cases, bit replication should be used. On the other hand, an
  -- implementation is not allowed to truncate the 11-bit value to less than 11 bits.” (§22.5) What is behind the last whole copy is the same again after each `bits` bits, and is worth less there, so the lengths
  -- up to two copies reach as far as all others (`Shaders.Test.DataFormat.numbers_are_extended`).
  | .extended isNegative bits n =>
    let as (width : Nat) : Interval := let i := quotient 64 (DataFormat.replicated n bits width : Dyadic) ((2 ^ width - 1 : Nat) : Dyadic); if isNegative then i.neg else i
    let all := (List.range bits).foldl (fun all i => all.hull (as (bits + i))) (as bits)
    .float (roundNearest binary32 (as bits).middle) (roundedRange binary32 all) none
where
  of (i : Interval) : Approx :=
    let i := if isSRGB then ⟨(fromSRGB i.low).low, (fromSRGB i.high).high⟩ else i
    .float (roundNearest binary32 i.middle) (roundedRange binary32 i) none

/-- The linear numbers of the 256 bytes of sRGB. -/
def linearBytes : Array Approx := .ofFn fun (n : Fin 256) => ofComponent true (.over n.val 255)

/-- `ofComponent`, which takes the number of a byte of sRGB from the table: nearly every texel of such a format has some of these, and each takes a power between bounds (`bytes_are_known`). So do the numbers between
two colors of a block, whose bounds have a table for each denominator (`linearOver`). -/
def ofKnownComponent (isSRGB : Bool) (x : DataFormat.Component) : Approx := match isSRGB, x with
  | true, .over (.ofNat n) 255 => if h : n < linearBytes.size then linearBytes[n] else ofComponent true (.over (.ofNat n) 255)
  | true, .over n d => let i := linearOver d (n : Dyadic); .float (roundNearest binary32 i.middle) (roundedRange binary32 i) none
  | isSRGB, x => ofComponent isSRGB x

/-- spec 067 FR8: a number from the table is the one that the formulae give. -/
theorem bytes_are_known (isSRGB : Bool) (x : DataFormat.Component) : ofKnownComponent isSRGB x = ofComponent isSRGB x := by
  unfold ofKnownComponent
  split
  · split
    · simp [linearBytes]
    · rfl
  · rfl
  · rfl

/-- Whether an `f32` with these bits is what a decoded number can be in a shader. Where the text leaves a choice it is one of the two and nothing between them, and “no number” is a choice of its own: the error color
of ASTC is magenta or a NaN, and no other color. -/
def allows (isSRGB : Bool) : DataFormat.Component → (bits : Nat) → Bool
  | .either this other, bits => allows isSRGB this bits || allows isSRGB other bits
  | .anything _, _ => true
  | x, bits => match ofComponent isSRGB x, binary32.ofBits bits with
    | .float _ (some r) _, some y => r.low ≤ y ∧ y ≤ r.high
    | .float (.infinity isNegative) _ _, none => bits = if isNegative then 0xFF800000 else 0x7F800000
    | .float (.nan _) _ _, none => bits % 2 ^ 23 ≠ 0
    | _, _ => false

/-- The texels of a block as they are here. The alpha is no number of sRGB. -/
def Blocks.texels (b : Blocks) (block : Nat) : Array Texel :=
  (b.decode block).map fun all => .numbers (all.zipIdx.map fun (x, i) => ofKnownComponent (b.isSRGB ∧ i < 3) x)

/-- The layout of such a format has no channels of its own: “f32” with four components. -/
def Blocks.layout : TexelFormatLayout := { channels := [], value := (.f32, [.channel 'r', .channel 'g', .channel 'b', .channel 'a']), bits := 0 }

/-- How many blocks an image has along each axis: “⌈w / 4⌉ × ⌈h / 4⌉” (§18), for “padding is added to ensure that the texture contains a whole number of 4×4 blocks in each dimension” (§22). “For a 3D image built from
2D slices, each 2D slice is a single texel thick” (§23.8). -/
def Blocks.size (b : Blocks) (width height depth : Nat) : Nat × Nat × Nat := ((width + b.width - 1) / b.width, (height + b.height - 1) / b.height, depth)

/-- The blocks that stand behind each other in memory, each as a number whose lowest byte is the first one: “the byte at the lowest address contains bits 0..7” (§23.9). -/
def blocksIn (size : Nat) (bytes : ByteArray) : Array Nat :=
  .ofFn fun (i : Fin (bytes.size / size)) => (List.range size).foldr (fun k n => n * 256 + bytes[i.val * size + k]!.toNat) 0

/-- The texels of an image of `width`×`height` texels, whose blocks stand along the rows with `columns` in each. “The values of padding texels are irrelevant” (§22). -/
def Blocks.image (b : Blocks) (columns width height : Nat) (blocks : Array Nat) : Array Texel :=
  -- Each block that is there is decoded once: a texture that nothing has written has the same one everywhere (`blocks_are_decoded`).
  let all := mapOnce some b.texels blocks
  .ofFn fun (i : Fin (width * height)) =>
    let x := i.val % width
    let y := i.val / width
    ((all[y / b.height * columns + x / b.width]?).bind (·[y % b.height * b.width + x % b.width]?)).getD (.numbers [])

/-- spec 067 FR8: a texel of an image is the one of its block, though each different block is decoded only once. -/
theorem blocks_are_decoded (b : Blocks) (columns width height : Nat) (blocks : Array Nat) : b.image columns width height blocks = .ofFn fun (i : Fin (width * height)) =>
    (((blocks[i.val / width / b.height * columns + i.val % width / b.width]?).map b.texels).bind (·[i.val / width % b.height * b.width + i.val % width % b.width]?)).getD (.numbers []) := by
  have h : mapOnce some b.texels blocks = blocks.map b.texels := mapOnce_eq_map _ _ (fun x y n hx hy => by rw [Option.some.inj hx, Option.some.inj hy]) _
  simp [Blocks.image, h]

end Shaders.Wgsl
