import JpegXl.Entropy

/-!
# The headers of an image (ISO/IEC 18181-1, annexes D and E)

What each bundle has is in a table of the text, a row for each field in their order: under which condition it is there, how it is written, and what it is where it isn't
there. Each reader here goes through the rows of one.
-/

namespace JpegXl

/-! ## Colors (annex E) -/

/-- `Customxy`, by a million (Table E.2). -/
structure Point where
  x : Int
  y : Int
deriving Repr, DecidableEq, Inhabited

def Point.read : M Point := do
  let one := u32 (.bits 19) (.bits 19 524288) (.bits 20 1048576) (.bits 21 2097152)
  return { x := signed (← one), y := signed (← one) }

/-- `ColourEncoding` (Table E.1). -/
structure Colors where
  hasIcc : Bool := false
  /-- 0 for red, green and blue, 1 for gray, 2 for XYB, 3 for what nobody knows (Table E.3). -/
  space : Nat := 0
  /-- Table E.4 -/
  white : Nat := 1
  whitePoint : Point := default
  /-- Table E.5 -/
  primaries : Nat := 1
  red : Point := default
  green : Point := default
  blue : Point := default
  /-- By ten millions, where the light is a power of the number (Table E.7). -/
  gamma? : Option Nat := none
  /-- Table E.6 -/
  transfer : Nat := 13
  /-- Table E.8 -/
  intent : Nat := 1
deriving Repr, DecidableEq, Inhabited

namespace Colors

def isGray (own : Colors) : Bool := own.space = 1

def read : M Colors := do
  if ← bool then return {}
  let hasIcc ← bool
  let space ← enum [0, 1, 2, 3] "E.2"
  if hasIcc then return { hasIcc, space }
  let mut own : Colors := { space }
  if space ≠ 2 then
    own := { own with white := ← enum [1, 2, 10, 11] "E.2" }
    if own.white = 2 then own := { own with whitePoint := ← Point.read }
    if space ≠ 1 then
      own := { own with primaries := ← enum [1, 2, 9, 11] "E.2" }
      if own.primaries = 2 then own := { own with red := ← Point.read, green := ← Point.read, blue := ← Point.read }
  if ← bool then
    let gamma ← u 24
    must "E.2" (0 < gamma && gamma ≤ 10000000)
    own := { own with gamma? := some gamma }
  else own := { own with transfer := ← enum [1, 2, 8, 13, 16, 17, 18] "E.2" }
  own := { own with intent := ← enum [0, 1, 2, 3] "E.2" }
  -- XYB is what it is (Table E.3).
  if space = 2 then must "E.2" (own.gamma? = some 3333333)
  return own

end Colors

/-- `ToneMapping` (Table E.9). -/
structure Tone where
  /-- What the number 1 stands for, in cd/m², and the darkest there is. -/
  intensity : Float := 255
  darkest : Float := 0
  isRelative : Bool := false
  linearBelow : Float := 0
deriving Repr, Inhabited

def Tone.read : M Tone := do
  if ← bool then return {}
  let own : Tone := { intensity := ← f16, darkest := ← f16, isRelative := ← bool, linearBelow := ← f16 }
  must "E.3" (0 < own.intensity && 0 ≤ own.darkest && own.darkest ≤ own.intensity && 0 ≤ own.linearBelow && (!own.isRelative || own.linearBelow ≤ 1))
  return own

/-! ## Sizes and what stands in the image (annex D) -/

structure Size where
  width : Nat
  height : Nat
deriving Repr, DecidableEq, Inhabited

/-- `AspectRatio` (D.2) -/
def widthFor (height ratio : Nat) : Nat := match ratio with
  | 1 => height
  | 2 => height * 6 / 5
  | 3 => height * 4 / 3
  | 4 => height * 3 / 2
  | 5 => height * 16 / 9
  | 6 => height * 5 / 4
  | _ => height * 2

/-- A size of one way in eighths or of another, whose width can be said by its shape. -/
def Size.by (eighths : M Nat) (all : M Nat) : M Size := do
  let isSmall ← bool
  let one : M Nat := if isSmall then return 8 * (← eighths) else all
  let height ← one
  let ratio ← u 3
  return { height, width := ← if ratio = 0 then one else pure (widthFor height ratio) }

/-- `SizeHeader` (Table D.2) -/
def Size.read : M Size := Size.by (return 1 + (← u 5)) (u32 (.bits 9 1) (.bits 13 1) (.bits 18 1) (.bits 30 1))

/-- `PreviewHeader` (Table D.5) -/
def Size.readPreview : M Size := do
  let own ← Size.by (u32 (.value 16) (.value 32) (.bits 5 1) (.bits 9 33)) (u32 (.bits 6 1) (.bits 8 65) (.bits 10 321) (.bits 12 1345))
  must "D.3.3" (own.width ≤ 4096 && own.height ≤ 4096)
  return own

/-- `AnimationHeader` (Table D.6): how many ticks a second has, how often it runs, 0 for without end, and whether frames say times. -/
structure Animation where
  ticks : Nat
  seconds : Nat
  loops : Nat
  hasTimes : Bool
deriving Repr, DecidableEq, Inhabited

def Animation.read : M Animation := do
  return {
    ticks := ← u32 (.value 100) (.value 1000) (.bits 10 1) (.bits 30 1), seconds := ← u32 (.value 1) (.value 1001) (.bits 8 1) (.bits 10 1)
    loops := ← u32 (.value 0) (.bits 3) (.bits 16) (.bits 32), hasTimes := ← bool }

/-- `BitDepth` (Table D.7): how many bits a sample has, and how many of them are an exponent, 0 for a whole number. -/
structure Depth where
  bits : Nat := 8
  exponent : Nat := 0
deriving Repr, DecidableEq, Inhabited

def Depth.read : M Depth := do
  if ← bool then
    let bits ← u32 (.value 32) (.value 16) (.value 24) (.bits 6 1)
    let exponent := 1 + (← u 4)
    must "D.3.5" (2 ≤ exponent && exponent ≤ 8 && exponent + 3 ≤ bits && bits ≤ exponent + 24)
    return { bits, exponent }
  let bits ← u32 (.value 8) (.value 10) (.value 12) (.bits 6 1)
  must "D.3.5" (bits ≤ 31)
  return { bits }

/-- The number that a sample of so many bits stands for: a part of the largest one, or what IEEE 754 makes of its bits (D.3.5). -/
def Depth.real (own : Depth) (sample : Int) : Float :=
  if own.exponent = 0 then Float.ofInt sample / Float.ofNat (2 ^ own.bits - 1)
  else
    let mantissa := own.bits - own.exponent - 1
    let n := (sample % 2 ^ own.bits).toNat
    let power := n / 2 ^ mantissa % 2 ^ own.exponent
    let part := n % 2 ^ mantissa
    let bias := 2 ^ (own.exponent - 1) - 1
    let size := if power = 0 then Float.scaleB (Float.ofNat part) (1 - bias - mantissa)
      else Float.scaleB (Float.ofNat (2 ^ mantissa + part)) (power - bias - mantissa)
    if n / 2 ^ (own.bits - 1) % 2 = 1 then -size else size

/-- What an extra channel is for (Table D.9). -/
inductive Extra where
  | alpha (isAssociated : Bool)
  | depth
  | spot (red green blue solidity : Float)
  | mask
  | black
  | filter (channel : Nat)
  | thermal
  /-- One that has to be understood, and one that needs not be. -/
  | unknown (isOptional : Bool)
deriving Repr, Inhabited

/-- `ExtraChannelInfo` (Table D.8) -/
structure ExtraChannel where
  kind : Extra := .alpha false
  depth : Depth := {}
  /-- By how many halvings the channel is smaller than the image. -/
  shift : Nat := 0
  name : String := ""
deriving Repr, Inhabited

def ExtraChannel.read : M ExtraChannel := do
  if ← bool then return {}
  let type ← enum [0, 1, 2, 3, 4, 5, 6, 15, 16] "D.3.6"
  let depth ← Depth.read
  let shift ← u32 (.value 0) (.value 3) (.value 4) (.bits 3 1)
  let name ← readName "D.3.6" (← u32 (.value 0) (.bits 4) (.bits 5 16) (.bits 10 48))
  let kind ← match type with
    | 0 => pure (Extra.alpha (← bool))
    | 1 => pure .depth
    | 2 => pure (.spot (← f16) (← f16) (← f16) (← f16))
    | 3 => pure .mask
    | 4 => pure .black
    | 5 => pure (.filter (← u32 (.value 1) (.bits 2) (.bits 4 3) (.bits 8 19)))
    | 6 => pure .thermal
    | 15 => pure (.unknown false)
    | _ => pure (.unknown true)
  return { kind, depth, shift, name }

/-- `OpsinInverseMatrix` (Table L.1) -/
structure Opsin where
  matrix : Array Float := #[Gen.opsin.inv_mat00, Gen.opsin.inv_mat01, Gen.opsin.inv_mat02, Gen.opsin.inv_mat10, Gen.opsin.inv_mat11, Gen.opsin.inv_mat12,
    Gen.opsin.inv_mat20, Gen.opsin.inv_mat21, Gen.opsin.inv_mat22]
  bias : Array Float := #[Gen.opsin.opsin_bias0, Gen.opsin.opsin_bias1, Gen.opsin.opsin_bias2]
  quantBias : Array Float := #[Gen.opsin.quant_bias0, Gen.opsin.quant_bias1, Gen.opsin.quant_bias2]
  numerator : Float := Gen.opsin.quant_bias_numerator
deriving Repr, Inhabited

def Opsin.read : M Opsin := do
  if ← bool then return {}
  return { matrix := ← many 9 f16, bias := ← many 3 f16, quantBias := ← many 3 f16, numerator := ← f16 }

/-- `ImageMetadata` (Table D.3) with the size (Table D.1). -/
structure Image where
  size : Size
  /-- 1 to 8, as in Table D.4. -/
  orientation : Nat := 1
  intrinsic? : Option Size := none
  preview? : Option Size := none
  animation? : Option Animation := none
  depth : Depth := {}
  isNarrow : Bool := true
  extra : Array ExtraChannel := #[]
  isXyb : Bool := true
  colors : Colors := {}
  tone : Tone := {}
  opsin : Opsin := {}
  /-- The weights for twice, four and eight times as many samples (K.2). -/
  weights : Array (Array Float) := #[Gen.upsampling2, Gen.upsampling4, Gen.upsampling8]
deriving Repr, Inhabited

/-- `Headers` (D.1) -/
def Image.read : M Image := do
  must "D.1" ((← u 16) = 0x0AFF)
  let mut own : Image := { size := ← Size.read }
  unless ← bool do
    let hasMore ← bool
    if hasMore then
      own := { own with orientation := 1 + (← u 3) }
      if ← bool then own := { own with intrinsic? := ← Size.read }
      if ← bool then own := { own with preview? := ← Size.readPreview }
      if ← bool then own := { own with animation? := ← Animation.read }
    own := { own with depth := ← Depth.read, isNarrow := ← bool }
    let count ← u32 (.value 0) (.value 1) (.bits 4 2) (.bits 12 1)
    own := { own with extra := ← many count ExtraChannel.read, isXyb := ← bool, colors := ← Colors.read }
    if hasMore then own := { own with tone := ← Tone.read }
    extensions
  unless ← bool do
    if own.isXyb then own := { own with opsin := ← Opsin.read }
    let mask ← u 3
    for (bit, count) in [(0, 15), (1, 55), (2, 210)] do
      if mask.testBit bit then
        let all ← many count f16
        own := { own with weights := own.weights.setIfInBounds bit all }
  return own

/-- How many channels of color there are where a frame isn't in XYB. -/
def Image.colorCount (own : Image) : Nat := if own.colors.isGray then 1 else 3

/-- The channel of the main transparency (L.4). -/
def Image.alpha? (own : Image) : Option Nat := own.extra.findIdx? fun one => one.kind matches .alpha _

end JpegXl
