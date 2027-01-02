import Shaders.DataFormat.Block
import Shaders.DataFormat.Gen.Etc

/-!
# ETC2 and EAC

The formats of §22 of the Khronos Data Format Specification, for blocks of 4×4 pixels. A pixel has a letter there, from `a` to `p` down the columns (Figure `etc2-pixellayout`).
-/

namespace Shaders.DataFormat

/-- The letter of a pixel: “the pixel g … would have x = 1 and y = 2”. -/
def letterOf (x y : Nat) : String := (["a", "b", "c", "d", "e", "f", "g", "h", "i", "j", "k", "l", "m", "n", "o", "p"].getD (4 * x + y) "a")

/-- “The function extend4to8bits(·) just replicates the four bits twice.” (§22.9) -/
def extend4to8 (n : Nat) : Int := n * 17

/-- “These five-bit codewords are extended to eight bits by replicating the top three highest-order bits to the three lowest-order bits.” -/
def extend5to8 (n : Nat) : Int := n <<< 3 ||| n >>> 2

/-- “the 6-bit blue and red channels are extended by replicating the two most significant of the six bits to the two least significant of the final 8 bits”, and the green with its 7 bits “in a manner analogous”. -/
def extend6to8 (n : Nat) : Int := n <<< 2 ||| n >>> 4
def extend7to8 (n : Nat) : Int := n <<< 1 ||| n >>> 6

def clamp255 (x : Int) : Int := clampTo 0 255 x

/-- Which mode a block has (§22.1): “First, R and Rd are added, and if the sum is not within the interval [0..31], the 'T' mode is selected. Otherwise, if the sum of G and Gd is outside the interval [0..31],
the 'H' mode is selected. Otherwise, if the sum of B and Bd is outside of the interval [0..31], the 'planar' mode is selected.” -/
inductive EtcMode where
  | individual
  | differential
  | t
  | h
  | planar
deriving DecidableEq, Repr

/-- “First, if the 'differential bit' marked D is set to 0, the 'individual' mode is used.” With punchthrough alpha that bit says something else, and “there is no individual mode” (§22). -/
def etcMode (block : Nat) (hasAlphaBit : Bool) : EtcMode :=
  let field := Gen.etc2Selection.get block
  let isOutside (one two : String) : Bool := let sum := (field one : Int) + signed 3 (field two); sum < 0 ∨ sum > 31
  if ¬hasAlphaBit ∧ field "D" = 0 then .individual
  else if isOutside "R" "Rd" then .t
  else if isOutside "G" "Gd" then .h
  else if isOutside "B" "Bd" then .planar
  else .differential

/-- A color with the same number added to each channel, “clamped to within [0..255]”. -/
def lighter (color : List Int) (by_ : Int) : List Int := color.map fun x => clamp255 (x + by_)

/-- The colors of a block of 64 bits (§22.1), and with a bit for its alpha (§22.9), where the last component is 0 or 255. -/
def etcColors (block : Nat) (hasAlphaBit : Bool) (x y : Nat) : List Int :=
  let index := Gen.etc2Indices.get block (letterOf x y)
  -- “if the 'opaque'-bit is zero, the alpha-value depends on the pixel indices; if MSB==1 and LSB==0, the alpha value will be zero, otherwise it will be 255. Finally, if the alpha value equals 0, the red,
  -- green and blue components will also be zero.”
  let isOpaque := ¬hasAlphaBit ∨ block.testBit 33
  let withAlpha (color : List Int) : List Int := if ¬isOpaque ∧ index = 2 then [0, 0, 0, 0] else color ++ [255]
  -- The flip bit, bit 32: “the block is divided into two 2×4 subblocks side-by-side” without it, and with it “into two 4×2 subblocks on top of each other”.
  let painted (field : String → Nat) (one two : List Int) : List Int :=
    let isSecond := if field "FB" = 0 then x ≥ 2 else y ≥ 2
    let table := (if isOpaque then Gen.etc2Modifiers else Gen.etc2ModifiersWithAlpha).getD (field (if isSecond then "table2" else "table1")) []
    lighter (if isSecond then two else one) (table.getD (Gen.etc2Order.getD index 0) 0)
  match etcMode block hasAlphaBit with
  | .individual =>
    let field := Gen.etc2Individual.get block
    withAlpha (painted field (["R", "G", "B"].map (extend4to8 <| field ·)) (["R2", "G2", "B2"].map (extend4to8 <| field ·)))
  | .differential =>
    let field := Gen.etc2Differential.get block
    let second (letter : String) : Int := extend5to8 ((field letter : Int) + signed 3 (field (letter ++ "d"))).toNat
    withAlpha (painted field (["R", "G", "B"].map (extend5to8 <| field ·)) (["R", "G", "B"].map second))
  | .t =>
    let field := Gen.etc2T.get block
    let one := ["R", "G", "B"].map (extend4to8 <| field ·)
    let two := ["R2", "G2", "B2"].map (extend4to8 <| field ·)
    let d := Gen.etc2Distances.getD (field "da" * 2 ||| field "db") 0
    withAlpha (([one, lighter two d, two, lighter two (-d)]).getD index one)
  | .h =>
    let field := Gen.etc2H.get block
    let one := ["R", "G", "B"].map (extend4to8 <| field ·)
    let two := ["R2", "G2", "B2"].map (extend4to8 <| field ·)
    -- “the least significant bit is computed as (base color 1 value ≥ base color 2 value), the 'value' of a color for the comparison being equal to (R ≪ 16) + (G ≪ 8) + B”
    let value (color : List Int) : Int := color.foldl (fun n x => n * 256 + x) 0
    let d := Gen.etc2Distances.getD (field "da" * 4 ||| field "db" * 2 ||| (if value one ≥ value two then 1 else 0)) 0
    withAlpha (([lighter one d, lighter one (-d), lighter two d, lighter two (-d)]).getD index one)
  | .planar =>
    let field := Gen.etc2Planar.get block
    -- “R(x,y) = clamp255((x × (Rh − R) + y × (Rv − R) + 4 × R + 2) ≫ 2)”
    let channel (letter : String) (extend : Nat → Int) : Int :=
      let own := extend (field letter)
      clamp255 ((x * (extend (field (letter ++ "h")) - own) + y * (extend (field (letter ++ "v")) - own) + 4 * own + 2) >>> 2)
    -- “Note that the alpha component is always 255 in the planar mode.”
    [channel "R" extend6to8, channel "G" extend7to8, channel "B" extend6to8, 255]

/-- RGB ETC2, and with punchthrough alpha: “This specification gives the output for each compression mode in 8-bit integer colors between 0 and 255, and these values all need to be divided by 255”. -/
def etc2 (hasAlphaBit : Bool) (block : Nat) : Texels := texelsOf 4 4 fun x y => (etcColors (bigEndian block 0) hasAlphaBit x y).map .byte

/-- ETC1 (§21), which has the two modes `individual` and `differential` alone. A sum that is below 0 or above 31 is no other mode there: “For over- or underflowing values, the behavior is undefined for all pixels in the
4×4 block.” What a decoder of ETC2 has for them is taken here, for “an older ETC1 texture can be decoded using an ETC2-compliant decoder” (§22). -/
def etc1 (block : Nat) : Texels :=
  let own := etc2 false block
  match etcMode (bigEndian block 0) false with
  | .individual | .differential => own
  | _ => own.map fun all => (all.take 3).map .anything ++ [.one]

/-- spec 067 FR8: a block of ETC1 is decoded as one of ETC2, unless its colors go over or under: RGB ETC2 “is a superset of the older ETC1 format” (§22). So what browsers show of ETC2 holds for ETC1, too. -/
theorem etc1_is_etc2 (block : Nat) (h : etcMode (bigEndian block 0) false = .individual ∨ etcMode (bigEndian block 0) false = .differential) : etc1 block = etc2 false block := by
  rcases h with h | h <;> simp [etc1, h]

/-- The modifier of a pixel in a block of EAC, and the multiplier: “Bits 51..48 form a 4-bit index used to select one of 16 pre-determined 'modifier tables'” (§22.5). -/
def eacModifier (block x y : Nat) : Int × Int :=
  let field := Gen.eacFields.get block
  (((Gen.eacModifiers.getD (field "tableindex") []).getD (Gen.eacIndices.get block (letterOf x y)) 0), field "multiplier")

/-- RGBA ETC2 (§22.3): the first 64 bits have the alpha, “clamp255(base codeword + modifier × multiplier)”, and the others the color. -/
def etc2WithAlpha (block : Nat) : Texels := texelsOf 4 4 fun x y =>
  let own := bigEndian block 0
  let (modifier, multiplier) := eacModifier own x y
  let alpha := clamp255 (Gen.eacFields.get own "basecodeword" + modifier * multiplier)
  ((etcColors (bigEndian block 8) false x y).take 3 ++ [alpha]).map .byte

/-- A channel of EAC with 11 bits. Without a sign it is “clamp2(base codeword × 8 + 4 + modifier × multiplier × 8)” over 2047 (§22.5), and with one “clamp2(base codeword × 8 + modifier × multiplier × 8)” over
1023 (§22.7), where “the value -128 is not allowed; however, if it should occur anyway it must be treated as -127”. “If the multiplier value is zero …, we should set the multiplier to 1.0 / 8.0”. -/
def eacNumber (block : Nat) (isSigned : Bool) (x y : Nat) : Int :=
  let base := Gen.eacFields.get block "basecodeword"
  let (modifier, multiplier) := eacModifier block x y
  let added := if multiplier = 0 then modifier else modifier * multiplier * 8
  if isSigned then clampTo (-1023) 1023 (max (-127) (signed 8 base) * 8 + added) else clampTo 0 2047 (base * 8 + 4 + added)

/-- The same as a component: “a negative 11-bit value must first be made positive before bit replication, and then made negative again” (§22.7), so the sign is no bit of the number. -/
def eacChannel (block : Nat) (isSigned : Bool) (x y : Nat) : Component :=
  let n := eacNumber block isSigned x y
  .extended (n < 0) (if isSigned then 10 else 11) n.natAbs

def eacR11 (isSigned : Bool) (block : Nat) : Texels := texelsOf 4 4 fun x y => [eacChannel (bigEndian block 0) isSigned x y, .zero, .zero, .one]

/-- “Both 64-bit integers are decoded in the same way as R11 EAC”, the second one for green (§22.6). -/
def eacRG11 (isSigned : Bool) (block : Nat) : Texels := texelsOf 4 4 fun x y =>
  [eacChannel (bigEndian block 0) isSigned x y, eacChannel (bigEndian block 8) isSigned x y, .zero, .one]

end Shaders.DataFormat
