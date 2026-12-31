import JpegXl.Decode

/-!
# Tests of what a codestream says before its samples, and of the small functions (ISO/IEC 18181-1)
-/

namespace JpegXl.HeaderTest

deriving instance BEq for Except

def bytes (hex : String) : ByteArray :=
  let digit (c : Char) : Nat := if c.isDigit then c.toNat - 48 else c.toNat - 87
  let rec go : List Char → ByteArray → ByteArray
    | a :: b :: more, out => go more (out.push (16 * digit a + digit b).toUInt8)
    | _, out => out
  go hex.toList .empty

/-- What a reader makes of bits, the first one first, and how many of them it takes. -/
def of {α : Type} (m : M α) (bits : List Nat) : Except Stop (α × Nat) :=
  let data := (List.range ((bits.length + 7) / 8)).map fun i => ((List.range 8).foldl (init := 0) fun n k => n + bits.getD (8 * i + k) 0 <<< k).toUInt8
  m.on ⟨data.toArray⟩ 0 bits.length

/-- spec 066 FR16: numbers in one of four ways, with the examples of the text (B.2.2). -/
def numbers_are_said_in_four_ways : Bool :=
  of (u32 (.value 8) (.value 16) (.value 32) (.bits 7)) [0, 1] == .ok (32, 2) && of (u32 (.bits 2) (.bits 4) (.bits 6) (.bits 8)) [1, 0, 1, 1, 1, 0] == .ok (7, 6) &&
    of (u32 (.value 0) (.value 0) (.value 0) (.bits 8 4294967295)) [1, 1, 1, 0, 0, 0, 0, 0, 0, 0] == .ok (0, 10) && of (u 0) [] == .ok (0, 0) && of (u 3) [1, 1] == .error .short

#guard numbers_are_said_in_four_ways

/-- spec 066 FR16: the largest number of 64 bits is 73 ones (B.2.3), and shorter ones have the other ways. -/
def long_numbers_go_up_to_64_bits : Bool :=
  of u64 (.replicate 73 1) == .ok (2 ^ 64 - 1, 73) && of u64 [0, 0] == .ok (0, 2) && of u64 [1, 0, 1, 0, 0, 0] == .ok (2, 6) && of u64 ([0, 1] ++ .replicate 8 0) == .ok (17, 10) &&
    of u64 ([1, 1] ++ .replicate 12 1 ++ [0]) == .ok (4095, 15)

#guard long_numbers_go_up_to_64_bits

/-- spec 066 FR16: numbers of 16 bits are those of IEEE 754, without infinities (B.2.4). -/
def halves_have_no_infinity : Bool :=
  let bits (n : Nat) : List Nat := (List.range 16).map fun i => n / 2 ^ i % 2
  binary16 0x3C00 == 1 && binary16 0xC000 == -2 && binary16 0x7BFF == 65504 && binary16 1 == Float.scaleB 1 (-24) && (of f16 (bits 0x7C00)).toOption.isNone && (of f16 (bits 0x7BFF)).toOption.isSome

#guard halves_have_no_infinity

/-- spec 066 FR16: bits up to the next byte are 0 (B.2.7). -/
def bytes_are_filled_with_zeros : Bool :=
  of (do let _ ← u 3; toByte) [1, 1, 1, 0, 0, 0, 0, 0] == .ok ((), 8) && of (do let _ ← u 3; toByte) [1, 1, 1, 0, 0, 1, 0, 0] == .error (.wrong "B.2.7")

#guard bytes_are_filled_with_zeros

/-- spec 066 FR16: a sample is a part of the largest one, or a number of IEEE 754 with other numbers of bits (D.3.5). -/
def samples_stand_for_numbers : Bool :=
  let half : Depth := { bits := 16, exponent := 5 }
  let whole : Depth := { bits := 32, exponent := 8 }
  let three : Depth := { bits := 8, exponent := 3 }
  ({} : Depth).real 255 == 1 && ({ bits := 10 } : Depth).real 1023 == 1 && ({} : Depth).real (-255) == -1 && half.real 0x3C00 == 1 && half.real 0xC000 == -2 && half.real 1 == Float.scaleB 1 (-24) &&
    whole.real 1065353216 == 1 && whole.real (-1082130432) == -1 && three.real 0x30 == 1 && three.real 0x31 == 1.0625

#guard samples_stand_for_numbers

/-- spec 066 FR16: a width by the shape of the image (D.2). -/
def widths_follow_from_shapes : Bool := (List.range 7).map (fun r => widthFor 900 (r + 1)) == [900, 1080, 1200, 1350, 1600, 1125, 1800]

#guard widths_follow_from_shapes

/-- spec 066 FR16: the example of the text for bytes that stand in rows (E.4.5), with rows of the same length and not. -/
def bytes_are_taken_by_columns : Bool :=
  Icc.shuffled [1, 2, 3, 4, 5, 6, 7] 2 == [1, 5, 2, 6, 3, 7, 4] && Icc.shuffled [1, 2, 3, 4, 5, 6, 7, 8] 4 == [1, 3, 5, 7, 2, 4, 6, 8] &&
    Icc.shuffled [1, 2, 3, 4, 5, 6] 4 == [1, 3, 5, 6, 2, 4]

#guard bytes_are_taken_by_columns

/-- spec 066 FR16: a profile whose data are 0 is what a profile usually is (E.4.3): its size, the names in its header, and the light of its connection space. A list of
two tags, and content with the name of a sort of tag (E.4.4, E.4.5). -/
def profiles_come_from_commands : Bool :=
  let zeros (n : Nat) : List UInt8 := .replicate n 0
  let short := Icc.decode ⟨([84, 0] ++ zeros 84 : List UInt8).toArray⟩
  let text (b : ByteArray) (i n : Nat) : List UInt8 := (b.extract i (i + n)).data.toList
  -- One tag with its size, three that stand behind each other, the end of the list, and the name of a curve.
  let long := Icc.decode ⟨([0xBC, 0x01, 6, 5, 4 + 128, 2, 3, 0, 21] ++ zeros 128 : List UInt8).toArray⟩
  short.toOption.any (fun b => b.size == 84 && text b 0 4 == [0, 0, 0, 84] && text b 12 12 == Icc.ascii "mntrRGB XYZ " && text b 36 4 == Icc.ascii "acsp" &&
      text b 68 12 == [0, 0, 246, 214, 0, 1, 0, 0, 0, 0, 211, 45]) &&
    long.toOption.any (fun b => b.size == 188 && text b 128 16 == [0, 0, 0, 4] ++ Icc.ascii "cprt" ++ [0, 0, 0, 176, 0, 0, 0, 2] &&
      text b 144 12 == Icc.ascii "rXYZ" ++ [0, 0, 0, 178, 0, 0, 0, 20] && text b 168 12 == Icc.ascii "bXYZ" ++ [0, 0, 0, 218, 0, 0, 0, 20] && text b 180 8 == Icc.ascii "curv" ++ [0, 0, 0, 0]) && (Icc.decode ⟨#[84, 0, 1]⟩).toOption.isNone

#guard profiles_come_from_commands

/-- spec 066 FR16: a mirror at each edge, which shows the last sample twice (5.2), and more than once where the image is small. -/
def edges_are_mirrors : Bool :=
  [-1, -2, -3, 0, 2, 3, 4, 5, 6, 7].map (mirror 3 ·) == [0, 1, 2, 0, 2, 2, 1, 0, 0, 1] && mirror 1 (-5) == 0 && mirror 2 7 == 0

#guard edges_are_mirrors

/-- spec 066 FR16: the lowest frequencies come first, and the others by how far they are from the first one, there and back (I.3.2). -/
def coefficients_go_back_and_forth : Bool :=
  let first (long short n : Nat) : List (Nat × Nat) := ((naturalOrder long short).extract 0 n).toList.map fun p => (p % long, p / long)
  first 8 8 10 == [(0, 0), (1, 0), (0, 1), (0, 2), (1, 1), (2, 0), (3, 0), (2, 1), (1, 2), (0, 3)] && first 16 8 4 == [(0, 0), (1, 0), (0, 1), (2, 0)] &&
    orderSizes.all fun (long, short) => ((naturalOrder long short).qsort (· < ·)) == Array.range (long * short)

#guard coefficients_go_back_and_forth

/-- spec 066 FR16: which weight is for which sample when there are to be twice as many (K.2): the first quarter of the example, and the last. -/
def weights_are_those_of_the_example : Bool :=
  let ink (x y : Nat) : Plane := .make 5 5 fun i j => if i = x && j = y then 1 else 0
  let weights := (Array.range 15).map Float.ofNat
  -- The sample in the middle of the five makes 2 × 2; the least and the greatest around it are 0 and 1.
  let own (x y : Nat) (at_ : Nat × Nat) : Float := (upsampled (ink x y) 2 (weights.map (· / 100)) 10 10).at_ (4 + at_.1) (4 + at_.2) * 100
  let near (a b : Float) : Bool := (a - b).abs < 1e-9
  near (own 0 0 (0, 0)) 0 && near (own 1 0 (0, 0)) 1 && near (own 3 2 (0, 0)) 10 && near (own 4 4 (0, 0)) 14 && near (own 0 0 (1, 0)) 4 && near (own 0 4 (0, 1)) 0 && near (own 4 4 (1, 1)) 0 &&
    near (own 0 0 (1, 1)) 14

#guard weights_are_those_of_the_example

/-- spec 066 FR16: functions that numbers of IEEE 754 don't have themselves are within a few units of their last place. -/
def functions_are_near : Bool :=
  let near (a b : Float) : Bool := (a - b).abs ≤ 1e-15 * max 1 b.abs
  near (Real.ln 10) 2.302585092994046 && near (Real.exp 1) 2.718281828459045 && near (Real.pow 2 0.5) 1.4142135623730951 && near (Real.pow 0.5 2.4) 0.18946457081379975 &&
    near (Real.erf 0.5) 0.5204998778130465 && near (Real.erf (-2)) (-0.9953222650189527) && Real.erf 7 == 1 && Real.pow 0 0.3 == 0 && near (Real.ln 1e-10) (-23.025850929940457)

#guard functions_are_near

/-- spec 066 FR16: a transform of cosines and back, for every size there is, and a first coefficient alone is an even surface (I.7). -/
def cosines_go_there_and_back : Bool :=
  let t := Cosines.new ()
  [(8, 8), (16, 8), (8, 16), (4, 8), (8, 32), (32, 8)].all fun (rows, columns) =>
    let samples : FloatArray := (List.range (rows * columns)).foldl (init := .empty) fun all i => all.push (Float.ofNat ((i * i * 7 + i * 13) % 101))
    let back := t.samples rows columns (t.coefficients rows columns samples)
    let even := t.samples rows columns ((zeros (rows * columns)).put 0 3)
    (List.range (rows * columns)).all fun i => (back.at_ i - samples.at_ i).abs < 1e-10 && even.at_ i == 3

#guard cosines_go_there_and_back

/-- spec 066 FR16: every small transform makes an even surface of a first coefficient alone, but for the parts of AFV, whose first numbers have other factors (I.9). -/
def first_coefficients_are_averages : Bool :=
  let t := Tables.new ()
  let one := (zeros 64).put 0 2
  [0, 1, 2, 3, 12, 13, 14, 15, 16, 17].all fun type => (List.range 64).all fun i => ((t.samples type one).at_ i - 2).abs < 1e-12

#guard first_coefficients_are_averages

end JpegXl.HeaderTest
