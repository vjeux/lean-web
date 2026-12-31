import Raster.CodePoints

/-!
# Tests of the code points of colors (ITU-T H.273, 8.1 and 8.2)

The matrices are held to those that CSS Color 4 prints, which come from the same chromaticities by other hands, and the functions to the numbers that the text itself has, to those of CSS Color HDR and to each other.
-/

namespace Raster.CodePoints.Test

open Raster Raster.Real

/-- Whether bounds have a number with so many digits, in the last of which it can be wrong by one, and are near to each other. -/
def isNear (i : Option Interval) (n : Int) (digits : Nat) : Bool := match i with
  | some i => i.meets ⟨(ofRat 80 (mkRat (n - 1) (10 ^ digits))).low, (ofRat 80 (mkRat (n + 1) (10 ^ digits))).high⟩ && i.high - i.low ≤ twoTo (-40)
  | none => false

def primaries (number : Nat) : Primaries := (Primaries.ofCode? number).getD default

/-- spec 065 FR5 (8.1): the matrices for sRGB, Display P3 and BT.2020 are those of CSS Color 4 (§18), fraction by fraction. -/
def matrices_are_those_of_css : Bool :=
  (primaries 1).toXyz? == some ⟨((506752 / 1228815, 87881 / 245763, 12673 / 70218), (87098 / 409605, 175762 / 245763, 12673 / 175545), (7918 / 409605, 87881 / 737289, 1001167 / 1053270))⟩ &&
  (primaries 12).toXyz? == some ⟨((608311 / 1250200, 189793 / 714400, 198249 / 1000160), (35783 / 156275, 247089 / 357200, 198249 / 2500400), (0, 32229 / 714400, 5220557 / 5000800))⟩ &&
  (primaries 9).toXyz? == some ⟨((63426534 / 99577255, 20160776 / 139408157, 47086771 / 278816314), (26158966 / 99577255, 472592308 / 697040785, 8267143 / 139408157), (0, 19567812 / 697040785, 295819943 / 278816314))⟩

/-- spec 065 FR5 (8.1): the primaries that are X, Y and Z change nothing but white, which there has as much of each. -/
def xyz_is_itself : Bool := (primaries 10).toXyz? == some ⟨((1, 0, 0), (0, 1, 0), (0, 0, 1))⟩

/-- Rounded to so many places. -/
def rounded (digits : Nat) (v : Rat × Rat × Rat) : Int × Int × Int := let r (x : Rat) : Int := roundAway (x * (10 ^ digits : Nat)); (r v.1, r v.2.1, r v.2.2)

/-- spec 065 FR5 (8.1): from one set of primaries to another: BT.709 to BT.2020 as every table has it, white to white also where the two whites differ, and back again; and white D50 for D65 is that of CSS Color 4. -/
def primaries_go_over : Bool :=
  let wide := (primaries 1).between? (primaries 9)
  wide.map (fun m => (rounded 4 m.rows.1, rounded 4 m.rows.2.1, rounded 4 m.rows.2.2)) == some ((6274, 3293, 433), (691, 9195, 114), (164, 880, 8956)) &&
  [1, 4, 5, 6, 8, 9, 10, 11, 12, 22].all (fun a => [1, 4, 8, 9, 11, 22].all fun b =>
    match (primaries a).between? (primaries b), (primaries b).between? (primaries a) with
    | some m, some n => m.apply (1, 1, 1) == (1, 1, 1) && (a = b || n.times m == ⟨((1, 0, 0), (0, 1, 0), (0, 0, 1))⟩)
    | _, _ => false) &&
  (Primaries.adapted? ⟨3457 / 10000, 3585 / 10000⟩ d65).map (fun m => (rounded 10 m.rows.1, rounded 10 m.rows.2.1, rounded 10 m.rows.2.2)) ==
    some ((9554734215, -230984549, 632592432), (-283697093, 10099953981, 210414412), (123140149, -205076493, 13303659262))

/-- spec 065 FR5 (Table 2): the numbers that are reserved, and the one that says nothing, have no primaries, and none has a function without being in Table 3. -/
def reserved_numbers_say_nothing : Bool :=
  (List.range 256).filter (fun n => (Primaries.ofCode? n).isSome) == [1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 22] && (List.range 256).filter (fun n => (Curve.ofCode? n).isSome) == [1] ++ (List.range 15).map (· + 4) &&
  Curve.ofCode? 13 0 != Curve.ofCode? 13 5

/-- The function of a number. -/
def coded (number : Nat) (matrix : Nat := 0) : Coded := .of ((Curve.ofCode? number matrix).getD default)

/-- spec 065 FR5 (8.2): `α` and `β` of BT.709 with the digits that the text prints, and those of sRGB, where its line and its power really meet. -/
def lines_meet_their_powers : Bool :=
  isNear (some (coded 1).alpha) 1099296826809442 15 && isNear (some (coded 1).beta) 18053968510807 15 && isNear (some (coded 13).alpha) 10550107189475866 16 && isNear (some (coded 13).beta) 30412825601275 16

/-- spec 065 FR5 (Table 3): what each function has for half of the light: worked out from its line in the table by another program, with binary64 and another way to find the joint. -/
def functions_are_those_of_the_table : Bool :=
  let half (number : Nat) (n : Int) : Bool := isNear ((coded number).number (1 / 2)) n 9
  half 1 705435553 && half 4 729740053 && half 5 780709182 && half 6 705435553 && half 7 702146280 && half 8 500000000 && half 9 849485002 && half 10 879588002 && half 11 705435553 && half 12 705435553 &&
  half 13 735354294 && half 16 926546704 && half 17 740738422 && half 18 871643471 &&
  -- White, and what is on a line.
  [1, 4, 5, 7, 8, 9, 10, 11, 12, 13, 16].all (fun n => isNear ((coded n).number 1) 1000000000 9) && isNear ((coded 1).number (1 / 100)) 45 3 && isNear ((coded 7).number (1 / 100)) 40 3 &&
  isNear ((coded 13).number (1 / 1000)) 12920 6 && isNear ((coded 18).number (1 / 12)) 500000000 9 && isNear ((coded 18).number 1) 999999996 9 && isNear ((coded 17).number (5237 / 4800)) 1000000000 9 &&
  -- The two logarithms are 0 up to where they would be below it.
  isNear ((coded 9).number (1 / 100)) 0 9 && (coded 9).number (1 / 200) == some (.point 0) && isNear ((coded 10).number (1 / 1000)) 0 9 && isNear ((coded 10).number (1 / 100)) 200000000 9

/-- spec 065 FR5 (Table 3): light below 0 has a number in three of the functions, and in no other. -/
def light_below_nothing : Bool :=
  isNear ((coded 11).number (-1 / 2)) (-705435553) 9 && isNear ((coded 13 5).number (-1 / 2)) (-735354294) 9 && isNear ((coded 12).number (-1 / 4)) (-250000000) 9 && ((coded 12).number (-3 / 10)).isNone &&
  isNear ((coded 12).number (-1 / 1000)) (-4500) 6 && [1, 4, 5, 7, 8, 9, 10, 13, 16, 17, 18].all fun n => ((coded n).number (-1 / 10)).isNone && ((coded n).light (-1 / 10)).isNone

/-- spec 065 FR5 (Table 3): the light for a number has that number again, for every function and on both sides of its joint. -/
def functions_go_back : Bool :=
  [1, 4, 5, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18].all fun n =>
    let own := coded n
    [1 / 100, 1 / 25, 1 / 10, 1 / 3, 1 / 2, 3 / 4, 1].all fun (v : Rat) => match own.light v with
      | some light => light.high - light.low ≤ twoTo (-32) && match own.number light.middle.toRat with
        | some back => (back.low.toRat - v).num.natAbs * 10 ^ 7 ≤ (back.low.toRat - v).den && (back.high.toRat - v).num.natAbs * 10 ^ 7 ≤ (back.high.toRat - v).den
        | none => false
      | none => false

/-- spec 065 FR5 (Table 3 with CSS Color HDR 8.1 and 8.2): white is the same light for the quantizer and the hybrid function as for sRGB: 0.58 and 0.75 are the numbers for it. -/
def white_is_the_same_for_all : Bool :=
  let white (transfer : Nat) (v : Rat) : Option Int := do
    let light ← (← Coding.ofCodes? 9 transfer 9).light (v, v, v)
    return roundAway (light.1.middle.toRat * 100)
  white 14 1 == some 100 && white 16 (5806888810 / 10000000000) == some 100 && white 18 (75 / 100) == some 100 && white 16 1 == some 4926 && white 18 1 == some 493 && white 16 0 == some 0 && white 18 0 == some 0

/-- spec 065 FR5: the numbers of a color for its light are those that it had, by every function that a display has; and light that a function has no number for becomes the nearest one. -/
def colors_come_back : Bool :=
  let near (a : Interval) (b : Rat) : Bool := (a.middle.toRat - b).num.natAbs * 10 ^ 6 ≤ (a.middle.toRat - b).den
  let back (transfer primaries : Nat) (v : Rat × Rat × Rat) : Bool := match Coding.ofCodes? primaries transfer 0 with
    | some own => match (own.light v).bind own.numbers with
      | some (r, g, b) => near r v.1 && near g v.2.1 && near b v.2.2
      | none => false
    | none => false
  [1, 4, 5, 7, 8, 9, 10, 13, 16, 18].all (fun t => back t 9 (1 / 2, 1 / 3, 9 / 10) && back t 1 (1, 1 / 10, 1 / 5)) &&
  match Coding.ofCodes? 1 13 0 with
  | some own => ((own.numbers (.point 2, .point (-1), .point 1)).any fun (r, g, b) => near r 1 && near g 0 && near b 1) && (own.light (2, -1, 1)).any fun (r, g, b) => near r 1 && near g 0 && near b 1
  | none => false

/-- spec 065 FR5 (Table 8): where the first sample of chroma is, by the number of a video. -/
def places_of_chroma : Bool := (List.range 7).map chromaPlace? == [some (0, 1 / 2), some (1 / 2, 1 / 2), some (0, 0), some (1 / 2, 0), some (0, 1), some (1 / 2, 1), none]

end Raster.CodePoints.Test

open Raster.CodePoints.Test

#guard matrices_are_those_of_css
#guard xyz_is_itself
#guard primaries_go_over
#guard reserved_numbers_say_nothing
#guard lines_meet_their_powers
#guard functions_are_those_of_the_table
#guard light_below_nothing
#guard functions_go_back
#guard white_is_the_same_for_all
#guard colors_come_back
#guard places_of_chroma
