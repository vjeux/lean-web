import Shaders.Run.Device

/-!
# Tests of what is computed once

That a result is the same whether it was kept or not is proved beside each (`Shaders.Kept.give_eq`, `Shaders.Run.Drawing.runWith_eq`). Here is which ones stay, for what stays takes memory, and the bytes of a buffer
from every place on.
-/

namespace Shaders.Run.OnceTest

open Shaders Raster.Real Shaders.Wgsl

/-- Squares, and how many are kept after some questions: of now, of before, and what those of now weigh. Each weighs what it is. -/
def after (most : Nat) (asked : List Nat) : List Nat × Nat × Nat × Nat :=
  let (given, kept) := asked.foldl (init := ([], ({} : Keeping fun n : Nat => n * n))) fun (given, kept) n => match kept.give most id n with
    | (own, kept) => (own.1 :: given, kept)
  (given.reverse, kept.now.all.size, kept.before.all.size, kept.held)

/-- spec 067 FR15, DEC-11: results stay for as long as they are asked for. Those of now become those of before when they weigh too much, one of before that is asked for is one of now again, and one that
is heavier than all that may be kept isn't kept. -/
def results_stay_while_they_are_asked_for : Bool :=
  after 30 [1, 2, 3] = ([1, 4, 9], 3, 0, 14) ∧ after 30 [1, 2, 3, 3, 1, 3] = ([1, 4, 9, 9, 1, 9], 3, 0, 14) ∧
    after 30 [1, 2, 3, 5] = ([1, 4, 9, 25], 1, 3, 25) ∧ after 30 [1, 2, 3, 5, 2] = ([1, 4, 9, 25, 4], 2, 3, 29) ∧
    after 30 [1, 2, 3, 5, 2, 3] = ([1, 4, 9, 25, 4, 9], 1, 2, 9) ∧ after 30 [1, 6, 1] = ([1, 36, 1], 1, 0, 1)

#guard results_stay_while_they_are_asked_for

/-- spec 067 FR15: two things are the same when they are the same inside, whether somebody has asked for their hash or not. -/
def marked_things_are_what_they_are : Bool :=
  let a : Marked (List Nat) := { is := [1, 2] }
  let b : Marked (List Nat) := { is := [1] }
  a = b.change (· ++ [2]) ∧ a ≠ b ∧ hash a = hash (b.change (· ++ [2])) ∧ (b.change (· ++ [2])).is = [1, 2]

#guard marked_things_are_what_they_are

/-- spec 067 FR2: the bytes of any part of a buffer, whole or half cells at its ends, and whatever scalars are in it, are those that a part from its beginning has there. -/
def parts_have_their_bytes : Bool :=
  let b : Buffer := #[.first .i32 (.ofInt (-2)), .second, .bits 0x1234, .half (.ofFloat 1), .first .f32 (.ofFloat 1), .second]
  let whole := (Run.bytesOf .taken b 0 12).toList
  whole = [254, 255, 255, 255, 0x34, 0x12, 0, 0x3C, 0, 0, 0x80, 0x3F] ∧
    ((List.range 12).all fun offset => (List.range (13 - offset)).all fun size => (Run.bytesOf .taken b offset size).toList = (whole.drop offset).take size)

#guard parts_have_their_bytes

/-- spec 067 FR8: a number of sRGB is where its formula has it, in a table or not: 128 of 255 is 0.21586, and 128.5 of 255, which no table has, is a little more (0.21769). -/
def numbers_of_sRGB_are_known : Bool :=
  let near (i : Interval) (n : Int) : Bool := ofRatDown n ≤ i.low ∧ i.high ≤ ofRatDown (n + 1)
  near (linearOver 255 128) 21586 ∧ near (linearOver 510 257) 21768 ∧ linearOver 255 0 = .point 0
where
  ofRatDown (n : Int) : Dyadic := (quotient 64 (n : Dyadic) (100000 : Dyadic)).low

#guard numbers_of_sRGB_are_known

end Shaders.Run.OnceTest
