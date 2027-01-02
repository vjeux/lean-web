import Codecs.H264.Hrd

/-!
# Tests of the buffer that goes by times

How many places some pictures take, where each has a time at which it is decoded and one at which it is shown (H.264 §C.2; spec 068 FR9). Whole streams are in the suite `codecs/examples`.
-/

namespace Codecs.H264.Hrd.HrdTest

/-- A picture that is decoded and shown at these times, with the references that it leaves. -/
def picture (number : Int) (decoded shown : Nat) (references : List Int) (buffers : Nat := 1) : Picture :=
  { number, isReference := references.contains number, isIdr := number = 0, dropsOthers := false, size := (1, 1), buffers, decoded := decoded, shown := shown, behind := { numbers := references } }

/-- spec 068 FR9: a picture that is no reference has a place from when it is decoded until it is shown, and none when that is the same time (H.264 §C.2.4.2, units 1 to 8). -/
def pictures_wait_in_their_places : Bool :=
  let pictures (shown : Nat) := [picture 0 0 0 [0], picture 1 1 shown [0], picture 2 2 2 [0]]
  (places (pictures 1)).map (·.1) == [1, 1, 1] && (places (pictures 5)).map (·.1) == [1, 2, 2] && hasRoom (pictures 1) && !hasRoom (pictures 5)
#guard pictures_wait_in_their_places

/-- spec 068 FR9: a picture that is shown when the next one is decoded has left its place by then, and a tick later it has not (H.264 §C.2.3, units 33 to 37). -/
def places_are_free_at_the_time_of_the_next : Bool :=
  let pictures (shown : Nat) := [picture 0 0 shown [0], picture 1 2 2 [1]]
  (places (pictures 2)).map (·.1) == [1, 1] && (places (pictures 3)).map (·.1) == [1, 2]
#guard places_are_free_at_the_time_of_the_next

/-- spec 068 FR9: an IDR picture takes all others away when it says so, or when the frames have another size behind it (H.264 §C.2.3, units 26 and 29); else those that wait keep their places. -/
def idr_pictures_take_others_away : Bool :=
  let pictures (drops : Bool) (size : Nat × Nat) := [picture 0 0 9 [0], { picture 0 1 1 [1] with number := 1, isReference := true, dropsOthers := drops, size }]
  (places (pictures false (1, 1))).map (·.1) == [1, 2] && (places (pictures true (1, 1))).map (·.1) == [1, 1] && (places (pictures false (2, 1))).map (·.1) == [1, 1]
#guard idr_pictures_take_others_away

/-- spec 068 FR9: frames that stand in for missing ones have places, too, and drive out references that were shown, before the picture itself is there (H.264 §C.2.1, units 10 to 12). -/
def stand_ins_have_places : Bool :=
  let second (shown : Nat) := [{ picture 0 0 shown [0] with buffers := 2 }, { picture 3 2 2 [3] with isIdr := false, buffers := 2, behindMissing := some { missing := 2 }, behind := { numbers := [3], missing := 1 } }]
  (places (second 1)).map (·.1) == [1, 2] && (places (second 9)).map (·.1) == [1, 3] && hasRoom (second 1) && !hasRoom (second 9)
#guard stand_ins_have_places

/-- spec 068 FR9: a picture that was no reference keeps its place while frames stand in, also when its time has come (H.264 §C.2.1, unit 10): only the third step takes it away. So the two frames
that stand in and the picture 1, which is shown when the picture 3 is decoded, are three. -/
def pictures_stay_while_others_stand_in : Bool :=
  let all := [picture 0 0 0 [0], picture 1 1 3 [0], { picture 3 3 3 [3] with isIdr := false, behindMissing := some { missing := 2 }, behind := { numbers := [3], missing := 1 } }]
  (places all).map (·.1) == [1, 2, 3]
#guard pictures_stay_while_others_stand_in

/-- spec 068 FR9: the first IDR picture takes nothing away for its size, where a stream begins with other pictures (H.264 §C.2.3, unit 26). -/
def first_idr_pictures_take_nothing_away : Bool :=
  let second : Picture := { picture 5 1 1 [5] with isIdr := true, size := (2, 1) }
  let all (isIdr : Bool) := [{ picture 0 0 9 [0] with isIdr }, second]
  (places (all false)).map (·.1) == [1, 2] && (places (all true)).map (·.1) == [1, 1]
#guard first_idr_pictures_take_nothing_away

/-- spec 068 FR9: two fields of a frame have one place, which is free when the later one was shown (H.264 §C.2.4.1, unit 3). -/
def two_fields_have_one_place : Bool :=
  let pictures := [{ picture 7 0 3 [0] with isIdr := false }, { picture 7 1 4 [0] with isIdr := false }, picture 8 3 3 [0], picture 9 4 4 [0]]
  (places pictures).map (·.1) == [1, 1, 1, 0]
#guard two_fields_have_one_place

/-- spec 068 FR9: a sequence that says 0 has room for one frame all the same (H.264 §C, unit 30). -/
def one_place_is_always_there : Bool := (places [picture 0 0 0 [0] (buffers := 0)]) == [(1, 1)]
#guard one_place_is_always_there

end Codecs.H264.Hrd.HrdTest
