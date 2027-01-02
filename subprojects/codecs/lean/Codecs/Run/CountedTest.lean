import Codecs.Run.Streams

/-!
# Tests of what is counted of a stream

The suite `codecs/held` compares these numbers with those of another program; here are two small streams whose numbers were counted by hand.
-/

namespace Codecs.Run.CountedTest

open Protocol

/-- What is counted of a stream: the numbers with these names. -/
def counted (stream : String) (names : List String) : List (Option Int) :=
  match ofHeld "h264" (.obj [("counted", .bool true), ("stream", .str stream)]) with
  | .ok own => names.map fun name => (own.field? "counted").bind (·.field? name) |>.bind (·.int?)
  | .error _ => []

/-- spec 068 FR19: two pictures of one macroblock, the second one with four blocks of 8x8 samples. The first of these has four parts with the vectors (0, 0), (35, 0), (0, 0) and (35, 0) in samples, each
by the median of its neighbors, so that it reaches from 0 to 42 and from 0 to 7: (42 + 6) · (7 + 6) samples with what a filter needs beside them. The others have one vector each. -/
def vectors_are_counted : Bool :=
  let stream := "00000001274d001eda790000000128ce3c80000001258884affffc3d7f00000001219a22a427c0231c0231ff"
  counted stream ["pictures", "slices", "macroblocks", "vectors", "vectors-of-one", "vectors-of-two", "samples", "samples-of-one", "right", "left", "up", "down", "bytes"]
    == [2, 2, 2, 7, 7, 7, 624, 624, 140, 0, 0, 0, 19].map some
#guard vectors_are_counted

/-- spec 068 FR19: where three planes are coded apart, each has its slices and its macroblocks, and the picture is one: it has the bytes of all of them. -/
def planes_are_counted_together : Bool :=
  let stream := "0000000127f4001e93969e80411f500000000128ce3c8000000125888128914e0000012588a128914e0000012588c128914e"
  counted stream ["pictures", "slices", "macroblocks", "bytes", "bytes-of-a-frame", "bytes-of-a-field"] == [1, 3, 3, 18, 18, 0].map some
#guard planes_are_counted_together

end Codecs.Run.CountedTest
