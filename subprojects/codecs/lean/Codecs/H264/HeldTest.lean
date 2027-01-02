import Codecs.H264.Held

/-!
# Tests of streams that are held to their text

What messages and times of several pictures have to do with one another, which no unit shows by itself (spec 068 FR9). Most of it is in the suite `codecs/examples`; here is one stream of each kind
that keeps to the text, and one that differs from it in as little as can be and does not.
-/

namespace Codecs.H264.HeldTest

def bytes (hex : String) : ByteArray :=
  let digit (c : Char) : Nat := if c.isDigit then c.toNat - 48 else c.toNat - 87
  let rec go : List Char → ByteArray → ByteArray
    | a :: b :: rest, out => go rest (out.push (16 * digit a + digit b).toUInt8)
    | _, out => out
  go hex.toList .empty

/-- How many pictures a stream shows, and the place that it does not keep to. -/
def asked (hex : String) : Nat × Option String := match checkedLinked with
  | .error _ => (0, some "no program")
  | .ok l => match held l (units (bytes hex)) with
    | (count, .done) => (count, none)
    | (count, .error (.refused place)) => (count, some place)
    | (count, _) => (count, some "something else")

/-- spec 068 FR9: messages about a whole sequence say the same wherever they stand (H.264 §D.2.31, unit 11): two pictures with the brightness 1,000 and 400, and then with 401 in the second one. -/
def messages_of_a_sequence_agree : Bool :=
  let stream (mean : String) := s!"0000012742000ada7900000128ce3c8000000106900403e8019080000001258884affffc3d7f00000106900403e8{mean}80000001219a2294"
  asked (stream "0190") == (2, none) && asked (stream "0191") == (2, some "D.2.31/11")
#guard messages_of_a_sequence_agree

/-- spec 068 FR9: all that a stream does not keep to is said at once: here a parameter set without a zero before its start code (H.264 §B.1.2, unit 7), and the picture behind it without one, too. With
all zeros it keeps to everything. -/
def all_that_is_broken_is_said : Bool :=
  let broken (hex : String) : List String := match brokenBy (units (bytes hex)) (some (bytes hex)) with | .ok (all, .done) => all | _ => ["no answer"]
  let stream (zero : String) := s!"{zero}00000127420 00ada7900{zero}00000128ce3c80{zero}000001258884affffc3d7f".replace " " ""
  broken (stream "00") == [] && broken (stream "") == ["B.1.2/7"]
#guard all_that_is_broken_is_said

/-- spec 068 FR9: three planes that are coded apart are one picture, whose bytes count together, and its macroblock has the samples of one of them (H.264 §E.2.1, units 263 and 267). Each slice has 6 bytes:
18 are more than the 16 that one sequence promises, and fewer than the 32 of the other. -/
def planes_are_one_picture : Bool :=
  let stream (most : String) := s!"0000000127f4001e93969e80{most}00000000128ce3c8000000125888128914e0000012588a128914e0000012588c128914e"
  (asked (stream "411f5")).2 == some "E.2.1/262,263,267,268" && asked (stream "427d4") == (1, none)
#guard planes_are_one_picture

/-- spec 068 FR9: who begins at a point of recovery that promises an exact match has the pictures of who began at the start (H.264 §D.2.8, units 12 to 14). Here it stands before a picture that is
made from the one before it, so nobody can keep that promise; without the promise the stream is good. -/
def points_of_recovery_keep_their_promise : Bool :=
  let before := "0000012742000af65c8000000128ce3c800000012588840a0c60008c085f42d8c9a9b6da1b074fa4392c6fa871b38ac5a14ac1f6881c2cb085822048d544f0f71b87385c39c3b8ec0c600081089abc4cab3b198850a5aa62b146d8a5711fd4074e515c848928404c68770fe3b0ee3f0f70f70e72000001219a282b11a8"
  let stream (message : String) := s!"{before}00000106060{message}80000001219a502b11a8000001219a782b11a8"
  asked (stream "1c4") == (4, some "D.2.8/13") && asked (stream "184") == (4, none)
#guard points_of_recovery_keep_their_promise

/-- spec 068 FR9: pictures are shown at the times that their messages give in the order that their counts give (H.264 §D.2.3, unit 19): a third picture that is shown before the second one comes out
two ticks behind the time at which it leaves the first buffer. With three it comes out at the time of the second one, and not before it. -/
def times_go_with_the_order : Bool :=
  let stream (delay : String) := s!"000001274d000af6f42000000300200000064c0001f40007d01739c01000000128ce3c800000010600078057e4000003004001020002800000012588840affffc3d7f0000001060102010480000001219a3029400000010601020{delay}80000001019e4814a0"
  asked (stream "202") == (3, none) && asked (stream "203") == (3, some "D.2.3/19")
#guard times_go_with_the_order

/-- spec 068 FR9: pictures have grain only for who asks for it, and by the numbers that are given (H.264 §D.2.21): a gray picture of 16 by 16 samples with a message whose grain has one frequency, the
lowest. With 16 as its number each sample is 1 more, for 16 / 16 times 8, divided by 2³, is 1; with zeros nothing changes. -/
def grain_is_put_in_for_who_asks : Bool :=
  let first (noise : Nat) : Option (Nat × Nat) := match decoderLinked with
    | .error _ => none
    | .ok l =>
      let (frames, _) := decodeWithGrain l (units (bytes stream)) fun _ _ _ place => if place = 0 then (noise : Rat) else 0
      frames[0]?.bind fun f => f.planes[0]?.map fun p => ((p.sample 0 0).toNat, (p.sample 15 15).toNat)
  first 0 == some (128, 128) && first 16 == some (129, 129)
where
  stream : String := "0000012742000ada7900000128ce3c8000000106130900e00200ff0804021880000001258884affffc90"
#guard grain_is_put_in_for_who_asks

end Codecs.H264.HeldTest
