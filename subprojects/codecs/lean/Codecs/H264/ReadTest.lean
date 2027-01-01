import Codecs.H264.Check

/-!
# Tests of the reader of H.264's headers

What stands around the headers: how a stream is cut into units, which units are passed over, and which parameter sets are in effect (spec 068 FR9). What each element is, is
the suite `codecs/examples`, and that the program has the signs of the text the suite `codecs/notation`.
-/

namespace Codecs.H264.ReadTest

open Notation

def bytes (all : List Nat) : ByteArray := ⟨(all.map Nat.toUInt8).toArray⟩

/-- spec 068 FR9: a unit begins behind the bytes 0, 0 and 1, and ends before three that are 0, 0 and 0 or 1, or with the stream (H.264 §B.1.1, §B.2). Zeros before, between and
behind the units belong to none, and what comes before the first start is nothing. -/
def units_are_cut : Bool :=
  let of (all : List Nat) := (places (bytes all)).map fun p => (p.first, p.size)
  of [0, 0, 1, 9, 16, 0, 0, 1, 10] == [(3, 2), (8, 1)]
    && of [0, 0, 0, 0, 1, 9, 16, 0, 0, 0, 0, 1, 10, 0, 0, 0] == [(5, 2), (12, 1)]
    && of [7, 7, 0, 0, 1, 9] == [(5, 1)]
    && of [0, 0, 1, 9, 0, 0, 2, 0, 0, 3, 1] == [(3, 8)]
    && of [0, 0, 1] == [(3, 0)] && of [0, 0, 2] == [] && of [] == []
#guard units_are_cut

/-- spec 068 FR9: one zero or two at the end of a stream stand behind its last unit, and a unit whose length is said by something else may not end with a zero (H.264 §B.1.1, §B.2,
§7.4.1, unit 75). -/
def zeros_behind_the_last_unit_are_none_of_it : Bool :=
  let of (all : List Nat) := (places (bytes all)).map fun p => (p.first, p.size)
  of [0, 0, 1, 9, 16, 0] == [(3, 2)] && of [0, 0, 1, 9, 16, 0, 0] == [(3, 2)] && of [0, 0, 1, 9, 16, 0, 0, 1, 10, 0, 0] == [(3, 2), (8, 1)]
    && wrongBytes (bytes [9, 16]) == none && wrongBytes (bytes [9, 16, 0]) == some "7.4.1/75"
    && wrongBytes (bytes [9, 0, 0, 3]) == none && wrongBytes (bytes [9, 0, 0, 3, 4]) == some "7.4.1/80"
    && wrongBytes (bytes [9, 0, 0, 0, 4]) == some "7.4.1/77" && wrongBytes (bytes [9, 0, 0, 2]) == some "7.4.1/79"
#guard zeros_behind_the_last_unit_are_none_of_it

/-- A sequence of one macroblock with this level, and its number. -/
def sequence (level : Nat) : List Nat := [0, 0, 1, 0x27, 0x42, 0x00, level, 0xda, 0x79]
/-- A picture parameter set that refers to it. -/
def picture : List Nat := [0, 0, 1, 0x28, 0xcf, 0x78, 0x80]
/-- A slice of an IDR picture that refers to that one. -/
def slice : List Nat := [0, 0, 1, 0x25, 0x88, 0x84, 0xe5, 0x80]

/-- What an element is behind the last unit that is read, when none of them stopped. -/
def last (stream : List Nat) (name : String) : Option Int := do
  let l ← linked.toOption
  let (_, own) ← (units (bytes stream)).foldlM (init := (start, none)) fun (s, last) data => do
    let (after, left) := unit l data s
    if left.signal != .on then none
    return (after, if passesOver s data then last else some left)
  l.number name (← own)

/-- spec 068 FR9: units of types that Annex A's profiles do not have are passed over and change nothing, and a unit behind a prefix goes with it unless it is a slice
(H.264 §7.4.1). -/
def units_are_passed_over : Bool :=
  let other (type : Nat) : List Nat := [0, 0, 1, 0x20 + type, 0x42, 0xc0, 0x1f, 0xc0]
  last (sequence 10) "level_idc" == some 10
    && last (sequence 10 ++ sequence 11) "level_idc" == some 11
    && [0, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 31].all (fun type => last (sequence 10 ++ other type) "level_idc" == some 10)
    && last (sequence 10 ++ other 14 ++ sequence 11) "level_idc" == some 10
    && last (sequence 10 ++ other 14 ++ sequence 11 ++ sequence 12) "level_idc" == some 12
#guard units_are_passed_over

/-- spec 068 FR9: the end of a sequence and that of a stream have nothing in them, and are units like any other; what fills a stream is read to its end (H.264 §7.3.2.5 to §7.3.2.7). -/
def ends_are_units : Bool :=
  let behind (own : List Nat) (name : String) := last (sequence 10 ++ [0, 0, 1] ++ own) name
  behind [10] "nal_unit_type" == some 10 && behind [11] "nal_unit_type" == some 11 && behind [12, 0xff, 0xff, 0x80] "nal_unit_type" == some 12
    && behind [9, 0x30] "primary_pic_type" == some 1
#guard ends_are_units

/-- spec 068 FR9: a slice needs both of its parameter sets, which can come in any order, and the last one with a number is the one that is in effect (H.264 §7.4.1.2.1). -/
def slices_have_their_parameters : Bool :=
  (last (sequence 10 ++ picture ++ slice) "slice_type").isSome
    && (last (picture ++ sequence 10 ++ slice) "slice_type").isSome
    && last (sequence 10 ++ picture ++ sequence 12 ++ slice) "level_idc" == some 12
    && last (sequence 10 ++ slice) "slice_type" == none
    && last (picture ++ slice) "slice_type" == none
#guard slices_have_their_parameters

end Codecs.H264.ReadTest
