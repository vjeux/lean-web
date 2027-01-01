import Codecs.H264.Check
import Codecs.H264.Decode

/-!
# Tests of H.264's pictures

What stands around the macroblocks: which pictures come out, how large they are, and that whatever is not decoded yet stops with the section of the text that is missing, and gives no
picture (spec 068 FR9). What each sample is, is the suite `codecs/examples`.

Each stream has one macroblock of 4x4 blocks, whose first level is 3; its headers are as small as they can be, but for what its name says.
-/

namespace Codecs.H264.DecodeTest

open Notation

def bytes (hex : String) : ByteArray :=
  let digit (c : Char) : Nat := if c.isDigit then c.toNat - 48 else c.toNat - 87
  let rec go : List Char → ByteArray → ByteArray
    | a :: b :: rest, out => go rest (out.push (16 * digit a + digit b).toUInt8)
    | _, out => out
  go hex.toList .empty

/-- The pictures of a stream, each with the sizes of its planes, and how it ended. -/
def shown (hex : String) : List (List (Nat × Nat)) × Option (End Error) := match checkedLinked with
  | .error _ => ([], none)
  | .ok l =>
    let (frames, own) := decode l (bytes hex)
    (frames.map fun f => f.planes.toList.map fun p => (p.width, p.height), some own)

/-- spec 068 FR9: a picture comes out when its stream ends, without what its sequence cuts off at the edges (H.264 §7.4.2.1.1). -/
def pictures_come_out : Bool :=
  shown "0000012742000ada7900000128ce3c80000001258884affffc3d14fc" == ([[(16, 16), (8, 8), (8, 8)]], some .done)
    && shown "0000012742000ada7d6d00000128ce3c80000001258884affffc3d14fc" == ([[(14, 12), (7, 6), (7, 6)]], some .done)
#guard pictures_come_out

/-- spec 068 FR9: what is not decoded yet is said by its section, and gives no picture: CABAC, slices of other kinds, groups of slices, fields, pairs of macroblocks, separate
planes, a slice in three parts, and planes with other depths. -/
def what_is_missing_is_said : Bool :=
  let is (hex «section» : String) := shown hex == ([], some (.unsupported «section»))
  is "0000012742000ada7900000128ee3c80000001258884affffc3d14fc" "9.3"
    && is "0000012742000ada7900000128ce3c80000001219a02bffff0f453f0" "8.4"
    && is "0000012742000ada7900000128ce3c80000001258a84d7fffe1e8a7e" "8.6"
    && is "0000012742000ada2e4000000128c5f1e4000001258884affffc3d14fc" "8.2.2.1"
    && is "0000012742000ada648000000128ce3c800000012588852bffff0f453f" "C.4.5.1"
    && is "0000012742000ada6c8000000128ce3c8000000125888257fffe1e8a7e" "6.4.10"
    && is "00000127f4000a93969e4000000128ce3c800000012588812bfffe2e29f8" "8"
    && is "0000012742000ada7900000128ce3c80000001228882bffff0f453f0" "7.3.2.9"
    && is "000001276e000aa52d3c8000000128ce3c80000001258884affffc3d14fc" "7.4.2.1.1"
#guard what_is_missing_is_said

/-- spec 068 FR9: a picture is given when each of its macroblocks was there once in it, in whatever order its slices come. When one is missing it is an error, and no picture with something of
the one before; and one that comes twice is refused, also where a second picture has the number of the first one (H.264 §7.4.1.2.4, §7.4.3). -/
def macroblocks_are_there_once : Bool :=
  let two : List (Nat × Nat) := [(32, 16), (16, 8), (16, 8)]
  let missing : Option (End Error) := some (.error (.undefined "picture"))
  let again : Option (End Error) := some (.error (.refused "macroblock_layer"))
  -- A picture of two macroblocks, and one of which the second one never came.
  shown "0000012742000ada2e4000000128ce3c80000001258884affffc3d14fffffe1e8a7e" == ([two], some .done)
    && shown "0000012742000ada2e4000000128ce3c80000001258884affffc3d14fc" == ([], missing)
    -- Two whole ones, and two whose second one has the first macroblock alone, or the second one.
    && shown "0000012742000ada2e4000000128ce3c80000001258884affffc3d14fffffe1e8a7e0000012588822bffff0f4500021fffff87a280010f80" == ([two, two], some .done)
    && shown "0000012742000ada2e4000000128ce3c80000001258884affffc3d14fffffe1e8a7e0000012588822bffff0f4500021f" == ([two], missing)
    && shown "0000012742000ada2e4000000128ce3c80000001258884affffc3d14fffffe1e8a7e0000012542208affffc3d1400087c0" == ([two], missing)
    -- One that comes again, in the same picture and with another one of the same number.
    && shown "0000012742000ada2e4000000128ce3c80000001258884affffc3d14fffffe1e8a7e0000012542212bffff0f4500021f" == ([], again)
    && shown "0000012742000ada2e4000000128ce3c80000001258884affffc3d14fffffe1e8a7e000001258884affffc3d1400087ffffe1e8a00043e" == ([], again)
    -- Two slices of a picture, in both orders.
    && shown "0000012742000ada2e4000000128ce3c80000001258884affffc3d14fc0000012542212bffff0f4500021f" == ([two], some .done)
    && shown "0000012742000ada2e4000000128ce3c800000012542212bffff0f4500021f000001258884affffc3d14fc" == ([two], some .done)
#guard macroblocks_are_there_once

/-- spec 068 FR9: a unit that stands before a picture ends the one before it (H.264 §7.4.1.2.3): here a delimiter, between two slices that are of one picture but for that. -/
def units_end_pictures : Bool := shown "0000012742000ada2e4000000128ce3c80000001258884affffc3d14fc00000109300000012542212bffff0f4500021f" == ([], some (.error (.undefined "picture")))
#guard units_end_pictures

/-- spec 068 FR9: a parameter set can stand between two slices of a picture, when those of the picture stay what they are (H.264 §7.4.1.2.1), and behind a picture with whatever it says. -/
def parameter_sets_stand_between_slices : Bool :=
  let two : List (Nat × Nat) := [(32, 16), (16, 8), (16, 8)]
  let changed : List (List (Nat × Nat)) × Option (End Error) := ([], some (.error (.refused "7.4.1.2.1/10")))
  -- Between two slices: the same picture parameter set, one with another number, and the same sequence.
  shown "0000012742000ada2e4000000128ce3c80000001258884affffc3d14fc00000128ce3c800000012542212bffff0f4500021f" == ([two], some .done)
    && shown "0000012742000ada2e4000000128ce3c80000001258884affffc3d14fc0000012853815c800000012542212bffff0f4500021f" == ([two], some .done)
    && shown "0000012742000ada2e4000000128ce3c80000001258884affffc3d14fc0000012742000ada2e400000012542212bffff0f4500021f" == ([two], some .done)
    -- And one of each that says something else than before.
    && shown "0000012742000ada2e4000000128ce3c80000001258884affffc3d14fc00000128ce05720000012542212bffff0f4500021f" == changed
    && shown "0000012742000ada2e4000000128ce3c80000001258884affffc3d14fc0000012742001fda2e400000012542212bffff0f4500021f" == changed
    -- Between two pictures it can be the same or another one.
    && shown "0000012742000ada2e4000000128ce3c80000001258884affffc3d14fffffe1e8a7e00000128ce3c800000012588822bffff0f4500021fffff87a280010f80" == ([two, two], some .done)
    && shown "0000012742000ada2e4000000128ce3c80000001258884affffc3d14fffffe1e8a7e00000128ce05720000012588822bffff0f4500021fffff87a280010f80" == ([two, two], some .done)
#guard parameter_sets_stand_between_slices

/-- spec 068 FR1, FR9: what a sequence says of its colors goes with each of its pictures, and with none of the next sequence: one that says nothing has the numbers for that (H.264 §E.2.1),
also when it has the others of these parameters. -/
def colors_are_said : Bool :=
  let of (hex : String) : List Signals := match checkedLinked with
    | .error _ => []
    | .ok l => (decode l (bytes hex)).1.map (·.signals)
  let said : Signals := { primaries := 9, transfer := 16, matrix := 1, isFull := true, chromaPlace := some 2 }
  let none : Signals := { primaries := 2, transfer := 2, matrix := 2, isFull := false }
  of "0000012742000ada7a6e122003704000000128ce3c80000001258884affffc3d14fc" == [said]
    && of "0000012742000ada7a6e122003704000000128ce3c80000001258884affffc3d14fc0000012742000ada7900000128ce3c800000012588822bffff0f453f" == [said, none]
    && of "0000012742000ada7a6e122003704000000128ce3c80000001258884affffc3d14fc0000012742000ada7a008000000128ce3c800000012588822bffff0f453f0000012742000ada7a6e122003704000000128ce3c80000001258884affffc3d14fc" == [said, none, said]
#guard colors_are_said

/-- spec 068 FR9: the edge between two flat macroblocks is filtered, or not when their slices say so (`disable_deblocking_filter_idc` 1), and not either when it is one between two
slices that keep to themselves (2); H.264 §8.7. These are the eight samples around it in the first line. -/
def edges_are_filtered : Bool :=
  let across (hex : String) : List Nat := match checkedLinked with
    | .error _ => []
    | .ok l => match (decode l (bytes hex)).1.head?.bind (·.planes[0]?) with
      | none => []
      | some own => (own.samples.toList.drop 12).take 8 |>.map (·.toNat)
  across "0000012742000ada2e4000000128ce029c80000001258884f262e4de" == [0x85, 0x85, 0x85, 0x84, 0x84, 0x84, 0x83, 0x83]
    && across "0000012742000ada2e4000000128ce029c80000001258884a262e4de" == [0x85, 0x85, 0x85, 0x85, 0x83, 0x83, 0x83, 0x83]
    && across "0000012742000ada2e4000000128ce029c80000001258884f262f00000012542213c9bc0" == [0x85, 0x84, 0x83, 0x82, 0x81, 0x80, 0x7f, 0x7e]
    && across "0000012742000ada2e4000000128ce029c80000001258884bc98bc0000012542212f26f0" == [0x85, 0x85, 0x85, 0x85, 0x7e, 0x7e, 0x7e, 0x7e]
#guard edges_are_filtered


/-- The first sample of each picture, in the order in which they are shown, and how the stream ended. In these streams each picture is of one color, so that says which one it is. -/
def order (hex : String) : List Nat × Option (End Error) := match checkedLinked with
  | .error _ => ([], none)
  | .ok l =>
    let (frames, own) := decode l (bytes hex)
    (frames.map fun f => ((f.planes[0]?.bind (·.samples[0]?)).getD 0).toNat, some own)

/-- spec 068 FR9: pictures come out by their counts and not as they stand in the stream, also where the low bits of a count go around (H.264 §8.2.1.1), and with counts of type 2 as they
stand there (§8.2.1.3). -/
def pictures_come_out_by_their_counts : Bool :=
  -- The stream has 125, 135, 118 and 141, with the low bits 0, 7, 15 and 3 of 16: the third one is before the first by its count, but the first was shown when it began a sequence.
  order "0000012742000af6f200000128ce3c800000012588840affffc3d7f000000121888babffff0f45fc000001018897d7fffe1e8a3f000001018891d7fffe1e8a1f80" == ([125, 141, 135, 118], some .done)
    && order "0000012742000adb7900000128ce3c80000001258884affffc3d7f00000121888abffff0f45fc00000010188957fffe1e8a3f0000001218892bffff0f450fc" == ([125, 135, 118, 141], some .done)
#guard pictures_come_out_by_their_counts

/-- spec 068 FR9: behind a picture that takes all references away its own count is 0, and those behind it count from there (H.264 §8.2.1, §8.2.5.4.5). -/
def counts_begin_anew_behind_operation_5 : Bool :=
  order "0000012742000af6f200000128ce3c800000012588840affffc3d7f000000121888b2bffff0f45fc0000012188954daffffc3d147e00000101888a57fffe1e8a1f8000000101888957fffe1e8a03f0" == ([125, 135, 118, 112, 141], some .done)
#guard counts_begin_anew_behind_operation_5

/-- spec 068 FR9: a picture that begins a sequence can say that those before it, which nobody has seen yet, are not to be shown (H.264 §C.4.4). -/
def pictures_can_be_dropped : Bool :=
  shown "0000012742000ada2e4000000128ce3c80000001258884affffc3d14fffffe1e8a7e000001258882abffff0f4500021fffff87a280010f80" == ([[(32, 16), (16, 8), (16, 8)]], some .done)
#guard pictures_can_be_dropped

/-- spec 068 FR9: a redundant picture, which is there for the case that the first one is lost, is left out (H.264 §7.4.3). Here it stands behind the second picture, with other samples. -/
def redundant_pictures_are_left_out : Bool :=
  let two := "0000012742000ad94b9000000128ce3d8000000125888657fffe1ebf278000000121888d5ffff87a280015f278"
  order two == ([125, 92], some .done)
    && order (two ++ "00000121888a57fffe1e8a0005bc9e") == ([125, 92], some .done)
#guard redundant_pictures_are_left_out

/-- spec 068 FR9: a whole picture is given although the unit behind it can't be read: here a slice names a parameter set that isn't there. -/
def pictures_before_a_wrong_unit_come_out : Bool :=
  shown "0000012742000ada7900000128ce3c80000001258884affffc3d14fc0000012588" == ([[(16, 16), (8, 8), (8, 8)]], some (.error (.undefined "slice_header")))
    && shown "0000012742000ada7900000128ce3c80000001258884affffc3d14fc00000125884fffff" == ([[(16, 16), (8, 8), (8, 8)]], some (.error (.undefined "slice_header")))
#guard pictures_before_a_wrong_unit_come_out

end Codecs.H264.DecodeTest
