import Codecs.H264.Check
import Codecs.H264.Decode

/-!
# Tests of H.264's pictures

What stands around the macroblocks: which pictures come out, how large they are, and where a stream stops (spec 068 FR9). What each sample is, is the suite `codecs/examples`.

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
def shown (hex : String) : List (List (Nat × Nat)) × Option (End Error) := match decoderLinked with
  | .error _ => ([], none)
  | .ok l =>
    let (frames, own) := decode l (bytes hex)
    (frames.map fun f => f.planes.toList.map fun p => (p.width, p.height), some own)

/-- spec 068 FR9: a picture comes out when its stream ends, without what its sequence cuts off at the edges (H.264 §7.4.2.1.1). -/
def pictures_come_out : Bool :=
  shown "0000012742000ada7900000128ce3c80000001258884affffc3d14fc" == ([[(16, 16), (8, 8), (8, 8)]], some .done)
    && shown "0000012742000ada7d6d00000128ce3c80000001258884affffc3d14fc" == ([[(14, 12), (7, 6), (7, 6)]], some .done)
#guard pictures_come_out

/-- spec 068 FR9: luma can have another depth than chroma, here 9 bits beside 8 (H.264 §7.4.2.1.1): the frame says both, and its bytes have room for the greater one in all planes. -/
def planes_have_their_depths : Bool :=
  let of (hex : String) : List (Nat × Option Nat × List Nat × Nat) := match decoderLinked with
    | .error _ => []
    | .ok l => (decode l (bytes hex)).1.map fun f => (f.bitDepth, f.chromaDepth?, f.planes.toList.map fun p => (p.sample 0 0).toNat, f.bytes.size)
  of "000001276e000aa52d3c8000000128ce3c80000001258884affffc3d14fc" == [(9, some 8, [276, 128, 128], 768)]
    && of "0000012742000ada7900000128ce3c80000001258884affffc3d14fc" == [(8, none, [138, 128, 128], 384)]
#guard planes_have_their_depths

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

/-- spec 068 FR9: a picture with CABAC that has more decisions than its bytes allow is refused where a stream is held to its text, and a decoder shows it (H.264 §7.4.2.10;
docs/spec-issues/h264-more-decisions-than-bytes.md). -/
def decoders_show_pictures_with_many_decisions : Bool :=
  let many := "000001274d000ada7900000128ee01af20000001258884affed75f972c0b44a308ed789467e08306952a5cfac159faf1d1e4506416291c712bb27d118b78132a5ed971eb41b584218670c557cc162f5ac824" ++
    "3403ce53cc82e85c6458a7248db6a6a2ce6b304abde3f8378d432d95b1565745e67560cedb43bf51447bc78b0c6cb0c6cb0c70fe5b368ced46c31b2c31b2c31b2c31c3d8e058af1e2c31b2c31b2c31b2c31c3d39d7d9" ++
    "b2c31b2c31b2c31b2c31b2df9e608f31b2c31b2c31b2c31b2c31add45f58d9618d9618d9618d9618d95a42f9d8c6cb0c6cb0c6cb0c6cb0c6b2144a063658636586365863658635020a0fb0c6cb0c6cb0c6cb0c6cb0b4" ++
    "00196e2c31b2c31b2c31b2c31b2a8007958636586365863658636585a002dbc586365863658636586365ef80"
  shown many == ([[(16, 16), (8, 8), (8, 8)]], some .done)
    -- It has more bytes, too, than a stream has that doesn't say how many (§E.2.1).
    && match (checked.without (·.startsWith "E.")).link with
      | .ok l => (decode l (bytes many)).2 == .error (.refused "7.4.2.10/4")
      | .error _ => false
#guard decoders_show_pictures_with_many_decisions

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
  let of (hex : String) : List Signals := match decoderLinked with
    | .error _ => []
    | .ok l => (decode l (bytes hex)).1.map (·.signals)
  let said : Signals := { primaries := 9, transfer := 16, matrix := 1, isFull := true, chromaPlace := some 2, chromaPlaceBelow := some 0 }
  let none : Signals := { primaries := 2, transfer := 2, matrix := 2, isFull := false }
  of "0000012742000ada7a6e122003704000000128ce3c80000001258884affffc3d14fc" == [said]
    && of "0000012742000ada7a6e122003704000000128ce3c80000001258884affffc3d14fc0000012742000ada7900000128ce3c800000012588822bffff0f453f" == [said, none]
    && of "0000012742000ada7a6e122003704000000128ce3c80000001258884affffc3d14fc0000012742000ada7a008000000128ce3c800000012588822bffff0f453f0000012742000ada7a6e122003704000000128ce3c80000001258884affffc3d14fc" == [said, none, said]
#guard colors_are_said

/-- spec 068 FR9: the edge between two flat macroblocks is filtered, or not when their slices say so (`disable_deblocking_filter_idc` 1), and not either when it is one between two
slices that keep to themselves (2); H.264 §8.7. These are the eight samples around it in the first line. -/
def edges_are_filtered : Bool :=
  let across (hex : String) : List Nat := match decoderLinked with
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
def order (hex : String) : List Nat × Option (End Error) := match decoderLinked with
  | .error _ => ([], none)
  | .ok l =>
    let (frames, own) := decode l (bytes hex)
    (frames.map fun f => ((f.planes[0]?.bind (·.samples[0]?)).getD 0).toNat, some own)

/-- spec 068 FR9: pictures come out by their counts and not as they stand in the stream, also where the low bits of a count go around (H.264 §8.2.1.1), and with counts of type 2 as they
stand there (§8.2.1.3). -/
def pictures_come_out_by_their_counts : Bool :=
  -- The stream has 125, 135, 118, 141 and 112, with the low bits 0, 8, 0, 12 and 4 of 16: these are 0, 8, 16, 12 and 20.
  order "0000012742000af6f200000128ce3c800000012588840affffc3d7f000000121888c2bffff0f45fc0000012188902bffff0f451f8000000101889e57fffe1e8a1f8000000101889a57fffe1e8a03f0" == ([125, 135, 141, 118, 112], some .done)
    && order "0000012742000adb7900000128ce3c80000001258884affffc3d7f00000121888abffff0f45fc00000010188957fffe1e8a3f0000001218892bffff0f450fc" == ([125, 135, 118, 141], some .done)
#guard pictures_come_out_by_their_counts

/-- spec 068 FR9: behind a picture that takes all references away its own count is 0, and those behind it count from there (H.264 §8.2.1, §8.2.5.4.5). -/
def counts_begin_anew_behind_operation_5 : Bool :=
  order "0000012742000af6f200000128ce3c800000012588840affffc3d7f000000121888b2bffff0f45fc0000012188954daffffc3d147e00000101888957fffe1e8a1f8000000101888a57fffe1e8a03f0" == ([125, 135, 118, 141, 112], some .done)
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


/-- The first sample of each macroblock in the first line of the last picture. In these streams each picture before it is of one color, so that says which picture each one is from. -/
def lastLine (hex : String) : List Nat × Option (End Error) := match decoderLinked with
  | .error _ => ([], none)
  | .ok l =>
    let (frames, own) := decode l (bytes hex)
    (((frames.getLast?.bind (·.planes[0]?)).elim [] fun p => (List.range (p.width / 16)).map fun (m : Nat) => ((p.samples[16 * m]?).getD 0).toNat), some own)

/-- spec 068 FR9: a macroblock is predicted from the picture that its index names in the list of its slice: the last reference comes first, and a long-term one behind the others (H.264 §8.2.4.2.1);
and a slice can take another one to the front of its list (§8.2.4.3.1). The pictures before have the colors 125, 135 and 118, and the macroblocks the indices 0, 1, 2 and the one of a skipped
macroblock, 0. -/
def references_come_from_their_list : Bool :=
  lastLine "0000012742000ad904e400000128ce3c80000001258884affffc3d7e4e4e4f00000121888abffff0f45f939393c0000001218892bffff0f451f2727278000001219a7657fafbea" == ([118, 135, 125, 118], some .done)
    && lastLine "0000012742000ad904e400000128ce3c80000001258884affffc3d7e4e4e4f00000121888abffff0f45f939393c0000001218892bffff0f451f2727278000001219a77b22bfd7df5" == ([125, 118, 135, 125], some .done)
    && lastLine "0000012742000ad904e400000128ce3c80000001258885affffc3d7e4e4e4f00000121888abffff0f45f939393c0000001218892bffff0f451f2727278000001219a7657fafbea" == ([118, 135, 125, 118], some .done)
#guard references_come_from_their_list

/-- spec 068 FR9: a vector says where the samples of a macroblock are in the picture before, in quarters of a sample (H.264 §8.4.2.2). That picture has two macroblocks of one color each, 130 and 127.
In the first stream the left one takes its samples 8 to the right, and the right one 16 to the left; its vector is the one of its neighbor and the difference (§8.4.1.3). In the second one the left
macroblock lies 12 and a half to the right: where the six taps of §8.4.2.2.1 reach over the border of the two colors, 130 * 36 - 127 * 4, 130 * 16 + 127 * 16 and 127 * 36 - 130 * 4 are divided by 32
and rounded. What is beyond the edge of the picture has the color at the edge. -/
def vectors_move_macroblocks : Bool :=
  let line (hex : String) : List (List Nat) := match decoderLinked with
    | .error _ => []
    | .ok l => (decode l (bytes hex)).1.map fun f => (f.planes[0]?).elim [] fun own => own.samples.toList.take 32 |>.map (·.toNat)
  let before := List.replicate 16 130 ++ List.replicate 16 127
  line "0000012742000ada2e4000000128ce3c80000001258884a262993141c0000001219a22b020780c1e"
      == [before, List.replicate 8 130 ++ List.replicate 8 127 ++ List.replicate 16 130]
    && line "0000012742000ada2e4000000128ce3c80000001258884a262993141c0000001219a22b0326a"
      == [before, [130, 130, 130, 129] ++ List.replicate 28 127]
#guard vectors_move_macroblocks

/-- spec 068 FR9: with weights a sample is half of the one before it, rounded up, and 9 more (H.264 §8.4.2.3.2): (125 + 1) / 2 + 9. And a list whose last place has no picture is refused, with the sentence
that says so (§7.4.3.1). -/
def weights_and_empty_places : Bool :=
  order "0000012742000ada7900000128cf3c80000001258884affffc3d7f000001219a22d048a5" == ([125, 72], some .done)
    && order "0000012742000ad91e4000000128ce3c80000001258884affffc3d7f000001219a345280" == ([125], some (.error (.refused "7.4.3.1/4")))
#guard weights_and_empty_places

/-- spec 068 FR9: two pictures that a stream has can't have one order count (H.264 §8.2.1), but a frame that only stands in for a number that is left out can have the one of another picture
(docs/spec-issues/h264-frames-that-stand-in.md). In the first stream the picture behind the gap has the count of a frame in it, and in the second one a frame in it has the count of the picture
before; in the third one both are pictures of the stream. -/
def frames_that_stand_in_can_have_the_counts_of_others : Bool :=
  order "0000012742000ad3447f2000000128ce3c8000000125888657fffe1ebf8000000121889955ffff87a2fe" == ([125, 135], some .done)
    && order "0000012742000ad3447f2000000128ce3c8000000125888657fffe1ebf800000010188892bffff0f45fc00000121889d5ffff87a28fc" == ([125, 135, 118], some .done)
    && (order "0000012742000af6f200000128ce3c800000012588840affffc3d7f000000121888a2bffff0f45fc0000012188922bffff0f451f80").2 matches some (.error (.refused _))
#guard frames_that_stand_in_can_have_the_counts_of_others

/-- spec 068 FR9: a B slice has two lists. In the first one the pictures before it come first, from the nearest one on, and then those behind it; in the second one it is the other way around
(H.264 §8.2.4.2.3). The pictures have the counts 0, 12 and 4 and the colors 125, 135 and 118, and the slice has the count 8. The last macroblock of the first stream takes the mean of both lists,
(118 + 135 + 1) / 2. Where the two lists are the same, the first two of the second one change places. -/
def second_lists_begin_at_the_other_side : Bool :=
  let last (hex : String) : List Nat × Option (End Error) := match decoderLinked with
    | .error _ => ([], none)
    | .ok l =>
      let (frames, own) := decode l (bytes hex)
      -- The B picture of the first two streams comes out before the one with the count 12.
      ((frames[2]?.bind (·.planes[0]?)).elim [] fun p => (List.range (p.width / 16)).map fun (m : Nat) => ((p.samples[16 * m]?).getD 0).toNat, some own)
  last "0000012742000aec827200000128ce3c8000000125888402bffff0f5f939393c0000012188898affffc3d17e4e4e4f0000012188908affffc3d147c9c9c9e0000001019e646d955f4bd3f27f80" == ([118, 125, 135, 127], some .done)
    && last "0000012742000aec827200000128ce3c8000000125888402bffff0f5f939393c0000012188898affffc3d17e4e4e4f0000012188908affffc3d147c9c9c9e0000001019e646d957f6bdbf7f0" == ([135, 118, 125, 135], some .done)
    && last "0000012742000aec827200000128ce3c8000000125888402bffff0f5f939393c0000012188888affffc3d17e4e4e4f000001019e4469155f4f7f6f" == ([135, 125, 125, 135], some .done)
#guard second_lists_begin_at_the_other_side

/-- spec 068 FR9: direct prediction takes the motion of the block at the same place in the first picture of the second list, in parts by the distances in time (H.264 §8.4.1.2.3): that block moves by
16 samples over 8 counts, and the B picture is 2 counts behind the first picture. So it takes the first picture 4 samples to the right, and the other one 12 to the left: 12 means of 130 and 127, and then
127. Or it takes that of its neighbours (§8.4.1.2.2): the left one moves by 8 samples to the left, and the skipped one does so too, unless the block at the same place stands still, which one that moves by
a quarter of a sample does. And where the picture that the block was predicted from is not in the list any more, the stream is refused. -/
def direct_prediction_takes_motion_from_elsewhere : Bool :=
  let second (hex : String) : List Nat × Option (End Error) := match decoderLinked with
    | .error _ => ([], none)
    | .ok l =>
      let (frames, own) := decode l (bytes hex)
      ((frames[1]?.bind (·.planes[0]?)).elim [] fun p => p.samples.toList.take 32 |>.map (·.toNat), some own)
  second "0000012742000aed972000000128ce3c8000000125888402898a64c507000001219a240ac04078081e000001019e410575"
      == (List.replicate 12 129 ++ List.replicate 20 127, some .done)
    && second "0000012742000aed972000000128ce3c8000000125888402898a64c507000001219a240ac040781ff8000001019e4145501075"
      == (List.replicate 16 130 ++ List.replicate 16 127, some .done)
    && second "0000012742000aed972000000128ce3c8000000125888402898a64c507000001219a240ac040781f78000001019e4145501075"
      == (List.replicate 24 130 ++ List.replicate 8 127, some .done)
    && (order "0000012742000aed972000000128ce3c8000000125888402bffff0f5f93c0000012188888affffc3d17e4f000001219a46515bef000001019e64394e").2
      == some (.error (.refused "8.4.1.2.3/22"))
#guard direct_prediction_takes_motion_from_elsewhere

/-- spec 068 FR9: weights by distance (H.264 §8.4.3): two counts behind the one picture and six before the other one, a sample is (125 * 48 + 135 * 16 + 32) / 64. -/
def weights_go_by_distance : Bool := order "0000012742000aedbc8000000128cebc8000000125888402bffff0f5fc0000012188890affffc3d17f000001019e414549f8" == ([125, 128, 135], some .done)
#guard weights_go_by_distance

/-- spec 068 FR9: the macroblocks of a picture can be in groups, and a slice goes on with the next one of its own (H.264 §8.2.2). In each of these pictures of 4 by 4 macroblocks the group 0 has one color
and the group 1 another one, so the picture is the map: one that grows out of the middle, by 5 macroblocks, one that grows from the left, and one where they go by turns. Without free order of the
slices a group does not come back behind another one (§7.4.1.2.5). -/
def groups_of_slices_have_their_maps : Bool :=
  let map (hex : String) : List Nat := match decoderLinked with
    | .error _ => []
    | .ok l => ((decode l (bytes hex)).1[0]?.bind (·.planes[0]?)).elim [] fun p => (List.range 16).map fun (m : Nat) =>
        ((p.samples[16 * (m / 4) * p.width + 16 * (m % 4)]?).getD 0).toNat
  let (a, b) := (135, 125)
  map "0000012742000ada109900000128c4471e400000012530884a2ffffe1ebf2727272780000001258884a2ffffe1e8bf2727272727ffffc3d17e4e4e4e4f"
      == [a, a, a, a, a, b, b, b, a, b, b, a, a, a, a, a]
    && map "0000012742000ada109900000128c4671e40000001258884a2ffffe1ebf27272727800000125622128bffff87a2fc9fffff0f45f9393939393939393c0"
      == [b, b, a, a, b, a, a, a, b, a, a, a, b, a, a, a]
    && map "0000012742000ada109900000128c4b1e4000001258884affffc3d7fffff87affffff0f5fffffe1ebfffffc3d7fffff87affffff0f5fffffe1ebf80000012542212bffff0f45fffffe1e8bfffffc3d17fffff87a2ffffff0f45fffffe1e8bfffffc3d17fffff87a2fe"
      == [b, a, b, a, a, b, a, b, b, a, b, a, a, b, a, b]
    && shown "000001274d000ada109900000128c4b1e4000001258884affffc3d7e4e4f0000012542212bffff0f45f93939393939393c00000125102212bffff0f451f272727278"
      == ([], some (.error (.refused "7.4.1.2.5/6,7,15,19")))
#guard groups_of_slices_have_their_maps

/-- spec 068 FR9: an SP picture, one that switches to it, and an SI picture have different levels and predictions, and the same samples (H.264 §8.6, units 6 and 8): what is predicted goes through the
transform too, and is quantized before the levels are added. The levels of the two others were worked out from the samples of the first one, as another decoder gives them. Decoded as a P slice, the same
levels give other samples. -/
def pictures_that_switch_give_the_same_samples : Bool :=
  let samples (hex : String) : Option (List (Array UInt16)) := match decoderLinked with
    | .error _ => none
    | .ok l => let (all, e) := decode l (bytes hex); if e matches .done then all[1]?.map (·.planes.toList.map (·.samples)) else none
  let primary := samples "0000012758000ada2e4000000128ce3c80000001258884afffff03cc12fe203fc1e1ff14c233080d2189fff14fffff1bc1e3ff14fc1d0b840e8a1183d8af11fc0000012189888182c24100a42e5542928aaa5fb5f2ec41ede81d62c486037a78065e4f89fc"
  primary.isSome
    && primary == samples "0000012758000ada2e4000000128ce3c80000001258884afffff03cc12fe203fc1e1ff14c233080d2189fff14fffff1bc1e3ff14fc1d0b840e8a1183d8af11fc000001218988c182c60e56f0a2d6"
    && primary == samples "0000012758000ada2e4000000128ce3c80000001258884afffff03cc12fe203fc1e1ff14c233080d2189fff14fffff1bc1e3ff14fc1d0b840e8a1183d8af11fc000001218a8a0c17fffe1bafdd6cff5ffffc15493bf4fc"
    && primary != samples "0000012758000ada2e4000000128ce3c80000001258884afffff03cc12fe203fc1e1ff14c233080d2189fff14fffff1bc1e3ff14fc1d0b840e8a1183d8af11fc000001219a22b09040290b9550a4a2aa97ed7cbb107b7a0758b12180de9e019793e27f"
#guard pictures_that_switch_give_the_same_samples

/-- spec 068 FR9: the same macroblocks with codes of variable length and with CABAC give the same samples, in an I, a P and a B picture with raw levels, both transforms, references, differences of
vectors, skipped macroblocks and direct prediction (H.264 §9.2, §9.3). -/
def both_codes_give_the_same_samples : Bool :=
  let samples (hex : String) : Option (List (List (Array UInt16))) := match decoderLinked with
    | .error _ => none
    | .ok l => let (all, e) := decode l (bytes hex); if e matches .done then some (all.map (·.planes.toList.map (·.samples))) else none
  let short := samples "0000012764001eacb47c8000000128ce3cb0000001258884abfffe08a0c425f519bfc1845358b8a0fafc5f0860e97f93fff0000001219a22a4a644434532112298462863a422050331229f000001019e5150bd321124722543450ad11b880001007f80"
  (short.map (·.length)) == some 3
    && short == samples "0000012764001eacb47c8000000128ee3cb0000001258884afde08e358c155e81be3a3d06ebf909591da1ffec4c348000001219a235fdd7c87e4c9af509f936e39dbd3772a3d84e72e8f000001019e51aff7761407fbbfdb3efe60cfd1cca93ff8d7ff"
#guard both_codes_give_the_same_samples

/-- spec 068 FR9: a slice whose levels are in units of their own gives what it gives whole (H.264 §8.2.3), also where these stand behind another slice of the picture, and where it has no levels and
no such units. When the slice has such levels and their unit is not there, or the one for intra macroblocks stands behind the other one, it is refused, and the picture before it comes out (§7.4.2.9.3,
§7.4.1.2.5). -/
def slices_come_in_parts : Bool :=
  let first := "0000012758000ada2e4000000128ce3c80000001258884a2628001084314717fffe0000001"
  let samples (hex : String) : Nat × List (Array UInt16) × Option (End Error) := match decoderLinked with
    | .error _ => (0, [], none)
    | .ok l => let (all, e) := decode l (bytes (first ++ hex)); (all.length, (all.getLast?.elim [] (·.planes.toList.map (·.samples))), some e)
  let (whole, other) := (samples "219a22b1171007fe15c53d7fff", samples "219a22b1171007fe000001214688af7d70")
  whole.1 == 2 && whole.2.2 == some .done && other.1 == 2 && other.2.2 == some .done && whole.2.1 != other.2.1
    && samples "229a22b88bc2bc000001238a7afffe000001248803ff" == whole
    && samples "229a22b88bc0000001224688a5ef000001248803ff000001245ae0" == other
    && (samples "229a22aa2046").2.2 == some .done
    && (samples "229a22b88bc2bc000001238a7afffe").2.2 == some (.error (.refused "7.4.2.9.3/8"))
    && (samples "229a22b88bc2bc000001248803ff000001238a7afffe").2.2 == some (.error (.refused "7.4.1.2.5/13"))
    && (samples "229a22b88bc2bc000001238a7afffe").1 == 1
#guard slices_come_in_parts

/-- spec 068 FR9: two fields behind each other are a frame whose lines they have by turns, the top field the first one, whichever comes first (H.264 §C.4.5.1). A frame behind them is predicted from
both together, and a field from the one that its index names, first those of its own parity (§8.2.4.2.5). A field whose other one never comes is shown with each of its lines twice (§C.4.5.3), and
in its turn when it is the last one: here between two pictures that came before it. -/
def two_fields_make_a_frame : Bool :=
  -- The first samples of the first four lines of each picture.
  let lines (hex : String) : List (List Nat) × Option (End Error) := match decoderLinked with
    | .error _ => ([], none)
    | .ok l =>
      let (all, e) := decode l (bytes ("000001274d000af6c900000128ce3c8000000125" ++ hex))
      (all.map fun f => f.planes[0]?.elim [] fun p => (List.range 4).map fun y => (p.samples[y * p.width]?.getD 0).toNat, some e)
  let (top, both) := ("888502bffff0f5fc", "888502bffff0f5fc0000012188862affffc3d17f")
  lines both == ([[125, 135, 125, 135]], some .done)
    && lines "888702bffff0f5fc0000012188842affffc3d17f" == ([[135, 125, 135, 125]], some .done)
    && lines (both ++ "000001219a2415ffc0") == ([[125, 135, 125, 135], [125, 135, 125, 135]], some .done)
    && lines (both ++ "000001219a32515bc0000001219a3ad15bc0") == ([[125, 135, 125, 135], [135, 135, 135, 135]], some .done)
    && lines top == ([[125, 125, 125, 125]], some .done)
    && lines "888502bffff0f5fc0000012188862affffc3d17f000001219a2815ffc0000001019e52455258" == ([[125, 135, 125, 135], [125, 125, 125, 125], [125, 135, 125, 135]], some .done)
#guard two_fields_make_a_frame

/-- spec 068 FR9, FR21: in a frame whose macroblocks go by pairs, two of them stand one below the other, or are two fields whose lines go by turns (H.264 §6.4.1). When the first one is
skipped, that is known by the second one alone, also where CABAC says it behind both flags for being skipped (§7.3.4, §7.4.4). -/
def pairs_are_of_frames_or_fields : Bool :=
  -- The first samples of the first two lines of both halves of each picture.
  let lines (hex : String) : List (List Nat) × Option (End Error) := match decoderLinked with
    | .error _ => ([], none)
    | .ok l =>
      let (all, e) := decode l (bytes ("000001274d001ef4d900000128" ++ hex))
      (all.map fun f => f.planes[0]?.elim [] fun p => [0, 1, 16, 17].map fun y => (p.samples[y * p.width]?.getD 0).toNat, some e)
  let pair := "ce3c8000000125888205498a64c501c0"
  lines "ce3c8000000125888205098a64c501c0" == ([[130, 130, 126, 126]], some .done)
    && lines pair == ([[130, 124, 130, 124]], some .done)
    -- The second one is predicted from the other field, or from the frame.
    && lines (pair ++ "000001219a2814b780") == ([[130, 124, 130, 124], [130, 130, 130, 130]], some .done)
    && lines (pair ++ "000001219a28149f") == ([[130, 124, 130, 124], [130, 124, 130, 124]], some .done)
    && lines "ee3c80000001258882057ffefe054fb47b9d60000001219a281aa02a44" == ([[130, 124, 130, 124], [130, 130, 130, 130]], some .done)
#guard pairs_are_of_frames_or_fields

/-- spec 068 FR9, FR21: three planes that are coded apart are three pictures without color, each of its own slices (H.264 §8). Those come in any order to each other, and a picture that lacks one of
its planes is refused (§6.3). -/
def planes_are_coded_apart : Bool :=
  let firsts (hex : String) : List (List Nat) × Option (End Error) := match decoderLinked with
    | .error _ => ([], none)
    | .ok l =>
      let (all, e) := decode l (bytes ("00000127f4001e93969e4000000128ce3c8000000125888128914e0000012588c12891407" ++ hex))
      (all.map fun f => f.planes.toList.map fun p => (p.samples[0]?.getD 0).toNat, some e)
  firsts "00000012588a1289c000001219a88afc0000001219a08a5000001219b08af5143f0" == ([[130, 128, 124], [130, 128, 137]], some .done)
    && firsts "0" == ([], some (.error (.refused "6.3/11")))
#guard planes_are_coded_apart

/-- spec 068 FR9: in the profiles for 4:4:4 a picture can have groups of slices that come one behind another, as streams of the ITU's own suite do, though the text has them nowhere but in two other
profiles (H.264 §7.4.3, docs/spec-issues/h264-groups-in-444.md). In the main profile that is refused, and so is a group that comes back behind another one. -/
def groups_in_444_come_one_behind_another : Bool :=
  shown "00000127f4001eacb45c8000000128c4b1e40000012542212898a7000001258884a2628e" == ([[(32, 16), (16, 8), (16, 8)]], some .done)
    && shown "000001274d001eda2e4000000128c4b1e40000012542212898a7000001258884a2628e" == ([], some (.error (.refused "7.4.3/3,4,5")))
    && shown "00000127f4001eacb4272000000128c4b1e4000001258884a2629c0000012542212898a32780000001256221289ac0" == ([], some (.error (.refused "7.4.1.2.5/6,7,15,19")))
#guard groups_in_444_come_one_behind_another

end Codecs.H264.DecodeTest
