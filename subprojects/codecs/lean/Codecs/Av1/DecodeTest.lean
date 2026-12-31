import Codecs.Av1.Decode

/-!
# Tests of the decoder of AV1

Pictures that libaom wrote, small enough to stand here, with the samples that dav1d and libaom both decode them to (spec 068 FR6). The published streams are the
suite `codecs/av1`.
-/

namespace Codecs.Av1.DecodeTest

/-- 16 by 8 samples with edges: a temporal delimiter, a sequence header and a frame. -/
def edges : ByteArray := ⟨#[
  0x12, 0x00, 0x0a, 0x05, 0x18, 0x0c, 0xbf, 0xf6, 0x01, 0x32, 0x44, 0x17, 0x80, 0x00, 0x00, 0x49, 0xfc, 0x60, 0x40, 0xc9, 0x71, 0xa4, 0xbe, 0x94, 0xdf,
  0x42, 0xdb, 0xe7, 0x36, 0xed, 0x61, 0xc4, 0x1d, 0x5c, 0x22, 0x68, 0xeb, 0x43, 0xeb, 0x5f, 0x46, 0x6d, 0xcf, 0x6e, 0x2b, 0x48, 0x92, 0xf6, 0x1c, 0xa5,
  0xbf, 0x9c, 0xc0, 0xce, 0xdf, 0x41, 0xc7, 0x98, 0xc6, 0xf4, 0x6b, 0x13, 0xdd, 0xc1, 0xca, 0xa2, 0x37, 0x34, 0x81, 0x1b, 0x43, 0x2e, 0x47, 0xd3, 0x0e,
  0x69, 0x1b, 0xe5, 0x4d]⟩

/-- 8 by 8 samples with a slope. -/
def slope : ByteArray := ⟨#[
  0x12, 0x00, 0x0a, 0x05, 0x18, 0x08, 0xbf, 0xec, 0x02, 0x32, 0x11, 0x1c, 0x80, 0x04, 0x00, 0x00, 0x05, 0x9f, 0xf0, 0x04, 0xa6, 0x1d, 0x01, 0x61, 0xd4,
  0x89, 0x06, 0x80]⟩

/-- How decoding ends, how much of the bytes it used, and the samples of each plane of each frame. -/
def run (data : ByteArray) (s : State := start) (framing : Framing := .plain) : End Error × Nat × List (List (List Nat)) :=
  let d := decode data s framing
  (d.ended, d.used, d.output.2.map fun f => (f.planes.map (·.samples.toList.map (·.toNat))).toList)

def edgesDecoded : List (List Nat) := [
  [ 58,  59,  68,  88,  87,  92, 100, 106,  44,  42,  45,  52,  58,  89, 104,  95,
    74,  98, 102,  95,  94,  74,  75,  91,  86,  82,  77,  70,  66,  81,  96,  95,
    57,  45,  46,  64,  58,  55,  55,  54,  51,  45,  40,  40,  46,  61,  61,  57,
    55,  28,  28,  51,  51,  54,  54,  49,  38,  33,  29,  26,  28,  34,  40,  42,
    61,  44,  45,  67,  67,  95, 110,  92,  29,  31,  37,  46,  48,  49,  48,  45,
    78,  76,  81, 119, 124, 176, 217, 196,  55,  52,  81, 122, 130, 132, 132, 104,
    81,  79,  85, 124, 125, 174, 221, 205,  55,  49,  86, 127, 128, 149, 176, 173,
    83,  81,  88, 132, 145, 177, 217, 196,  57,  28,  59, 101, 104, 138, 174, 168],
  [130, 102,  90,  90, 135, 143, 134, 111, 108, 109, 110, 122, 132, 137, 136, 127,
   106, 105,  82,  58, 202, 176, 150, 146,  94,  93,  67,  29, 230, 197, 173, 164],
  [169, 143, 119, 137, 150, 146, 146, 112, 176, 134, 113, 108, 126, 126, 131, 115,
   224, 160, 114, 130, 108, 106, 139, 160, 244, 165,  74, 142, 103, 136, 126,  25]]

def slopeDecoded : List (List Nat) := [
  [ 79,  82,  95, 109, 124, 140, 155, 163,  75,  85, 101, 121, 140, 157, 171, 183,
   101, 111, 124, 143, 158, 172, 183, 191, 137, 140, 148, 160, 173, 184, 191, 194,
   142, 151, 161, 173, 183, 191, 193, 195, 153, 161, 173, 183, 191, 193, 194, 195,
   162, 173, 183, 191, 193, 194, 195, 195, 173, 183, 190, 193, 194, 195, 195, 195],
  [144, 125, 104,  88, 118, 102,  86,  74, 100,  86,  74,  71,  85,  74,  71,  71],
  [149, 141, 132, 126, 138, 132, 126, 121, 131, 125, 121, 120, 125, 121, 120, 120]]

/-- spec 068 FR6: the samples are those of libaom and dav1d. -/
def small_pictures_decode : Bool := run edges == (.done, 79, [edgesDecoded]) && run slope == (.done, 28, [slopeDecoded])
#guard small_pictures_decode

/-- spec 068 FR16: a stream goes on with other bytes, given at once or from the state before, and nothing is left of the picture before. -/
def streams_go_on : Bool :=
  run (slope ++ edges) == (.done, 107, [slopeDecoded, edgesDecoded]) && run edges (decode slope start).output.1 == (.done, 79, [edgesDecoded])
#guard streams_go_on

/-- spec 068 FR6: the same OBUs, of two bytes, seven and nineteen, in units with their lengths (Annex B). -/
def units_with_lengths_decode : Bool :=
  run (⟨#[32, 31, 2]⟩ ++ slope.extract 0 2 ++ ⟨#[7]⟩ ++ slope.extract 2 9 ++ ⟨#[19]⟩ ++ slope.extract 9 28) start .delimited == (.done, 33, [slopeDecoded])
#guard units_with_lengths_decode

/-- spec 068 FR16: bytes that end too early ask for more, but between two OBUs, and no frame is shown. -/
def cut_streams_ask_for_more : Bool := (List.range 28).all fun n =>
  let (ended, used, frames) := run (slope.extract 0 n)
  frames.isEmpty && if n ∈ [0, 2, 9] then ended == .done && used == n else ended == .needsInput
#guard cut_streams_ask_for_more

/-- spec 068 FR16: a frame of 64 samples is not decoded where 63 are allowed, and with 64 it is. -/
def frames_have_a_limit : Bool :=
  (run slope (start (limits := { samples := 63 }))).1 == .limit "Most_Samples" && (run slope (start (limits := { samples := 64 }))).1 == .done
#guard frames_have_a_limit

/-- spec 068 FR21: when one of the first 18 bytes is another one, decoding comes to an end as well, and nothing that it needs is missing here. -/
def damaged_streams_end : Bool := (List.range 18).all fun place => match (run (slope.set! place (slope.get! place ^^^ 0x24))).1 with
  | .unsupported _ => false
  | _ => true
#guard damaged_streams_end

/-- The same picture in a stream with two layers in time, of which the lower one is decoded: its operating point is 0x101. -/
def layered : ByteArray := ⟨#[
  0x12, 0x00, 0x0a, 0x09, 0x00, 0x01, 0x01, 0x01, 0x17, 0xee, 0x0d, 0x80, 0x40, 0x32, 0x12, 0x10, 0xf2, 0x00, 0x10, 0x00, 0x00, 0x16, 0x7f, 0xc0, 0x10,
  0xa6, 0x1d, 0x01, 0x61, 0xd4, 0x89, 0x06, 0x80]⟩

/-- spec 068 FR16: a frame of the higher layer is passed over, whatever is in it. One that says that it is longer than the bytes that are there asks for more. -/
def obus_that_are_passed_over_have_to_be_there : Bool :=
  let more (size : UInt8) : ByteArray := layered ++ ⟨#[0x36, 0x20, size, 1, 2, 3]⟩
  run (more 3) == (.done, 39, [slopeDecoded]) && (run (more 200)).1 == .needsInput
#guard obus_that_are_passed_over_have_to_be_there

/-- spec 068 FR16: a temporal unit begins with each call. What was left in the middle is forgotten, whether a delimiter says so or not. -/
def units_begin_with_a_call : Bool :=
  let left := (decode (slope.extract 0 20) start).output.1
  run (slope.extract 2 28) left == (.done, 26, [slopeDecoded]) && run slope left == (.done, 28, [slopeDecoded])
#guard units_begin_with_a_call

/-- spec 068 FR6: the frame in an OBU for its header and one for its tiles. Between them a copy of the header can stand, but no other header, and no copy comes
first (§6.8.1). -/
def headers_come_in_their_order : Bool :=
  let header := slope.extract 11 19 ++ ⟨#[0x05]⟩
  let one := ⟨#[0x1a, 9]⟩ ++ header
  let copy := ⟨#[0x3a, 9]⟩ ++ header
  let tiles := ⟨#[0x22, 8]⟩ ++ slope.extract 20 28
  let start := slope.extract 0 9
  let refused := End.error (.refused "frame_header_obu")
  run (start ++ one ++ copy ++ tiles) == (.done, 41, [slopeDecoded]) && (run (start ++ one ++ one)).1 == refused && (run (start ++ copy)).1 == refused
#guard headers_come_in_their_order

/-- spec 068 FR6: of each temporal unit the frame of the highest layer in space that it has, or all of its frames; and all where a stream has no layers. -/
def layers_are_chosen : Bool :=
  let shownOf (spatial : Nat) (isLayered := true) : Shown :=
    { frame := { bitDepth := 8, subX := 1, subY := 1, planes := #[], signals := default, spatial }, isLayered }
  let units := [[shownOf 0, shownOf 1], [], [shownOf 0]]
  (Layers.highest.of units).map (·.spatial) == [1, 0] && (Layers.all.of units).map (·.spatial) == [0, 1, 0] &&
  (Layers.highest.of [[shownOf 0 false, shownOf 0 false]]).length == 2 && run (slope ++ slope.extract 9 28) == (.done, 47, [slopeDecoded, slopeDecoded])
#guard layers_are_chosen

/-- spec 068 FR6: what the sequence header says is there without a frame; and none without a header. -/
def sequences_are_read_alone : Bool :=
  let own : Sequence := {
    profile := 0, level := 0, tier := 0, bitDepth := 8, isMonochrome := false, subX := 1, subY := 1, width := 8, height := 8
    signals := { primaries := 2, transfer := 2, «matrix» := 2, isFull := false, chromaPlace := some 0 }, hasColors := false }
  sequence? (slope.extract 2 9) == some own && sequence? slope == some own && (sequence? edges).map (fun s => (s.width, s.height)) == some (16, 8) &&
  sequence? (slope.extract 0 8) == none && sequence? (slope.extract 9 28) == none && sequence? .empty == none
#guard sequences_are_read_alone

end Codecs.Av1.DecodeTest
