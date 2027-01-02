# Media codecs and containers

Video and audio as browsers decode them: containers, the video codecs, the audio codecs, and decoded video as RGB.

This is a sub-project of lean-web: it uses nothing of JavaScript, and everything of it is in this folder ([spec 060](../../specs/060-sub-projects/spec.md)).

## Use it from Lean

How to add lean-web to your project is in the [main README](../../README.md#use-it-from-lean); build this library with `lake build Codecs`.

**It decodes AV1, VP9, VP8 and H.264, and of sound Opus**, each by a program that is made of its own specification. The other formats come after them, in the same way ([plan](specs/068-media-codecs/plan.md)).

```lean
import Codecs.Av1.Check

open Codecs

/-- A picture of 8 by 8 samples in 28 bytes: a temporal delimiter, a sequence header and a frame. -/
def picture : ByteArray := ⟨#[
  0x12, 0x00, 0x0a, 0x05, 0x18, 0x08, 0xbf, 0xec, 0x02, 0x32, 0x11, 0x1c, 0x80, 0x04,
  0x00, 0x00, 0x05, 0x9f, 0xf0, 0x04, 0xa6, 0x1d, 0x01, 0x61, 0xd4, 0x89, 0x06, 0x80]⟩

def decoded := Av1.decode picture Av1.start

#eval (decoded.ended, decoded.used)
-- (Codecs.End.done, 28)

-- its brightness, the first of three planes, row by row
#eval decoded.output.2.flatMap fun frame => (List.range frame.height).map fun y => (List.range frame.width).map ((frame.planes[0]!).sample · y)
-- [[79, 82, 95, 109, 124, 140, 155, 163],
--  [75, 85, 101, 121, 140, 157, 171, 183],
--  [101, 111, 124, 143, 158, 172, 183, 191],
--  [137, 140, 148, 160, 173, 184, 191, 194],
--  [142, 151, 161, 173, 183, 191, 193, 195],
--  [153, 161, 173, 183, 191, 193, 194, 195],
--  [162, 173, 183, 191, 193, 194, 195, 195],
--  [173, 183, 190, 193, 194, 195, 195, 195]]

-- bytes that end too early, and bytes that are damaged
#eval (Av1.decode (picture.extract 0 20) Av1.start).ended
-- Codecs.End.needsInput
#eval (Av1.decode (picture.set! 27 0x00) Av1.start).ended
-- Codecs.End.error (Codecs.Av1.Error.refused "process_8_2_4")

-- what the specification asks of a stream and this one does not keep to, by section and paragraph
#eval (Av1.check picture).problems
-- []
#eval (Av1.check (picture.set! 8 0x03)).problems
-- ["6.2.4/3"]
```

`decode` takes whole temporal units, as a container has them, and gives a state for the next ones. What comes with a frame is in `Codecs.Frame`; what a stream leaves to whoever decodes it, such as the layer that is shown, is in `Av1.Choices`. `import Codecs.Av1.Decode` is enough to decode. It decodes exactly, and slowly: a picture of 352 by 288 samples takes about ten seconds, and among 1,189 short streams that dav1d and libaom decode to the same samples, the slowest took 100 seconds for eight pictures of about 250 by 190.

`Av1.check` goes through a stream with everything that the text asks of streams, which a decoder does not look after. What it reports beside that are the frames at which decoding can begin, and the metadata, such as the display that the colors were made on (`Av1.Metadata`). `Av1.operatingPoints` gives a stream of numbers for each operating point behind each sequence header, since what a header says is for the frames behind it alone: `Levels.problems` says where they go beyond the level that the header names, and `Model.problems` what a decoder of that level cannot do in time. `Av1.decodeTiles` decodes some tiles of a number of frames, by a list (§7.3).

`Codecs.Vp8` is used in the same way, with one frame at a time:

```lean
import Codecs.Vp8.Decode

open Codecs

/-- A key frame of 16 by 16 samples in one color. -/
def key : ByteArray := ⟨#[
  0xf0, 0x02, 0x00, 0x9d, 0x01, 0x2a, 0x10, 0x00, 0x10, 0x00, 0x02, 0x47, 0x08, 0x85, 0x85, 0x88, 0x85, 0x84,
  0x88, 0x0c, 0x8c, 0x10, 0x13, 0xad, 0x50, 0x1f, 0xc0, 0x1f, 0xc0, 0x10, 0x6a, 0x68, 0xc0, 0xfe, 0xed, 0x90,
  0x3f, 0xfe, 0xc6, 0x63, 0xf6, 0x8c, 0xff, 0x24, 0xaf, 0xfd, 0x95, 0x7c, 0x26, 0x47, 0xfe, 0xc9, 0x00]⟩

-- the first sample of its luma and of its two planes of chroma
#eval (Vp8.decode key Vp8.start).output.2.map fun frame => frame.planes.map (·.sample 0 0)
-- some #[100, 38, 222]
```

The program is that of RFC 6386, whose C defines the format. It is much faster: a second of video of 176 by 144 samples takes about half a second. The C that the RFC shows before its program is in `Codecs.C.Narrative`, with an encoder of bools that the program doesn't have.

`Codecs.Opus` takes the packets of a stream, as Ogg, Matroska or MP4 have them. Its program is that of RFC 6716, with the changes of RFC 8251:

```lean
import Codecs.Opus.Decode

open Codecs

/-- 20 ms of sound for one channel, in a packet of 9 bytes. -/
def packet : ByteArray := ⟨#[0xf8, 0xff, 0x00, 0xaa, 0x55, 0xaa, 0x55, 0xaa, 0x55]⟩

/-- Packets one after the other with 48,000 samples a second, and one that is lost behind them: how many samples each gives, and the largest one. -/
def heard (packets : List ByteArray) : Except Opus.Error (List (Option (Nat × Int))) := do
  let mut s ← Opus.start 48000 1
  let mut all := []
  for packet in packets do
    let d := Opus.decodeWhole packet s
    s := d.output.1
    all := all ++ [d.output.2]
  all := all ++ [(Opus.concealWhole 960 s).output.2]
  return all.map fun samples => samples.bind fun own => match own.data with
    | .whole _ channels => some ((channels[0]!).size, (channels[0]!).foldl max 0)
    | .real _ => none

#eval heard [packet, packet]
-- Except.ok [some (960, 32767), some (960, 32767), some (960, 11547)]

-- what the first byte says of it, and its frames
#eval (Opus.framesOf packet).toOption.map fun own => (own.mode, own.bandwidth, own.samples, own.channels, own.frames.map (·.size))
-- some (Codecs.Opus.Mode.celt, 4, 960, 1, [8])
```

`decode` and `conceal` give real numbers from -1 to 1 and a little beyond, and `decodeWhole` and `concealWhole` samples of 16 bits. They are the samples of the RFC's own program, bit for bit as gcc compiles it. With `isRedundant`, `decode` gives what a packet has of the one before it, which was lost. A `Layout` is for packets with several streams. The RFC's range encoder is there as well (`Codecs.C.Opus.ec_encode` and so on), and the rest of its encoder isn't.

`Codecs.Vp9` takes a chunk at a time, a frame or a superframe with several, and gives the frames that it shows:

```lean
import Codecs.Vp9.Decode

open Codecs

/-- A key frame of 16 by 16 samples in one color. -/
def key : ByteArray := ⟨#[
  0x82, 0x49, 0x83, 0x42, 0x00, 0x00, 0xf0, 0x00, 0xf6, 0x00, 0x38, 0x24, 0x1c, 0x18, 0xf0, 0x00,
  0x00, 0x30, 0x70, 0x00, 0x00, 0x4a, 0xa5, 0xa8, 0x46, 0x7f, 0xc1, 0x20, 0xff, 0xac, 0xdc, 0x00]⟩

-- the first sample of its luma and of its two planes of chroma
#eval (Vp9.decode key Vp9.start).output.2.map fun frame => frame.planes.map (·.sample 0 0)
-- [#[116, 166, 97]]
```

`Vp9.check` holds a stream to what the text asks of it, and `Vp9.Levels` says what of it is beyond a level (`import Codecs.Vp9.Check`). It gives libvpx's samples for the small streams that we made with libvpx's encoder; libvpx's own test vectors, with frames that change their size, 4:4:4 and more than 8 bits, have not run yet.

**H.264: pictures, and what a stream keeps to.** `Codecs.H264` cuts a byte stream into NAL units and reads the parameter sets and the headers of slices, with every value that the specification infers for what is not there. `H264.decode` gives the pictures of a stream, each a frame, two fields (a field without its other one has each line twice), or a frame whose pairs of macroblocks can each be two fields (MBAFF), and each in one piece or with its three planes coded apart, in the order in which they are shown: slices of every type (I, P, B, SP and SI), with codes of variable length (CAVLC) or arithmetic ones (CABAC), groups of slices, slices whose levels are in parts of their own (data partitioning), and the deblocking filter. Chroma can have another depth than luma (`Frame.chromaDepth?`). `cargo xtask conformance codecs/h264` runs the 244 bitstreams of the ITU's own suite (H.264.1). 231 of them come to an end and are right, picture by picture: 191 beside the samples that the ITU publishes with them, and 40 that it publishes without any, beside the sums that the JM reference software 19.1 gives for them, and FFmpeg 9.1 where it decodes them. 13 large ones take longer than the two hours that a stream has. None stops or is refused.

`H264.held` holds a stream to what the specification asks of it: how its units and the bytes around them stand, its profile and its level, what its messages say, when its pictures come and go, and whether the buffer that it speaks of has room for them (`import Codecs.H264.Held`). It answers with the first place that the stream does not keep to, and `H264.brokenBy` with all of them. Streams of the ITU's suite are beyond their own level, some have 32 vectors where 16 are allowed, and [a page](../../docs/spec-issues/h264-streams-beyond-their-level.md) says which. The suite `codecs/held` asks it of all 244. The ITU says nothing about that, so it is a comparison with another program, the JM reference software 19.1: both count what limits are about, and the 25 numbers of each stream have to be the same before any limit is held to them. What an encoder may do with its buffers of bytes (§C.1.1, §C.3) is not asked. A decoder asks only what its pictures need. What messages say is in `H264.Message`, and of these a decoder uses one, the transfer function that they prefer. `Raster.Signals.Meaning`, of the sub-project for colors, says what samples mean by the formulas of §E.2.1, for all 16 matrices and two depths: the samples for some light, and the light that samples stand for. Grain that a message describes is put in only for who asks: `H264.decodeWithGrain` makes it of random numbers that the caller gives, for the specification leaves them open.

```lean
import Codecs.H264.Check

open Codecs

/-- A sequence parameter set for pictures of 176 by 144 samples, and a picture parameter set. -/
def headers : ByteArray := ⟨#[
  0x00, 0x00, 0x00, 0x01, 0x27, 0x42, 0xe0, 0x0c, 0x8d, 0x8d, 0x41, 0x62, 0x72, 0x00, 0x00, 0x00, 0x01, 0x28, 0xce, 0x08, 0x15, 0xc8]⟩

-- the width and the height that they say, and the quantization that a slice starts from
#eval H264.valuesOf headers ["PicWidthInSamples_L", "FrameHeightInMbs", "pic_init_qp_minus26"]
-- Except.ok [some 176, some 9, some 2]

-- what the specification asks of a stream and this one does not keep to: here nothing, and then the number of a set is too high
#eval H264.problems headers
-- Except.ok []
#eval H264.problems (headers.set! 8 0x02)
-- Except.ok [(1, ["7.4.2.1.1/31"])]
```

**What is in an MP4 file,** box by box, and in every file whose format is made of it, such as AVIF. `Mp4` is a library of its own, `lake build Mp4`, for its standard is sold. The fields of a box are read by the class that the standard gives it, under the names that they have there:

```lean
import Compression.Bytes
import Mp4.Tracks

open Mp4 Mp4.Gen.Iso14496_12

/-- The header of a movie of three seconds, with 1,000 units in each. -/
def file := Compression.hex "0000 0010 6674 7970 6d70 3431 0000 0000 0000 0074 6d6f 6f76 0000 006c 6d76 6864 0000 0000 0000 0000 0000 0000 0000 03e8
  0000 0bb8 0001 0000 0100 0000 0000 0000 0000 0000 0001 0000 0000 0000 0000 0000 0000 0000 0001 0000 0000 0000 0000 0000 0000 0000 4000 0000
  0000 0000 0000 0000 0000 0000 0000 0000 0000 0000 0000 0000 0000 0001"

def movie := first? (fileBoxes file).all "moov"

#eval (fileBoxes file).all.map fun box => (characters box.type, box.stop - box.payload)
-- [("ftyp", 8), ("moov", 108)]
#eval do
  let header ← first? ((← movie).inside file).all "mvhd"
  let fields ← header.read file MovieHeaderBox
  some (fields.get MovieHeaderBox.timescale, fields.get MovieHeaderBox.duration)
-- some (1000, 3000)
```

`movie?` reads the tables of a movie's tracks: where each sample is, when it is decoded and shown, and by which entry (`Track.samples`); `Track.timeline` is what a track shows by its edits. `Box.meta?` has the items of a file, with their properties, references and groups, and `Meta.bytes` the data of one. `fullMovie?` gives the movie of a file with all that its fragments add to it (§8.8), and a sample says with which one it came.

What the specification says in its own notation is there as data too: every syntax table, every function in pseudo-code, every table of numbers and every name for a number.

```lean
import Codecs.Gen.Av1.Index
import Codecs.Notation.Signs

open Codecs

#eval (Av1.functions.length, Av1.tables.length, Av1.constants.length)
-- (187, 216, 438)

-- where a function stands, what it takes, and how many signs the text has for it
#eval (Av1.get_tx_size.section, Av1.get_tx_size.parameters, Av1.get_tx_size.signs.length)
-- ("5.11.37", ["plane", "txSz"], 75)
```

A tree has everything that the text writes but the spaces, so `signs` gives the text's own signs again: names, numbers and marks. `Codecs.Notation.Link` makes a program of such trees that can be run. The types are in `Codecs.Notation.Tree`, and are the same for the other standards of video, whose notation is of this kind:

```lean
import Codecs.Notation.Link
import Codecs.Notation.Signs

open Codecs.Notation

/-- `return n > 1 ? n / 2 : n` -/
def halve : Stmt := .give (some (.choice (.between .gt (.name "n") (.num 1)) (.between .over (.name "n") (.num 2)) (.name "n")))

#eval String.intercalate " " (halve.signs [])
-- "return n > 1 ? n / 2 : n"
```

**Not there yet:** every other codec, every other container, and color ([spec 068](specs/068-media-codecs/spec.md) has them all).

## What is where

- [Spec 068](specs/068-media-codecs/spec.md) says what it has to do, and which tests hold it to that. Its [plan](specs/068-media-codecs/plan.md) has the order of the work, and who begins a text of sound or of a container reads [its last part](specs/068-media-codecs/plan.md#before-you-start-on-a-text-of-sound-or-of-a-container) first.
- `lean/Codecs/` is its library, `Codecs`. It may import `Raster`, `Compression` and `Crypto`, and Lean's own library. `Codecs/Gen/` is generated from the texts. `lean/Mp4/` is a library of its own, `Mp4`, with the boxes of ISO/IEC 14496-12.
- `crates/` has its Rust tools: `codecs-notation` reads the texts, `codecs-c` the programs in C that some of them have, `boxes` the classes of boxes, and `codecs-tests` has the suites. `cargo xtask conformance codecs/notation` compares everything that the library has of a text with the text, sign by sign; `codecs/av1` and `codecs/vp8` decode the streams of dav1d's test data and of libvpx's test vectors and compare the sums of their samples, and `codecs/vp9` those of `tests/profiles/vp9-bitstream/`.

To build it and to check it alone, from the root of the repository:

```
lake build Codecs
cargo xtask full-check --cycle --sub-project codecs
```
