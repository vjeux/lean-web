# Plan: codecs and containers

Lane: media, which also has spec 027 when this is complete. The texts first: each form that a text is written in gets a reader for the whole of it, the Lean is generated, and only what a text says in plain words is read sentence by sentence.

## Order of work

The numbers are those of `cargo xtask coverage Codecs` on Dec 30 2026. AV1 and VP9 are the texts with a reader of their own so far; those that count by their sections, or as one unit when they are PDFs, will have many more.

| | Piece | Requirements | What is there to read |
|---|---|---|---|
| 1 | **AV1's notation**: syntax tables, pseudo-code, tables of numbers, constants, into trees that print back | FR21 | 123 tables of syntax with 187 functions, those in pseudo-code among them, 215 tables of numbers, 438 constants: read |
| 2 | **The evaluator** of the trees, and what a run of it is | FR21, FR16 | done: `Codecs.Notation.Link` resolves the names of a program and `Code` runs it |
| 3 | **AV1's processes**: the sentences of its chapters 5 to 8 and of Annex B into the same trees | FR6 | 1,684 paragraphs are read, 149 are said by hand, 122 say nothing that is done, and 7 ask something of streams |
| 4 | **AV1 measured**: dav1d's test data with libaom's vectors, and Argon's streams | FR6, FR19 | done: `codecs/av1` |
| 5 | **VP8** by the program of its RFC | FR8, FR19 | done: the 118 functions of RFC 6386 §20 as Lean, by `codecs-c`; `codecs/vp8` |
| 6 | **AV1 to its end**, before anything new: what its elements mean (`marks.txt`) and what streams keep to (`checks.txt`), tiles at a large scale (§7.3), its levels (Annex A), the model of a decoder (Annex E), and the theorems about its symbols and transforms | FR6, FR20 | written; what waits for its second reader is in `cargo xtask coverage Codecs`. The theorems are to come |
| 7 | **VP8 to its end**: the narrative of RFC 6386 beside its program | FR8, FR20 | written: its C as Lean, held against the program, and a mark for each of 999 sentences, tables and formulas. The theorem is to come |
| 8 | **A faster way to run the trees** (spec 068 DEC-5): Lean functions made of them, by the back end that VP8's program has. Earlier, when the evaluator gets in the way of 6 | FR19, FR21 | nothing |
| 9 | **VP9**, and to its end, before the next one | FR7 | written, through AV1's reader: 83 tables of syntax, 126 pieces of code and 82 tables of numbers; 587 of its paragraphs are read and 108 are said by hand. What waits for its second reader is in `cargo xtask coverage Codecs`. libvpx's 314 test vectors are to come |
| 10 | **H.264 and H.265**, one after the other: a reader of the tables of each PDF, and no new evaluator | FR9 | H.264 is written: all of its pictures, held to the ITU's own bitstreams by `codecs/h264`, and what a stream keeps to, its levels, messages and times with it. What waits for its second reader is in `cargo xtask coverage Codecs`. Its mutations are to come, and H.265 is not begun |
| 11 | **Boxes** from the description language of ISO/IEC 14496-1, for MP4 here and for HEIF and AVIF in `Images` | FR1 | ISO/IEC 14496-12, 14496-14, 14496-15, 23001-7, AV1 in ISOBMFF |
| 12 | **Matroska, Ogg, WAV, transport streams**, and the byte streams of Media Source Extensions | FR2 to FR5 | RFC 9559, RFC 8794: 465 units |
| 13 | **Audio**: FLAC, Opus, Vorbis, AAC, MP3, PCM | FR10 to FR13 | RFC 9639, 6716, 8251, 7845; Vorbis; ISO/IEC 14496-3 |
| 14 | **Color, encoders, profiles** | FR14, FR15, FR17 | H.273, and the browsers |

A codec is handed over as soon as its official vectors are right. More streams, rare cases, speed and long runs come in later commits, and `Not-run:` names them (vjeux, Dec 30 2026).

Then spec 027.

## Decisions

- **Trees, and one evaluator** (spec 068 DEC-4). A generated module holds data. `Codecs.Notation.Link` looks up the names of a program once and gives code whose variables are places, which `Codecs.Notation.Code` runs, since a decoder goes through the same tree millions of times.
- **Names mean what the texts say they mean.** In AV1, VP9, H.264 and H.265 a variable that begins with a capital letter and every syntax element stay for what comes later, and the others are of their process alone. The generator writes that down for each function, and the evaluator refuses a function that uses a name that is neither.
- **Nothing decides that was not written.** Every variable and every place of an array starts as "nothing written", and a run ends with the place where such a thing is asked, or already where it is stored when the run is strict. It finds slips in our reading of the words, and in the texts.
- **Words are read by their wording, or said by hand by their place.** The grammar of the wordings (`words/`) has no sentence of AV1, only the turns that its sentences are made of; what it cannot read is said in the notation in `readings.txt`, by section and paragraph. A phrase that is more than common English is named there by its place, and the reader takes its words from the pinned text.
- **No words of AV1, VP9, Vorbis, the ITU's and ISO's texts are here.** They are cited by section and piece, and what is generated has their numbers and variables alone.
- **A program in C is read as one** (spec 068 DEC-7). `codecs-c` has a preprocessor, a parser of the C that the RFCs use, their types, and a writer of Lean. What it does not read stops it, and so does what C leaves open and Lean would decide. `given/own.c` has every construct whose meaning is easily read otherwise, and `Codecs.C.MachineTest` compares what is made of it with what gcc makes of it.

## Before you start on a text of sound or of a container

For whoever takes one of these texts from media. [Spec 068](spec.md) says what has to come out of it (FR1 to FR5 for containers, FR10 to FR13 for sound), and the [README](../../README.md)
of the sub-project says where everything is.

### Which pieces there are

None of them needs a program of another one, but for what the last column says. The numbers of their units are in `cargo xtask coverage Codecs`.

| Piece | Texts | What it needs |
|---|---|---|
| FLAC, Vorbis and Ogg | RFC 9639, `vorbis-1`, RFC 3533 | MD5 of the library `Crypto`, for FLAC's checksum |
| Opus | RFC 6716, RFC 8251, RFC 7845 | `codecs-c`, and the pages of Ogg |
| Matroska and WebM | RFC 8794, RFC 9559 | nothing |
| MP4 | ISO/IEC 14496-12, -14, -15, -1 and 23001-7 | the library `Mp4`, which reads the classes of boxes already |
| Transport streams and HLS | H.222.0, RFC 8216 | nothing |
| MP3, and the small ones | ISO/IEC 11172-3 and 13818-3, `minimp3`; G.711, EBU 3306, `id3v2` | nothing |
| AAC | ISO/IEC 14496-3, 14496-26 and 13818-7 | nothing |

IAMF plays FLAC, Opus and AAC in MP4, so it comes behind these.

### What every decoder gives

- **Its result is `Codecs.Decoded`:** the output so far, how many bytes were used, and how it ended. An error keeps what was there before it. What isn't written yet ends as `unsupported`
  with the number of its section, and never as other samples.
- **Sound is `Codecs.Samples`:** a rate, and for each channel its samples, as whole numbers with their depth where the text defines them so (FLAC, PCM), and as binary32 otherwise.
  `Data.bytes?` puts them into the order that suites compare.
- **A decoder is total and has limits** (FR16): no `partial`, and each size that a stream says has a bound with a name, before anything is made that large.
- **Real numbers** go through Lean's model of binary64 and binary32. `Raster/Binary.lean` has what C does with them.

### How a text is counted

1. `cargo xtask coverage --sentences <text>` prints every sentence, formula and table with its name, such as `5.3/2`. For `vorbis-1`, `id3v2` and `iamf` it says which command does that.
   For `minimp3`, a program, nothing does yet.
2. A mark says which Lean does what a unit says, or `reader` where it asks for nothing: `cargo xtask coverage --mark <text> <file>` puts them into
   `spec-data/<text>/<version>/marks.txt`.
3. A second agent reads each of them (`--sign`). Whoever wrote it can't.
4. Each unit has examples on both sides of where the answer changes (spec 006 FR17), in `examples.txt`, and `cargo xtask examples --ask <text>` asks another program for the answers. FFmpeg
   is that program for H.264 (`crates/codecs-tests/src/ffmpeg.rs`), and it is built there with one decoder: another codec needs its line in `BUILT`.

### What may not be written here

- **No words of Vorbis, of the ITU, the EBU, ISO or AOM** in a comment, a message or a file: cite the section. `cargo xtask words` finds them, also turns that seem to be anybody's.
  RFCs may be quoted.
- **FFmpeg (LGPL) and Symphonia (MPL-2.0) are compared with, never transcribed** (FR17). The programs that RFC 6716 and RFC 8251 have in them are a part of the text.
- **The ISO texts are not public.** The coordinator says how to get them. They stay outside of the repository, and are deleted from a machine before it is given back.

### What each of them has of its own

- **Opus is a program in C.** RFC 6716 makes the decoder of its Appendix A the normative part: base64 in the text, 34,914 lines with the encoder and the tests, and RFC 8251 changes it. By
  the text the result is that of the version with floating point. `codecs-c` has made it into Lean since Jan 2 2027, and it gives the same samples as gcc's build (DEC-7). A conforming decoder
  may differ from the reference as far as §6 of the RFC allows. What is left are the pages of Ogg with RFC 7845, and a suite with RFC 8251's test vectors.
- **FLAC can be checked by itself.** A stream can have the MD5 of its samples (§8.2), and a frame has a CRC of its head and one of all of it (§9.1.8, §9.3). Appendix D goes through three
  streams, field by field.
- **The tables of AAC and MP3** are in PDFs. `codecs-notation` reads their sentences (`src/pdfs.rs`). For tables as Lean, talk to media first: that reader changes every day.
- **Boxes come from their classes.** `crates/boxes` reads the description language of ISO/IEC 14496-1 and writes Lean, so that no box is written by hand.
