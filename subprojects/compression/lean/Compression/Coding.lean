import Compression.DictionaryCoding
import Compression.Gzip
import Compression.Zlib

/-!
# Content codings (RFC 9110 §8.4.1, RFC 9659, RFC 9842)

"Content coding values indicate an encoding transformation that has been or can be applied to a representation" (RFC 9110 §8.4.1): a response says which
ones were, and whoever gets it undoes them. What becomes of a body that is not what its coding says is for the recipient to choose, and browsers choose
otherwise than the texts of the formats: `Rules` has each choice by its name.

What `Rules.chromium`, `Rules.firefox` and `Rules.webkit` choose was seen in the pinned browsers, asked from a page: `docs/disagreements.md` has it in rows, with
cases in `tests/profiles/`, and the comparisons with the three hold the library to them. What Zstandard's decoder lets through is by its source
(`Compression.Zstd.Loose`, `Compression.Zstd.Wrapped`, `Compression.Zstd.History`).

Two of the rules also say how something works inside, by the sources that have a link where they are: how large the buffers of Firefox's converters are, and what
they begin with (`buffersOf`, `gzipHeader`), and in which calls libsoup undoes a coding for WebKit (`undoInCalls`, with `brotliCalls`, `zlibCalls` and
`Rules.comesFirst`). What comes of them was compared with the two browsers like the rest.
-/

namespace Compression

/-- A content coding that can be undone. -/
inductive Coding where
  /-- "[A]n LZ77 coding with a 32-bit Cyclic Redundancy Check (CRC) that is commonly produced by the gzip file compression program"
  (RFC 9110 §8.4.1.3). -/
  | gzip
  /-- "[A] "zlib" data format [RFC1950] containing a "deflate" compressed data stream" (RFC 9110 §8.4.1.2). -/
  | deflate
  /-- Brotli (RFC 7932 §13). -/
  | br
  /-- "A stream of bytes compressed using the Zstandard protocol with a Window_Size of not more than 8 MB" (RFC 9659 §5.1). -/
  | zstd
  /-- "Dictionary-Compressed Brotli" (RFC 9842 §4). -/
  | dcb
  /-- "Dictionary-Compressed Zstandard" (RFC 9842 §5). -/
  | dcz
deriving Repr, DecidableEq

namespace Coding

/-- The coding with a name. "All content codings are case-insensitive" (RFC 9110 §8.4.1), and "A recipient SHOULD consider "x-gzip" to be equivalent to
"gzip"" (§8.4.1.3). -/
def named (name : String) : Option Coding :=
  match name.toLower with
  | "gzip" | "x-gzip" => some gzip
  | "deflate" => some deflate
  | "br" => some br
  | "zstd" => some zstd
  | "dcb" => some dcb
  | "dcz" => some dcz
  | _ => none

/-! ## What a recipient chooses -/

/-- What becomes of a body with a coding that is not known by its name. -/
inductive Unknown where
  /-- It is left as it came, whatever other codings it has. -/
  | leaves
  /-- The coding is passed over, and the others are undone. -/
  | passes
deriving Repr, DecidableEq

/-- What becomes of a body with more codings than a recipient takes. -/
inductive TooMany where
  | fails
  /-- Only the ones that were applied first are undone. The body is not that of the last one then, so this seldom ends well. -/
  | cuts
deriving Repr, DecidableEq

/-- What a recipient makes of a body that is not what its coding says. -/
structure Rules where
  /-- The codings that it has. -/
  isKnown : Coding → Bool := fun _ => true
  /-- Whether a name counts only in small letters, though "All content codings are case-insensitive" (RFC 9110 §8.4.1). -/
  hasCases : Bool := false
  unknown : Unknown := .leaves
  /-- Whether a body is given as it came whose only coding is `gzip` and whose media type says that it is a gzip file: some servers name the coding of a file that they send
  as it is. The texts have no such rule. -/
  keepsFiles : Bool := false
  /-- How many codings a body may have, and what becomes of one with more. -/
  most : Option (Nat × TooMany) := none
  /-- The rules of the decoder for `gzip` and `deflate`. -/
  deflate : Deflate.Rules := .standard
  /-- What of a gzip member is examined. -/
  gzip : Gzip.Checks := {}
  /-- Whether the first bytes of a gzip member are looked at one after the other. zlib takes two at a time, so a body that ends after a wrong one of them only
  asks for more there. -/
  looksAtBytes : Bool := false
  /-- Whether a body in gzip is a file, whose members are all decoded, or only its first member. -/
  hasMembers : Bool := true
  /-- Whether a body that ends before its stream does is taken for a whole one. -/
  takesCut : Bool := false
  /-- Whether that is so of a body in `dcb` or `dcz` too that ends within its header, before any stream. -/
  takesCutHeader : Bool := false
  /-- Whether the bytes of such a header are looked at before all of it is there. Otherwise a body with fewer bytes than a header is no more than that. -/
  readsCutHeader : Bool := true
  /-- Whether what follows the stream of a body in `deflate`, `br` or `gzip` is ignored. -/
  ignoresRest : Bool := false
  /-- Whether `deflate` may come without its zlib wrapper: "Some non-conformant implementations send the "deflate" compressed data without the zlib
  wrapper" (RFC 9110 §8.4.1.2). -/
  takesRaw : Bool := false
  /-- Whether the codings give their output to the next one in buffers, as Firefox's converters do (`Coding.buffersOf`), and `deflate` that fails as zlib is
  read again without the wrapper from the beginning of the piece of input in which it failed, keeping only the full buffers that it gave out before. Without it
  each coding gives all of its output at once, and such a stream is read again from its beginning. -/
  hasBuffers : Bool := false
  /-- Whether each coding is undone in calls of its decoder with room for so many bytes, as libsoup does it for WebKit (`Coding.undoInCalls`). -/
  givesAtATime : Option Nat := none
  /-- How many bytes of a body its first piece has then. It comes with the head of the response, and libsoup reads 8,192 bytes at a time, so it has as many as the
  head leaves of these. -/
  comesFirst : Nat := 8192
  /-- Whether a body in `gzip` or `deflate` is given as it came, as if it had not been encoded, when the first of these calls fails. -/
  givesBack : Bool := false
  /-- The largest Window_Size of a body in `zstd`: "decoders MUST support a Window_Size of up to and including 8 MB" (RFC 9659 §3). -/
  window : Option Nat := Zstd.codingLimits.window
  /-- The rules of the decoder for `br` and `dcb`. -/
  brotli : Brotli.Rules := .standard
  /-- The rules by which Zstandard's reference decoder decodes a frame that comes in pieces, if the decoder is that one. It has some for a frame of which it has
  all when it begins, and that says that it has no more content than there is room for: that one it decodes at once (`Zstd.Rules.atOnce`), and looks neither at the
  window then, unless it has 2³² bytes or more, nor at how far offsets go. -/
  reference : Option Zstd.Rules := none
  /-- How much room there is. -/
  room : Nat := 0
  /-- The rules by which it decodes a frame at once. -/
  atOnce : Zstd.Rules := .atOnce
  /-- Whether the processor has what the fast loop of that decoder needs (`Zstd.Rules.looseLiterals`): the same body can be taken on one machine and refused on
  another. -/
  isFast : Bool := true
  /-- Whether all of a body is there when the decoder begins. That is a matter of how it comes over the network, and browsers give both answers to the same
  one. -/
  comesWhole : Bool := true
  /-- Whether the header of `dcb` has to name the dictionary that the recipient has. -/
  isHeldToHash : Bool := true
  /-- Whether the header of `dcz` is looked at. Otherwise all of the body is a file of frames with the dictionary, and its header one that is skipped
  (`DictionaryCoding.dcz_header_is_skipped`), like any other frame that stands in its place. -/
  readsDczHeader : Bool := true
  /-- The largest Window_Size of a body in `dcz`, by the size of the dictionary (RFC 9842 §5). -/
  dczWindow : Nat → Nat := DictionaryCoding.dczWindow

/-- A body is what its coding says it is. The texts leave to the recipient what it does with another one, and here that is an error. -/
def Rules.standard : Rules := {}

/-- What Chromium does. -/
def Rules.chromium : Rules where
  deflate := .zlib
  most := some (10, .fails)
  gzip := { reserved := false, header := false, trailer := false }
  looksAtBytes := true
  hasMembers := false
  takesCut := true
  ignoresRest := true
  takesRaw := true
  brotli := .reference
  reference := some .before16
  room := 65536
  atOnce := .atOnceBefore16

/-- What Firefox does. -/
def Rules.firefox : Rules where
  deflate := .zlib
  takesCutHeader := true
  readsCutHeader := false
  hasBuffers := true
  unknown := .passes
  most := some (16, .cuts)
  gzip := { reserved := true, header := false, trailer := false }
  looksAtBytes := true
  hasMembers := false
  takesCut := true
  ignoresRest := true
  takesRaw := true
  brotli := .reference
  reference := some .reference
  room := 131072
  isHeldToHash := false
  readsDczHeader := false
  dczWindow := fun _ => 2 ^ 23

/-- What WebKit does on Linux, where libsoup undoes the codings. -/
def Rules.webkit : Rules where
  deflate := .zlib
  isKnown := fun coding => coding matches .gzip | .deflate | .br
  hasCases := true
  keepsFiles := true
  hasMembers := false
  takesCut := true
  ignoresRest := true
  takesRaw := true
  brotli := .reference
  givesAtATime := some 8192
  givesBack := true

/-! ## One coding -/

/-- What makes a body other than its coding says. -/
inductive Error where
  | gzip (e : Gzip.Error)
  | deflate (e : Zlib.Error)
  | br (e : Brotli.Error)
  | zstd (e : Zstd.Error)
  | dcb (e : DictionaryCoding.Error Brotli.Error)
  | dcz (e : DictionaryCoding.Error Zstd.Error)
  /-- More bytes after the end of the stream. -/
  | rest
  /-- A coding with a dictionary, and none is known. -/
  | noDictionary
  /-- More codings than the recipient takes. -/
  | tooMany
deriving Repr, DecidableEq

/-- What something decodes to that has the same bytes, with its errors by the names that they have there. -/
def _root_.Compression.Decoded.asPartOf {ε ε' : Type} (d : Decoded ε) (error : ε → ε') : Decoded ε' :=
  ⟨d.output, d.used, match d.ended with
    | .done => .done
    | .needsInput => .needsInput
    | .limit l => .limit l
    | .error e => .error (error e)⟩

/-- What is wrong with the first byte that no gzip member has at its place, if a body has one: ID1, ID2 and CM. -/
def firstWrong (body : ByteArray) : Option Gzip.Error :=
  let isRight (i value : Nat) : Bool := body.data[i]?.all (·.toNat = value)
  if !isRight 0 Gen.Gzip.identification.1 || !isRight 1 Gen.Gzip.identification.2 then some .identification
  else if !isRight 2 Gen.Gzip.deflate then some .method
  else none

/-- A body in `gzip`. -/
def gunzip (rules : Rules) (body : ByteArray) (limits : Limits) : Decoded Gzip.Error :=
  match if rules.looksAtBytes then firstWrong body else none with
  | some e => ⟨.empty, 0, .error e⟩
  | none => if rules.hasMembers then Gzip.decodeFile body limits rules.deflate else Gzip.decode body limits rules.deflate rules.gzip

/-- The bytes that "a raw deflate stream" needs to be a zlib stream: CMF and FLG for a window of 32 KB. -/
def wrapper : ByteArray := ⟨#[0x78, 0x01]⟩

/-- A stream of `deflate`. Without a wrapper it gets one, and then what follows it is read as ADLER32, which is an error unless the body ends there. -/
def inflate (rules : Rules) (body : ByteArray) (limits : Limits) : Decoded Zlib.Error :=
  let d := Zlib.decode body limits rules.deflate
  match d.ended with
  | .error _ =>
    if ¬ rules.takesRaw then d
    else
      let raw := Zlib.decode (wrapper ++ body) limits rules.deflate
      { raw with used := raw.used - wrapper.size }
  | _ => d

/-! ## Codings that give their output in buffers

After `OnDataAvailable` and `check_header` of Firefox's `nsHTTPCompressConv.cpp`:
<https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/netwerk/streamconv/converters/nsHTTPCompressConv.cpp>.

Firefox's converters do so (`Rules.hasBuffers`). Each has a buffer for its output of three times the first piece of input that it gets, and again three times a
larger piece when the buffer is less than twice that one; it gives out a buffer when it is full, and what is in it when its piece of input is through. A body
comes to the first coding as one piece. A stream of `deflate` that fails as zlib is read again without the wrapper from the beginning of the piece of input in
which it failed, unless it began there; what it gave out before stays, and what is in its buffer is lost. -/

/-- The buffer of a converter at each piece of its input, by the lengths of the pieces. -/
def buffersOf (lengths : List Nat) : List Nat :=
  let rec go : List Nat → (input output : Nat) → List Nat
    | [], _, _ => []
    | l :: rest, input, output =>
      let (input, output) := if input = 0 then (l, 3 * l) else if input < l then (l, if output < 2 * l then 3 * l else output) else (input, output)
      output :: go rest input output
  go lengths 0 0

/-- The lengths of the pieces that end at these places. -/
def lengthsOf (ends : List Nat) : List Nat := (ends.zip (0 :: ends)).map fun (stop, start) => stop - start

/-- Where the pieces of output end that a converter gives out, by how much it has given at the end of each piece of input, `outAt`, and its buffers. -/
def given (outAt : List Nat) (buffers : List Nat) : List Nat :=
  let rec go : List Nat → List Nat → (before : Nat) → List Nat
    | out :: rest, buffer :: more, before =>
      let buffer := max buffer 1
      let full := (List.range ((out - before) / buffer)).map fun k => before + (k + 1) * buffer
      full ++ (if (out - before) % buffer = 0 then [] else [out]) ++ go rest more out
    | _, _, _ => []
  go outAt buffers 0

/-- How many bytes of a gzip member's header Firefox takes before it begins to read the member: the header, with what its flags add. Its first piece of input is
the rest. -/
def gzipHeader (body : ByteArray) : Nat :=
  match Gzip.headerOf body with
  | none => Gen.Gzip.headBytes
  | some h =>
    let has (field : Nat → Nat) := field h.flags = 1
    Gen.Gzip.headBytes + (if has Gen.Gzip.FEXTRA.of then Gen.Gzip.xlenBytes + h.extra.size else 0) + (if has Gen.Gzip.FNAME.of then h.name.size + 1 else 0) +
      (if has Gen.Gzip.FCOMMENT.of then h.comment.size + 1 else 0) + (if has Gen.Gzip.FHCRC.of then Gen.Gzip.crc16Bytes else 0)

/-- A stream of `deflate` in pieces of input that end at `ends`, as a recipient with buffers reads it; with where its pieces of output end. -/
def inflateIn (rules : Rules) (body : ByteArray) (limits : Limits) (ends : List Nat) : Decoded Zlib.Error × List Nat :=
  let buffers := buffersOf (lengthsOf ends)
  let attempt (start stop : Nat) (raw : Bool) : Decoded Zlib.Error :=
    let d := Zlib.decode (if raw then wrapper ++ body.extract start stop else body.extract start stop) limits rules.deflate
    { d with used := start + d.used - if raw then wrapper.size else 0 }
  -- `start` and `raw`: where the attempt began, and whether without the wrapper; `upTo` what it had at the end of the piece before; `begun` where that ended.
  let rec go : (fuel : Nat) → List (Nat × Nat) → (start : Nat) → (raw : Bool) → (out : ByteArray) → (outEnds : List Nat) → (begun upTo : Nat) →
      Decoded Zlib.Error × List Nat
    | 0, _, start, _, out, outEnds, _, _ => (⟨out, start, .needsInput⟩, outEnds)
    | _, [], start, raw, out, outEnds, _, upTo =>
      let d := attempt start body.size raw
      (⟨out, d.used, d.ended⟩, outEnds ++ (if d.output.size = upTo then [] else [out.size]))
    | fuel + 1, (stop, buffer) :: rest, start, raw, out, outEnds, begun, upTo =>
      let buffer := max buffer 1
      let d := attempt start stop raw
      let inPiece := d.output.size - upTo
      let full := inPiece / buffer * buffer
      let fullEnds := (List.range (inPiece / buffer)).map fun k => out.size + (k + 1) * buffer
      match d.ended with
      | .error .dictionary => (⟨out ++ d.output.extract upTo (upTo + full), d.used, d.ended⟩, outEnds ++ fullEnds)
      | .error e =>
        let out := out ++ d.output.extract upTo (upTo + full)
        if raw ∧ start = begun ∨ ¬ rules.takesRaw then (⟨out, d.used, .error e⟩, outEnds ++ fullEnds)
        else go fuel ((stop, buffer) :: rest) begun true out (outEnds ++ fullEnds) begun 0
      | _ =>
        let out := out ++ d.output.extract upTo d.output.size
        let last := if inPiece % buffer = 0 then [] else [out.size]
        go fuel rest start raw out (outEnds ++ fullEnds ++ last) stop d.output.size
  let (d, outEnds) := go (2 * ends.length + 2) (ends.zip buffers) 0 false .empty [] 0 0
  -- Read as zlib, the stream ended where its ADLER32 did; what follows that is the recipient's business, as without buffers.
  (d, outEnds)


/-- Whether the frame at a position says how much content it has, and there is room for that. -/
def fits (room : Nat) (body : ByteArray) (pos : Nat) : Bool :=
  match Zstd.readMagic body pos with
  | .ok true pos => match Zstd.readFrameHeader body pos with
    | .ok header _ => header.size.any (· ≤ room)
    | _ => false
  | _ => false

/-- How much room the reference decoder makes for the frame at a position when it comes in pieces. A skippable one is for it a frame with the smallest window,
whose content is the user's data. -/
def needs (body : ByteArray) (pos : Nat) : Nat :=
  match Zstd.readMagic body pos with
  | .ok true pos => match Zstd.readFrameHeader body pos with
    | .ok header _ => header.needs
    | _ => 0
  | .ok false pos => match (.number (8 * Gen.Zstd.frameSizeBytes) : Reader Zstd.Error Nat) body pos with
    | .ok size _ => ({ window := 0, size, dictionary := 0, hasChecksum := false } : Zstd.Header).needs
    | _ => 0
  | _ => 0

/-- The rules of that decoder on the processor that there is. -/
def Rules.here (rules : Rules) (z : Zstd.Rules) : Zstd.Rules := { z with looseLiterals := z.looseLiterals.map fun _ => rules.isFast }

/-- The frame that begins at the byte `start` of a body, after `out`: decoded at once when it fits into the room and all of it is there, and in pieces
otherwise. Then the decoder keeps the room that it has made, which is given with it. -/
def frame (rules : Rules) (reference : Zstd.Rules) (limits : Limits) (dictionary : Zstd.Dictionary) (body : ByteArray) (start : Nat)
    (out : ByteArray) : Stop Zstd.State Zstd.Error × Nat :=
  let inPieces := fun () => ((Zstd.format (rules.here reference) dictionary).runFrom limits body (8 * start) out .start,
    max reference.buffer (needs body (8 * start)))
  let atOnce := fun (limits : Limits) =>
    (Zstd.format (rules.here rules.atOnce) dictionary).runFrom { limits with window := some (2 ^ 32 - 1) } body (8 * start) out .start
  if ¬ (rules.comesWhole ∧ fits rules.room body (8 * start)) then inPieces ()
  else
    let stop := atOnce limits
    match stop.why with
    | .needsInput => inPieces ()
    -- Whether all of it is there has nothing to do with the limits.
    | .limit _ => if (atOnce {}).why = .needsInput then inPieces () else (stop, reference.buffer)
    | _ => (stop, reference.buffer)

/-- The frames of a body in `zstd` from the byte `start` on, after `out`. `fuel` is more than there are. -/
def frames (rules : Rules) (reference : Zstd.Rules) (limits : Limits) (dictionary : Zstd.Dictionary) (body : ByteArray) :
    (fuel start : Nat) → (out : ByteArray) → Decoded Zstd.Error
  | 0, start, out => ⟨out, start, .needsInput⟩
  | fuel + 1, start, out =>
    let (stop, buffer) := frame rules reference limits dictionary body start out
    let used := (stop.pos + 7) / 8
    match stop.why with
    | .done =>
      if body.size ≤ used then ⟨stop.out, used, .done⟩
      else frames rules { reference with buffer } limits dictionary body fuel used stop.out
    | why => ⟨stop.out, used, why⟩

/-- The frames of a body, by the text or as the reference decoder does it. The window of the limits is the largest that the recipient takes. -/
def zstandard (rules : Rules) (limits : Limits) (dictionary : Zstd.Dictionary) (body : ByteArray) : Decoded Zstd.Error :=
  match rules.reference with
  | none => Zstd.decodeFrames body limits .standard dictionary
  | some reference => frames rules reference limits dictionary body (body.size + 1) 0 .empty

/-- What a stream decodes to, as what a body does. `header` is how many bytes come before the stream, which a recipient may hold to another rule. -/
def settle {ε : Type} (rules : Rules) (body : ByteArray) (error : ε → Error) (d : Decoded ε) (header : Nat := 0) : Decoded Error :=
  match d.ended with
  | .error e => ⟨d.output, d.used, .error (error e)⟩
  | .done => ⟨d.output, d.used, if d.used < body.size ∧ ¬ rules.ignoresRest then .error .rest else .done⟩
  | .needsInput =>
    let isTaken := if body.size < header then rules.takesCutHeader else rules.takesCut
    ⟨d.output, d.used, if isTaken then .done else .needsInput⟩
  | .limit l => ⟨d.output, d.used, .limit l⟩

/-- One coding undone. -/
def undo (rules : Rules) (dictionary : Option DictionaryCoding.Raw) (limits : Limits) (coding : Coding) (body : ByteArray) : Decoded Error :=
  match coding with
  | .gzip => settle rules body .gzip (gunzip rules body limits)
  | .deflate => settle rules body .deflate (inflate rules body limits)
  | .br => settle rules body .br (Brotli.decode body limits rules.brotli)
  | .zstd => settle rules body .zstd (zstandard rules { limits with window := rules.window } .none body)
  | .dcb => match dictionary with
    | none => ⟨.empty, 0, .error .noDictionary⟩
    | some d =>
      let start := Gen.Brotli.dcbMagic.length
      -- For a recipient who doesn't look at the hash, the dictionary has the one that the header names.
      let d := if rules.isHeldToHash then d else { d with hash := body.extract start (start + Gen.Brotli.dictionaryHashBytes) }
      let header := start + Gen.Brotli.dictionaryHashBytes
      if ¬ rules.readsCutHeader ∧ body.size < header then settle rules body .dcb ⟨.empty, 0, .needsInput⟩ header
      else settle rules body .dcb (DictionaryCoding.dcb body d limits rules.brotli) header
  | .dcz => match dictionary with
    | none => ⟨.empty, 0, .error .noDictionary⟩
    | some d => (settle · (header := if rules.readsDczHeader then Gen.Zstd.dczMagic.length + Gen.Brotli.dictionaryHashBytes else 0))
      rules body .dcz (match Zstd.Dictionary.raw d.content (rules.reference.getD .standard) with
        | .error _ => ⟨.empty, 0, .error .unusable⟩
        | .ok known =>
          let frames := zstandard rules { limits with window := some (rules.dczWindow d.content.size) } known
          if rules.readsDczHeader then DictionaryCoding.behindHeader Gen.Zstd.dczMagic d body fun stream => .ok (frames stream)
          else (frames body).asPartOf .stream)

/-! ## Codings that are undone in calls

After libsoup 3.6.6, which the pinned WebKit has: `soup_brotli_decompressor_convert` and `soup_converter_wrapper_real_convert`,
<https://github.com/GNOME/libsoup/blob/3.6.6/libsoup/content-decoder/soup-brotli-decompressor.c> and
<https://github.com/GNOME/libsoup/blob/3.6.6/libsoup/content-decoder/soup-converter-wrapper.c>. A call of the first one that has given something keeps an error, and "more input required" is one, for
the next call, which then gives nothing else.

libsoup undoes a coding with a decoder that it calls again and again, with a piece of the input and with room for 8,192 bytes (`Rules.givesAtATime`). A body whose
first call fails is given as it came. And when Brotli says that it needs more input, it is not called again without any: so of a stream that is cut short, what the
decoder still has beyond that room is lost. -/

/-- How much Brotli's decoder has given after each call, by where each piece of input ends and how much output there is then. A call gives what there is room for. It
ends when its piece is used, or when its window, of `ring` bytes, is full of what it could not give: then it is called again, with the rest of the piece, or with the
next one when nothing is left of it, or with nothing when that was the last. `usedAt` is how much input it needs for so much output. -/
def brotliCalls (room ring : Nat) (usedAt : Nat → Nat) (pieces : List (Nat × Nat)) : List Nat :=
  let rec go : (fuel : Nat) → List (Nat × Nat) → (before : Nat) → List Nat
    | 0, _, _ | _, [], _ => []
    | fuel + 1, (stop, out) :: rest, before =>
      let upTo := min (before + room) out
      let full := (upTo / ring + 1) * ring
      let goesOn := full ≤ out ∧ (rest = [] ∨ usedAt full < stop)
      upTo :: go fuel (if goesOn then (stop, out) :: rest else rest) upTo
  go (pieces.length + (pieces.getLast?.map (·.2)).getD 0 / max room 1 + 1) pieces 0

/-- How much zlib has given after each call, by where each piece of input ends and how much output there is then; `usedAt` is how much input it needs for so much
output. It keeps nothing but the rest of a copy, and gets the next piece when it has used all of this one. -/
def zlibCalls (room : Nat) (usedAt : Nat → Nat) (pieces : List (Nat × Nat)) : List Nat :=
  let rec go : (fuel : Nat) → List (Nat × Nat) → (before : Nat) → List Nat
    | 0, _, _ | _, [], _ => []
    | fuel + 1, (stop, out) :: rest, before =>
      let upTo := min (before + room) out
      let isUsed := upTo = out ∨ stop ≤ usedAt upTo
      upTo :: if isUsed ∧ rest ≠ [] then go fuel rest upTo else if upTo = out then [] else go fuel ((stop, out) :: rest) upTo
  go (pieces.length + (pieces.getLast?.map (·.2)).getD 0 / max room 1 + 1) pieces 0

/-- How many bytes of a stream zlib has used when it has given `out` bytes and there is no room for more. It reads the code of what comes next before it looks for room. But of a stored block
it takes only what it can copy, so a byte that shows that there is more is still to come. `block` is where in DEFLATE a state of the format is. -/
def usedWithoutRoom {σ ε : Type} (format : Format σ ε) (block : σ → Option Deflate.State) (limits : Limits) (body : ByteArray) (out : Nat) : Nat :=
  let stop := format.runFrom { limits with output := some out } body 0 .empty format.start
  let isToCome := (stop.why matches .limit _) && (block stop.state).any (· matches .stored ..)
  (stop.pos + 7) / 8 - if isToCome then 1 else 0

/-- Where the pieces of output end, by how much there is after each call: some calls give nothing. -/
def placesOf (calls : List Nat) : List Nat := calls.foldl (init := []) fun places n => if places.getLastD 0 < n then places ++ [n] else places

/-- One coding undone, of a body in pieces that end at `ends`, in calls with room for `room` bytes; with where the pieces of its output end. -/
def undoInCalls (rules : Rules) (room : Nat) (dictionary : Option DictionaryCoding.Raw) (limits : Limits) (coding : Coding) (body : ByteArray)
    (ends : List Nat) : Decoded Error × List Nat :=
  let asItCame : Decoded Error × List Nat := (⟨body, body.size, .done⟩, ends)
  let failsAtOnce {ε : Type} (decode : ByteArray → Limits → Decoded ε) : Bool :=
    let d := decode (body.extract 0 (ends.headD body.size)) limits
    d.ended matches .error _ && d.output.size ≤ room
  let zlib {ε : Type} (decode : ByteArray → Limits → Decoded ε) (usedAt : Nat → Nat) (error : ε → Error) : Decoded Error × List Nat :=
    (settle rules body error (decode body limits),
      placesOf (zlibCalls room usedAt (ends.map fun n => (n, (decode (body.extract 0 n) limits).output.size))))
  match coding with
  | .gzip =>
    if rules.givesBack ∧ failsAtOnce (gunzip rules) then asItCame
    else zlib (gunzip rules) (usedWithoutRoom (Gzip.format rules.deflate rules.gzip) (fun | .body _ s => some s | _ => none) limits body) .gzip
  | .deflate =>
    let wrapped := fun bytes limits => Zlib.decode bytes limits rules.deflate
    let raw := fun bytes limits => Deflate.decode bytes limits rules.deflate
    if ¬ (rules.takesRaw ∧ failsAtOnce wrapped) then
      zlib wrapped (usedWithoutRoom (Zlib.format rules.deflate []) (fun | .body _ _ s => some s | _ => none) limits body) .deflate
    else if rules.givesBack ∧ failsAtOnce raw then asItCame
    else zlib raw (usedWithoutRoom (Deflate.format rules.deflate .empty) some limits body) fun e => .deflate (.deflate e)
  | .br =>
    let outAt (n : Nat) := (Brotli.decode (body.extract 0 n) limits rules.brotli).output.size
    let usedAt (out : Nat) := (Brotli.decode body { limits with output := some (out - 1) } rules.brotli).used
    let ring := match Brotli.readWindow rules.brotli body 0 with
      | .ok window _ => window.size + 16
      | _ => 1
    let calls := brotliCalls room ring usedAt (ends.map fun n => (n, outAt n))
    let given := calls.getLastD 0
    let d := Brotli.decode body limits rules.brotli
    let settled := settle rules body .br d
    if d.ended = .needsInput then ({ settled with output := d.output.extract 0 given }, placesOf calls)
    else
      -- At the end of the stream it is called until there is nothing more.
      let more := (List.range ((d.output.size - given) / max room 1)).map fun k => given + (k + 1) * room
      (settled, placesOf (calls ++ more ++ [d.output.size]))
  | _ => (undo rules dictionary limits coding body, ends)

/-- The pieces in which a body comes: with the head of its response, and then `room` bytes at a time. -/
def Rules.pieces (rules : Rules) (room size : Nat) : List Nat :=
  let first := max 1 rules.comesFirst
  ((List.range (size / max room 1 + 2)).map fun k => min size (first + k * room)).eraseDups

/-- One coding undone, of a body in pieces of input that end at `ends`, by a recipient with buffers; with where the pieces of its output end. -/
def undoIn (rules : Rules) (dictionary : Option DictionaryCoding.Raw) (limits : Limits) (coding : Coding) (body : ByteArray) (ends : List Nat) :
    Decoded Error × List Nat :=
  match coding with
  | .deflate =>
    let (d, outEnds) := inflateIn rules body limits ends
    (settle rules body .deflate d, outEnds)
  | .gzip =>
    let d := undo rules dictionary limits coding body
    let header := gzipHeader body
    let ends := ends.filter (header < ·)
    let outAt := ends.map fun stop => (gunzip rules (body.extract 0 stop) limits).output.size
    (d, given outAt (buffersOf (lengthsOf (ends.map (· - header)))))
  | _ =>
    let d := undo rules dictionary limits coding body
    (d, [d.output.size])

/-! ## All codings of a body -/

/-- The coding with a name, for a recipient. -/
def Rules.named (rules : Rules) (name : String) : Option Coding :=
  if rules.hasCases ∧ name.toLower ≠ name then none else (Coding.named name).filter rules.isKnown

/-- Whether the media type of a body, as its header has it, is that of a gzip file, by which libsoup passes over a coding (`soup_content_decoder_get_decoders_for_msg`,
<https://github.com/GNOME/libsoup/blob/3.6.6/libsoup/content-decoder/soup-content-decoder.c>). Its parameters don't count, nor do the cases of its letters. -/
def isGzipFile (mediaType : String) : Bool :=
  let essence := ((mediaType.takeWhile (· != ';')).trimAscii.toString).toLower
  essence = "application/gzip" || essence = "application/x-gzip"

/-- The codings that a recipient undoes of those with these names, or why it does not begin, by the media type of the body if it has one. -/
def Rules.known (rules : Rules) (names : List String) (mediaType : Option String := none) : Except Error (List Coding) :=
  let named (names : List String) := match rules.unknown with
    | .leaves => (names.mapM rules.named).getD []
    | .passes => names.filterMap rules.named
  if rules.keepsFiles ∧ named names = [.gzip] ∧ mediaType.any isGzipFile then .ok []
  else match rules.most with
  | none => .ok (named names)
  | some (most, .cuts) => .ok (named (names.take most))
  | some (most, .fails) => if most < (named names).length then .error .tooMany else .ok (named names)

/-- What a body is without its codings, which come "in the order in which they were applied" (RFC 9110 §8.4), so the last one is undone first. The output
before an error is there, because whoever reads the body while it comes sees it; the error is then the one of the coding that was applied last. -/
def decode (names : List String) (body : ByteArray) (limits : Limits := {}) (rules : Rules := .standard)
    (dictionary : Option DictionaryCoding.Raw := none) (mediaType : Option String := none) : Decoded Error :=
  match (rules.known names mediaType).map List.reverse with
  | .error e => ⟨.empty, 0, .error e⟩
  | .ok [] => ⟨body, body.size, .done⟩
  | .ok (last :: codings) =>
    if let some room := rules.givesAtATime then
      (codings.foldl (fun (outer, ends) coding =>
        let (inner, ends) := undoInCalls rules room dictionary limits coding outer.output ends
        ({ outer with output := inner.output, ended := if outer.ended = .done then inner.ended else outer.ended }, ends))
        (undoInCalls rules room dictionary limits last body (rules.pieces room body.size))).1
    else if rules.hasBuffers then
      (codings.foldl (fun (outer, ends) coding =>
        let (inner, ends) := undoIn rules dictionary limits coding outer.output ends
        ({ outer with output := inner.output, ended := if outer.ended = .done then inner.ended else outer.ended }, ends))
        (undoIn rules dictionary limits last body [body.size])).1
    else codings.foldl (fun outer coding =>
      let inner := undo rules dictionary limits coding outer.output
      { outer with output := inner.output, ended := if outer.ended = .done then inner.ended else outer.ended })
      (undo rules dictionary limits last body)

end Coding
end Compression
