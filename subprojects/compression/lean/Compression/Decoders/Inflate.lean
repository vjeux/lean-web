import Compression.Encoders.Zlib.Stream
import Compression.Gzip
import Compression.Zlib

/-!
# A call of zlib that decompresses (`inflate`)

What a stream decodes to is in `Compression.Deflate`, `Compression.Zlib` and `Compression.Gzip`, from the RFCs. A browser gives its input to zlib chunk by chunk, with room for so much output, and what a page sees for which chunk depends on
where a call stops: when the next element needs more input, or when there is no more room. So here is a call as zlib has it, over those formats. Three things are zlib's own:

* What adds nothing to the output, as the end of a block or a checksum, is read when the room is full, too. An error there is one of the same call.
* An element that adds something is read when the room is full, and waits. The bytes of a stored block aren't: they stay in the input.
* That a distance goes back too far is only seen when there is room for the copy.
-/

namespace Compression.Decoders

open Encoders (StreamFormat)

/-- A format as `inflate` goes through it. -/
structure Inflates (σ ε : Type) where
  format : Format σ ε
  /-- Where in the compressed data the decoder is, when it is there. -/
  body? : σ → Option Deflate.State
  isTooFar : ε → Bool
  /-- `msg`: what zlib says of an error. It says nothing of a dictionary that is missing (`Z_NEED_DICT`). -/
  message : ε → Option String

variable {σ ε : Type}

/-! ## What zlib says -/

/-- What it says of the errors of DEFLATE. -/
def deflateMessage : Deflate.Error → String
  | .reservedBlockType => "invalid block type"
  | .storedLengths => "invalid stored block lengths"
  | .tooManySymbols => "too many length or distance symbols"
  | .codeLengthCode => "invalid code lengths set"
  | .lengthRepeat => "invalid bit length repeat"
  | .noEndOfBlock => "invalid code -- missing end-of-block"
  | .literalLengths => "invalid literal/lengths set"
  | .distanceLengths => "invalid distances set"
  | .literalCode => "invalid literal/length code"
  | .distanceCode => "invalid distance code"
  | .distanceTooFar => "invalid distance too far back"

/-- And of those of zlib. -/
def zlibMessage : Zlib.Error → Option String
  | .headerCheck => some "incorrect header check"
  | .method => some "unknown compression method"
  | .windowSize => some "invalid window size"
  | .dictionary => none
  | .deflate e => some (deflateMessage e)
  | .dataCheck => some "incorrect data check"

/-- And of those of gzip. -/
def gzipMessage : Gzip.Error → Option String
  | .identification => some "incorrect header check"
  | .method => some "unknown compression method"
  | .reservedFlags => some "unknown header flags set"
  | .headerCheck => some "header crc mismatch"
  | .deflate e => some (deflateMessage e)
  | .dataCheck => some "incorrect data check"
  | .lengthCheck => some "incorrect length check"

/-! ## The formats -/

/-- `inflateInit2` with a window of -15 bits: DEFLATE alone. -/
def raw : Inflates Deflate.State Deflate.Error where
  format := Deflate.format .zlib .empty
  body? := some
  isTooFar e := e = .distanceTooFar
  message e := some (deflateMessage e)

/-- With 15 bits: zlib's format. -/
def zlib : Inflates Zlib.State Zlib.Error where
  format := Zlib.format .zlib []
  body?
    | .body _ _ s => some s
    | _ => none
  isTooFar e := e = .deflate .distanceTooFar
  message := zlibMessage

/-- With 15 + 16 bits: gzip. -/
def gzip : Inflates Gzip.State Gzip.Error where
  format := Gzip.format .zlib
  body?
    | .body _ s => some s
    | _ => none
  isTooFar e := e = .deflate .distanceTooFar
  message := gzipMessage

/-- What each browser has for the formats of a `DecompressionStream`. -/
@[inline] def _root_.Compression.Encoders.StreamFormat.inflates {α : Type} (format : StreamFormat) (use : {σ ε : Type} → Inflates σ ε → α) : α :=
  match format with
  | .gzip => use gzip
  | .deflate => use zlib
  | .deflateRaw => use raw

/-! ## A stream that is read -/

/-- What there is between two calls (`z_stream`, and what `inflate_state` has). -/
structure Stream (σ : Type) where
  /-- All of the input that has come so far. -/
  data : ByteArray := .empty
  /-- How far it has been read, in bits. -/
  pos : Nat := 0
  state : σ
  /-- What the elements up to there give, and how much of that has come out. The rest waits for room. -/
  out : ByteArray := .empty
  given : Nat := 0
  /-- `avail_in`: how much of the input nobody has looked at. -/
  left : Nat := 0
  /-- `DONE` -/
  isDone : Bool := false

/-- `next_in` and `avail_in` for some more input. All that came before has been read then. -/
def Stream.feed (z : Stream σ) (chunk : ByteArray) : Stream σ := { z with data := z.data ++ chunk, left := chunk.size }

/-- Why the loop of `inflate` stops. -/
inductive Why (ε : Type) where
  | input
  | room
  | done
  | error (e : ε)

/-- Where it stops. `read` is up to where the input was looked at, which can be behind `pos`. -/
structure Stopped (σ ε : Type) where
  why : Why ε
  pos : Nat
  read : Nat
  out : ByteArray
  state : σ

/-- Whether the decoder is in a stored block. -/
def Inflates.isStored (F : Inflates σ ε) (s : σ) : Bool := F.body? s matches some (.stored ..)

/-- Where the bits of a copy end whose distance goes back too far: where they would end with a whole window before it. -/
def Inflates.behindCopy (F : Inflates σ ε) (s : σ) (out data : ByteArray) (pos : Nat) : Nat :=
  match F.body? s with
  | some (.coded codes last) => match Deflate.element (fun _ _ => true) codes last ⟨.replicate 32768 0⟩ 0 out data pos with
    | .ok _ pos => pos
    | _ => pos
  | _ => pos

/-- The loop of `inflate`: elements are read until the output has more than `most` bytes, or the next one needs more input. -/
@[specialize] def Inflates.loop (F : Inflates σ ε) (data : ByteArray) (most : Nat) : (fuel pos : Nat) → (out : ByteArray) → σ → Stopped σ ε
  | 0, pos, out, s => ⟨.input, pos, 8 * data.size, out, s⟩
  | fuel + 1, pos, out, s =>
    if most < out.size || most = out.size && F.isStored s then ⟨.room, pos, pos, out, s⟩
    else match F.format.next s out data pos with
      | .needsInput => ⟨.input, pos, 8 * data.size, out, s⟩
      | .error e => if most = out.size && F.isTooFar e then ⟨.room, pos, F.behindCopy s out data pos, out, s⟩ else ⟨.error e, pos, pos, out, s⟩
      | .ok (.more p s) pos => loop F data most fuel pos (p.add out) (F.format.settle s)
      | .ok (.last p) pos => ⟨.done, pos, pos, p.add out, s⟩

/-- What a call says: `Z_OK`, `Z_STREAM_END`, `Z_BUF_ERROR`, or `Z_DATA_ERROR` and `Z_NEED_DICT`. -/
inductive Returned (ε : Type) where
  | ok
  | streamEnd
  | bufError
  | error (e : ε)

/-- What it gives: the stream, and what it has written. -/
structure Called (σ ε : Type) where
  stream : Stream σ
  written : ByteArray
  says : Returned ε

/-- `inflate` with room for so many bytes, with `Z_FINISH` or `Z_NO_FLUSH`. "If there was no progress during the inflate() call, return a buffer error", and with `Z_FINISH` whenever the stream isn't at its end. -/
@[specialize] def Inflates.inflate (F : Inflates σ ε) (z : Stream σ) (isLast : Bool) (room : Nat) : Called σ ε :=
  if z.isDone then ⟨z, .empty, .streamEnd⟩
  else
    let most := z.given + room
    let stop := F.loop z.data most (F.format.budget (8 * z.data.size - z.pos) z.state + 1) z.pos z.out z.state
    let given := min most stop.out.size
    let written := stop.out.extract z.given given
    let left := z.data.size - (stop.read + 7) / 8
    let now := { z with pos := stop.pos, state := stop.state, out := stop.out, given, left }
    match stop.why with
    | .done => ⟨{ now with isDone := true }, written, .streamEnd⟩
    | .error e => ⟨now, written, .error e⟩
    | .input | .room => ⟨now, written, if left = z.left && written.isEmpty || isLast then .bufError else .ok⟩

/-! ## What a page gets -/

/-- How much a stream still has to do: how many elements can follow at most, and how many bytes wait. -/
def Inflates.work (F : Inflates σ ε) (z : Stream σ) : Nat × Nat := (F.format.budget (8 * z.data.size - z.pos) z.state, z.out.size - z.given)

/-- What a `DecompressionStream` gives for a chunk, or for the end: the pieces that come out, and the message of the `TypeError` with which it fails, if it does. -/
structure Given where
  pieces : List ByteArray := []
  failed : Option String := none

/-- The pieces with one more, unless that is empty. The last one is the first here. -/
def put (written : ByteArray) (pieces : List ByteArray) : List ByteArray := if written.isEmpty then pieces else written :: pieces

/-- What some chunks give, one after the other, and the end behind them. Nothing comes after a chunk with which the stream fails. -/
@[specialize] def through {τ : Type} (transform : τ → ByteArray → Given × τ) (flush : τ → Given) : (chunks : List ByteArray) → τ → List Given
  | [], z => [flush z]
  | chunk :: chunks, z =>
    let (own, z) := transform z chunk
    own :: if own.failed.isSome then [] else through transform flush chunks z

end Compression.Decoders
