import Compression.Adler32
import Compression.Crc32
import Compression.Encoders.Zlib.Medium

/-!
# A call of zlib (`deflate`)

Whoever compresses calls `deflate` with a piece of the input and with room for some output, as often as it takes: with `Z_NO_FLUSH`, and with `Z_FINISH` when there is no more input. It writes a header in front of the blocks and a
checksum behind them. Chromium's copy of zlib, Ubuntu's zlib 1.3 and Firefox's zlib-rs do the same here but for one thing (`Stream.endsAtOnce`).

The errors that `deflate` has for whoever calls it wrongly are not here, since no browser does.

The file in zlib 1.3:
<https://github.com/madler/zlib/blob/v1.3/deflate.c>.
-/

namespace Compression.Encoders

/-- The formats of `CompressionStream` that all three browsers have. -/
inductive StreamFormat where
  /-- `gzip` -/
  | gzip
  /-- `deflate`, which is zlib's -/
  | deflate
  /-- `deflate-raw` -/
  | deflateRaw
deriving Repr, DecidableEq

/-- The format with a name, as Chromium has it (`LookupCompressionFormat`); any other name is a `TypeError`. -/
def StreamFormat.named : String → Option StreamFormat
  | "gzip" => some gzip
  | "deflate" => some deflate
  | "deflate-raw" => some deflateRaw
  | _ => none

namespace Zlib

/-- What `deflate` writes in front of the blocks: the header of zlib with the bits for the level, or that of gzip without anything that is optional. -/
def headerOf (level : Nat) : StreamFormat → ByteArray
  | .deflateRaw => .empty
  | .deflate =>
    -- `(Z_DEFLATED + ((s->w_bits - 8) << 4)) << 8`
    let first := (8 + 7 * 16) * 256
    let flags := if level < 2 then 0 else if level < 6 then 1 else if level = 6 then 2 else 3
    let header := first + flags * 64
    let header := header + (31 - header % 31)
    ⟨#[(header / 256).toUInt8, header.toUInt8]⟩
  | .gzip => ⟨#[31, 139, 8, 0, 0, 0, 0, 0, if level = 9 then 2 else if level < 2 then 4 else 0, 3]⟩

/-- What it writes behind them, of a checksum and of how many bytes there were. -/
def trailerOf (check : UInt32) (total : Nat) : StreamFormat → ByteArray
  | .deflateRaw => .empty
  -- `putShortMSB`
  | .deflate => ⟨#[(check >>> 24).toUInt8, (check >>> 16).toUInt8, (check >>> 8).toUInt8, check.toUInt8]⟩
  | .gzip =>
    let total := total.toUInt32
    ⟨#[check.toUInt8, (check >>> 8).toUInt8, (check >>> 16).toUInt8, (check >>> 24).toUInt8,
      total.toUInt8, (total >>> 8).toUInt8, (total >>> 16).toUInt8, (total >>> 24).toUInt8]⟩

/-- `status`: a header is due (`INIT_STATE`, or `GZIP_STATE`), blocks are written (`BUSY_STATE`), or the last block has been (`FINISH_STATE`). -/
inductive Status where
  | init
  | busy
  | finish
deriving Repr, DecidableEq

/-- What a call says: `Z_OK`, `Z_STREAM_END` when all of the stream has come out, or `Z_BUF_ERROR` when there was nothing to do. -/
inductive Returned where
  | ok
  | streamEnd
  | bufError
deriving Repr, DecidableEq

/-- A stream that is written (`z_stream`, and what `deflate_state` has besides `State`). -/
structure Stream where
  format : StreamFormat
  level : Nat
  config : Config
  /-- Whether `Z_STREAM_END` is said at once when the last block of a stream without a wrapper just fills the room (`FLUSH_BLOCK`), as Chromium's copy of zlib does, or only by the next call. -/
  endsAtOnce : Bool
  state : State := {}
  /-- `adler`: the checksum of what has been read so far. -/
  check : UInt32 := if format = .gzip then 0 else 1
  /-- `total_in` -/
  total : Nat := 0
  status : Status := .init
  /-- Whether nothing comes behind the blocks any more: a stream without a wrapper has nothing there, and another one gets its checksum once (`wrap` is 0, or negative). -/
  isClosed : Bool := format = .deflateRaw
  /-- `last_flush` -/
  lastFlush : Int := -2

/-- `RANK`, for which a block without its bits would come before a flush. -/
def rank (flush : Int) : Int := flush * 2 - if 4 < flush then 9 else 0

/-- What a call gives: the stream, with what came out of it (`stream.state.given`) and the room that is left; how much of the input has been read, and what it says. -/
structure Called where
  stream : Stream
  pos : Nat
  says : Returned

/-- Some bytes are read: `read_buf` counts them for the checksum. -/
def Stream.read (s : Stream) (bytes : ByteArray) : Stream :=
  let check := match s.format with
    | .gzip => Crc32.update s.check bytes
    | .deflate => Adler32.update s.check bytes
    | .deflateRaw => s.check
  { s with check, total := s.total + bytes.size }

/-- Some bytes go behind what is written, and what there is room for comes out. -/
def Stream.put (s : Stream) (bytes : ByteArray) : Stream :=
  { s with state := State.give { s.state with out := { s.state.out with bytes := s.state.out.bytes ++ bytes } } }

/-- The function of the level, for the input from `pos` on (zlib-rs has `algorithm::run`). -/
def search (c : Config) (input : ByteArray) (isLast : Bool) (pos : Nat) (s : State) : Nat × State :=
  let size := s.ahead + (input.size - pos)
  if c.isMedium then medium c input isLast (259 * size + 259) pos s {} else slow c input isLast (size + 1) pos s

/-- "Start a new block or continue the current one": `search` for the input from `pos` on, and the last block when the input ends and there is room to begin it. -/
def Stream.blocks (s : Stream) (input : ByteArray) (pos : Nat) (isLast : Bool) : Nat × Stream :=
  let (pos', state) := search s.config input isLast pos s.state
  let s := { s.read (input.extract pos pos') with state }
  if isLast && state.room ≠ 0 then (pos', { s with status := .finish, state := state.finish }) else (pos', s)

/-- What `deflate` does behind the blocks: "Write the trailer", once. -/
def Stream.close (s : Stream) (pos : Nat) (isLast : Bool) : Called :=
  if !isLast then ⟨s, pos, .ok⟩
  else if s.isClosed then ⟨s, pos, .streamEnd⟩
  else
    let s := { s.put (trailerOf s.check s.total s.format) with isClosed := true }
    ⟨s, pos, if s.state.out.bytes.size ≠ 0 then .ok else .streamEnd⟩

/-- A call begins with so much room, and what waits comes out first: "Flush as much pending output as possible". -/
def Stream.call (s : Stream) (isLast : Bool) (room : Nat) : Stream :=
  { s with lastFlush := if isLast then 4 else 0, state := State.give { s.state with given := .empty, room } }

/-- "Write the header", when that hasn't been done. -/
def Stream.header (s : Stream) : Stream := if s.status = .init then { s.put (headerOf s.level s.format) with status := .busy } else s

/-- `deflate` with the input from `pos` on, with `Z_FINISH` or `Z_NO_FLUSH`, and with room for so many bytes. -/
def Stream.deflate (s : Stream) (input : ByteArray) (pos : Nat) (isLast : Bool) (room : Nat) : Called :=
  let old := s.lastFlush
  let isPending := s.state.out.bytes.size ≠ 0
  let s := s.call isLast room
  -- "Since avail_out is 0, deflate will be called again with more output space, but possibly with both pending and avail_in equal to zero. There won't be anything to do, but this is not an error situation so make sure we return OK
  -- instead of BUF_ERROR at next call of deflate".
  let full (s : Stream) : Stream := if s.state.room = 0 then { s with lastFlush := -1 } else s
  if isPending && s.state.room = 0 then ⟨full s, pos, .ok⟩
  -- "Make sure there is something to do and avoid duplicate consecutive flushes."
  else if !isPending && input.size ≤ pos && !isLast && rank 0 ≤ rank old then ⟨s, pos, .bufError⟩
  else
    let s := s.header
    if s.state.out.bytes.size ≠ 0 then ⟨{ s with lastFlush := -1 }, pos, .ok⟩
    else if pos < input.size || s.state.ahead ≠ 0 || isLast && s.status ≠ .finish then
      let (pos, s) := s.blocks input pos isLast
      -- `need_more` or `finish_started`
      let isStarted := s.status = .finish && s.state.room = 0 && !(s.endsAtOnce && s.state.out.bytes.size = 0 && s.format = .deflateRaw)
      if s.status ≠ .finish || isStarted then ⟨full s, pos, .ok⟩ else s.close pos isLast
    else s.close pos isLast

/-! ## How far a stream is -/

/-- How much a stream still has to do, in two numbers: what has not been read or is in the window, with what comes before and behind the blocks; and how many bytes wait to come out. A call that does something makes the first one
smaller, or the second one and not the first one larger. -/
def Stream.left (s : Stream) (input : ByteArray) (pos : Nat) : Nat × Nat :=
  (input.size - pos + s.state.ahead + (match s.status with | .init => 2 | .busy => 1 | .finish => 0) + (if s.isClosed then 0 else 1), s.state.out.bytes.size)

/-- Whether there is less to do than there was. -/
abbrev IsLess (now before : Nat × Nat) : Prop := Prod.Lex (· < ·) (· < ·) now before

end Zlib

end Compression.Encoders
