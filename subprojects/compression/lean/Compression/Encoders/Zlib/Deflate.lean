import Compression.Encoders.Zlib.Trees

/-!
# How zlib looks for what it copies (`deflate.c`, `deflate_slow`)

"Same as above, but achieves better compression. We use a lazy evaluation for matches: a match is finally adopted only if there is no better match at the next window position." This is what zlib does with the levels
4 to 9, and browsers ask for 5 or 6. Chromium's copy of zlib and Ubuntu's zlib 1.3 have the same steps but for the hash of a string, and for what stands in the table of the levels (`Config`).

The window is the one that they have, 64 KiB of which the lower half is thrown away when the upper one is full, since what is written depends on it: no copy begins at its first byte, and a string at the very end of the input has a
hash in Chromium that takes in the byte behind it.

What is otherwise than there, and nobody can tell from the bytes:

* A match is kept with its distance, not with its place (`match_start`, `prev_match`), so nothing changes in it when the window slides.
* `insert` is 0 all the time: it is for strings before a flush, and no browser asks for one.
* `high_water` only has bytes set to 0 that nobody has written yet, and here the window begins with zeros, as Chromium's does.

The file in zlib 1.3:
<https://github.com/madler/zlib/blob/v1.3/deflate.c>.

The hash of Chromium's copy is in this file of Chromium 159.0.8154.112, and that of zlib-rs in this one of Firefox:
<https://github.com/chromium/chromium/blob/159.0.8154.112/third_party/zlib/contrib/optimizations/insert_string.h>,
<https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/third_party/rust/zlib-rs/src/deflate/hash_calc.rs>.
-/

namespace Compression.Encoders.Zlib

open Compression.Deflate (Symbol)

/-- `w_size`: how large each half of the window is. -/
def windowSize : Nat := 32768
/-- `MIN_LOOKAHEAD`, `MAX_MATCH+MIN_MATCH+1`: "Minimum amount of lookahead, except at the end of the input file." -/
def minLookahead : Nat := 262
/-- `MAX_DIST`: how far back a copy goes, `w_size-MIN_LOOKAHEAD`. -/
def maxDistance : Nat := 32506
/-- `TOO_FAR`: "Matches of length 3 are discarded if their distance exceeds TOO_FAR". -/
def tooFar : Nat := 4096
/-- `sym_end`: a block ends with so many symbols, `lit_bufsize - 1`, for a memory level of 8. -/
def mostSymbols : Nat := 16383

/-- What makes a hash of a string: its first three bytes, or a number from its first four, with 15 bits in Chromium's zlib and with 16 in Firefox's zlib-rs. -/
inductive Hash where
  | three
  | chromium
  | rust
deriving Repr, DecidableEq

/-- What a level says (`configuration_table`), and which hash the strings have. -/
structure Config where
  /-- "reduce lazy search above this match length" -/
  good : Nat
  /-- "do not perform lazy search above this match length" -/
  lazy : Nat
  /-- "quit search above this match length" -/
  nice : Nat
  /-- How many strings with the same hash are looked at. -/
  chain : Nat
  hash : Hash
  /-- Whether the function of the level is zlib-rs' `deflate_medium` (`Compression.Encoders.Zlib.Medium`), and not `deflate_slow`. -/
  isMedium : Bool := false
deriving Repr, DecidableEq

/-! ## Strings with the same hash -/

/-- `UPDATE_HASH`, with `hash_shift` and `hash_mask` for 15 bits. -/
@[inline] def updateHash (h : UInt32) (c : UInt8) : UInt32 := ((h <<< 5) ^^^ c.toUInt32) &&& 0x7FFF

/-- Four bytes as a number, the first one lowest. -/
@[inline] def fourAt (window : ByteArray) (i : Nat) : UInt32 :=
  window[i]!.toUInt32 ||| (window[i + 1]!.toUInt32 <<< 8) ||| (window[i + 2]!.toUInt32 <<< 16) ||| (window[i + 3]!.toUInt32 <<< 24)

/-- The hash of the string at a place: Chromium's `insert_string` and zlib-rs' `StandardHashCalc::hash_calc` read four bytes as a number, and `INSERT_STRING` updates a hash with each byte, of which only the last three stay in it. -/
@[inline] def hashAt (hash : Hash) (window : ByteArray) (i : Nat) : Nat :=
  match hash with
  | .three => (updateHash (updateHash (updateHash 0 window[i]!) window[i + 1]!) window[i + 2]!).toNat
  | .chromium => (((fourAt window i * 66521 + 66521) >>> 16) &&& 0x7FFF).toNat
  | .rust => ((fourAt window i * 2654435761) >>> 16).toNat

/-- The strings with the same hash (`head`, `prev`). -/
structure Chains where
  /-- The last string with each hash, 0 for none. zlib-rs has 65,536 (`HASH_SIZE`), and the others half of them. -/
  head : Array Nat := .replicate 65536 0
  /-- The one before it, for each string of the last 32 KiB. -/
  prev : Array Nat := .replicate 32768 0

/-- `insert_string`: a string with its hash. -/
@[inline] def Chains.insert (c : Chains) (hash i : Nat) : Chains :=
  let { head, prev } := c
  let first := head[hash]!
  { head := head.set! hash i, prev := prev.set! (i % windowSize) first }

/-- The same for `count` strings one after the other, those that a copy goes over. -/
def Chains.insertAll (hash : Hash) (window : ByteArray) : (count i : Nat) → Chains → Chains
  | 0, _, c => c
  | count + 1, i, c => insertAll hash window count (i + 1) (c.insert (hashAt hash window i) i)

/-! ## Where a stream is -/

/-- What there is between two calls (`deflate_state`). -/
structure State where
  window : ByteArray := ⟨.replicate 65552 0⟩
  chains : Chains := {}
  /-- `strstart`: the string that is looked at. -/
  start : Nat := 0
  /-- `lookahead`: how many bytes there are from it on. -/
  ahead : Nat := 0
  /-- `block_start`: "Window position at the beginning of the current output block. Gets negative when the window is moved backwards." -/
  blockStart : Int := 0
  /-- `match_length`, for the string before `start`: 2 when it has no match. -/
  length : Nat := 2
  distance : Nat := 0
  /-- `match_available`: whether the byte before `start` still waits for the next step to decide. -/
  isOpen : Bool := false
  symbols : Array Symbol := #[]
  /-- What is written and hasn't come out (`pending_buf`), with the bits that are no whole byte yet. -/
  out : Bits := {}
  /-- What has come out in the call that goes on (`next_out`), and for how many bytes more there is room (`avail_out`). -/
  given : ByteArray := .empty
  room : Nat := 0

/-! ## Matches -/

/-- `compare256` and its like: how many bytes from two places on are the same, `length` and up to `left` more. -/
def sameBytes (window : ByteArray) (a b : Nat) : (left length : Nat) → Nat
  | 0, length => length
  | left + 1, length => if window[a + length]! == window[b + length]! then sameBytes window a b left (length + 1) else length

/-- `longest_match`: the longest match for the string at `start` among those with the same hash, the last one first. Only one that is longer than `best` counts, which begins as the length of the match before. It gives a length and a
distance. The source asserts that each string is before `start` ("no future"). -/
def longestMatch (window : ByteArray) (prev : Array Nat) (start limit nice : Nat) : (chain place best distance : Nat) → Nat × Nat
  | 0, _, best, distance => (best, distance)
  | chain + 1, place, best, distance =>
    if start ≤ place then (best, distance)
    else
      let length :=
        if window[place + best]! == window[start + best]! && window[place + best - 1]! == window[start + best - 1]! then
          sameBytes window place start 258 0
        else 0
      if best < length && nice ≤ length then (length, start - place)
      else
        let (best, distance) := if best < length then (length, start - place) else (best, distance)
        let next := prev[place % windowSize]!
        if limit < next then longestMatch window prev start limit nice chain next best distance else (best, distance)

/-! ## The window -/

/-- What becomes of the window when it is almost full: "move the upper half to the lower one to make room in the upper half", with `slide_hash`. -/
def State.slide (s : State) : State :=
  let more := 2 * windowSize - s.ahead - s.start
  { s with
    window := s.window.copySlice windowSize s.window 0 (windowSize - more)
    chains := { head := s.chains.head.map (· - windowSize), prev := s.chains.prev.map (· - windowSize) }
    start := s.start - windowSize
    blockStart := s.blockStart - windowSize }

/-- A string with its hash, unless it is the last one with that hash (`quick_insert_value`). -/
@[inline] def Chains.insertNew (c : Chains) (hash i : Nat) : Chains := if c.head[hash]! = i then c else c.insert hash i

/-- What zlib-rs does when it has read: it inserts the string that begins one byte before `strstart`, which may not have been there because its end was missing. -/
@[inline] def State.touch (c : Config) (s : State) : State :=
  if c.isMedium && 3 ≤ s.ahead && 1 ≤ s.start then { s with chains := s.chains.insertNew (hashAt c.hash s.window (s.start - 1)) (s.start - 1) } else s

/-- `fill_window`: "Fill the window when the lookahead becomes insufficient." What is left of `input` begins at `pos` (`next_in`). -/
def fill (c : Config) (input : ByteArray) : (fuel pos : Nat) → State → Nat × State
  | 0, pos, s => (pos, s)
  | fuel + 1, pos, s =>
    let s := if windowSize + maxDistance ≤ s.start then s.slide else s
    if input.size ≤ pos then (pos, s)
    else
      -- `read_buf`
      let count := min (input.size - pos) (2 * windowSize - s.ahead - s.start)
      let s := State.touch c { s with window := input.copySlice pos s.window (s.start + s.ahead) count, ahead := s.ahead + count }
      if s.ahead < minLookahead then fill c input fuel (pos + count) s else (pos + count, s)

/-! ## The steps -/

/-- `flush_pending`: "Flush as much pending output as possible." -/
def State.give (s : State) : State :=
  let count := min s.room s.out.bytes.size
  { s with
    given := s.given ++ s.out.bytes.extract 0 count
    room := s.room - count
    out := { s.out with bytes := s.out.bytes.extract count s.out.bytes.size } }

/-- `FLUSH_BLOCK_ONLY`: a block with all symbols that there are, which end before `start`. -/
def State.flush (s : State) (last : Bool) : State :=
  let size := (s.start - s.blockStart).toNat
  let stored := if 0 ≤ s.blockStart then some (s.window.extract s.blockStart.toNat s.start) else none
  State.give { s with out := flushBlock s.symbols stored size last s.out, symbols := #[], blockStart := s.start }

/-- The same when there are as many symbols as a block can have. -/
@[inline] def State.flushFull (s : State) : State := if s.symbols.size = mostSymbols then s.flush false else s

/-- The match of the string before `start` is copied, and the strings that it goes over have been in the window: "strstart - 1 and strstart are already inserted. If there is not enough lookahead, the last two
strings are not inserted in the hash table." -/
def State.copy (s : State) (c : Config) (length : Nat) : State :=
  let { window, chains, start, ahead, blockStart, distance, symbols, out, given, room, .. } := s
  { window, blockStart, out, given, room
    chains := chains.insertAll c.hash window (min (length - 2) (ahead - 3)) (start + 1)
    start := start + (length - 1)
    ahead := ahead - (length - 1)
    symbols := symbols.push (.copy length distance) }

/-- "Find the longest match, discarding those <= prev_length": the length and the distance of the match for the string at `start`, among those from `first` on, or a length of 2. -/
@[inline] def State.search (c : Config) (s : State) (first : Nat) : Nat × Nat :=
  let { start, ahead, length := before, .. } := s
  if first ≠ 0 && before < c.lazy && start - first ≤ maxDistance then
    let chain := if c.good ≤ before then c.chain / 4 else c.chain
    let (best, distance) := longestMatch s.window s.chains.prev start (start - maxDistance) (min c.nice ahead) chain first before s.distance
    let length := min best ahead
    if length = 3 && tooFar < distance then (2, distance) else (length, distance)
  else (2, 0)

/-- One step of `deflate_slow`, from "Insert the string" on. -/
def State.step (c : Config) (s : State) : State :=
  let start := s.start
  let ahead := s.ahead
  -- "Insert the string window[strstart .. strstart + 2] in the dictionary, and set hash_head to the head of the hash chain"
  let hash := if ahead < 3 then 0 else hashAt c.hash s.window start
  let first := if ahead < 3 then 0 else s.chains.head[hash]!
  let s := if ahead < 3 then s else { s with chains := s.chains.insert hash start }
  let before := s.length
  let (length, distance) := s.search c first
  if 3 ≤ before && length ≤ before then
    -- "If there was a match at the previous step and the current match is not better, output the previous match".
    State.flushFull (s.copy c before)
  else if s.isOpen then
    -- "If there was no match at the previous position, output a single literal. If there was a match but the current match is longer, truncate the previous match to a single literal."
    let s := State.flushFull { s with symbols := s.symbols.push (.literal s.window[start - 1]!) }
    { s with start := start + 1, ahead := ahead - 1, length, distance }
  else
    -- "There is no previous match to compare with, wait for the next step to decide."
    { s with start := start + 1, ahead := ahead - 1, length, distance, isOpen := true }

/-- The loop of `deflate_slow`. "Make sure that we always have enough lookahead, except at the end of the input file": without `isLast` it ends when there is less. It ends as well when there is no more room for the output, and
goes on from there in the next call. Gives how much of the input has been read. -/
def slow (c : Config) (input : ByteArray) (isLast : Bool) : (fuel pos : Nat) → State → Nat × State
  | 0, pos, s => (pos, s)
  | fuel + 1, pos, s =>
    let (pos, s) := if s.ahead < minLookahead then fill c input (input.size - pos + 1) pos s else (pos, s)
    if s.ahead < minLookahead && !isLast || s.ahead = 0 then (pos, s)
    else
      let s := s.step c
      if s.room = 0 then (pos, s) else slow c input isLast fuel pos s

/-- What `deflate_slow` does behind its loop with `Z_FINISH`: the byte that still waits, and the last block. -/
def State.finish (s : State) : State :=
  let s := if s.isOpen then { s with symbols := s.symbols.push (.literal s.window[s.start - 1]!), isOpen := false } else s
  s.flush true

end Compression.Encoders.Zlib
