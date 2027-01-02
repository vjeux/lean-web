import Compression.Encoders.Zlib.Deflate

/-!
# How zlib-rs looks for what it copies (`deflate_medium`)

Firefox has zlib-rs, a zlib in Rust, whose levels 3 to 6 are after Intel's: a match is found for a string and at once another one for the string behind it, and the second one is moved to the left as far as it goes, so that a first one that
is hardly left becomes a literal. Blocks, the window, the loop over a chain (`longest_match`) and the calls do what those of zlib do.

What is otherwise than there, and nobody can tell from the bytes:

* A match has its distance, not its place.
* `prev_length` and `match_start` say nothing here: the first is always 0 with this function, and so a match has to be longer than 2 bytes, and the second one is only looked at when no match was found.
* The next match is forgotten at the end of a step, and not at the beginning of the next one, when so little is left that the window will be filled.
* What a level below 5 leaves out (`early_exit`) isn't here, since Firefox asks for 6.

The file in zlib-rs, at the commit of Firefox that `external.toml` has:
<https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/third_party/rust/zlib-rs/src/deflate/algorithm/medium.rs>.
-/

namespace Compression.Encoders.Zlib

/-- `Match`: a string with the bytes that are the same `distance` before. One of 1 is a literal. -/
structure Match where
  /-- `strstart` -/
  start : Nat := 0
  /-- `match_length` -/
  length : Nat := 0
  distance : Nat := 0
  /-- `orgstart`: where the first string is that isn't in the chains yet, when the match was moved. -/
  org : Nat := 0
deriving Repr, DecidableEq, Inhabited

/-- `quick_insert_string` for the string at `i`, and its longest match, or a literal when that has less than 4 bytes (`WANT_MIN_MATCH`). -/
def State.find (c : Config) (s : State) (i : Nat) : State × Match :=
  let hash := hashAt c.hash s.window i
  let first := s.chains.head[hash]!
  let s := { s with chains := s.chains.insertNew hash i }
  let (best, distance) :=
    if first ≠ 0 && first < i && i - first ≤ maxDistance then longestMatch s.window s.chains.prev i (i - maxDistance) (min c.nice s.ahead) c.chain first 2 0 else (1, 0)
  let length := min best s.ahead
  (s, { start := i, org := i, length := if length < 4 then 1 else length, distance })

/-- `insert_string`: some strings one after the other. -/
def Chains.insertAllNew (hash : Hash) (window : ByteArray) : (count i : Nat) → Chains → Chains
  | 0, _, c => c
  | count + 1, i, c => insertAllNew hash window count (i + 1) (c.insertNew (hashAt hash window i) i)

/-- `insert_match`: the strings that a match goes over, but for those that are there already. "Insert new strings in the hash table only if the match length is not too large. This saves time but degrades compression": then only the last one. -/
def State.insertMatch (c : Config) (s : State) (m : Match) : State :=
  let behind := m.start + m.length
  if s.ahead ≤ m.length + 4 || m.length < 4 then s
  else if m.length ≤ 16 * c.lazy then
    let first := max (m.start + 1) m.org
    { s with chains := s.chains.insertAllNew c.hash s.window (behind - first) first }
  else { s with chains := s.chains.insertNew (hashAt c.hash s.window (behind - 1)) (behind - 1) }

/-- "step one: try to move the "next" match to the left as much as possible". What is left of the first one is `length`. -/
def moveLeft (window : ByteArray) (limit : Nat) : (fuel length : Nat) → Match → Nat × Match
  | 0, length, m => (length, m)
  | fuel + 1, length, m =>
    if 1 < m.start - m.distance && window[m.start - m.distance - 1]! == window[m.start - 1]! && 1 ≤ length && limit < m.start && m.length < 256 then
      moveLeft window limit fuel (length - 1) { m with start := m.start - 1, length := m.length + 1 }
    else (length, m)

/-- `fizzle_matches`: the second match takes the first one's bytes, when no more than one is left of it then. -/
def fizzle (window : ByteArray) (current next : Match) : Match × Match :=
  let place := next.start - next.distance
  if current.length ≤ 1 || 1 + place < current.length || window[place + 1 - current.length]! != window[next.start + 1 - current.length]! then (current, next)
  else
    let (length, moved) := moveLeft window (next.start - maxDistance) current.length current.length next
    if length = current.length || 1 < length then (current, next) else ({ current with length }, { moved with org := moved.org + 1 })

/-- `emit_match`, with the block that is full then. One that has nothing left writes nothing. -/
def State.emit (s : State) (m : Match) : State :=
  let s' := { s with start := s.start + m.length, ahead := s.ahead - m.length }
  if m.length = 0 then s
  else if m.length < 4 then State.flushFull { s' with symbols := s.symbols.push (.literal s.window[s.start]!) }
  else State.flushFull { s' with symbols := s.symbols.push (.copy m.length m.distance) }

/-- The match that a step begins with: "If we already have a future match from a previous round, just use that". -/
def State.current (c : Config) (s : State) (next : Match) : State × Match :=
  if 0 < next.length then (s, next) else if 4 ≤ s.ahead then s.find c s.start else (s, { start := s.start, org := s.start, length := 1 })

/-- "now, look ahead one": the match for the string behind that one, and what it leaves of it. -/
def State.lookAhead (c : Config) (s : State) (current : Match) : State × Match × Match :=
  let behind := current.start + current.length
  if minLookahead < s.ahead && behind < 2 * windowSize - minLookahead then
    let (s, next) := s.find c behind
    (s, if next.length < 4 then (current, next) else fizzle s.window current next)
  else (s, current, {})

/-- One step of `deflate_medium`, with the next match of the step before. It gives that of this step. -/
def State.mediumStep (c : Config) (s : State) (next : Match) : State × Match :=
  let (s, current) := s.current c next
  let (s, current, next) := (s.insertMatch c current).lookAhead c current
  let s := s.emit current
  (s, if s.ahead < minLookahead then {} else next)

/-- The loop of `deflate_medium`. It ends as that of `deflate_slow` does. -/
def medium (c : Config) (input : ByteArray) (isLast : Bool) : (fuel pos : Nat) → State → (next : Match) → Nat × State
  | 0, pos, s, _ => (pos, s)
  | fuel + 1, pos, s, next =>
    let (pos, s) := if s.ahead < minLookahead then fill c input (input.size - pos + 1) pos s else (pos, s)
    if s.ahead < minLookahead && !isLast || s.ahead = 0 then (pos, s)
    else
      let (s, next) := s.mediumStep c next
      if s.room = 0 then (pos, s) else medium c input isLast fuel pos s next

end Compression.Encoders.Zlib
