import Compression.Zstd.Huffman

/-!
# What Zstandard's reference decoder lets through (spec 062 FR13)

A browser takes some frames that RFC 8878 calls corrupted, since the reference decoder looks less closely in the loops that have to be fast. So what it gives
for them is in no text but its own (spec 006 FR13): the functions here do what those of its version 1.6.0 do, by the names that they have there
(`lib/common/bitstream.h`, `lib/decompress/huf_decompress.c`). They are asked only where the text's own reader refuses a stream
(`Rules.looseLiterals`).

The files, at the commit that the pinned Chromium has:
<https://github.com/facebook/zstd/blob/10da6ba6de05e29169261fa4b68eb99239f770dd/lib/common/bitstream.h>,
<https://github.com/facebook/zstd/blob/10da6ba6de05e29169261fa4b68eb99239f770dd/lib/decompress/huf_decompress.c>.
-/

namespace Compression.Zstd

/-! ## The bits of a stream (`BIT_DStream_t`) -/

/-- The 64 bits from a byte on (`MEM_readLE64`). -/
def word (bytes : ByteArray) (i : Nat) : UInt64 := .ofNat (bytesFrom bytes i 8)

/-- A stream that is read from its end through 64 bits at a time. -/
structure Loaded where
  bits : UInt64
  /-- How many of them are used, from the highest on. More than 64 when there were not as many. -/
  consumed : Nat
  /-- Where they were loaded from. -/
  at_ : Nat
  /-- The first byte that may be loaded. -/
  start : Nat

/-- The stream in the bytes from `start` to `stop` (`BIT_initDStream`). -/
def Loaded.init (bytes : ByteArray) (start stop : Nat) : Option Loaded :=
  if stop ≤ start then none
  else
    let last := bytes[stop - 1]!.toNat
    if last = 0 then none
    else if start + 8 ≤ stop then some { bits := word bytes (stop - 8), consumed := 8 - last.log2, at_ := stop - 8, start }
    else some { bits := .ofNat (bytesFrom bytes start (stop - start)), consumed := 8 - last.log2 + 8 * (8 - (stop - start)), at_ := start, start }

/-- The stream with more bits in the place of those that are used, and whether it goes on behind them (`BIT_reloadDStream`). Once more than 64 are used, nothing
is loaded any more. -/
def Loaded.reload (bytes : ByteArray) (s : Loaded) : Loaded × Bool :=
  if 64 < s.consumed ∨ s.at_ = s.start then (s, false)
  else
    let whole := s.consumed / 8
    let count := min whole (s.at_ - s.start)
    ({ s with bits := word bytes (s.at_ - count), at_ := s.at_ - count, consumed := s.consumed - 8 * count }, s.start + 8 ≤ s.at_ ∨ s.start + whole ≤ s.at_)

/-- Whether exactly all of its bits are used (`BIT_endOfDStream`). -/
def Loaded.isAtEnd (s : Loaded) : Bool := s.at_ = s.start ∧ s.consumed = 64

/-- The next `n` bits (`BIT_lookBitsFast`). Behind the end they begin again with the highest one. -/
def Loaded.look (s : Loaded) (n : Nat) : Nat := ((s.bits <<< (s.consumed % 64).toUInt64) >>> (64 - n).toUInt64).toNat

/-! ## One symbol at a time, or two -/

/-- With how many bits the reference decoder asks its table: 11, unless there are codes of 12. -/
def Huffman.log (code : Huffman) : Nat := max code.depth 11

/-- The symbol that `bits` begin with, `code.log` of them, and the length of its code. -/
def Huffman.first (code : Huffman) (bits : Nat) : UInt8 × Nat := code.cells[bits >>> (code.log - code.depth)]!

/-- The two symbols that they begin with, when both codes are there (`HUF_DEltX2`), and how many bits they have. -/
def Huffman.pair (code : Huffman) (bits : Nat) : UInt8 × Option UInt8 × Nat :=
  let (first, length) := code.first bits
  let (second, more) := code.first ((bits <<< length) % 1 <<< code.log)
  if length + more ≤ code.log then (first, some second, length + more) else (first, none, length)

/-- What a stream has given so far. -/
structure Giving where
  stream : Loaded
  /-- How many symbols are still to come. -/
  left : Nat
  out : ByteArray

/-- One symbol (`HUF_decodeSymbolX1`). -/
def Giving.single (code : Huffman) (g : Giving) : Giving :=
  let (symbol, length) := code.first (g.stream.look code.log)
  { stream := { g.stream with consumed := g.stream.consumed + length }, left := g.left - 1, out := g.out.push symbol }

/-- One symbol or two (`HUF_decodeSymbolX2`). -/
def Giving.double (code : Huffman) (g : Giving) : Giving :=
  let (first, second, length) := code.pair (g.stream.look code.log)
  let stream := { g.stream with consumed := g.stream.consumed + length }
  match second with
  | some second => { stream, left := g.left - 2, out := (g.out.push first).push second }
  | none => { stream, left := g.left - 1, out := g.out.push first }

/-- The last symbol, where a table of pairs may say two: then the bits of both are used, as far as there are any (`HUF_decodeLastSymbolX2`). -/
def Giving.last (code : Huffman) (g : Giving) : Giving :=
  let (symbol, second, length) := code.pair (g.stream.look code.log)
  let consumed := if second.isNone then g.stream.consumed + length
    else if g.stream.consumed < 64 then min 64 (g.stream.consumed + length) else g.stream.consumed
  { stream := { g.stream with consumed }, left := g.left - 1, out := g.out.push symbol }

/-- `step` as long as the stream goes on and more than `least` symbols are to come, with the bits loaded again before each. -/
def Giving.whileMore (bytes : ByteArray) (least : Nat) (step : Giving → Giving) : (fuel : Nat) → Giving → Giving
  | 0, g => g
  | fuel + 1, g =>
    let (stream, goesOn) := g.stream.reload bytes
    let g := { g with stream }
    if goesOn ∧ least < g.left then whileMore bytes least step fuel (step g) else g

/-- `step` until no more than `least` symbols are to come. -/
def Giving.until (least : Nat) (step : Giving → Giving) : (fuel : Nat) → Giving → Giving
  | 0, g => g
  | fuel + 1, g => if least < g.left then Giving.until least step fuel (step g) else g

/-- All symbols that are to come, one at a time (`HUF_decodeStreamX1`). -/
def Giving.singles (code : Huffman) (bytes : ByteArray) (g : Giving) : Giving :=
  let g := if 3 < g.left then g.whileMore bytes 3 (·.single code |>.single code |>.single code |>.single code) g.left
    else { g with stream := (g.stream.reload bytes).1 }
  g.until 0 (·.single code) g.left

/-- All symbols that are to come, two at a time (`HUF_decodeStreamX2`). -/
def Giving.doubles (code : Huffman) (bytes : ByteArray) (g : Giving) : Giving :=
  let four := fun g : Giving => g.double code |>.double code |>.double code |>.double code
  let g := if g.left < 8 then { g with stream := (g.stream.reload bytes).1 }
    else if code.log ≤ 11 then g.whileMore bytes 9 (fun g => (four g).double code) g.left
    else g.whileMore bytes 7 four g.left
  let g := if 2 ≤ g.left then (g.whileMore bytes 1 (·.double code) g.left).until 1 (·.double code) g.left else g
  if 0 < g.left then g.last code else g

/-- The same with the table that the code has. -/
def Giving.all (code : Huffman) (bytes : ByteArray) (g : Giving) : Giving := if code.isDouble then g.doubles code bytes else g.singles code bytes

/-- `count` literals of the stream in some bytes, after `out`, if exactly all of it is used (`HUF_decompress1X1_usingDTable`, `HUF_decompress1X2_usingDTable`). -/
def looseStream (code : Huffman) (bytes : ByteArray) (start stop count : Nat) (out : ByteArray) : Option ByteArray := do
  let g := { stream := ← Loaded.init bytes start stop, left := count, out : Giving }.all code bytes
  guard g.stream.isAtEnd
  return g.out

/-! ## Four streams at once

On processors with 64 bits, and of x86 on those with BMI2, there is a loop that decodes five times from each of the four streams before it loads new bits
(`HUF_decompress4X1_usingDTable_internal_fast`, `HUF_decompress4X2_usingDTable_internal_fast`). It holds a stream to its beginning only when it is left, and what
comes behind it doesn't look whether the bits are used up. So bits may be left over there, or taken from the stream before. -/

/-- How many zeros a number ends with (`ZSTD_countTrailingZeros64`), for numbers other than 0. -/
def trailingZeros (bits : UInt64) : Nat := ((List.range 64).find? fun i => (bits >>> i.toUInt64) &&& 1 = 1).getD 64

/-- One of the four streams in that loop. The lowest bit is set below the bits that are left, so that its place says how many are used. -/
structure Lane where
  bits : UInt64
  at_ : Nat
  /-- How many symbols are to come. -/
  left : Nat
  out : ByteArray

/-- The bits from a byte on of which `consumed` are used. -/
def Lane.load (bytes : ByteArray) (at_ consumed : Nat) : UInt64 := (word bytes at_ ||| 1) <<< consumed.toUInt64

/-- One table lookup. -/
def Lane.step (code : Huffman) (l : Lane) : Lane :=
  let bits := (l.bits >>> 53).toNat
  if code.isDouble then match code.pair bits with
    | (first, some second, length) => { l with bits := l.bits <<< length.toUInt64, left := l.left - 2, out := (l.out.push first).push second }
    | (first, none, length) => { l with bits := l.bits <<< length.toUInt64, left := l.left - 1, out := l.out.push first }
  else
    let (symbol, length) := code.first bits
    { l with bits := l.bits <<< length.toUInt64, left := l.left - 1, out := l.out.push symbol }

/-- Five of them, and new bits. -/
def Lane.five (code : Huffman) (bytes : ByteArray) (l : Lane) : Lane :=
  let l := l.step code |>.step code |>.step code |>.step code |>.step code
  let used := trailingZeros l.bits
  { l with at_ := l.at_ - used / 8, bits := Lane.load bytes (l.at_ - used / 8) (used % 8) }

/-- Five from each stream until the last one has no more than `least` symbols to come. -/
def fives (code : Huffman) (bytes : ByteArray) (least : Nat) : (fuel : Nat) → List Lane → List Lane
  | 0, lanes => lanes
  | fuel + 1, lanes =>
    let lanes := lanes.map (·.five code bytes)
    if least < (lanes.getLast?.map (·.left)).getD 0 then fives code bytes least fuel lanes else lanes

/-- The loop (`HUF_decompress4X1_usingDTable_internal_fast_c_loop`, `HUF_decompress4X2_usingDTable_internal_fast_c_loop`): as often as the first stream surely has
bits (7 bytes each time) and there is surely room for the symbols, and then again, until that is not even once, or one of the streams has come to an earlier
place than the one before it. -/
def fastLoop (code : Huffman) (bytes : ByteArray) : (fuel : Nat) → List Lane → List Lane
  | 0, lanes => lanes
  | fuel + 1, lanes =>
    let last := (lanes.getLast?.map (·.left)).getD 0
    let byInput := (lanes.head?.map (·.at_)).getD 0 / 7
    let times := if code.isDouble then lanes.foldl (fun n l => min n (l.left / 10)) byInput else min (last / 5) byInput
    let isInOrder := (lanes.zip lanes.tail).all fun (l, next) => l.at_ ≤ next.at_
    if times = 0 ∨ ¬ isInOrder then lanes else fastLoop code bytes fuel (fives code bytes (last - 5 * times) times lanes)

/-- `count` literals of the four streams that lie behind each other in some bytes, from `start` on with their lengths, if they are for that loop: `none` when
they are not, and `some none` for an error. -/
def fastStreams (code : Huffman) (bytes : ByteArray) (start : Nat) (lengths : List Nat) (count : Nat) : Option (Option ByteArray) :=
  let each := (count + 3) / 4
  if code.log ≠ 11 ∨ lengths.any (· < 8) ∨ count ≤ 3 * each then none
  else
    let begins := lengths.foldl (init := [start]) fun begins length => begins ++ [begins.getLast?.getD 0 + length]
    let counts := [each, each, each, count - 3 * each]
    let lanes := (begins.tail.zip counts).map fun (stop, left) =>
      let last := bytes[stop - 1]!.toNat
      { at_ := stop - 8, bits := Lane.load bytes (stop - 8) (if last = 0 then 0 else 8 - last.log2), left, out := .empty : Lane }
    let ended := ((fastLoop code bytes count lanes).zip begins).map fun (l, begin_) => do
      -- `HUF_initRemainingDStream`
      guard (begin_ ≤ l.at_ + 8)
      let stream := { bits := word bytes l.at_, consumed := trailingZeros l.bits, at_ := l.at_, start := 0 : Loaded }
      return ({ stream, left := l.left, out := l.out : Giving }.all code bytes).out
    some (ended.foldlM (init := ByteArray.empty) fun (out : ByteArray) (own : Option ByteArray) => own.map (out ++ ·))

/-- `count` literals of four streams, by the fast loop where it is and is for them, and otherwise one stream after the other
(`HUF_decompress4X_usingDTable`). -/
def looseStreams (isFast : Bool) (code : Huffman) (bytes : ByteArray) (start : Nat) (lengths : List Nat) (count : Nat) : Option ByteArray :=
  match if isFast then fastStreams code bytes start lengths count else none with
  | some answer => answer
  | none =>
    let each := (count + 3) / 4
    let step := fun (stop : Nat × ByteArray) (own : Nat × Nat) => do
      return (stop.1 + own.1, ← looseStream code bytes stop.1 (stop.1 + own.1) own.2 stop.2)
    ((lengths.zip [each, each, each, count - 3 * each]).foldlM step (start, .empty)).map (·.2)

/-! ## Which table a tree gets -/

/-- How long the reference decoder expects a table of single symbols and one of pairs to take, by how well some literals are compressed: for the table, and
for each 256 literals (`algoTime`). -/
def tableTimes : Array ((Nat × Nat) × (Nat × Nat)) :=
  #[((0, 0), (1, 1)), ((0, 0), (1, 1)), ((150, 216), (381, 119)), ((170, 205), (514, 112)), ((177, 199), (539, 110)), ((197, 194), (644, 107)),
    ((221, 192), (735, 107)), ((256, 189), (881, 106)), ((359, 188), (1167, 109)), ((582, 187), (1570, 114)), ((688, 187), (1712, 122)),
    ((825, 186), (1965, 136)), ((976, 185), (2131, 150)), ((1180, 186), (2070, 175)), ((1377, 185), (1731, 202)), ((1412, 185), (1695, 202))]

/-- Whether the tree of four streams gets a table of pairs, by how many literals there are and in how many bytes, those of the tree among them
(`HUF_selectDecoder`). -/
def takesPairs (count size : Nat) : Bool :=
  let (single, double) := tableTimes[if count ≤ size then 15 else size * 16 / count]!
  let time := double.1 + double.2 * (count / 256)
  time + time / 32 < single.1 + single.2 * (count / 256)

end Compression.Zstd
