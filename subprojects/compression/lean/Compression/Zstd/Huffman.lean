import Compression.Zstd.Wrapped

/-!
# Huffman codes of literals (RFC 8878 §4.2)

"The bitstream contains Huffman-coded symbols in little-endian order, with the codes defined by the method below" (§4.2) "Prefix
coding represents symbols from an a priori known alphabet by bit sequences (codewords), one codeword for each symbol, in a manner
such that different symbols may be represented by bit sequences of different lengths, but a parser can always parse an encoded
string unambiguously, symbol by symbol" (§4.2.1). A code is described by weights: "All literal values from zero (included) to the
last present one (excluded) are represented by Weight with values from 0 to Max_Number_of_Bits" (§4.2.1).
-/

namespace Compression.Zstd

/-! ## The weights (§4.2.1.1, §4.2.1.2) -/

/-- "The Huffman header compression uses two states, which share the same FSE distribution table. The first state (State1) encodes
the even-numbered index symbols, and the second (State2) encodes the odd-numbered index symbols. State1 is initialized first, and
then State2, and they take turns decoding a single symbol and updating their state." "The number of symbols to be decoded is
determined by tracking the bitStream overflow condition: if updating state after decoding a symbol would require more bits than
remain in the stream, it is assumed that extra bits are zero. Then, symbols for each of the final states are decoded and the
process is complete" (§4.2.1.2): the state that can not be updated has given its symbol, and the other one gives one more.
`current` is the state whose turn it is. There may be `fuel` more weights. -/
def readTurns (t : Table) (stream : ByteArray) : (fuel pos current other : Nat) → (weights : Array Nat) → Option (Array Nat)
  | 0, _, _, _, _ => none
  | fuel + 1, pos, current, other, weights =>
    let cell := t.cells[current]!
    let weights := weights.push cell.symbol
    match takeBefore stream pos cell.bits with
    | some (bits, pos) => readTurns t stream fuel pos other (cell.base + bits) weights
    | none => if fuel = 0 then none else some (weights.push t.cells[other]!.symbol)

/-- "In this case, the series of Huffman weights is compressed using FSE compression. It is a single bitstream with two
interleaved states, sharing a single distribution table. To decode an FSE bitstream, it is necessary to know its compressed size.
Compressed size is provided by headerByte. It's also necessary to know its maximum possible decompressed size, which is 255, since
literal values span from 0 to 255, and the last symbol's Weight is not represented. An FSE bitstream starts by a header,
describing probabilities distribution. It will create a decoding table" (§4.2.1.2) -/
def compressedWeights (rules : Rules) (bytes : ByteArray) : Except Error (Array Nat) :=
  match describedTable rules Gen.Zstd.mostWeightLog 256 bytes 0 with
  | .error e => .error e
  | .ok (distribution, stop) =>
    let most := if distribution.log = 5 then rules.weights.1 else rules.weights.2
    if most < distribution.points.size then .error .distribution
    else
      let table := Table.of distribution
      let stream := bytes.extract stop bytes.size
      let weights := do
        let (state1, pos) ← takeBefore stream (← lastBit? stream) table.log
        let (state2, pos) ← takeBefore stream pos table.log
        readTurns table stream Gen.Zstd.mostWeights pos state1 state2 #[]
      match weights with
      | some weights => .ok weights
      | none => .error .weights

/-- "headerByte >= 128: This is a direct representation, where each Weight is written directly as a 4-bit field (0-15). They are
encoded forward, 2 weights to a byte with the first weight taking the top 4 bits and the second taking the bottom 4; for example,
the following operations could be used to read the weights:" "The full representation occupies ceiling(Number_of_Symbols/2) bytes,
meaning it uses only full bytes even if Number_of_Symbols is odd" (§4.2.1.1) -/
def directWeights (bytes : ByteArray) (count : Nat) : Array Nat :=
  (Array.range count).map fun i =>
    (if i % 2 = 0 then Gen.Zstd.firstWeight else Gen.Zstd.secondWeight).of bytes[i / 2]!.toNat

/-! ## The code (§4.2.1.3) -/

/-- A prefix code, by all the numbers of Max_Number_of_Bits bits. -/
structure Huffman where
  /-- Max_Number_of_Bits. -/
  depth : Nat
  /-- The symbol whose code the number begins with, and how many bits the code has. -/
  cells : Array (UInt8 × Nat)
  /-- Whether the reference decoder has a table of two symbols at a time for it (`Loose`). -/
  isDouble : Bool := false
deriving Repr, DecidableEq

/-- The code of a series of weights, whose longest codes have `most` bits at most. "The prefix code must not exceed a maximum code
length. More bits improve accuracy but yield a larger header size and require more memory or more complex decoding operations.
This specification limits the maximum code length to 11 bits" (§4.2.1)

"The last symbol's Weight is deduced from previously decoded ones, by completing to the nearest power of 2. This power of 2 gives
Max_Number_of_Bits the depth of the current tree" (§4.2.1) In the example of the text the codes have 1, 2, 3, 0, 4 and 4 bits for
the values 0 to 5: "The decoder will do the inverse operation: having collected weights of literals from 0 to 4, it knows the last
literal, 5, is present with a nonzero Weight. The Weight of 5 can be determined by advancing to the next power of 2. The sum of
2^((Weight-1)) (excluding 0's) is 15. The nearest power of 2 is 16. Therefore, Max_Number_of_Bits = 4 and Weight[5] = 16 - 15 = 1"
(§4.2.1) When the sum is a power of 2 already the next one is meant, because the last symbol "is present with a nonzero Weight".
What is missing has to be a power of 2 itself, and Max_Number_of_Bits is "the depth of the current tree", so there are codes of
that length.

"All present symbols will now have a Weight value." "Symbols are sorted by Weight. Within the same Weight, symbols keep natural
sequential order. Symbols with a Weight of zero are removed. Then, starting from the lowest Weight, prefix codes are distributed
in sequential order" (§4.2.1.3) A code of "Number_of_Bits = Max_Number_of_Bits + 1 - Weight" bits is the beginning of 2^(Weight-1)
numbers. -/
def Huffman.of (most : Nat) (weights : Array Nat) : Except Error Huffman :=
  let sum := weights.foldl (fun sum weight => sum + (1 <<< weight) >>> 1) 0
  let depth := sum.log2 + 1
  let rest := 1 <<< depth - sum
  if most < depth then .error .treeDepth
  else if rest ≠ 1 <<< rest.log2 then .error .weights
  else
    -- When all of them are zero, the last one is 2, and none is 1.
    let weights := weights.push (rest.log2 + 1)
    if ¬ weights.contains 1 then .error .weights
    else
      let cells := (List.range depth).foldl (init := .emptyWithCapacity (1 <<< depth)) fun cells w =>
        weights.size.fold (init := cells) fun symbol _ cells =>
          if weights[symbol] = w + 1 then
            cells ++ Array.replicate (1 <<< w) (symbol.toUInt8, Gen.Zstd.Number_of_Bits depth weights[symbol])
          else cells
      .ok { depth, cells }

/-- Huffman_Tree_Description at the beginning of some bytes, and how many of them it has. "This is a single byte value (0-255),
which describes how the series of weights is encoded. headerByte < 128: The series of weights is compressed using FSE (see below).
The length of the FSE-compressed series is equal to headerByte (0-127)." "Number_of_Symbols = headerByte - 127" (§4.2.1.1), "2
weights to a byte". A direct representation has no more than 128 weights, for symbols from 0 to 127, and the last symbol's behind
them: "If any literal has a value over 128, raw header mode is not possible, and it is necessary to use FSE compression"
(§4.2.1.1). -/
def treeDescription (rules : Rules) (bytes : ByteArray) : Except Error (Huffman × Nat) := do
  if bytes.size = 0 then throw .literalsEnd
  let header := bytes[0]!.toNat
  let count := header - Gen.Zstd.directWeightsLess
  let isDirect := Gen.Zstd.directWeights ≤ header
  let size := if isDirect then (count + 1) / 2 else header
  if bytes.size < 1 + size then throw .literalsEnd
  let own := bytes.extract 1 (1 + size)
  let weights ← if isDirect then pure (directWeights own count) else compressedWeights rules own
  if weights.any (12 < ·) then throw .weights
  return (← Huffman.of rules.depth weights, 1 + size)

/-! ## Streams (§4.2.2) -/

/-- The number in the `n` bits before a position, as if there were zeros before the first bit of the stream. -/
def bitsBefore (stream : ByteArray) (pos n : Nat) : Nat :=
  if n ≤ pos then numberBefore stream pos n else numberBefore stream pos pos <<< (n - pos)

/-- `count` more literals from a stream, after `out`. "Given a Huffman decoding table, it is possible to decode a Huffman-coded
stream." "Starting from the end, it is possible to read the bitstream in a little-endian fashion, keeping track of already used
bits. Since the bitstream is encoded in reverse order, starting from the end, read symbols in forward order." "Reading the highest
Max_Number_of_Bits bits, it's possible to compare the extracted value to the decoding table, determining the symbol to decode and
number of bits to discard. The process continues reading up to the required number of symbols per stream. If a bitstream is not
entirely and exactly consumed, hence reaching exactly its beginning position with all bits consumed, the decoding process is
considered faulty" (§4.2.2) -/
def readSymbols (code : Huffman) (stream : ByteArray) : (count pos : Nat) → (out : ByteArray) → Option ByteArray
  | 0, pos, out => if pos = 0 then some out else none
  | count + 1, pos, out =>
    let (symbol, bits) := code.cells[bitsBefore stream pos code.depth]!
    if bits ≤ pos then readSymbols code stream count (pos - bits) (out.push symbol) else none

/-- `count` literals of a stream, after `out`. -/
def readStream (code : Huffman) (stream : ByteArray) (count : Nat) (out : ByteArray) : Except Error ByteArray :=
  match lastBit? stream with
  | none => .error .literalsStream
  | some pos => match readSymbols code stream count pos out with
    | some out => .ok out
    | none => .error .literalsStream

end Compression.Zstd
