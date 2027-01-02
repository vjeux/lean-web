import Compression.Encoders.Brotli.Split
import Compression.Encoders.Zlib.Trees

/-!
# What Brotli's encoder writes

`entropy_encode.c` and `brotli_bit_stream.c` of Brotli as Firefox has it: the prefix codes of some symbols, what describes them, and a meta-block with its header and its commands (RFC 7932 §9.2, §9.3). Everything is a list of `Field`s, each a
number in so many bits, as the source calls `BrotliWriteBits`.

The files, at the commit of Firefox that `external.toml` has:
<https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/modules/brotli/enc/brotli_bit_stream.c>,
<https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/modules/brotli/enc/entropy_encode.c>.
-/

namespace Compression.Encoders.Brotli

open Zlib (Shape Bits genCodes)

/-- A number, and how many bits it takes: what `BrotliWriteBits` is called with. -/
abbrev Field := Nat × Nat

/-- The bits with some numbers behind them. -/
def sendAll (b : Bits) (fields : List Field) : Bits := fields.foldl (fun b (value, count) => b.send value count) b

/-! ## Prefix codes (`entropy_encode.c`) -/

/-- The first of two queues whose least node is taken: the symbols and the unions are each sorted by how often they come up. Of two that are as often the symbol comes first. -/
def takeLeast : (symbols unions : List (Nat × Shape)) → Option ((Nat × Shape) × List (Nat × Shape) × List (Nat × Shape))
  | [], [] => none
  | a :: symbols, [] => some (a, symbols, [])
  | [], b :: unions => some (b, [], unions)
  | a :: symbols, b :: unions => if a.1 ≤ b.1 then some (a, symbols, b :: unions) else some (b, a :: symbols, unions)

/-- The loop of `BrotliCreateHuffmanTree` that makes one tree of all nodes. -/
def union : (fuel : Nat) → (symbols unions : List (Nat × Shape)) → Option Shape
  | 0, _, _ => none
  | fuel + 1, symbols, unions =>
    match takeLeast symbols unions with
    | none => none
    | some (a, symbols, unions) => match takeLeast symbols unions with
      | none => some a.2
      | some (b, symbols, unions) => union fuel symbols (unions ++ [(a.1 + b.1, .father a.2 b.2)])

/-- The tree of some symbols, when each counts for `least` at least. `SortHuffmanTreeItems` sorts by how often they come up, and of two that are as often the larger symbol comes first; no two are the same, so any sorting gives this one. -/
def treeOf (used : List (Nat × Nat)) (least : Nat) : Option Shape :=
  let sorted := (used.map fun (symbol, count) => (max count least, symbol)).mergeSort fun a b => a.1 < b.1 || a.1 = b.1 && b.2 ≤ a.2
  union (used.length + 1) (sorted.map fun (count, symbol) => (count, .symbol symbol)) []

/-- `BrotliCreateHuffmanTree`: each symbol with the length of its code, which is at most `most`. When a code is longer, what comes up seldom counts for twice as much, and so on. With `fuel` of 32 all count the same at last. -/
def depths (most : Nat) (used : List (Nat × Nat)) : (fuel least : Nat) → Option (List (Nat × Nat))
  | 0, _ => none
  | fuel + 1, least =>
    match treeOf used least with
    | none => none
    | some tree =>
      let leaves := tree.leaves 0
      if leaves.all (·.2 ≤ most) then some leaves else depths most used fuel (2 * least)

/-- The symbols that come up, each with how often. -/
def usedOf (counts : Array Nat) (size : Nat) : List (Nat × Nat) := (List.range size).filterMap fun s => if counts[s]! = 0 then none else some (s, counts[s]!)

/-- The lengths of the codes of all symbols below `size`. One symbol alone has a code of one bit. -/
def lengthsBy (leaves : List (Nat × Nat)) (size : Nat) : List Nat := (leaves.foldl (fun (all : Array Nat) leaf => all.set! leaf.1 leaf.2) (.replicate size 0)).toList

/-! ## What describes a code (RFC 7932 §3.4, §3.5) -/

/-- A symbol of the code for lengths, with its extra bits. -/
abbrev Run := Nat × Nat

/-- The digits of a number of repetitions, where the first code says three to six or ten, and each after it takes the ones before as many times more (§3.5): the loops of `BrotliWriteHuffmanTreeRepetitions` and `…Zeros` with `Reverse`. -/
def digits (bits : Nat) : (fuel count : Nat) → (more : List Nat) → List Nat
  | 0, _, more => more
  | fuel + 1, count, more =>
    let more := count % 2 ^ bits :: more
    let count := count / 2 ^ bits
    if count = 0 then more else digits bits fuel (count - 1) more

/-- `BrotliWriteHuffmanTreeRepetitions`: a length that comes `count` times, where the one before it that wasn't 0 was `previous`. -/
def repeated (previous length count : Nat) : List Run :=
  let (first, count) := if previous ≠ length then ([(length, 0)], count - 1) else ([], count)
  let (second, count) := if count = 7 then ([(length, 0)], 6) else ([], count)
  first ++ second ++ if count < 3 then List.replicate count (length, 0) else (digits 2 count (count - 3) []).map (16, ·)

/-- `BrotliWriteHuffmanTreeRepetitionsZeros` -/
def repeatedZeros (count : Nat) : List Run :=
  let (first, count) := if count = 11 then ([(0, 0)], 10) else ([], count)
  first ++ if count < 3 then List.replicate count (0, 0) else (digits 3 count (count - 3) []).map (17, ·)

/-- Some lengths as runs, each with how long it is. -/
def group : List Nat → List (Nat × Nat)
  | [] => []
  | l :: rest => match group rest with
    | (m, count) :: more => if l = m then (m, count + 1) :: more else (l, 1) :: (m, count) :: more
    | [] => [(l, 1)]

/-- `DecideOverRleUse`: whether runs of lengths, and whether runs of zeros, are worth their codes. -/
def decideRuns (runs : List (Nat × Nat)) : Bool × Bool :=
  let worth (least : Nat) (isZero : Bool) : Bool :=
    let long := runs.filter fun (length, count) => (length = 0) = isZero ∧ least ≤ count
    (long.length + 1) * 2 < (long.map (·.2)).sum
  (worth 4 false, worth 3 true)

/-- `BrotliWriteHuffmanTree`: the symbols that say the lengths of all codes, without the zeros at the end. The first length is compared with 8 (`BROTLI_INITIAL_REPEATED_CODE_LENGTH`). -/
def lengthSymbols (lengths : List Nat) : List Run :=
  let used := (lengths.reverse.dropWhile (· = 0)).reverse
  let runs := group used
  let (ofLengths, ofZeros) := if 50 < lengths.length then decideRuns runs else (false, false)
  let rec go : (previous : Nat) → List (Nat × Nat) → List Run
    | _, [] => []
    | previous, (length, count) :: rest =>
      if length = 0 then (if ofZeros then repeatedZeros count else (List.replicate count (repeatedZeros 1)).flatten) ++ go previous rest
      else (if ofLengths then repeated previous length count else repeated previous length 1 ++ (List.replicate (count - 1) (repeated length length 1)).flatten) ++ go length rest
  go 8 runs

/-- `kHuffmanBitLengthHuffmanCodeSymbols` and `kHuffmanBitLengthHuffmanCodeBitLengths`: a length in the code of code lengths. -/
def codeLengthField : Nat → Field
  | 0 => (0, 2)
  | 1 => (7, 4)
  | 2 => (3, 3)
  | 3 => (2, 2)
  | 4 => (1, 2)
  | _ => (15, 4)

/-- `BrotliStoreHuffmanTreeOfHuffmanTreeToBitMask`, whose `kStorageOrder` is the order of the text. Of a code with several symbols the zeros at the end are left out. -/
def codeLengthFields (lengths : List Nat) (isOne : Bool) : List Field :=
  let inOrder := Gen.Brotli.order.map fun s => lengths.getD s 0
  let skipped := if inOrder.getD 0 0 = 0 ∧ inOrder.getD 1 0 = 0 then if inOrder.getD 2 0 = 0 then 3 else 2 else 0
  let written := if isOne then inOrder else (inOrder.reverse.dropWhile (· = 0)).reverse
  (skipped, 2) :: (written.drop skipped).map codeLengthField

/-- `BrotliStoreHuffmanTree`: a complex prefix code. None if the code of the lengths can't be made, which doesn't happen. -/
def complexFields (lengths : List Nat) : Option (List Field) :=
  let symbols := lengthSymbols lengths
  let used := usedOf (symbols.foldl (fun counts s => counts.modify s.1 (· + 1)) (.replicate 18 0)) 18
  let write (ofLengths : List Nat) (isOne : Bool) : List Field :=
    let codes := genCodes (if isOne then List.replicate 18 0 else ofLengths)
    codeLengthFields ofLengths isOne ++ symbols.flatMap fun (s, more) =>
      let extra := if s = 16 then 2 else if s = 17 then 3 else 0
      [codes[s]!, (more, extra)]
  match used with
  | [(s, _)] => some (write ((List.replicate 18 0).set s 1) true)
  | _ => (depths 5 used 32 1).map fun leaves => write (lengthsBy leaves 18) false

/-- The loops of `StoreSimpleHuffmanTree` that sort symbols by the lengths of their codes: the first one and every later one change places when the later one's is shorter. -/
def pull (length : Nat → Nat) (s : Nat) : List Nat → Nat × List Nat
  | [] => (s, [])
  | t :: rest =>
    if length t < length s then let (least, rest) := pull length t rest; (least, s :: rest)
    else let (least, rest) := pull length s rest; (least, t :: rest)

def sortByLength (length : Nat → Nat) : (fuel : Nat) → List Nat → List Nat
  | 0, l => l
  | _, [] => []
  | fuel + 1, s :: rest => let (least, rest) := pull length s rest; least :: sortByLength length fuel rest

/-- A prefix code: for each symbol its bits with the first one lowest, and how many they are; and what describes it in a header. -/
structure Coding where
  codes : Array (Nat × Nat)
  fields : List Field
deriving Inhabited

/-- `BuildAndStoreHuffmanTree`, for the symbols below `size`: one alone takes no bits, and up to four are written as a simple code. None if there is no such code, which doesn't happen. -/
def codingOf (counts : Array Nat) (size : Nat) : Option Coding :=
  let used := usedOf counts size
  let bits := if size ≤ 1 then 0 else Nat.log2 (size - 1) + 1
  match used with
  | [] => some { codes := .replicate size (0, 0), fields := [(1, 4), (0, bits)] }
  | [(s, _)] => some { codes := .replicate size (0, 0), fields := [(1, 4), (s, bits)] }
  | _ => (depths 15 used 32 1).bind fun leaves =>
    let lengths := lengthsBy leaves size
    let codes := genCodes lengths
    if used.length ≤ 4 then
      let symbols := sortByLength (lengths.getD · 0) 4 (used.map (·.1))
      let select : List Field := if symbols.length = 4 then [(if lengths.getD (symbols.headD 0) 0 = 1 then 1 else 0, 1)] else []
      some { codes, fields := [(1, 2), (symbols.length - 1, 2)] ++ symbols.map (·, bits) ++ select }
    else (complexFields lengths).map fun fields => { codes, fields }

/-! ## Block types (RFC 7932 §6) -/

/-- `StoreVarLenUint8`: a number of types or of codes, less 1. -/
def countFields (n : Nat) : List Field :=
  if n ≤ 1 then [(0, 1)] else
    let bits := Nat.log2 (n - 1)
    [(1, 1), (bits, 3), (n - 1 - 2 ^ bits, bits)]

/-- `NextBlockTypeCode`: the symbol of a type behind the type `last`, before which there was `second`. -/
def typeSymbol (last second type : Nat) : Nat := if type = last + 1 then 1 else if type = second then 0 else type + 2

/-- `BlockLengthPrefixCode` -/
def lengthSymbol (length : Nat) : Nat := ((List.range 26).filter fun i => (Gen.Brotli.blockCounts[i]!).1 ≤ length).getLastD 0

/-- `BlockSplitCode`: how the blocks of a category are said, when there are several types. -/
structure Switches where
  types : Coding
  lengths : Coding
deriving Inhabited

/-- The fields of a block's length (`GetBlockLengthPrefixCode`). -/
def Switches.length (s : Switches) (length : Nat) : List Field :=
  let symbol := lengthSymbol length
  let (first, extra) := Gen.Brotli.blockCounts[symbol]!
  [s.lengths.codes[symbol]!, (length - first, extra)]

/-- The symbols of the types of some blocks. -/
def typeSymbols : (last second : Nat) → (blocks : List (Nat × Nat)) → List Nat
  | _, _, [] => []
  | last, second, (type, _) :: rest => typeSymbol last second type :: typeSymbols type last rest

/-- How often each symbol comes up. -/
def countsOf (size : Nat) (symbols : List Nat) : Array Nat := symbols.foldl (fun counts s => counts.modify s (· + 1)) (.replicate size 0)

/-- `BuildAndStoreBlockSplitCode`: what the header says of the blocks of a category. The type of the first one is 0 and is not written. None for more than 256 types, which the format doesn't have: `clusterBlocks` leaves 256 at most, for
any two of more would cost less as one, and that hangs on logarithms, of which a proof knows nothing. -/
def switchesOf (b : Blocks) : Option (Option Switches × List Field) :=
  if b.types ≤ 1 then some (none, countFields 1)
  else if 256 < b.types then none
  else do
    let types ← codingOf (countsOf (b.types + 2) (typeSymbols 1 0 b.blocks).tail) (b.types + 2)
    let lengths ← codingOf (countsOf 26 (b.blocks.map (lengthSymbol ·.2))) 26
    let s : Switches := { types, lengths }
    return (some s, countFields b.types ++ types.fields ++ lengths.fields ++ s.length (b.blocks.headD (0, 0)).2)

/-! ## Context maps (RFC 7932 §7.3) -/

/-- `MoveToFrontTransform` with `IndexOf` and `MoveToFront`. -/
def moveToFront : (front : List Nat) → (values : List Nat) → List Nat
  | _, [] => []
  | front, v :: values => front.idxOf v :: moveToFront (v :: front.erase v) values

/-- So many zeros as symbols with their extra bits, where the longest run that a symbol says has `2 ^ (most + 1) - 1` of them. -/
def zeroRuns (most : Nat) : (fuel count : Nat) → List Run
  | 0, _ => []
  | fuel + 1, count =>
    if count = 0 then []
    else if count < 2 ^ (most + 1) then [(Nat.log2 count, count - 2 ^ Nat.log2 count)]
    else (most, 2 ^ most - 1) :: zeroRuns most fuel (count - (2 ^ (most + 1) - 1))

/-- `RunLengthCodeZeros` -/
def mapSymbols (most : Nat) (runs : List (Nat × Nat)) : List Run :=
  runs.flatMap fun (v, count) => if v = 0 then zeroRuns most count count else List.replicate count (v + most, 0)

/-- `EncodeContextMap`. None for more than 256 codes, as in `switchesOf`. -/
def mapFields (map : List Nat) (codes : Nat) : Option (List Field) :=
  if codes ≤ 1 then some (countFields 1)
  else if 256 < codes then none
  else
    let runs := group (moveToFront (List.range codes) map)
    let longest := (runs.filter (·.1 = 0)).foldl (fun n r => max n r.2) 0
    let most := min (Nat.log2 longest) 6
    let symbols := mapSymbols most runs
    (codingOf (countsOf (codes + most) (symbols.map (·.1))) (codes + most)).map fun own =>
      countFields codes ++ (if most = 0 then [(0, 1)] else [(1, 1), (most - 1, 4)]) ++ own.fields ++
        symbols.flatMap (fun (s, more) => own.codes[s]! :: if 0 < s ∧ s ≤ most then [(more, s)] else []) ++ [(1, 1)]

/-! ## Meta-blocks (RFC 7932 §9.2) -/

/-- `BrotliEncodeMlen`: MNIBBLES and MLEN. -/
def sizeFields (size : Nat) : List Field :=
  let bits := if size = 1 then 1 else Nat.log2 (size - 1) + 1
  let nibbles := (if bits < 16 then 16 else bits + 3) / 4
  [(nibbles - 4, 2), (size - 1, 4 * nibbles)]

/-- `BlockEncoder`: a category while its symbols are written. -/
structure Category where
  switches : Option Switches
  codes : Array Coding
  walk : Walk
  /-- `BlockTypeCodeCalculator`: the type before the current one. -/
  before : Nat := 1
deriving Inhabited

/-- What comes before the next symbol of a category: nothing, or the next block (`StoreBlockSwitch`). -/
def Category.next (c : Category) : List Field × Category :=
  if c.walk.left = 0 then match c.walk.rest, c.switches with
    | (type, length) :: rest, some s =>
      (s.types.codes[typeSymbol c.walk.type c.before type]! :: s.length length, { c with walk := ⟨type, length - 1, rest⟩, before := c.walk.type })
    | _, _ => ([], c)
  else ([], { c with walk := { c.walk with left := c.walk.left - 1 } })

/-- The three categories. -/
structure Encoder where
  literals : Category
  commands : Category
  distances : Category
deriving Inhabited

/-- The literals of a command: `count` of them from `pos` on (`StoreSymbolWithContext`). -/
def storeLiterals (input : ByteArray) (isText : Bool) (map : Array Nat) : (count pos : Nat) → Category → Bits → Category × Bits
  | 0, _, c, b => (c, b)
  | count + 1, pos, c, b =>
    let (fields, c) := c.next
    let code := c.codes[map[64 * c.walk.type + contextAt input isText pos]!]!.codes[input[pos]!.toNat]!
    storeLiterals input isText map count (pos + 1) c (sendAll b (fields ++ [code]))

/-- One command that begins at `pos`, as in the loop of `BrotliStoreMetaBlock`, with `StoreCommandExtra`. -/
def storeCommand (input : ByteArray) (isText : Bool) (plan : Plan) (pos : Nat) (e : Encoder) (b : Bits) (c : Command) : Encoder × Bits :=
  let (fields, commands) := e.commands.next
  let (insert, insertBits) := Gen.Brotli.insertLengths[insertCode c.insert]!
  let (copy, copyBits) := Gen.Brotli.copyLengths[copyCode c.code]!
  let b := sendAll b (fields ++ [commands.codes[commands.walk.type]!.codes[c.symbol]!, (c.insert - insert, insertBits), (c.code - copy, copyBits)])
  let (literals, b) := storeLiterals input isText plan.literalMap c.insert pos e.literals b
  if c.hasDistance then
    let (fields, distances) := e.distances.next
    let code := distances.codes[plan.distanceMap[4 * distances.walk.type + c.distanceContext]!]!.codes[c.distance]!
    ({ literals, commands, distances }, sendAll b (fields ++ [code, (c.extra, c.extraBits)]))
  else ({ e with literals, commands }, b)

/-- All commands, the first of which begins at `pos`. -/
def storeCommands (input : ByteArray) (isText : Bool) (plan : Plan) : (commands : List Command) → (pos : Nat) → Encoder → Bits → Bits
  | [], _, _, b => b
  | c :: commands, pos, e, b =>
    let (e, b) := storeCommand input isText plan pos e b c
    storeCommands input isText plan commands (pos + c.insert + c.copy) e b

/-- What the header says behind the length, and the categories at the beginning: the first part of `BrotliStoreMetaBlock`. -/
def header (isText : Bool) (p : DistanceParams) (plan : Plan) : Option (Encoder × List Field) := do
  let (ofL, l) ← switchesOf plan.literals
  let (ofC, c) ← switchesOf plan.commands
  let (ofD, d) ← switchesOf plan.distances
  let literalMap ← mapFields plan.literalMap.toList plan.ofLiterals.size
  let distanceMap ← mapFields plan.distanceMap.toList plan.ofDistances.size
  let literals ← plan.ofLiterals.mapM (codingOf · 256)
  let commands ← plan.ofCommands.mapM (codingOf · 704)
  let distances ← plan.ofDistances.mapM (codingOf · p.alphabet)
  let all (codes : Array Coding) : List Field := codes.toList.flatMap (·.fields)
  return ({ literals := { switches := ofL, codes := literals, walk := plan.literals.walk }, commands := { switches := ofC, codes := commands, walk := plan.commands.walk }
            distances := { switches := ofD, codes := distances, walk := plan.distances.walk } },
    l ++ c ++ d ++ [(p.npostfix, 2), (p.ndirect / 2 ^ p.npostfix, 4)] ++ List.replicate plan.literals.types (if isText then 2 else 3, 2) ++
      literalMap ++ distanceMap ++ all literals ++ all commands ++ all distances)

/-- `StoreCompressedMetaBlockHeader` -/
def kindFields (isLast : Bool) (size : Nat) : List Field := (if isLast then [(1, 1), (0, 1)] else [(0, 1)]) ++ sizeFields size ++ if isLast then [] else [(0, 1)]

/-- `BrotliStoreUncompressedMetaBlock`: the last one has an empty one behind it, for it can't be the last itself. -/
def storeUncompressed (b : Bits) (bytes : ByteArray) (isLast : Bool) : Bits :=
  let b := (sendAll b ((0, 1) :: sizeFields bytes.size ++ [(1, 1)])).windup
  let b := { b with bytes := b.bytes ++ bytes }
  if isLast then (sendAll b [(1, 1), (1, 1)]).windup else b

end Compression.Encoders.Brotli
