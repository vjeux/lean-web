import Compression.Deflate.Compress
import Compression.Encoders.Zlib.Tables

/-!
# Blocks as zlib writes them (`trees.c`)

RFC 1951 leaves to a compressor which codes a block has, and whether it has any. zlib chooses the shortest of three ways to write a block: with codes of its own, with the fixed ones, or stored. This is
`trees.c`, which Chromium's copy of zlib and Ubuntu's zlib 1.3 have alike: `buildTree` makes a Huffman code of how often each symbol comes up, `flushBlock` a block of some symbols. The functions have the names
that they have there, without `_` and with capitals.

Two things are otherwise than there, and nobody can tell from the bytes:

* The symbols of a block are counted when it ends (`tally`), and not one after the other.
* `send_bits` keeps up to 64 bits, or 16, before it writes them. `Bits` keeps fewer than 8. `_tr_flush_bits` leaves no more than that before anybody takes what is written (`flush_pending`).

The file in zlib 1.3:
<https://github.com/madler/zlib/blob/v1.3/trees.c>.
-/

namespace Compression.Encoders.Zlib

open Compression.Deflate (Symbol)

/-! ## Bits -/

/-- What is written: whole bytes, and the bits that are left over, the first one lowest (`pending_buf`, `bi_buf`, `bi_valid`). -/
structure Bits where
  bytes : ByteArray := .empty
  buffer : Nat := 0
  valid : Nat := 0

/-- The whole bytes of `valid` bits go out, `fuel` of them at most. -/
def Bits.out (bytes : ByteArray) : (fuel buffer valid : Nat) → Bits
  | 0, buffer, valid => { bytes, buffer, valid }
  | fuel + 1, buffer, valid =>
    if valid < 8 then { bytes, buffer, valid } else out (bytes.push buffer.toUInt8) fuel (buffer / 256) (valid - 8)

/-- `send_bits`: a value in so many bits, the lowest first. -/
@[inline] def Bits.send (b : Bits) (value length : Nat) : Bits :=
  out b.bytes ((b.valid + length) / 8) (b.buffer + value * 2 ^ b.valid) (b.valid + length)

/-- `bi_windup`: zeros up to the next byte. -/
def Bits.windup (b : Bits) : Bits := if b.valid = 0 then b else b.send 0 (8 - b.valid)

/-! ## The codes of a block -/

/-- What is known of a tree before its symbols are counted (`static_tree_desc`): the lengths of the static code, if it has one, the extra bits with the first symbol that has any, how many symbols there are, and
how long a code can be. -/
structure Description where
  static : Option (Array (Nat × Nat))
  extra : Array Nat
  base : Nat
  elems : Nat
  maxLength : Nat

/-- `static_l_desc`, with `LITERALS+1` and `L_CODES`. -/
def literalsDescription : Description := ⟨some staticLiterals, extraLengthBits, 257, 286, 15⟩
/-- `static_d_desc`, with `D_CODES`. -/
def distancesDescription : Description := ⟨some staticDistances, extraDistanceBits, 0, 30, 15⟩
/-- `static_bl_desc`, with `BL_CODES` and `MAX_BL_BITS`. -/
def lengthsDescription : Description := ⟨none, extraLengthLengthBits, 0, 19, 7⟩

/-- A tree: a symbol, or the father of two nodes. The source keeps the father of each node in an array (`Dad`). -/
inductive Shape where
  | symbol (n : Nat)
  | father (n m : Shape)
deriving Inhabited

/-- The symbol, when a tree is no more than that. -/
def Shape.single : Shape → List Nat
  | symbol n => [n]
  | father _ _ => []

/-- A node of the heap: its tree, how often what is in it comes up, and how deep it is. -/
structure Node where
  shape : Shape
  freq : Nat
  depth : Nat := 0
deriving Inhabited

/-- `smaller`: "Compares to subtrees, using the tree depth as tie breaker when the subtrees have equal frequency. This minimizes the worst case length." -/
@[inline] def smaller (n m : Node) : Bool := n.freq < m.freq || n.freq == m.freq && n.depth ≤ m.depth

/-- `pqdownheap`: "Restore the heap property by moving down the tree starting at node k, exchanging a node with the smallest of its two sons if necessary, stopping when the heap property is re-established (each father
smaller than its two sons)." The first node is `heap[0]` here and `heap[1]` there, so the sons of `heap[k]` are `heap[2 * k + 1]` and the one behind it. -/
def downHeap : (fuel k : Nat) → (heap : Array Node) → Array Node
  | 0, _, heap => heap
  | fuel + 1, k, heap =>
    let j := 2 * k + 1
    if heap.size ≤ j then heap
    else
      let j := if j + 1 < heap.size && smaller heap[j + 1]! heap[j]! then j + 1 else j
      if smaller heap[k]! heap[j]! then heap else downHeap fuel j (heap.swapIfInBounds k j)

/-- "Construct the Huffman tree by repeatedly combining the least two frequent nodes", until one node is left. `sorted` are the symbols that have a father, the last one first: "keep the nodes sorted by frequency". -/
def combineAll : (fuel : Nat) → (heap : Array Node) → (sorted : List Nat) → Shape × List Nat
  | 0, heap, sorted => (heap[0]!.shape, sorted)
  | fuel + 1, heap, sorted =>
    if heap.size < 2 then (heap[0]!.shape, sorted)
    else
      -- `pqremove`: the last node takes the place of the first one, and goes down.
      let n := heap[0]!
      let heap := downHeap heap.size 0 (heap.set! 0 heap[heap.size - 1]!).pop
      let m := heap[0]!
      let father : Node := { shape := .father n.shape m.shape, freq := n.freq + m.freq, depth := max n.depth m.depth + 1 }
      combineAll fuel (downHeap heap.size 0 (heap.set! 0 father)) (m.shape.single ++ n.shape.single ++ sorted)

/-- The symbols that come up, and the last of them. "The pkzip format requires that at least one distance code exists, and that at least one bit should be sent even if there is only one possible code. So to avoid
special checks later on we force at least two codes of non zero frequency": the symbols that are forced come behind the others. -/
def forced : (fuel : Nat) → (last : Option Nat) → (count : Nat) → List Nat × Option Nat
  | 0, last, _ => ([], last)
  | fuel + 1, last, count =>
    if 2 ≤ count then ([], last)
    else
      -- `max_code < 2 ? ++max_code : 0`, where it is -1 when no symbol comes up.
      let (node, last) := match last with
        | none => (0, 0)
        | some last => if last < 2 then (last + 1, last + 1) else (0, last)
      let (more, last) := forced fuel (some last) (count + 1)
      (node :: more, last)

/-! ### `gen_bitlen` -/

/-- Each symbol of a tree with how deep it is, when the root is so deep: "compute the optimal bit lengths". -/
def Shape.leaves : Shape → (bits : Nat) → List (Nat × Nat)
  | symbol n, bits => [(n, bits)]
  | father n m, bits => n.leaves (bits + 1) ++ m.leaves (bits + 1)

/-- How many nodes, symbols or not, are deeper than a code can be long ("which may overflow in the case of the bit length tree"): `overflow`. -/
def Shape.overflow (most : Nat) : Shape → (bits : Nat) → Nat
  | symbol _, bits => if most < bits then 1 else 0
  | father n m, bits => (if most < bits then 1 else 0) + n.overflow most (bits + 1) + m.overflow most (bits + 1)

/-- `bl_count`: how many symbols have each length, where those that are too deep have the longest one. -/
def countLengths (most : Nat) (leaves : List (Nat × Nat)) : Array Nat :=
  leaves.foldl (fun counts leaf => counts.modify (min leaf.2 most) (· + 1)) (.replicate (most + 1) 0)

/-- The largest length up to `bits` that a symbol has. -/
def lastUsed (counts : Array Nat) : (bits : Nat) → Nat
  | 0 => 0
  | bits + 1 => if counts[bits + 1]! = 0 then lastUsed counts bits else bits + 1

/-- "Find the first bit length which could increase", for half as often as there are nodes that are too deep: "move one leaf down the tree", "move one overflow item as its brother". "The brother of the overflow item also
moves one step up". -/
def moveOverflow (most : Nat) : (times : Nat) → (counts : Array Nat) → Array Nat
  | 0, counts => counts
  | times + 1, counts =>
    let bits := lastUsed counts (most - 1)
    moveOverflow most times (((counts.modify bits (· - 1)).modify (bits + 1) (· + 2)).modify most (· - 1))

/-- "Now recompute all bit lengths, scanning in increasing frequency": the symbols that come up least have the longest codes. -/
def spread (counts : Array Nat) : (bits : Nat) → (symbols : List Nat) → List (Nat × Nat)
  | 0, _ => []
  | bits + 1, symbols =>
    (symbols.take counts[bits + 1]!).map (·, bits + 1) ++ spread counts bits (symbols.drop counts[bits + 1]!)

/-- `gen_bitlen` without the sums: each symbol with the length of its code. -/
def bitLengths (most : Nat) (tree : Shape) (sorted : List Nat) : List (Nat × Nat) :=
  let leaves := tree.leaves 0
  let overflow := tree.overflow most 0
  if overflow = 0 then leaves else spread (moveOverflow most (overflow / 2) (countLengths most leaves)) most sorted.reverse

/-- `build_tree` with `gen_bitlen`: "Construct one Huffman tree and assigns the code bit strings and lengths." It gives the lengths of the codes of all symbols up to the last one that has any. -/
def buildTree (d : Description) (freq : Array Nat) : List Nat :=
  let used := (List.range d.elems).filter fun n => freq[n]! ≠ 0
  let (more, last) := forced 2 used.getLast? used.length
  let nodes : List Node := used.map (fun n => { shape := .symbol n, freq := freq[n]! }) ++ more.map fun n => { shape := .symbol n, freq := 1 }
  -- "The elements heap[heap_len/2 + 1 .. heap_len] are leaves of the tree, establish sub-heaps of increasing lengths."
  let heap := (List.range (nodes.length / 2)).reverse.foldl (fun heap k => downHeap heap.size k heap) nodes.toArray
  let (tree, sorted) := combineAll heap.size heap []
  let none : Array Nat := .replicate (last.getD 0 + 1) 0
  ((bitLengths d.maxLength tree sorted).foldl (fun lengths leaf => lengths.set! leaf.1 leaf.2) none).toList

/-- `bi_reverse`: "Reverse the first len bits of a code". -/
def reverseBits : (length code : Nat) → Nat
  | 0, _ => 0
  | length + 1, code => reverseBits length (code / 2) + code % 2 * 2 ^ length

/-- The codes of some symbols, each with its first bit lowest, and its length (`gen_codes`). `next` has the next code of each length. -/
def genCodesFrom (next : Array Nat) : (lengths : List Nat) → List (Nat × Nat)
  | [] => []
  | 0 :: lengths => (0, 0) :: genCodesFrom next lengths
  | length :: lengths => (reverseBits length next[length]!, length) :: genCodesFrom (next.set! length (next[length]! + 1)) lengths

/-- `gen_codes`: "Generate the codes for a given tree and bit counts (which need not be optimal)", as RFC 1951 §3.2.2 has it. -/
def genCodes (lengths : List Nat) : Array (Nat × Nat) :=
  (genCodesFrom (0 :: smallestCodes lengths 15 1 0).toArray lengths).toArray

/-- How many bits the symbols take by some lengths, with their extra bits (`opt_len` and `static_len`). A symbol that was forced comes up 0 times. -/
def costOf (d : Description) (freq : Array Nat) (lengths : Nat → Nat) : Nat :=
  ((List.range d.elems).map fun n => freq[n]! * (lengths n + if n < d.base then 0 else d.extra[n - d.base]!)).sum

/-! ## The lengths of the codes (`scan_tree` and `send_tree`) -/

/-- A symbol of the code for lengths, with its extra bits: how many, and what they say. -/
structure Run where
  symbol : Nat
  extra : Nat := 0
  more : Nat := 0
deriving Repr, DecidableEq

/-- What says that a length comes `count` times, where the one before it was `before`: with `REP_3_6`, `REPZ_3_10` and `REPZ_11_138`. -/
def runsOf (before : Option Nat) (length count least : Nat) : List Run :=
  if count < least then List.replicate count ⟨length, 0, 0⟩
  else if length ≠ 0 then
    if some length = before then [⟨16, 2, count - 3⟩] else [⟨length, 0, 0⟩, ⟨16, 2, count - 1 - 3⟩]
  else if count ≤ 10 then [⟨17, 3, count - 3⟩]
  else [⟨18, 7, count - 11⟩]

/-- The loop that `scan_tree` and `send_tree` both have. So many of the same lengths were passed over, and so many can be said at once at most and at least. -/
def scan : (before : Option Nat) → (count most least : Nat) → (lengths : List Nat) → List Run
  | _, _, _, _, [] => []
  | before, count, most, least, length :: lengths =>
    let next := lengths.head?
    if count + 1 < most && next = some length then scan before (count + 1) most least lengths
    else
      let (most', least') := if next = some 0 then (138, 3) else if next = some length then (6, 3) else (7, 4)
      runsOf before length (count + 1) least ++ scan (some length) 0 most' least' lengths

/-- What says all lengths of a tree. -/
def scanTree (lengths : List Nat) : List Run :=
  if lengths.head? = some 0 then scan none 0 138 3 lengths else scan none 0 7 4 lengths

/-- How often each symbol comes up in some of them. -/
def countRuns (runs : List Run) (freq : Array Nat) : Array Nat :=
  runs.foldl (fun freq run => freq.set! run.symbol (freq[run.symbol]! + 1)) freq

/-- `send_tree`: the lengths of a tree with the code for them. -/
def sendTree (codes : Array (Nat × Nat)) (runs : List Run) (b : Bits) : Bits :=
  runs.foldl (fun b run =>
    let (code, length) := codes[run.symbol]!
    let b := b.send code length
    if run.extra = 0 then b else b.send run.more run.extra) b

/-- How many of the lengths of that code are sent: "The pkzip format requires that at least 4 bit length codes be sent" (`build_bl_tree`). -/
def lengthsSent (lengths : List Nat) : (count : Nat) → Nat
  | 0 => 4
  | count + 1 => if count + 1 ≤ 4 then 4 else if lengths.getD lengthOrder[count]! 0 = 0 then lengthsSent lengths count else count + 1

/-! ## Symbols -/

/-- `d_code`: the code of a distance less 1. -/
@[inline] def dCode (dist : Nat) : Nat := if dist < 256 then distCode[dist]! else distCode[256 + dist / 128]!

/-- How often each literal and each length comes up, with one end of the block, and each distance (`_tr_tally_lit`, `_tr_tally_dist`, `init_block`). -/
def tally (symbols : Array Symbol) : Array Nat × Array Nat :=
  let literals := (Array.replicate 286 0).set! 256 1
  symbols.foldl (init := (literals, .replicate 30 0)) fun (literals, distances) symbol =>
    match symbol with
    | .literal b => (literals.modify b.toNat (· + 1), distances)
    | .copy length distance => (literals.modify (lengthCode[length - 3]! + 257) (· + 1), distances.modify (dCode (distance - 1)) (· + 1))

/-- One symbol, with the codes of a block. -/
def sendSymbol (literals distances : Array (Nat × Nat)) (b : Bits) : Symbol → Bits
  | .literal c =>
    let (code, length) := literals[c.toNat]!
    b.send code length
  | .copy length distance =>
    let row := lengthCode[length - 3]!
    let (code, bits) := literals[row + 257]!
    let b := b.send code bits
    let extra := extraLengthBits[row]!
    let b := if extra = 0 then b else b.send (length - 3 - baseLength[row]!) extra
    let row := dCode (distance - 1)
    let (code, bits) := distances[row]!
    let b := b.send code bits
    let extra := extraDistanceBits[row]!
    if extra = 0 then b else b.send (distance - 1 - baseDist[row]!) extra

/-- `compress_block`: "Send the block data compressed using the given Huffman trees", and `END_BLOCK`. -/
def compressBlock (literals distances : Array (Nat × Nat)) (symbols : Array Symbol) (b : Bits) : Bits :=
  let b := symbols.foldl (sendSymbol literals distances) b
  let (code, length) := literals[256]!
  b.send code length

/-- `_tr_stored_block`: "Send a stored block". -/
def storedBlock (stored : ByteArray) (last : Bool) (b : Bits) : Bits :=
  let b := (b.send last.toNat 3).windup
  let b := (b.send stored.size 16).send (65535 - stored.size) 16
  { b with bytes := b.bytes ++ stored }

/-- The three codes that a block of its own describes. -/
structure Trees where
  literals : List Nat
  distances : List Nat
  runs : List Run
  lengths : List Nat
  /-- How many of `lengths` are sent. -/
  sent : Nat

/-- The trees for some symbols (`build_tree` for both, and `build_bl_tree`). -/
def Trees.of (literals distances : Array Nat) : Trees :=
  let l := buildTree literalsDescription literals
  let d := buildTree distancesDescription distances
  let runs := scanTree l ++ scanTree d
  let lengths := buildTree lengthsDescription (countRuns runs (.replicate 19 0))
  { literals := l, distances := d, runs, lengths, sent := lengthsSent lengths 19 }

/-- How many bits a block takes with these, without the three of its header (`opt_len`). -/
def Trees.cost (t : Trees) (literals distances : Array Nat) : Nat :=
  costOf literalsDescription literals (t.literals.toArray.getD · 0) + costOf distancesDescription distances (t.distances.toArray.getD · 0) +
    costOf lengthsDescription (countRuns t.runs (.replicate 19 0)) (t.lengths.toArray.getD · 0) + (3 * t.sent + 5 + 5 + 4)

/-- `send_all_trees`: "Send the header for a block using dynamic Huffman trees: the counts, the lengths of the bit length codes, the literal tree and the distance tree." -/
def Trees.send (t : Trees) (b : Bits) : Bits :=
  let b := ((b.send (t.literals.length - 257) 5).send (t.distances.length - 1) 5).send (t.sent - 4) 4
  let b := (lengthOrder.toList.take t.sent).foldl (fun b s => b.send (t.lengths.getD s 0) 3) b
  sendTree (genCodes t.lengths) t.runs b

/-- `_tr_flush_block`: "Determine the best encoding for the current block: dynamic trees, static trees or store, and write out the encoded block." `stored` are the bytes that the symbols stand for, if the window still
has them, and `size` is how many. -/
def flushBlock (symbols : Array Symbol) (stored : Option ByteArray) (size : Nat) (last : Bool) (b : Bits) : Bits :=
  let (literals, distances) := tally symbols
  let trees := Trees.of literals distances
  let static := costOf literalsDescription literals (staticLiterals[·]!.2) + costOf distancesDescription distances (staticDistances[·]!.2)
  let optimal := (trees.cost literals distances + 3 + 7) / 8
  let static := (static + 3 + 7) / 8
  let shortest := min static optimal
  let b := match (if size + 4 ≤ shortest then stored else none) with
    | some stored => storedBlock stored last b
    | none =>
      if static = shortest then compressBlock staticLiterals staticDistances symbols (b.send (2 + last.toNat) 3)
      else compressBlock (genCodes trees.literals) (genCodes trees.distances) symbols (trees.send (b.send (4 + last.toNat) 3))
  if last then b.windup else b

end Compression.Encoders.Zlib
