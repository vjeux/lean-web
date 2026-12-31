import Pdf.Jpeg2000.Grid

/-!
# Packets (ITU-T T.800, B.8 to B.12)

The data of a tile are packets, each with what one layer adds to the code-blocks of one precinct. In front of a packet, or apart from all data,
stands a header that says which blocks get something, how many coding passes and how many bytes.
-/

namespace Pdf.Jpeg2000

open Gen (Kind)

/-! ## The bits of a header (B.10.1) -/

/-- Where the reader of a header is: the next byte, and what is left of the one before it. Behind a byte 0xFF one bit is there for nothing. -/
structure Bits where
  data : ByteArray
  pos : Nat
  byte : UInt8 := 0
  left : Nat := 0
  /-- Whether more was asked for than there is. All further bits are 0 then, and nothing of this header counts. -/
  isOver : Bool := false
deriving Inhabited

def bit : StateM Bits Bool := fun s =>
  if s.left = 0 then
    if inside : s.pos < s.data.size then
      let byte := s.data[s.pos]
      let left := if s.byte = 0xFF then 6 else 7
      (byte.toNat.testBit left, { s with byte, left, pos := s.pos + 1 })
    else (false, { s with isOver := true })
  else (s.byte.toNat.testBit (s.left - 1), { s with left := s.left - 1 })

/-- How many bits there can still be. -/
def Bits.rest (s : Bits) : Nat := 8 * (s.data.size - s.pos) + s.left

/-- Some bits as a number, the first one the highest. A header can ask for any number of them (B.10.7.1). Where there are fewer, nothing of it counts, and many are read in
halves, for one after the other would take as long as the square of their number. -/
def bits (count : Nat) : StateM Bits Nat := do
  let s ← get
  if s.rest < count then
    set { s with pos := s.data.size, left := 0, isOver := true }
    return 0
  go count
where
  go (count : Nat) : StateM Bits Nat :=
    if count ≤ 64 then count.foldM (init := 0) fun _ _ value => return 2 * value + (if ← bit then 1 else 0)
    else do
      let high ← go (count - count / 2)
      return high <<< (count / 2) + (← go (count / 2))
  termination_by count

/-- The place behind a header: what is left of its last byte is for nothing, and so is the byte behind one that is 0xFF. -/
def Bits.behind (s : Bits) : Nat := if s.byte = 0xFF then s.pos + 1 else s.pos

/-! ## Tag trees (B.10.2) -/

/-- A tree over the blocks of a precinct in one sub-band, whose nodes have the least number of those below them. A node is twice what is known to
be no more than its number, and one more where it is that number. -/
structure Tree where
  /-- Where each level begins among the nodes, and how many of them stand in a row there, from the blocks themselves on. -/
  levels : Array (Nat × Nat)
  nodes : Array Nat
deriving Repr, Inhabited

/-- A tree in which nothing is known. The last level has one node. -/
def Tree.new (wide high : Nat) : Tree :=
  let rec levels : (fuel wide high first : Nat) → List (Nat × Nat) × Nat
    | 0, _, _, first => ([], first)
    | fuel + 1, wide, high, first =>
      let next := first + wide * high
      if wide ≤ 1 && high ≤ 1 then ([(first, wide)], next)
      else
        let (rest, size) := levels fuel (overUp wide 2) (overUp high 2) next
        ((first, wide) :: rest, size)
  let (own, size) := levels 64 wide high 0
  ⟨own.toArray, .replicate size 0⟩

/-- One node, whose number is no less than `low`: a 0 says that it is more, and a 1 that it is this one. It ends as soon as it is known to be
`most` or more. -/
def readNode (known : Bool) (most : Nat) : (fuel low : Nat) → StateM Bits (Nat × Bool)
  | 0, low => return (low, known)
  | fuel + 1, low =>
    if known || most ≤ low then return (low, known)
    else do if ← bit then return (low, true) else readNode known most fuel (low + 1)

/-- What is said of a block from the top of the tree down: its number, or only that it is `most` or more. -/
def readTree (tree : Tree) (x y most : Nat) : StateM Bits (Tree × Option Nat) := do
  let count := tree.levels.size
  let (nodes, low, known) ← count.foldM (init := (tree.nodes, 0, false)) fun i _ (nodes, low, _) => do
    let level := count - 1 - i
    let (first, wide) := tree.levels[level]?.getD (0, 0)
    let at_ := first + (y / 2 ^ level) * wide + x / 2 ^ level
    let own := nodes[at_]?.getD 0
    let (low, known) ← readNode (own % 2 = 1) most (most + 1) (max low (own / 2))
    return (nodes.setIfInBounds at_ (2 * low + if known then 1 else 0), low, known)
  return ({ tree with nodes }, if known then some low else none)

/-! ## The passes of a block (B.10.6, D.4, D.6) -/

/-- Whether the data of a pass are its bits as they are (table D.9). The first pass is a cleanup pass, and then each bit-plane has three. -/
def isRaw (style : BlockStyle) (pass : Nat) : Bool := style.bypasses && 10 ≤ pass && pass % 3 ≠ 0

/-- Whether data end behind a pass (tables D.8, D.9), for another reason than that the block does. -/
def isLast (style : BlockStyle) (pass : Nat) : Bool :=
  style.terminates || (style.bypasses && 9 ≤ pass && pass % 3 ≠ 1)

/-- How many passes each piece of data has, of `count` ones from a pass on (B.10.7.2). -/
def pieces (style : BlockStyle) (first count : Nat) : List Nat :=
  let (all, open_) := count.fold (init := (([] : List Nat), 0)) fun i _ (all, own) =>
    if isLast style (first + i) then ((own + 1) :: all, 0) else (all, own + 1)
  (if open_ = 0 then all else open_ :: all).reverse

/-- How many passes a block gets (table B.4). -/
def readPasses : StateM Bits Nat :=
  let rec go : (fuel count word : Nat) → StateM Bits Nat
    | 0, _, _ => return 0
    | fuel + 1, count, word => do
      let word := 2 * word + if ← bit then 1 else 0
      let is : Nat × Nat × Nat × Nat × Nat → Bool := fun (first, last, length, own, rest) =>
        length + rest = count + 1 && word / 2 ^ rest = own && first + word % 2 ^ rest ≤ last
      match Gen.passes.find? is with
      | some (first, _, _, _, rest) => return first + word % 2 ^ rest
      | none => go fuel (count + 1) word
  go 16 0 0

/-- A bit that is 1 was there, so that fewer are left. -/
theorem rest_bit (s : Bits) (h : (bit s).1 = true) : (bit s).2.rest < s.rest := by
  by_cases hleft : s.left = 0
  · by_cases hdata : s.pos < s.data.size
    · simp only [bit, Bits.rest, hleft, hdata, ↓reduceIte, ↓reduceDIte]
      split <;> omega
    · simp [bit, hleft, hdata] at h
  · simp only [bit, Bits.rest, hleft, ↓reduceIte]
    omega

/-- By how much `Lblock` grows: as many 1s as there are in front of a 0, however many these are (B.10.7.1/9). -/
def readGrowth (s : Bits) (known : Nat := 0) : Nat × Bits :=
  match _h : bit s with
  | (true, next) => readGrowth next (known + 1)
  | (false, next) => (known, next)
termination_by s.rest
decreasing_by
  have own := rest_bit s (by rw [_h])
  rwa [_h] at own

/-! ## What is known of code-blocks -/

/-- Passes whose data are one row of bytes, which can come in several packets, each as a place in the data of the tile. -/
structure Codeword where
  passes : Nat
  places : Array (Nat × Nat)
deriving Repr, Inhabited

structure Block where
  area : Area
  isIncluded : Bool := false
  /-- How many bit-planes have only 0s and no passes (B.10.5). -/
  missing : Nat := 0
  lblock : Nat := 3
  passes : Nat := 0
  words : Array Codeword := #[]
deriving Repr, Inhabited

/-- The blocks of a precinct in one of its sub-bands. -/
structure Part where
  kind : Kind
  level : Nat
  wide : Nat
  blocks : Array Block
  inclusion : Tree
  missing : Tree
deriving Inhabited

/-- A precinct, where the orders by position reach it on the reference grid (B.12.1.3), and the layer whose packet comes next. -/
structure Precinct where
  component : Nat
  level : Nat
  number : Nat
  x : Nat
  y : Nat
  next : Nat := 0
  /-- Its blocks, once a packet has something for them. -/
  parts : Option (Array Part) := none
deriving Inhabited

/-- What a packet has for a block: its sub-band, its place there, and for each piece of data how many passes and bytes it has. -/
structure Share where
  part : Nat
  block : Nat
  pieces : List (Nat × Nat)
deriving Repr, Inhabited

/-! ## One header (B.10.3 to B.10.8) -/

/-- One block in a header. The trees are taken out of the part while they change, so that nobody else holds them. -/
def readBlock (style : BlockStyle) (layer x y : Nat) (part : Part) (block : Block) : StateM Bits (Part × Block × Option (List (Nat × Nat))) := do
  let { kind, level, wide, blocks, inclusion, missing } := part
  let (inclusion, isThere) ← if block.isIncluded then pure (inclusion, ← bit)
    else do
      let (inclusion, first) ← readTree inclusion x y (layer + 1)
      pure (inclusion, first.isSome)
  if !isThere then return ({ kind, level, wide, blocks, inclusion, missing }, block, none)
  let (missing, block) ← if block.isIncluded then pure (missing, block)
    else do
      -- No sub-band has as many bit-planes (A.6.4, H-3).
      let (missing, count) ← readTree missing x y 1000
      pure (missing, { block with isIncluded := true, missing := count.getD 1000 })
  let count ← readPasses
  let lblock := block.lblock + (← modifyGet readGrowth)
  let own ← (pieces style block.passes count).mapM fun passes => return (passes, ← bits (lblock + passes.log2))
  return ({ kind, level, wide, blocks, inclusion, missing }, { block with lblock }, some own)

/-- A header, and what the packet has. Its first bit says whether that is anything. -/
def readPacketHeader (style : BlockStyle) (layer : Nat) (parts : Array Part) : StateM Bits (Array Part × Array Share) := do
  let count := parts.size
  count.foldM (init := (parts, #[])) fun i _ (parts, shares) => do
    let part := parts[i]?.getD default
    let parts := parts.setIfInBounds i default
    let blocks := part.blocks
    let part := { part with blocks := #[] }
    let (part, blocks, shares) ← blocks.size.foldM (init := (part, blocks, shares)) fun j _ (part, blocks, shares) => do
      if (← get).isOver then return (part, blocks, shares)
      let block := blocks[j]?.getD default
      let (part, block, own) ← readBlock style layer (j % part.wide) (j / part.wide) part block
      return (part, blocks.setIfInBounds j block, match own with | some pieces => shares.push { part := i, block := j, pieces } | none => shares)
    return (parts.setIfInBounds i { part with blocks }, shares)

/-- A block with the data of a piece. They belong to those before them, unless these end with the pass in front of it. -/
def Block.add (block : Block) (style : BlockStyle) (passes : Nat) (place : Nat × Nat) : Block :=
  let isNew := block.words.isEmpty || isLast style (block.passes - 1)
  let words := if isNew then block.words.push { passes, places := #[place] }
    else block.words.modify (block.words.size - 1) fun own => { passes := own.passes + passes, places := own.places.push place }
  { block with passes := block.passes + passes, words }

end Pdf.Jpeg2000
