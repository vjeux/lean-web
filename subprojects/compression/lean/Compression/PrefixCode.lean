import Compression.Steady

/-!
# Prefix codes

"Prefix coding represents symbols from an a priori known alphabet by bit sequences (codes), one code for each symbol, in a manner
such that different symbols may be represented by bit sequences of different lengths, but a parser can always parse an encoded
string unambiguously symbol-by-symbol. We define a prefix code in terms of a binary tree in which the two edges descending from
each non-leaf node are labeled 0 and 1 and in which the leaf nodes correspond one-for-one with (are labeled with) the symbols of
the alphabet; then the code for a symbol is the sequence of 0's and 1's on the edges leading from the root to the leaf labeled
with that symbol" (RFC 1951 §3.2.1). RFC 7932 §3.1 says the same.

"The Huffman codes used for each alphabet in the "deflate" format have two additional rules: All codes of a given bit length have
lexicographically consecutive values, in the same order as the symbols they represent; Shorter codes lexicographically precede
longer codes." "Given this rule, we can define the Huffman code for an alphabet just by giving the bit lengths of the codes for
each symbol of the alphabet in order; this is sufficient to determine the actual codes" (RFC 1951 §3.2.2)
-/

namespace Compression

/-- The tree of a prefix code. -/
inductive Tree where
  /-- No code begins like this. -/
  | unused
  | symbol (s : Nat)
  | node (zero one : Tree)
deriving Repr, DecidableEq, Inhabited

namespace Tree

/-- The tree with one more code, unless it is taken: it is the beginning of another one, or has one as its beginning. -/
def insert (s : Nat) : (code : List Bool) → Tree → Option Tree
  | [], unused => some (symbol s)
  | [], _ => none
  | b :: bs, unused => match insert s bs unused, b with
    | some t, false => some (node t unused)
    | some t, true => some (node unused t)
    | none, _ => none
  | _ :: _, symbol _ => none
  | false :: bs, node l r => match insert s bs l with
    | some l => some (node l r)
    | none => none
  | true :: bs, node l r => match insert s bs r with
    | some r => some (node l r)
    | none => none

/-- "A parser can decode the next symbol from an encoded input stream by walking down the tree from the root, at each step
choosing the edge corresponding to the next input bit" (RFC 1951 §3.2.1). `none` where no code goes. -/
def read {ε : Type} : Tree → Reader ε (Option Nat)
  | unused => pure none
  | symbol s => pure (some s)
  | node l r => .branch l.read r.read

/-- Whether every sequence of bits begins with a code. -/
def isComplete : Tree → Bool
  | unused => false
  | symbol _ => true
  | node l r => l.isComplete && r.isComplete

end Tree

/-! ## Codes from their lengths (RFC 1951 §3.2.2) -/

/-- "Find the numerical value of the smallest code for each code length": step 2, for the lengths from `length` on, `left` of
them, where `code` is the one of the length before:

    code = 0;
    bl_count[0] = 0;
    for (bits = 1; bits <= MAX_BITS; bits++) {
        code = (code + bl_count[bits-1]) << 1;
        next_code[bits] = code;
    } -/
def smallestCodes (lengths : List Nat) : (left length code : Nat) → List Nat
  | 0, _, _ => []
  | left + 1, length, code =>
    let code := (code + if length = 1 then 0 else lengths.count (length - 1)) * 2
    code :: smallestCodes lengths left (length + 1) code

/-- The `length` lowest bits of a code, "from most- to least-significant bit". -/
def codeBits : (length code : Nat) → List Bool
  | 0, _ => []
  | length + 1, code => code.testBit length :: codeBits length code

/-- "Assign numerical values to all codes, using consecutive values for all codes of the same length with the base values
determined at step 2. Codes that are never used (which have a bit length of zero) must not be assigned a value" (RFC 1951 §3.2.2,
RFC 7932 §3.2). Gives each symbol from `s` on that has a code with its code. -/
def assignCodes (next : Array Nat) : (s : Nat) → (lengths : List Nat) → List (Nat × List Bool)
  | _, [] => []
  | s, 0 :: lengths => assignCodes next (s + 1) lengths
  | s, length :: lengths =>
    (s, codeBits length next[length]!) :: assignCodes (next.set! length (next[length]! + 1)) (s + 1) lengths

/-- The code of each symbol that has one, from the lengths of the codes of all symbols, which are at most `most`: "Note that in
the "deflate" format, the Huffman codes for the various alphabets must not exceed certain maximum code lengths" (RFC 1951 §3.2.1),
and "In the brotli format, note that the prefix codes for the various alphabets must not exceed certain maximum code lengths" (RFC
7932 §3.1). -/
def codesOf (most : Nat) (lengths : List Nat) : List (Nat × List Bool) :=
  assignCodes (0 :: smallestCodes lengths most 1 0).toArray 0 lengths

/-- The tree with several codes. -/
def Tree.insertAll : (codes : List (Nat × List Bool)) → Tree → Option Tree
  | [], t => some t
  | (s, code) :: codes, t => match t.insert s code with
    | some t => insertAll codes t
    | none => none

/-! ## Codes in which every symbol takes a bit -/

/-- A prefix code in which every symbol takes a bit at least, by the two edges of its root. -/
structure Code where
  zero : Tree
  one : Tree
deriving Repr, DecidableEq

namespace Code

/-- The code with these lengths, which are at most `most`, unless they are of more codes than there is room for. -/
def ofLengths (most : Nat) (lengths : List Nat) : Option Code :=
  match Tree.insertAll (codesOf most lengths) (.node .unused .unused) with
  | some (.node zero one) => some ⟨zero, one⟩
  | _ => none

/-- Reads a symbol, `none` where no code goes. -/
def read {ε : Type} (c : Code) : Reader ε (Option Nat) := (Tree.node c.zero c.one).read

/-- Whether every sequence of bits begins with a code. -/
def isComplete (c : Code) : Bool := c.zero.isComplete && c.one.isComplete

end Code

/-! ## Codes that use every sequence of bits -/

/-- The tree of a prefix code in which every sequence of bits begins with the code of a symbol. A single symbol takes no bits. -/
inductive Full where
  | symbol (s : Nat)
  | node (zero one : Full)
deriving Repr, DecidableEq

instance instInhabitedFull : Inhabited Full := ⟨.symbol 0⟩

/-- Reads a symbol. -/
def Full.read {ε : Type} : Full → Reader ε Nat
  | symbol s => pure s
  | node l r => .branch l.read r.read

/-- The tree as one that uses every sequence of bits, if it does. -/
def Tree.full? : Tree → Option Full
  | unused => none
  | symbol s => some (.symbol s)
  | node l r => match l.full?, r.full? with
    | some l, some r => some (.node l r)
    | _, _ => none

/-- The code with these lengths, which are at most `most`, if it uses every sequence of bits. -/
def Full.ofLengths? (most : Nat) (lengths : List Nat) : Option Full :=
  match Tree.insertAll (codesOf most lengths) .unused with
  | some t => t.full?
  | none => none

/-! ## Reading symbols is steady -/

theorem Tree.steady_read {ε : Type} (t : Tree) : (t.read : Reader ε (Option Nat)).Steady := by
  induction t with
  | unused => exact Reader.steady_pure _
  | symbol s => exact Reader.steady_pure _
  | node l r hl hr => exact Reader.steady_branch hl hr

/-- A tree with two edges takes a bit at least. -/
theorem Tree.eager_read {ε : Type} (l r : Tree) : ((node l r).read : Reader ε (Option Nat)).Eager :=
  Reader.eager_branch l.steady_read r.steady_read

theorem Full.steady_read {ε : Type} (t : Full) : (t.read : Reader ε Nat).Steady := by
  induction t with
  | symbol s => exact Reader.steady_pure _
  | node l r hl hr => exact Reader.steady_branch hl hr

theorem Code.steady_read {ε : Type} (c : Code) : (c.read : Reader ε (Option Nat)).Steady := Tree.steady_read _

theorem Code.eager_read {ε : Type} (c : Code) : (c.read : Reader ε (Option Nat)).Eager :=
  Reader.eager_branch (Tree.steady_read _) (Tree.steady_read _)

end Compression
