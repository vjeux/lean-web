import Crypto.Hash.Blake2

/-!
# Argon2

RFC 9106, version 0x13: a key from a password that takes much memory, in its three types. A block of 1,024 bytes is an array of 128 words of 64 bits, each with its lowest byte first.
-/

namespace Crypto.Argon2

/-- The types (3.1), by the numbers 0, 1 and 2. -/
inductive Kind where
  | d | i | id
deriving DecidableEq

def Kind.number : Kind → Nat
  | .d => 0
  | .i => 1
  | .id => 2

/-- The input parameters beside the password and the salt (3.1). `lanes` is p, `memory` m in kibibytes, `passes` t, and `tagLength` T. -/
structure Parameters where
  kind : Kind
  lanes : Nat
  memory : Nat
  passes : Nat
  tagLength : Nat
  /-- The secret value K and the associated data X, which are optional. -/
  secret : ByteArray := .empty
  data : ByteArray := .empty

/-- The limits of 3.1. -/
def Parameters.supported (p : Parameters) (password salt : ByteArray) : Bool :=
  let most := 2 ^ 32 - 1
  1 ≤ p.lanes && p.lanes ≤ 2 ^ 24 - 1 && 4 ≤ p.tagLength && p.tagLength ≤ most && 8 * p.lanes ≤ p.memory && p.memory ≤ most && 1 ≤ p.passes && p.passes ≤ most &&
    password.size ≤ most && salt.size ≤ most && p.secret.size ≤ most && p.data.size ≤ most

/-- H^x (3.2): BLAKE2b with a digest of `x` bytes, from 1 to 64. -/
def h (x : Nat) (a : ByteArray) : ByteArray := Blake2.final UInt64 x {} a

/-- H_0 (3.2, step 1). -/
def first (p : Parameters) (password salt : ByteArray) : ByteArray :=
  let le := ofNatLE 4
  let own := fun (s : ByteArray) => le s.size ++ s
  h 64 (le p.lanes ++ le p.tagLength ++ le p.memory ++ le p.passes ++ le 0x13 ++ le p.kind.number ++ own password ++ own salt ++ own p.secret ++ own p.data)

/-- V_2 to V_r (3.3): of each the first 32 bytes go to the output. What comes back is the last one too. -/
def more : (n : Nat) → (v output : ByteArray) → ByteArray × ByteArray
  | 0, v, output => (v, output)
  | n + 1, v, output =>
    let v := h 64 v
    more n v (output ++ v.extract 0 32)

/-- The hash function H′ with `t` bytes of output (3.3). -/
def h' (t : Nat) (a : ByteArray) : ByteArray :=
  let a := ofNatLE 4 t ++ a
  if t ≤ 64 then h t a
  else
    let r := (t + 31) / 32 - 2
    let v1 := h 64 a
    let (v, output) := more (r - 1) v1 (v1.extract 0 32)
    output ++ h (t - 32 * r) v

/-- A block of 1,024 bytes: 128 words. -/
abbrev Cell := Array UInt64

def Cell.ofBytes (bytes : ByteArray) : Cell := Array.ofFn fun i : Fin 128 => read64LE bytes (8 * i)
def Cell.bytes (b : Cell) : ByteArray := b.foldl push64LE .empty
def Cell.zero : Cell := Array.replicate 128 0
def Cell.xor (a b : Cell) : Cell := Array.zipWith (· ^^^ ·) a b

/-- a + b + 2 * trunc(a) * trunc(b) (3.6), modulo 2^64. -/
@[inline] def multiplyAdd (a b : UInt64) : UInt64 := a + b + 2 * (a &&& 0xffffffff) * (b &&& 0xffffffff)

/-- GB (3.6). -/
@[inline] def gb (a b c d : UInt64) : UInt64 × UInt64 × UInt64 × UInt64 :=
  let a := multiplyAdd a b
  let d := rotr64 (d ^^^ a) 32
  let c := multiplyAdd c d
  let b := rotr64 (b ^^^ c) 24
  let a := multiplyAdd a b
  let d := rotr64 (d ^^^ a) 16
  let c := multiplyAdd c d
  (a, rotr64 (b ^^^ c) 63, c, d)

/-- The permutation P (3.6) on the sixteen words of a block whose places `at'` gives: GB on the columns of the matrix of them, and then on its diagonals. -/
@[inline] def permute (b : Cell) (at' : Nat → Nat) : Cell :=
  let v := fun i => b[at' i]!
  let (v0, v4, v8, v12) := gb (v 0) (v 4) (v 8) (v 12)
  let (v1, v5, v9, v13) := gb (v 1) (v 5) (v 9) (v 13)
  let (v2, v6, v10, v14) := gb (v 2) (v 6) (v 10) (v 14)
  let (v3, v7, v11, v15) := gb (v 3) (v 7) (v 11) (v 15)
  let (v0, v5, v10, v15) := gb v0 v5 v10 v15
  let (v1, v6, v11, v12) := gb v1 v6 v11 v12
  let (v2, v7, v8, v13) := gb v2 v7 v8 v13
  let (v3, v4, v9, v14) := gb v3 v4 v9 v14
  let b := (((b.set! (at' 0) v0).set! (at' 1) v1).set! (at' 2) v2).set! (at' 3) v3
  let b := (((b.set! (at' 4) v4).set! (at' 5) v5).set! (at' 6) v6).set! (at' 7) v7
  let b := (((b.set! (at' 8) v8).set! (at' 9) v9).set! (at' 10) v10).set! (at' 11) v11
  (((b.set! (at' 12) v12).set! (at' 13) v13).set! (at' 14) v14).set! (at' 15) v15

/-- The compression function G (3.5): P on each row of the matrix of 8 × 8 registers of 16 bytes, then on each column, and the sum with what went in. -/
def g (x y : Cell) : Cell :=
  let r := x.xor y
  let q := (List.range 8).foldl (fun b row => permute b fun i => 16 * row + i) r
  let z := (List.range 8).foldl (fun b column => permute b fun i => 2 * column + 16 * (i / 2) + i % 2) q
  z.xor r

/-- Where a block stands that is computed: the pass r, the lane l, the slice sl, and its index in the segment. `q` is how many blocks a lane has. -/
structure Position where
  (pass lane slice index q : Nat)

/-- The values J_1 || J_2 of a segment for Argon2i (3.4.1.2): of each 128 blocks of the segment one block of addresses, G(0, G(0, Z || LE64(i) || 0)). -/
def addresses (p : Parameters) (blocks : Nat) (pass lane slice count : Nat) : Cell :=
  let z := #[pass, lane, slice, blocks, p.passes, p.kind.number].map Nat.toUInt64
  (List.range ((count + 127) / 128)).foldl (fun all i => all ++ g .zero (g .zero (z.push (i + 1).toUInt64 ++ Array.replicate 121 0))) #[]

/-- The index z of the reference block in lane l (3.4.2), for J_1 and how the lanes stand: W has the blocks of the last three segments that are finished, and for the own lane those of this segment too, without the one before. -/
def reference (at' : Position) (j1 : Nat) (sameLane : Bool) : Nat :=
  let segment := at'.q / 4
  let finished := if at'.pass = 0 then at'.slice * segment else 3 * segment
  let w := if sameLane then finished + at'.index - 1 else if at'.index = 0 then finished - 1 else finished
  let x := j1 * j1 / 2 ^ 32
  let y := w * x / 2 ^ 32
  let zz := w - 1 - y
  let start := if at'.pass = 0 ∨ at'.slice = 3 then 0 else (at'.slice + 1) * segment
  (start + zz) % at'.q

/-- The blocks of a segment from `at'.index` on, `n` of them (3.2, steps 5 and 6). `memory` has the blocks of all lanes, one lane after the other. -/
def segment (p : Parameters) (blocks : Nat) (own : Cell) : (n : Nat) → Position → Array Cell → Array Cell
  | 0, _, memory => memory
  | n + 1, at', memory =>
    let column := at'.slice * (at'.q / 4) + at'.index
    let here := at'.lane * at'.q + column
    let before := memory[at'.lane * at'.q + (column + at'.q - 1) % at'.q]!
    -- J_1 and J_2 come from the addresses, or from the block before (3.4.1.1).
    let j := if own.isEmpty then before[0]! else own[at'.index]!
    let (j1, j2) := ((j &&& 0xffffffff).toNat, (j >>> 32).toNat)
    let lane := if at'.pass = 0 ∧ at'.slice = 0 then at'.lane else j2 % p.lanes
    let z := reference at' j1 (lane == at'.lane)
    let next := g before memory[lane * at'.q + z]!
    let next := if at'.pass = 0 then next else next.xor memory[here]!
    segment p blocks own n { at' with index := at'.index + 1 } (memory.set! here next)

/-- A slice of a pass for all lanes, one after the other, which do not ask for blocks of each other's segments (3.4). -/
def slice (p : Parameters) (blocks q pass sl : Nat) (memory : Array Cell) : Array Cell :=
  let count := q / 4
  let independent := p.kind = .i ∨ (p.kind = .id ∧ pass = 0 ∧ sl < 2)
  (List.range p.lanes).foldl (fun memory lane =>
    let own := if independent then addresses p blocks pass lane sl count else #[]
    let start := if pass = 0 ∧ sl = 0 then 2 else 0
    segment p blocks own (count - start) ⟨pass, lane, sl, start, q⟩ memory) memory

/-- The memory before the first pass (3.2, steps 3 and 4): `q` blocks in each lane, of which the first two are made from H_0. -/
def firstMemory (p : Parameters) (h0 : ByteArray) (q : Nat) : Array Cell :=
  let start := fun lane => [0, 1].map fun column => Cell.ofBytes (h' 1024 (h0 ++ ofNatLE 4 column ++ ofNatLE 4 lane))
  (List.range p.lanes).foldl (fun memory lane => memory ++ (start lane).toArray ++ Array.replicate (q - 2) Cell.zero) #[]

/-- A pass over the memory (3.2, steps 5 and 6), slice by slice. -/
def onePass (p : Parameters) (q pass : Nat) (memory : Array Cell) : Array Cell :=
  (List.range 4).foldl (fun memory sl => slice p (p.lanes * q) q pass sl memory) memory

/-- How many blocks a lane has: m' / p, where m' is m rounded down to a multiple of 4 p (3.1, 3.2). -/
def Parameters.laneLength (p : Parameters) : Nat := 4 * (p.memory / (4 * p.lanes))

/-- Argon2 (3.2) of a password and a salt: a tag of T bytes; `none` outside of the limits of 3.1. -/
def derive (p : Parameters) (password salt : ByteArray) : Option ByteArray :=
  if p.supported password salt then
    let q := p.laneLength
    let memory := (List.range p.passes).foldl (fun memory pass => onePass p q pass memory) (firstMemory p (first p password salt) q)
    let c : Cell := (List.range p.lanes).foldl (fun (c : Cell) lane => c.xor memory[lane * q + q - 1]!) Cell.zero
    some (h' p.tagLength c.bytes)
  else none

end Crypto.Argon2
