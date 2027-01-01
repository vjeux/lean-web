import Crypto.Basic.Word
import Crypto.Kdf.Pbkdf2

/-!
# scrypt

RFC 7914: a key from a password that takes much memory. Blocks are arrays of words of 32 bits here, which RFC 7914's octet strings have with their lowest byte first (3).
-/

namespace Crypto.Scrypt

/-- The sixteen words of a block of 64 octets. -/
structure Words where
  (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 : UInt32)

/-- Four assignments of the code of 3, `x[b] ^= R(x[a] + x[d], 7)` and the three that follow. -/
@[inline] def quarter (a b c d : UInt32) : UInt32 × UInt32 × UInt32 × UInt32 :=
  let b := b ^^^ rotl32 (a + d) 7
  let c := c ^^^ rotl32 (b + a) 9
  let d := d ^^^ rotl32 (c + b) 13
  (a ^^^ rotl32 (d + c) 18, b, c, d)

/-- `n` times the two halves of the loop (3): columns, and then rows. -/
def rounds : (n : Nat) → Words → Words
  | 0, x => x
  | n + 1, x =>
    let (x0, x4, x8, x12) := quarter x.x0 x.x4 x.x8 x.x12
    let (x5, x9, x13, x1) := quarter x.x5 x.x9 x.x13 x.x1
    let (x10, x14, x2, x6) := quarter x.x10 x.x14 x.x2 x.x6
    let (x15, x3, x7, x11) := quarter x.x15 x.x3 x.x7 x.x11
    let (x0, x1, x2, x3) := quarter x0 x1 x2 x3
    let (x5, x6, x7, x4) := quarter x5 x6 x7 x4
    let (x10, x11, x8, x9) := quarter x10 x11 x8 x9
    let (x15, x12, x13, x14) := quarter x15 x12 x13 x14
    rounds n ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩

/-- Salsa20/8 Core (3) of the exclusive or of two blocks, one of them in an array. -/
def salsa (x : Words) (b : Array UInt32) (at' : Nat) : Words :=
  let w := fun i => b[at' + i]!
  let t : Words := ⟨x.x0 ^^^ w 0, x.x1 ^^^ w 1, x.x2 ^^^ w 2, x.x3 ^^^ w 3, x.x4 ^^^ w 4, x.x5 ^^^ w 5, x.x6 ^^^ w 6, x.x7 ^^^ w 7,
    x.x8 ^^^ w 8, x.x9 ^^^ w 9, x.x10 ^^^ w 10, x.x11 ^^^ w 11, x.x12 ^^^ w 12, x.x13 ^^^ w 13, x.x14 ^^^ w 14, x.x15 ^^^ w 15⟩
  let y := rounds 4 t
  ⟨y.x0 + t.x0, y.x1 + t.x1, y.x2 + t.x2, y.x3 + t.x3, y.x4 + t.x4, y.x5 + t.x5, y.x6 + t.x6, y.x7 + t.x7,
   y.x8 + t.x8, y.x9 + t.x9, y.x10 + t.x10, y.x11 + t.x11, y.x12 + t.x12, y.x13 + t.x13, y.x14 + t.x14, y.x15 + t.x15⟩

def Words.ofArray (b : Array UInt32) (at' : Nat) : Words :=
  let w := fun i => b[at' + i]!
  ⟨w 0, w 1, w 2, w 3, w 4, w 5, w 6, w 7, w 8, w 9, w 10, w 11, w 12, w 13, w 14, w 15⟩

def Words.push (x : Words) (out : Array UInt32) : Array UInt32 :=
  ((((((((((((((((out.push x.x0).push x.x1).push x.x2).push x.x3).push x.x4).push x.x5).push x.x6).push x.x7).push x.x8).push x.x9).push x.x10).push x.x11).push x.x12).push
    x.x13).push x.x14).push x.x15)

/-- The loop of scryptBlockMix (4, step 2) from Y[i] on for `n` pairs of blocks. The even ones go into the first result and the odd ones into the second, which step 3 puts one after the other. -/
def mixBlocks (b : Array UInt32) : (n i : Nat) → Words → (even odd : Array UInt32) → Array UInt32
  | 0, _, _, even, odd => even ++ odd
  | n + 1, i, x, even, odd =>
    let y := salsa x b (16 * i)
    let z := salsa y b (16 * (i + 1))
    mixBlocks b n (i + 2) z (y.push even) (z.push odd)

/-- scryptBlockMix (4) of 2 r blocks of 64 octets. -/
def blockMix (r : Nat) (b : Array UInt32) : Array UInt32 :=
  mixBlocks b r 0 (.ofArray b (16 * (2 * r - 1))) (Array.emptyWithCapacity (32 * r)) (Array.emptyWithCapacity (16 * r))

/-- V[0] to V[n - 1] (5, step 2), and what X is then. -/
def fill (r : Nat) : (n : Nat) → (x : Array UInt32) → (v : Array (Array UInt32)) → Array UInt32 × Array (Array UInt32)
  | 0, x, v => (x, v)
  | n + 1, x, v => fill r n (blockMix r x) (v.push x)

/-- The steps of 5, step 3: Integerify is the last block as a number with its lowest octet first, and N is a power of 2 below 2^64, so that two of its words say which V is taken. -/
def mix (r cost : Nat) (v : Array (Array UInt32)) : (n : Nat) → Array UInt32 → Array UInt32
  | 0, x => x
  | n + 1, x =>
    let at' := 16 * (2 * r - 1)
    let j := (x[at']!.toUInt64 ||| x[at' + 1]!.toUInt64 <<< 32).toNat % cost
    mix r cost v n (blockMix r (Array.zipWith (· ^^^ ·) x v[j]!))

/-- scryptROMix (5). -/
def roMix (r cost : Nat) (b : Array UInt32) : Array UInt32 :=
  let (x, v) := fill r cost b (Array.emptyWithCapacity cost)
  mix r cost v cost x

/-- Octets as words with the lowest octet first, and back. -/
def toWords (bytes : ByteArray) : Array UInt32 := Array.ofFn fun i : Fin (bytes.size / 4) => read32LE bytes (4 * i)
@[inherit_doc toWords] def toBytes (words : Array UInt32) : ByteArray := words.foldl push32LE .empty

/-- The parameters that there are (2, 6): N is a power of 2, larger than 1 and less than 2^(128 r / 8); r is positive, and p from 1 to ((2^32 - 1) 32)/(128 r); and the key has 1 to (2^32 - 1) 32 octets. -/
def supported (n r p length : Nat) : Bool :=
  1 < n && 2 ^ Nat.log2 n == n && 1 ≤ r && Nat.log2 n < 16 * r && 1 ≤ p && p ≤ (2 ^ 32 - 1) * 32 / (128 * r) && 1 ≤ length && length ≤ (2 ^ 32 - 1) * 32

/-- scrypt (6) of a passphrase and a salt: N, r, p and how many octets are derived. `none` for parameters that there are not. N up to 2^64 is computed as the text says; the blocks that it stands for, 128 N r octets, have to fit into memory. -/
def derive (password salt : ByteArray) (n r p length : Nat) : Option ByteArray :=
  if supported n r p length ∧ n ≤ 2 ^ 64 then do
    let b ← Pbkdf2.derive .sha256 password salt 1 (p * 128 * r)
    let mixed := (List.range p).foldl (fun all i => all ++ toBytes (roMix r n (toWords (b.extract (128 * r * i) (128 * r * (i + 1)))))) .empty
    Pbkdf2.derive .sha256 password mixed 1 length
  else none

end Crypto.Scrypt
