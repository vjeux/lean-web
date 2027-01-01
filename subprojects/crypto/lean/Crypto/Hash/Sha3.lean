import Crypto.Basic.Bytes
import Crypto.Basic.Word

/-!
# The SHA-3 family

FIPS 202: SHA3-224, SHA3-256, SHA3-384, SHA3-512, SHAKE128 and SHAKE256.

The state of KECCAK-p[1600, 24] is an array of 5 × 5 × 64 bits. A lane, the 64 bits with the same `x` and `y`, is a word here
with the bit of `z` in the place 2^z, and the step mappings work on whole lanes. Bytes are strings of bits as in B.1: the
first bit of a byte is the least significant one, so a lane is eight bytes, the first the least significant (3.1.2).
-/

namespace Crypto.Sha3

/-- The five lanes with the same `y`, by `x`. -/
structure Plane where
  (x0 x1 x2 x3 x4 : UInt64)
deriving DecidableEq

namespace Plane

@[inline] def xor (p q : Plane) : Plane := ⟨p.x0 ^^^ q.x0, p.x1 ^^^ q.x1, p.x2 ^^^ q.x2, p.x3 ^^^ q.x3, p.x4 ^^^ q.x4⟩

def zero : Plane := ⟨0, 0, 0, 0, 0⟩

/-- What θ adds to each plane, from the parities of the columns (3.2.1, step 2): of the lane at `x`, the bit at `z` gets
C[x - 1, z] ⊕ C[x + 1, z - 1]. -/
@[inline] def d (c : Plane) : Plane :=
  ⟨c.x4 ^^^ rotl64 c.x1 1, c.x0 ^^^ rotl64 c.x2 1, c.x1 ^^^ rotl64 c.x3 1, c.x2 ^^^ rotl64 c.x4 1, c.x3 ^^^ rotl64 c.x0 1⟩

/-- χ (3.2.4), which works on each plane by itself. -/
@[inline] def chi (p : Plane) : Plane :=
  ⟨p.x0 ^^^ (~~~p.x1 &&& p.x2), p.x1 ^^^ (~~~p.x2 &&& p.x3), p.x2 ^^^ (~~~p.x3 &&& p.x4), p.x3 ^^^ (~~~p.x4 &&& p.x0),
   p.x4 ^^^ (~~~p.x0 &&& p.x1)⟩

end Plane

/-- The state, by planes. -/
structure State where
  (y0 y1 y2 y3 y4 : Plane)
deriving DecidableEq

namespace State

def zero : State := ⟨.zero, .zero, .zero, .zero, .zero⟩

/-- θ (3.2.1). -/
@[inline] def theta (a : State) : State :=
  let d := ((((a.y0.xor a.y1).xor a.y2).xor a.y3).xor a.y4).d
  ⟨a.y0.xor d, a.y1.xor d, a.y2.xor d, a.y3.xor d, a.y4.xor d⟩

/-- ρ and then π (3.2.2, 3.2.3): the lane at (x, y) is the one from ((x + 3y) mod 5, x), rotated by its offset. -/
@[inline] def rhoPi (a : State) : State :=
  ⟨⟨a.y0.x0, rotl64 a.y1.x1 44, rotl64 a.y2.x2 43, rotl64 a.y3.x3 21, rotl64 a.y4.x4 14⟩,
   ⟨rotl64 a.y0.x3 28, rotl64 a.y1.x4 20, rotl64 a.y2.x0 3, rotl64 a.y3.x1 45, rotl64 a.y4.x2 61⟩,
   ⟨rotl64 a.y0.x1 1, rotl64 a.y1.x2 6, rotl64 a.y2.x3 25, rotl64 a.y3.x4 8, rotl64 a.y4.x0 18⟩,
   ⟨rotl64 a.y0.x4 27, rotl64 a.y1.x0 36, rotl64 a.y2.x1 10, rotl64 a.y3.x2 15, rotl64 a.y4.x3 56⟩,
   ⟨rotl64 a.y0.x2 62, rotl64 a.y1.x3 55, rotl64 a.y2.x4 39, rotl64 a.y3.x0 41, rotl64 a.y4.x1 2⟩⟩

/-- χ (3.2.4). -/
@[inline] def chi (a : State) : State := ⟨a.y0.chi, a.y1.chi, a.y2.chi, a.y3.chi, a.y4.chi⟩

/-- ι (3.2.5), with the round constant. -/
@[inline] def iota (a : State) (rc : UInt64) : State := { a with y0 := { a.y0 with x0 := a.y0.x0 ^^^ rc } }

/-- The bytes of the state (3.1.3). -/
def bytes (a : State) : ByteArray :=
  let plane := fun bytes (p : Plane) =>
    push64LE (push64LE (push64LE (push64LE (push64LE bytes p.x0) p.x1) p.x2) p.x3) p.x4
  plane (plane (plane (plane (plane .empty a.y0) a.y1) a.y2) a.y3) a.y4

@[simp] theorem size_bytes (a : State) : a.bytes.size = 200 := by simp [bytes]

end State

/-- The round constants of the 24 rounds, as Algorithms 5 and 6 of 3.2.5 give them (`Crypto.Test.Tables.round_constants`). -/
def roundConstants : List UInt64 := [
  0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000, 0x000000000000808b, 0x0000000080000001,
  0x8000000080008081, 0x8000000000008009, 0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
  0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003, 0x8000000000008002, 0x8000000000000080,
  0x000000000000800a, 0x800000008000000a, 0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]

/-- KECCAK-p[1600, 24] (3.3). -/
def permute (a : State) : State := roundConstants.foldl (fun a rc => a.theta.rhoPi.chi.iota rc) a

/-- The state with the block of `rate` bytes at a place added to it (4, step 6). -/
def absorb (a : State) (padded : ByteArray) (start rate : Nat) : State :=
  let l := fun i => if 8 * i < rate then read64LE padded (start + 8 * i) else 0
  ⟨a.y0.xor ⟨l 0, l 1, l 2, l 3, l 4⟩, a.y1.xor ⟨l 5, l 6, l 7, l 8, l 9⟩, a.y2.xor ⟨l 10, l 11, l 12, l 13, l 14⟩,
   a.y3.xor ⟨l 15, l 16, l 17, l 18, l 19⟩, a.y4.xor ⟨l 20, l 21, l 22, l 23, l 24⟩⟩

/-- The state after `n` blocks, the first at a place in the padded message (4, step 6). -/
def absorbAll (padded : ByteArray) (rate : Nat) : (n start : Nat) → State → State
  | 0, _, a => a
  | n + 1, start, a => absorbAll padded rate n (start + rate) (permute (absorb a padded start rate))

/-- The first `rate` bytes of this state and of the `n` that come after it, one permutation after the other
(4, steps 7 to 10). -/
def squeeze (rate : Nat) : (n : Nat) → State → ByteArray → ByteArray
  | 0, a, output => output ++ a.bytes.extract 0 rate
  | n + 1, a, output => squeeze rate n (permute a) (output ++ a.bytes.extract 0 rate)

/-- What tells the functions apart: bits after the message, as a number with the first bit the least significant. -/
structure Suffix where
  (value bits : Nat)

/-- 01, for the hash functions (6.1). -/
def Suffix.hash : Suffix := ⟨0b10, 2⟩

/-- 1111, for the extendable-output functions (6.2). -/
def Suffix.xof : Suffix := ⟨0b1111, 4⟩

/-- 00, for cSHAKE and what is made of it (SP 800-185, 3.3). -/
def Suffix.custom : Suffix := ⟨0b00, 2⟩

/-- 11, for the two functions of 6.3. -/
def Suffix.raw : Suffix := ⟨0b11, 2⟩

/-- No bits: KECCAK[c] of a message by itself (5.2), which Node has as `keccak-224` to `keccak-512`. -/
def Suffix.none : Suffix := ⟨0, 0⟩

/-- The first `length` bits of a message, which has as many, its suffix, and the padding (5.1): a bit 1, the fewest bits 0 that make
whole blocks of `rate` bytes, and a bit 1. -/
def pad (rate : Nat) (message : ByteArray) (length : Nat) (suffix : Suffix) : ByteArray :=
  let whole := length / 8
  let part := length % 8
  -- What is left of the message, with the suffix and the first bit 1: the bits of one byte or two.
  let tail := (if part = 0 then 0 else message[whole]!.toNat % 2 ^ part) + (suffix.value + 2 ^ suffix.bits) * 2 ^ part
  let size := ((length + suffix.bits + 1) / (8 * rate) + 1) * rate
  tabulate size fun i =>
    let byte :=
      if i < whole then message[i]! else if i = whole then tail.toUInt8 else if i = whole + 1 then (tail / 256).toUInt8 else 0
    if i + 1 = size then byte ||| 0x80 else byte

/-- KECCAK[c](N, d) (5.2), where N is a message of `length` bits with its suffix and the rate is `rate` bytes: `d` bits, in as many
bytes as they need. In a byte that is not whole they are the least significant ones, and the others are 0 (B.1, Algorithm 11). -/
def keccak (rate : Nat) (suffix : Suffix) (message : ByteArray) (length d : Nat) : ByteArray :=
  let padded := pad rate message length suffix
  let a := absorbAll padded rate (padded.size / rate) 0 .zero
  let output := squeeze rate ((d - 1) / (8 * rate)) a .empty
  let whole := output.extract 0 (d / 8)
  if d % 8 = 0 then whole else whole.push (output[d / 8]! % (1 <<< (d % 8).toUInt8))

/-- SHA3-224, SHA3-256, SHA3-384 and SHA3-512 (6.1): a digest of `size` bytes, with a capacity of twice as many. -/
def digest (size : Nat) (message : ByteArray) (length : Nat := 8 * message.size) : ByteArray :=
  keccak (200 - 2 * size) .hash message length (8 * size)

/-- SHAKE128(M, d) (6.2): the first `d` bits of its output. -/
def shake128 (message : ByteArray) (d : Nat) (length : Nat := 8 * message.size) : ByteArray :=
  keccak 168 .xof message length d

/-- RawSHAKE128(J, d), and RawSHAKE256(J, d) for the rate of 136 bytes (6.3): the first `d` bits for an input of `length` bits. -/
def rawShake (rate : Nat) (j : ByteArray) (d : Nat) (length : Nat := 8 * j.size) : ByteArray :=
  keccak rate .raw j length d

/-- SHAKE256(M, d) (6.2): the first `d` bits of its output. -/
def shake256 (message : ByteArray) (d : Nat) (length : Nat := 8 * message.size) : ByteArray :=
  keccak 136 .xof message length d

/-! ## Sizes -/

theorem size_squeeze {rate : Nat} (h : rate ≤ 200) (n : Nat) (a : State) (output : ByteArray) :
    (squeeze rate n a output).size = output.size + (n + 1) * rate := by
  induction n generalizing a output with
  | zero => simp [squeeze, Nat.min_eq_left h]
  | succ n ih => simp [squeeze, ih, Nat.min_eq_left h, Nat.succ_mul]; omega

@[simp] theorem size_keccak {rate : Nat} (h : 0 < rate) (h' : rate ≤ 200) (suffix : Suffix) (message : ByteArray)
    (length d : Nat) : (keccak rate suffix message length d).size = (d + 7) / 8 := by
  have enough : d / 8 ≤ ((d - 1) / (8 * rate) + 1) * rate := by
    have := Nat.lt_div_mul_add (a := d - 1) (b := 8 * rate) (by omega)
    rw [Nat.succ_mul]
    rw [Nat.mul_left_comm] at this
    omega
  simp only [keccak]
  split
  · simp [size_squeeze h', Nat.min_eq_left enough]
    omega
  · simp [size_squeeze h', Nat.min_eq_left enough]
    omega

theorem size_digest {size : Nat} (h : size < 100) (message : ByteArray) (length : Nat) :
    (digest size message length).size = size := by
  rw [digest, size_keccak (by omega) (by omega)]
  omega

end Crypto.Sha3
