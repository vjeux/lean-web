import Crypto.Hash.Function
import Crypto.Number.Draws
import Crypto.Number.Modular

/-!
# Private keys and secret numbers from a generator's bits

FIPS 186-5, A.2 to A.4, and FIPS 186-4, B.1 and B.2: a number from 1 to n - 1 from a string of bits, where n is the order of a curve's base point or DSA's q. Either the string is longer than n, and the number is what
it leaves modulo n - 1; or it's as long as n, and another one is drawn when the number is too large. The string is an argument (spec 063 FR14), and the same functions say whether a key or a number is one that a
generator can give.
-/

namespace Crypto.Number

/-- The number from 1 to n - 1 of a string of `length` bits, modulo n - 1 and plus 1 (FIPS 186-5, A.4.1). "INVALID" is `none`: for n below 2, for a string that is too short, and where the numbers are not as likely as each
other: with r = 2^length mod (n - 1) the bias 2 r (n - 1 - r) / (n - 1) is above 2^(length - t), which is what the text says with ρ = r / (n - 1) and ε = 2^-t. -/
def fromLongString (length x n : Nat) (t : Nat := 64) : Option Nat :=
  let total := 2 ^ length
  let r := total % (n - 1)
  if n < 2 ∨ total ≤ n ∨ t < 64 ∨ 2 * r * (n - 1 - r) * 2 ^ t > total * (n - 1) ∨ total ≤ x then none else some (x % (n - 1) + 1)

/-- The number from 1 to n - 1 of a string of `length` bits, plus 1 (FIPS 186-5, A.4.2): `none` for one that is above n - 2. -/
def fromString (length x n : Nat) : Option Nat := if n ≤ 1 ∨ 2 ^ length ≤ n ∨ 2 ^ length ≤ x ∨ n - 2 < x then none else some (x + 1)

/-- A private key or a secret number by the first method (FIPS 186-5, A.2.1 and A.3.1; FIPS 186-4, B.1.1 and B.2.1): the generator gives a string of `length` bits, for which 64 more than n has are always enough
(`fromLongString_isSome`). -/
def byExtraBits (n : Nat) (length : Nat := len n + 64) (t : Nat := 64) : Draws (Option Nat) := return fromLongString length (← Draws.bits length) n t

/-- spec 063 FR14: with 64 bits more than n has, every string gives a number, and that is from 1 to n - 1. -/
theorem fromLongString_isSome {n x : Nat} (two : 2 ≤ n) (short : x < 2 ^ (len n + 64)) : ∃ k, fromLongString (len n + 64) x n = some k ∧ 1 ≤ k ∧ k < n := by
  have pos : 0 < n - 1 := by omega
  have below : n < 2 ^ len n := by
    unfold len
    rw [ite_eq_right (by omega)]
    exact Nat.lt_log2_self
  have total : 2 ^ (len n + 64) = 2 ^ len n * 2 ^ 64 := Nat.pow_add ..
  have large : n < 2 ^ (len n + 64) := by rw [total]; exact Nat.lt_of_lt_of_le below (Nat.le_mul_of_pos_right _ (by decide))
  have rest : 2 ^ (len n + 64) % (n - 1) < n - 1 := Nat.mod_lt _ pos
  generalize hr : 2 ^ (len n + 64) % (n - 1) = r at rest
  have bias : ¬(2 * r * (n - 1 - r) * 2 ^ 64 > 2 ^ (len n + 64) * (n - 1)) := by
    -- 4 r (m - r) is at most m^2, and so 2 r (m - r) is below m^2.
    obtain ⟨s, hs⟩ : ∃ s, n - 1 = r + s := ⟨n - 1 - r, by omega⟩
    have two_rs : 2 * r * s ≤ (r + s) * (r + s) := by
      have : (r + s) * (r + s) = r * r + 2 * r * s + s * s := by grind
      omega
    have le : 2 * r * (n - 1 - r) ≤ 2 ^ len n * (n - 1) := by
      rw [hs, Nat.add_sub_cancel_left]
      exact Nat.le_trans two_rs (Nat.mul_le_mul_right _ (by omega))
    rw [total, Nat.not_lt, Nat.mul_right_comm (2 ^ len n)]
    exact Nat.mul_le_mul_right _ le
  refine ⟨x % (n - 1) + 1, ?_, by omega, by have := Nat.mod_lt x pos; omega⟩
  unfold fromLongString
  simp only [hr]
  rw [ite_eq_right]
  rintro (h | h | h | h | h)
  · omega
  · omega
  · simp at h
  · exact bias h
  · omega

/-- The same by the second method (FIPS 186-5, A.2.2 and A.3.2; FIPS 186-4, B.1.2 and B.2.2): as many bits as n has, drawn again while the number is too large. -/
def byTesting (n : Nat) : Draws Nat := Draws.again do return fromString (len n) (← Draws.bits (len n)) n

/-- The number from 1 to n - 1 of a string b of `length` bits, which is 1 more than its remainder modulo n - 1, unless b is one of the last ones, by which some remainders would be likelier than others (see SEC 1, 3.10.3). Then, and for a
string with fewer bits than n - 1 needs, there is none. [SEC 1: 3.10.3/2, 9, 11, 12] -/
def fromWholeRounds (length b n : Nat) : Option Nat := if n ≤ 1 ∨ 2 ^ length < n - 1 ∨ 2 ^ length / (n - 1) * (n - 1) ≤ b then none else some (1 + b % (n - 1))

/-- The same from a generator's strings, another one being drawn for each that gives none (see SEC 1, 3.10.3). [SEC 1: 3.10.3/2, 8 to 10, 13] -/
def byWholeRounds (n : Nat) (length : Nat := len n) : Draws Nat := Draws.again do return fromWholeRounds length (← Draws.bits length) n

/-- Whether n can be the order of a curve for ECDSA: it has 224 bits or more (FIPS 186-5, 6.1.1, table 1, which A.2.1, A.2.2, A.3.1 and A.3.2 ask for in their first step). -/
def forEcdsa (n : Nat) : Bool := 224 ≤ len n

/-- A key pair from the generator's bits: a private key by either method, which is from 1 to n - 1, and its public key, [d]G on a curve (FIPS 186-5, A.2.1 and A.2.2) or g^x modulo p (FIPS 186-4, B.1.1 and B.1.2). `publicKey` computes that; `some
none` stands for the ERROR of an order that is too short or a string that is. The first method takes strings of `length` bits. [SEC 1: 3.2.1/1, 2; 4.1.2/3; 6.1.2/3, 6] -/
def keyPair {α : Type} (n : Nat) (isAllowed : Nat → Bool) (byTest : Bool) (publicKey : Nat → Option α) (length : Nat := len n + 64) : Draws (Option (Nat × α)) := do
  if !isAllowed n then return none
  -- [SEC 1: 3.2.1/6; 4.1.2/4; 6.1.2/4, 7]
  let d ← if byTest then some <$> byTesting n else byExtraBits n length
  -- [SEC 1: 3.2.1/3, 8; 4.1.2/4; 6.1.2/4, 7]
  return d.bind fun d => (publicKey d).map (d, ·)

/-- The least number of bits that the first method needs for a curve of NIST's, and how many the text recommends (FIPS 186-5, table A.2), by the bits of the curve's prime. -/
def outputSizes : List (Nat × Nat × Nat) := [(224, 224, 224), (256, 288, 352), (384, 384, 384), (521, 521, 521), (255, 252, 252), (448, 446, 446)]

/-- Whether a string of `length` bits is long enough for a curve over the prime with so many bits, as the table requires it or as it recommends it (FIPS 186-5, A.2.1, step 3). `none` for a curve that the table doesn't have. -/
def isLongEnough (bits length : Nat) (isRecommended : Bool := false) : Option Bool :=
  (outputSizes.lookup bits).map fun (required, recommended) => decide ((if isRecommended then recommended else required) ≤ length)

end Crypto.Number
