import Crypto.Number.Groups

/-!
# Groups modulo a prime, as texts print them

What `curve-gen` writes for each group of RFC 2409, RFC 3526 and RFC 7919: the prime in digits, its generator, and the formula that the prime comes from. Its middle has the digits of π or of e, so that whoever chose it could hide nothing
there. The formula is computed here, so that the digits can be held to it.
-/

namespace Crypto.Group

/-- The number whose digits are in a prime. -/
inductive Constant where
  | e
  | pi
deriving DecidableEq, Repr

/-- The whole parts of 2^n/k! from one on, until one is 0: their sum, and how many they are. `term` is the one for k - 1. -/
def factorials : (fuel k term : Nat) → Nat × Nat
  | 0, _, _ => (0, 0)
  | fuel + 1, k, term =>
    if term = 0 then (0, 0) else
      let (sum, count) := factorials fuel (k + 1) (term / k)
      (term + sum, count + 1)

/-- The whole parts of 2^n/(k x^k) for k, k + 2, … until one of 2^n/x^k is 0, each with the other sign than the one before it: their sum, and how many they are. `power` is the whole part of 2^n/x^k. -/
def arctangent (x : Nat) : (fuel k power : Nat) → Int × Nat
  | 0, _, _ => (0, 0)
  | fuel + 1, k, power =>
    if power = 0 then (0, 0) else
      let (rest, count) := arctangent x fuel (k + 2) (power / (x * x))
      ((power / k : Nat) - rest, count + 1)

/-- Two whole numbers that have 2^n times the constant between them. e is the sum of all 1/k!, and π is 16 arctan(1/5) - 4 arctan(1/239), which is Machin's formula, where arctan(1/x) is 1/x - 1/(3 x³) + 1/(5 x⁵) - …. A whole part is less
than 1 below its number, and what stands behind the last one is less than 2 for e and less than 1 for an arctangent, whose terms become smaller and change their signs. -/
def Constant.bounds (n : Nat) : Constant → Nat × Nat
  | .e =>
    let (sum, count) := factorials (n + 2) 1 (2 ^ n)
    (sum, sum + count + 2)
  | .pi =>
    let (a, c) := arctangent 5 (n + 2) 1 (2 ^ n / 5)
    let (b, d) := arctangent 239 (n + 2) 1 (2 ^ n / 239)
    let (own, most) := ((16 * a - 4 * b).toNat, 16 * (c + 1) + 4 * (d + 1))
    (own - most, own + most)

/-- [2^n e] or [2^n pi]: "e is the base of the natural logarithm and square brackets denote the floor operation" (RFC 7919, A). With 64 bits more both bounds say the same for every group here; where they don't, there is `none`. -/
def Constant.floor? (n : Nat) (own : Constant) : Option Nat :=
  let (low, high) := own.bounds (n + 64)
  if low / 2 ^ 64 = high / 2 ^ 64 then some (low / 2 ^ 64) else none

/-- A group as its text prints it. -/
structure Printed where
  /-- Its name: that of its section in RFC 7919. The older texts have only numbers, and Node calls the group of the number 14 `modp14`. -/
  name : String
  /-- Its number, among the groups of IKE or in TLS's registry. -/
  number : Nat
  bits : Nat
  constant : Constant
  /-- "[T]he lowest positive integer X that creates a safe prime" (RFC 7919, A). -/
  plus : Nat
  p : Nat
  /-- (p - 1)/2, where the text prints it too. -/
  half : Option Nat := none
  g : Nat

/-- p = 2^b - 2^{b-64} + {[2^{b-130} e] + X } * 2^64 - 1, or the same with pi. -/
def Printed.formula? (own : Printed) : Option Nat := do
  return 2 ^ own.bits - 2 ^ (own.bits - 64) + ((← own.constant.floor? (own.bits - 130)) + own.plus) * 2 ^ 64 - 1

/-- Whether what the text prints of a group is the same each time: the digits of the prime are those of its formula, and it has as many bits; the digits of its half are those of (p - 1)/2; and the generator has that order. -/
def Printed.isRight (own : Printed) : Bool :=
  own.formula? == some own.p && Number.len own.p = own.bits && own.half.all (· = (own.p - 1) / 2) && Nat.powMod own.g ((own.p - 1) / 2) own.p = 1

/-- Its domain parameters: "The primes in these finite field groups are all safe primes; that is, a prime p is a safe prime when q = (p-1)/2 is also prime" (RFC 7919, A). -/
def Printed.domain (own : Printed) : Domain := ⟨own.p, (own.p - 1) / 2, own.g⟩

/-- Its parameters for PKCS #3, as Node has them for `getDiffieHellman`. -/
def Printed.pkcs3 (own : Printed) : Pkcs3 := { p := own.p, g := own.g }

end Crypto.Group
