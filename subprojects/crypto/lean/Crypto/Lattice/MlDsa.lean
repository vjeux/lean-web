import Crypto.Lattice.Bits
import Crypto.Lattice.Sample
import Crypto.Lattice.Vectors

/-!
# ML-DSA

FIPS 204: the signatures of module lattices with q = 8380417 and n = 256, in its three parameter sets, with a context. NIST's list of
potential corrections (of Jul 31 2026) changes two things that an implementation can see: a context that is too long makes
verification false, and not an error; and a bound on the rounds of signing, if there is one, is at least 821. What is random is an
argument (spec 063 FR14): ξ for the keys, and rnd for a signature, where 32 zeros make the deterministic variant.

The other corrections change words and not what is computed: names of variables in the text around the algorithms (FIPS 204, corrections 2, 5, 6, 7 and 8), links and
fonts (FIPS 204, corrections 3 and 4), and the estimates of how many rounds signing takes, in Table 1 and Appendix C (FIPS 204, correction 12).
-/

namespace Crypto.MlDsa

open Lattice (all? concat pack part unpack)

/-- The modulus, 2^23 - 2^13 + 1 (2.3). -/
abbrev q : Nat := 8380417

/-- A polynomial of R_q, or an element of T_q (2.4.1). -/
abbrev Poly := Lattice.Poly q

/-- How many bits of t the public key leaves out (4, Table 1). -/
def d : Nat := 13

/-- A parameter set (4, Table 1). -/
structure Params where
  (k l eta tau lambda gamma1 gamma2 omega : Nat)

def mlDsa44 : Params := ⟨4, 4, 2, 39, 128, 2 ^ 17, (q - 1) / 88, 80⟩
def mlDsa65 : Params := ⟨6, 5, 4, 49, 192, 2 ^ 19, (q - 1) / 32, 55⟩
def mlDsa87 : Params := ⟨8, 7, 2, 60, 256, 2 ^ 19, (q - 1) / 32, 75⟩

/-- β = τ η (Table 1). -/
def Params.beta (P : Params) : Nat := P.tau * P.eta

/-! ## Numbers (2.3) -/

/-- The number of digits of a positive number in base 2. -/
def bitlen (a : Nat) : Nat := a.log2 + 1

/-- m mod± α: the number from -⌈α/2⌉ + 1 to ⌊α/2⌋ that is m modulo α. -/
def modPm (m α : Nat) : Int := if m % α ≤ α / 2 then (m % α : Nat) else (m % α : Nat) - (α : Int)

/-- |x mod± q|. -/
def size (x : Field q) : Nat := min x.val (q - x.val)

/-- Whether ‖w‖∞ is below a bound. -/
def isBelow {n : Nat} (bound : Nat) (w : Vector Poly n) : Bool := w.all fun f => f.all fun x => size x < bound

/-! ## Bytes (7.1)

SimpleBitPack and SimpleBitUnpack (Algorithms 16 and 18) for b are `pack` and `unpack` with bitlen b bits. -/

/-- BitPack(w, a, b) (Algorithm 17), of coefficients from -a to b. -/
def bitPack (a b : Nat) (w : Poly) : ByteArray :=
  let top : Field q := b
  pack (bitlen (a + b)) (w.map fun x => (top - x).val)

/-- BitUnpack(v, a, b) (Algorithm 19). -/
def bitUnpack (a b : Nat) (v : ByteArray) : Poly :=
  let top : Field q := b
  (unpack (bitlen (a + b)) v).map fun (x : Nat) => top - (x : Field q)

/-- The coefficients of a hint: 256 bits for each polynomial. -/
abbrev Hint (k : Nat) := Vector (Vector Bool 256) k

/-- The places of the bits that are 1. -/
def places (h : Vector Bool 256) : List Nat := (List.range 256).filter fun j => h.getD j false

/-- How many places there are up to the end of each list, from `index` on (Algorithm 20, step 10). -/
def ends : (index : Nat) → List (List Nat) → List Nat
  | _, [] => []
  | index, l :: rest => (index + l.length) :: ends (index + l.length) rest

/-- Numbers below 256 as bytes. -/
def bytesOf (l : List Nat) : ByteArray := ⟨(l.map Nat.toUInt8).toArray⟩

/-- How many bits of a hint are 1. -/
def ones {k : Nat} (h : Hint k) : Nat := (h.toList.map places).flatten.length

/-- HintBitPack (Algorithm 20): the places of all polynomials, zeros up to ω bytes, and for each polynomial how many places there are up
to its end. -/
def hintPack {k : Nat} (omega : Nat) (h : Hint k) : ByteArray :=
  let lists := h.toList.map places
  let all := lists.flatten
  bytesOf (all ++ List.replicate (omega - all.length) 0 ++ ends 0 lists)

/-- Whether each number is below the next one. -/
def increasing : List Nat → Bool
  | a :: b :: rest => a < b && increasing (b :: rest)
  | _ => true

/-- The loop of HintBitUnpack (Algorithm 21, steps 3 to 15) for the ends that are left, from the place `index` on. -/
def hintUnpackFrom (omega : Nat) (y : ByteArray) : (ends : List Nat) → (index : Nat) → Option (List (List Nat) × Nat)
  | [], index => some ([], index)
  | stop :: ends, index =>
    if stop < index ∨ omega < stop then none else
      let here := (List.range (stop - index)).map fun j => y[index + j]!.toNat
      if increasing here then (hintUnpackFrom omega y ends stop).map fun (rest, last) => (here :: rest, last) else none

/-- HintBitUnpack (Algorithm 21). `none` for bytes that no hint has: ends that go back or past ω, places that do not grow, or bytes after
the last place that are not 0. -/
def hintUnpack (k omega : Nat) (y : ByteArray) : Option (Hint k) := do
  let (lists, last) ← hintUnpackFrom omega y ((List.range k).map fun i => y[omega + i]!.toNat) 0
  if (List.range (omega - last)).all fun j => y[last + j]! = 0 then
    return Vector.ofFn fun i => let here := lists.getD i.val []; Vector.ofFn fun j => here.contains j.val
  else none

/-! ## Sampling (7.3) -/

/-- H(str, ℓ) = SHAKE256(str, 8 ℓ) (3.7). -/
def H (str : ByteArray) (l : Nat) : ByteArray := Sha3.shake256 str (8 * l)

/-- RejNTTPoly (Algorithm 30) with CoeffFromThreeBytes (Algorithm 14), over 3 bytes at a time of a block of SHAKE128's output. -/
def takeThree (block : ByteArray) : (n i : Nat) → Array (Field q) → Array (Field q)
  | 0, _, a => a
  | n + 1, i, a =>
    let z := block[i]!.toNat + 2 ^ 8 * block[i + 1]!.toNat + 2 ^ 16 * (block[i + 2]!.toNat % 128)
    takeThree block n (i + 3) (if h : z < q then if a.size < 256 then a.push ⟨z, h⟩ else a else a)

/-- 256 numbers, once there are as many. -/
def whole (a : Array (Field q)) : Option Poly := if h : a.size = 256 then some ⟨a, h⟩ else none

def rejNttPoly (rho : ByteArray) : Option Poly :=
  Lattice.sample 168 rho (fun block a => takeThree block 56 0 a) whole (Array.mkEmpty 256)

/-- CoeffFromHalfByte (Algorithm 15), for η = 2 and η = 4. -/
def fromHalfByte (eta b : Nat) : Option (Field q) :=
  if eta = 2 ∧ b < 15 then some ((2 : Field q) - ((b % 5 : Nat) : Field q))
  else if eta = 4 ∧ b < 9 then some ((4 : Field q) - (b : Field q))
  else none

/-- A coefficient more, if there is one and there are not 256 yet. -/
def pushed (a : Array (Field q)) : Option (Field q) → Array (Field q)
  | some z => if a.size < 256 then a.push z else a
  | none => a

/-- RejBoundedPoly (Algorithm 31), over a block of SHAKE256's output. -/
def takeHalves (eta : Nat) (block : ByteArray) : (n i : Nat) → Array (Field q) → Array (Field q)
  | 0, _, a => a
  | n + 1, i, a =>
    let z := block[i]!.toNat
    takeHalves eta block n (i + 1) (pushed (pushed a (fromHalfByte eta (z % 16))) (fromHalfByte eta (z / 16)))

def rejBoundedPoly (eta : Nat) (rho : ByteArray) : Option Poly :=
  Lattice.sample 136 rho (fun block a => takeHalves eta block 136 0 a) whole (Array.mkEmpty 256)

/-- Where SampleInBall is: the bits h for the signs once they are read, the polynomial c, and the next i. -/
structure Ball where
  signs : Option Nat
  c : Poly
  i : Nat

/-- One byte j (Algorithm 29, steps 7 to 12): more than i, it is left out; otherwise c_i takes the value of c_j, and c_j the next sign. -/
def Ball.next (tau signs : Nat) (s : Ball) (j : Nat) : Ball :=
  if s.i < 256 ∧ j ≤ s.i then
    let sign : Field q := if signs >>> (s.i + tau - 256) % 2 = 1 then -1 else 1
    { s with c := (s.c.setIfInBounds s.i (s.c.at j)).setIfInBounds j sign, i := s.i + 1 }
  else s

def Ball.take (tau signs : Nat) (block : ByteArray) : (n i : Nat) → Ball → Ball
  | 0, _, s => s
  | n + 1, i, s => Ball.take tau signs block n (i + 1) (s.next tau signs block[i]!.toNat)

/-- SampleInBall (Algorithm 29): a polynomial with τ coefficients 1 or -1, and zeros. The first 8 bytes are the signs. -/
def sampleInBall (tau : Nat) (rho : ByteArray) : Option Poly :=
  Lattice.sample 136 rho
    (fun block (s : Ball) => match s.signs with
      | none => let signs := toNatLE (block.extract 0 8); Ball.take tau signs block 128 8 { s with signs := some signs }
      | some signs => Ball.take tau signs block 136 0 s)
    (fun s => if s.i = 256 then some s.c else none) ⟨none, .zero, 256 - tau⟩

/-- ExpandA (Algorithm 32): Â[r, s] is RejNTTPoly(ρ ‖ s ‖ r). -/
def expandA (P : Params) (rho : ByteArray) : Option (Vector (Vector Poly P.l) P.k) :=
  all? fun r => all? fun s => rejNttPoly ((rho.push s.val.toUInt8).push r.val.toUInt8)

/-- ExpandS (Algorithm 33): the vectors s₁ and s₂. -/
def expandS (P : Params) (rho : ByteArray) : Option (Vector Poly P.l × Vector Poly P.k) := do
  let s1 ← all? fun r : Fin P.l => rejBoundedPoly P.eta (rho ++ ofNatLE 2 r.val)
  let s2 ← all? fun r : Fin P.k => rejBoundedPoly P.eta (rho ++ ofNatLE 2 (r.val + P.l))
  return (s1, s2)

/-- ExpandMask (Algorithm 34): the vector y, from the counter κ on. -/
def expandMask (P : Params) (rho : ByteArray) (kappa : Nat) : Vector Poly P.l :=
  Vector.ofFn fun r => bitUnpack (P.gamma1 - 1) P.gamma1 (H (rho ++ ofNatLE 2 (kappa + r.val)) (32 * (1 + bitlen (P.gamma1 - 1))))

/-! ## High and low bits, and hints (7.4) -/

/-- Power2Round (Algorithm 35): r₁ and r₀ with r = r₁ 2^d + r₀. -/
def power2Round (r : Field q) : Int × Int := let r0 := modPm r.val (2 ^ d); ((r.val - r0) / 2 ^ d, r0)

/-- Decompose (Algorithm 36): r₁ and r₀ with r = r₁ (2 γ₂) + r₀ modulo q. -/
def decompose (gamma2 : Nat) (r : Field q) : Int × Int :=
  let r0 := modPm r.val (2 * gamma2)
  if r.val - r0 = q - 1 then (0, r0 - 1) else ((r.val - r0) / (2 * gamma2), r0)

/-- HighBits (Algorithm 37), which is never negative, and LowBits (Algorithm 38). -/
def highBits (gamma2 : Nat) (r : Field q) : Nat := (decompose gamma2 r).1.toNat
def lowBits (gamma2 : Nat) (r : Field q) : Int := (decompose gamma2 r).2

/-- MakeHint (Algorithm 39). -/
def makeHint (gamma2 : Nat) (z r : Field q) : Bool := highBits gamma2 r != highBits gamma2 (r + z)

/-- UseHint (Algorithm 40): a number below (q - 1) / (2 γ₂) (FIPS 204, correction 11). -/
def useHint (gamma2 : Nat) (h : Bool) (r : Field q) : Nat :=
  let m := (q - 1) / (2 * gamma2)
  let (r1, r0) := decompose gamma2 r
  if h ∧ 0 < r0 then ((r1 + 1) % m).toNat else if h ∧ r0 ≤ 0 then ((r1 - 1) % m).toNat else r1.toNat

/-! ## The number-theoretic transform (7.5) -/

/-- BitRev_8 (Algorithm 43): the 8 bits of a number, in the other order. -/
def bitRev8 (i : Nat) : Nat := (List.range 8).foldl (fun r j => 2 * r + (i >>> j) % 2) 0

/-- It is the text's: the bits of a byte in the other order, as a number. -/
theorem bitRev8_eq : ∀ m < 256, bitRev8 m = Lattice.bitsToInteger (Lattice.integerToBits m 8).reverse := by decide +kernel

/-- 1753 is a 512th root of 1 modulo q (2.5, 7.5): its 256th power is -1. -/
theorem root_of_unity : (1753 : Field q) ^ 256 = -1 := by decide +kernel

/-- ζ^BitRev_8(i) modulo q, with ζ = 1753 (7.5; Appendix B). -/
def zetas : Vector (Field q) 256 := Vector.ofFn fun i => (1753 : Field q) ^ bitRev8 i.val

def zeta (i : Nat) : Field q := zetas.getD i 0

/-- NTT (Algorithm 41), whose value at each place is that of the polynomial at one power of ζ (FIPS 204, correction 1). -/
def ntt (w : Poly) : Poly := Lattice.transform zeta [128, 64, 32, 16, 8, 4, 2, 1] w

/-- NTT⁻¹ (Algorithm 42); 8347681 is the inverse of 256 (step 21). -/
def nttInverse (w : Poly) : Poly := (Lattice.inverse zeta [1, 2, 4, 8, 16, 32, 64, 128] w).scale 8347681

/-- MultiplyNTT (Algorithm 45). -/
def multiply (a b : Poly) : Poly := Vector.ofFn fun i => a[i] * b[i]

/-- Σ a[j] ∘ b[j], for the products of a matrix and a vector (Algorithm 48). -/
def dot {n : Nat} (a b : Vector Poly n) : Poly := Lattice.Poly.sum n fun j => multiply (a.poly j) (b.poly j)

/-- NTT⁻¹(Â ∘ v̂). -/
def product {k l : Nat} (A : Vector (Vector Poly l) k) (v : Vector Poly l) : Vector Poly k := Vector.ofFn fun i => nttInverse (dot A[i] v)

/-- NTT⁻¹(ĉ ∘ v̂) (Algorithm 47). -/
def times {n : Nat} (c : Poly) (v : Vector Poly n) : Vector Poly n := v.map fun f => nttInverse (multiply c f)

def plus {n : Nat} (a b : Vector Poly n) : Vector Poly n := Vector.ofFn fun i => a[i].add b[i]
def minus {n : Nat} (a b : Vector Poly n) : Vector Poly n := Vector.ofFn fun i => a[i].sub b[i]

/-! ## Keys (6.1, 7.2) -/

/-- The lengths of keys and signatures (4, Table 2; Algorithms 22, 24 and 26). -/
def Params.publicKeySize (P : Params) : Nat := 32 + 320 * P.k
def Params.secretSize (P : Params) : Nat := 32 * bitlen (2 * P.eta)
def Params.privateKeySize (P : Params) : Nat := 128 + P.secretSize * (P.l + P.k) + 32 * d * P.k
def Params.responseSize (P : Params) : Nat := 32 * (1 + bitlen (P.gamma1 - 1))
def Params.signatureSize (P : Params) : Nat := P.lambda / 4 + P.responseSize * P.l + P.omega + P.k

/-- They are those of Table 2: the private key, the public key and the signature. -/
theorem sizes_eq : [mlDsa44, mlDsa65, mlDsa87].map (fun P => (P.privateKeySize, P.publicKeySize, P.signatureSize)) =
    [(2560, 1312, 2420), (4032, 1952, 3309), (4896, 2592, 4627)] := by decide +kernel

/-- What a private key has (Algorithm 25). -/
structure Secret (P : Params) where
  (rho key tr : ByteArray)
  s1 : Vector Poly P.l
  (s2 t0 : Vector Poly P.k)

/-- skEncode (Algorithm 24). -/
def Secret.encode {P : Params} (s : Secret P) : ByteArray :=
  s.rho ++ s.key ++ s.tr ++ concat (s.s1.map (bitPack P.eta P.eta)) ++ concat (s.s2.map (bitPack P.eta P.eta)) ++
    concat (s.t0.map (bitPack (2 ^ (d - 1) - 1) (2 ^ (d - 1))))

/-- skDecode (Algorithm 25). `none` for another length, and where s₁ or s₂ has a coefficient outside -η to η: a malformed key, for which the
text says no more than that it must not come here. -/
def Secret.decode (P : Params) (sk : ByteArray) : Option (Secret P) :=
  let short := fun (start i : Nat) => bitUnpack P.eta P.eta (part (sk.extract start sk.size) P.secretSize i)
  let s1 : Vector Poly P.l := Vector.ofFn fun i => short 128 i.val
  let s2 : Vector Poly P.k := Vector.ofFn fun i => short (128 + P.secretSize * P.l) i.val
  let rest := sk.extract (128 + P.secretSize * (P.l + P.k)) sk.size
  if sk.size = P.privateKeySize ∧ isBelow (P.eta + 1) s1 ∧ isBelow (P.eta + 1) s2 then
    some ⟨sk.extract 0 32, sk.extract 32 64, sk.extract 64 128, s1, s2,
      Vector.ofFn fun i => bitUnpack (2 ^ (d - 1) - 1) (2 ^ (d - 1)) (part rest (32 * d) i.val)⟩
  else none

/-- pkEncode (Algorithm 22), of t₁ with 10 bits a coefficient. -/
def publicEncode {k : Nat} (rho : ByteArray) (t1 : Vector (Vector Nat 256) k) : ByteArray := rho ++ concat (t1.map (pack 10))

/-- ML-DSA.KeyGen (Algorithms 1 and 6) from the random ξ of 32 bytes: the public key and the private key. -/
def keyGen (P : Params) (xi : ByteArray) : Option (ByteArray × ByteArray) := do
  if xi.size = 32 then
    let seeds := H ((xi.push P.k.toUInt8).push P.l.toUInt8) 128
    let rho := seeds.extract 0 32
    let A ← expandA P rho
    let (s1, s2) ← expandS P (seeds.extract 32 96)
    let t := plus (product A (s1.map ntt)) s2
    let pk := publicEncode rho (t.map fun f => f.map fun x => (power2Round x).1.toNat)
    let t0 := t.map fun f => f.map fun x => ((power2Round x).2 : Field q)
    return (pk, (Secret.mk (P := P) rho (seeds.extract 96 128) (H pk 64) s1 s2 t0).encode)
  else none

/-- The public key of a private one: t = A s₁ + s₂ and its two parts, as key generation has them (Algorithm 6, lines 5 to 9). `none` where the key has another t₀ or another tr than these: then it is not one that key generation gives, which
"would not be detected by implementations that do not regenerate the public key from the private key or, when they do, they neglect to check consistency of tr and t_0" (RFC 9881, C.4). -/
def publicKeyOf? (P : Params) (sk : ByteArray) : Option ByteArray := do
  let own ← Secret.decode P sk
  let t := plus (product (← expandA P own.rho) (own.s1.map ntt)) own.s2
  let pk := publicEncode own.rho (t.map fun f => f.map fun x => (power2Round x).1.toNat)
  let t0 : Vector Poly P.k := t.map fun f => f.map fun x => ((power2Round x).2 : Field q)
  guard (own.t0 == t0 && own.tr == H pk 64)
  return pk

/-! ## Signing (5.2, 6.2) -/

/-- w1Encode (Algorithm 28). -/
def w1Encode {k : Nat} (gamma2 : Nat) (w1 : Vector (Vector Nat 256) k) : ByteArray :=
  concat (w1.map (pack (bitlen ((q - 1) / (2 * gamma2) - 1))))

/-- A round of signing (Algorithm 7, steps 11 to 30): `some none` when it is rejected. -/
def attempt (P : Params) (A : Vector (Vector Poly P.l) P.k) (s1 : Vector Poly P.l) (s2 t0 : Vector Poly P.k) (mu rho : ByteArray)
    (kappa : Nat) : Option (Option ByteArray) := do
  let y := expandMask P rho kappa
  let w := product A (y.map ntt)
  let commitment := H (mu ++ w1Encode P.gamma2 (w.map fun f => f.map (highBits P.gamma2))) (P.lambda / 4)
  let c := ntt (← sampleInBall P.tau commitment)
  let z := plus y (times c s1)
  let r := minus w (times c s2)
  if ¬isBelow (P.gamma1 - P.beta) z ∨ ¬r.all fun f => f.all fun x => (lowBits P.gamma2 x).natAbs < P.gamma2 - P.beta then return none
  let ct0 := times c t0
  let h : Hint P.k := Vector.ofFn fun i => Vector.ofFn fun j => makeHint P.gamma2 (-(ct0[i][j])) (r[i][j] + ct0[i][j])
  if ¬isBelow P.gamma2 ct0 ∨ P.omega < ones h then return none
  return some (commitment ++ concat (z.map (bitPack (P.gamma1 - 1) P.gamma1)) ++ hintPack P.omega h)

/-- The loop of signing (Algorithm 7, steps 8 to 32). The counter κ has 16 bits, and grows by ℓ each time: after 2^16 rounds it would be
0 again, and all that follows the same, so the loop ends in 2^16 rounds or never. -/
def rounds (P : Params) (attempt : Nat → Option (Option ByteArray)) : (n kappa : Nat) → Option ByteArray
  | 0, _ => none
  | n + 1, kappa => (attempt kappa).bind fun
    | some signature => some signature
    | none => rounds P attempt n (kappa + P.l)

/-- The message representative μ = H(tr ‖ M', 64) (Algorithm 7, step 6), of an M' of `length` bits. -/
def representative (tr message : ByteArray) (length : Nat := 8 * message.size) : ByteArray :=
  Sha3.shake256 (tr ++ message) (8 * 64) (8 * tr.size + length)

/-- ML-DSA.Sign_internal (Algorithm 7) from μ on, which can be computed elsewhere, with the random or zero rnd of 32 bytes. -/
def signRepresentative (P : Params) (secret : Secret P) (mu rnd : ByteArray) : Option ByteArray := do
  if mu.size = 64 ∧ rnd.size = 32 then
    let A ← expandA P secret.rho
    let rho := H (secret.key ++ rnd ++ mu) 64
    rounds P (attempt P A (secret.s1.map ntt) (secret.s2.map ntt) (secret.t0.map ntt) mu rho) (2 ^ 16) 0
  else none

/-- What goes in front of a message with a context (Algorithm 2, step 10; Algorithm 3, step 5): 0, the context's length, and the context. -/
def header (context : ByteArray) : ByteArray := (ByteArray.empty.push 0).push context.size.toUInt8 ++ context

/-- ML-DSA.Sign (Algorithm 2) of a message of `length` bits. `none` for a context of more than 255 bytes and for a malformed key. -/
def sign (P : Params) (sk message context rnd : ByteArray) (length : Nat := 8 * message.size) : Option ByteArray := do
  if context.size ≤ 255 then
    let secret ← Secret.decode P sk
    signRepresentative P secret (representative secret.tr (header context ++ message) (8 * (header context).size + length)) rnd
  else none

/-! ## Verifying (5.3, 6.3) -/

/-- ML-DSA.Verify_internal (Algorithm 8) from μ on. False for a key or a signature of another length, and for a μ of another length than the
64 bytes of step 7. -/
def verifyRepresentative (P : Params) (pk mu signature : ByteArray) : Bool :=
  mu.size = 64 ∧ pk.size = P.publicKeySize ∧ signature.size = P.signatureSize ∧ (do
    let commitment := signature.extract 0 (P.lambda / 4)
    let responses := signature.extract (P.lambda / 4) signature.size
    let z : Vector Poly P.l := Vector.ofFn fun i => bitUnpack (P.gamma1 - 1) P.gamma1 (part responses P.responseSize i.val)
    let h ← hintUnpack P.k P.omega (signature.extract (P.lambda / 4 + P.responseSize * P.l) signature.size)
    let A ← expandA P (pk.extract 0 32)
    let c := ntt (← sampleInBall P.tau commitment)
    let t1 : Vector Poly P.k := Vector.ofFn fun i =>
      (unpack 10 (part (pk.extract 32 pk.size) 320 i.val)).map fun (x : Nat) => ((x * 2 ^ d : Nat) : Field q)
    let w := minus (product A (z.map ntt)) (times c (t1.map ntt))
    let w1 : Vector (Vector Nat 256) P.k := Vector.ofFn fun i => Vector.ofFn fun j => useHint P.gamma2 h[i][j] w[i][j]
    return isBelow (P.gamma1 - P.beta) z && commitment == H (mu ++ w1Encode P.gamma2 w1) (P.lambda / 4) : Option Bool) = some true

/-- ML-DSA.Verify (Algorithm 3) of a message of `length` bits. False for a context of more than 255 bytes (FIPS 204, correction 10). -/
def verify (P : Params) (pk message context signature : ByteArray) (length : Nat := 8 * message.size) : Bool :=
  context.size ≤ 255 ∧ verifyRepresentative P pk
    (representative (H pk 64) (header context ++ message) (8 * (header context).size + length)) signature

/-! ## Montgomery's reduction (Appendix A)

A way to compute products modulo q without a division, which nothing here needs. -/

/-- MontgomeryReduce (Algorithm 49). In step 2 it's the number from -2^31 to 2^31 - 1 that counts, as in the reference implementation (FIPS 204, correction 9). -/
def montgomeryReduce (a : Int) : Int := (a - (a * 58728449).bmod (2 ^ 32) * q) / 2 ^ 32

/-- spec 063 FR7: what it gives times 2^32 is the input modulo q, and it is smaller than q, for each input smaller than 2^31 q. -/
theorem montgomeryReduce_eq {a : Int} (h : a.natAbs < 2 ^ 31 * q) :
    (montgomeryReduce a * 2 ^ 32 - a) % q = 0 ∧ (montgomeryReduce a).natAbs < q := by
  have low : -(2 : Int) ^ 31 ≤ (a * 58728449).bmod (2 ^ 32) := by have := Int.le_bmod (x := a * 58728449) (m := 2 ^ 32) (by decide); omega
  have high : (a * 58728449).bmod (2 ^ 32) < 2 ^ 31 := by have := Int.bmod_lt (x := a * 58728449) (m := 2 ^ 32) (by decide); omega
  have same : (a * 58728449).bmod (2 ^ 32) % 2 ^ 32 = (a * 58728449) % 2 ^ 32 := Int.bmod_emod
  unfold montgomeryReduce
  generalize (a * 58728449).bmod (2 ^ 32) = t at *
  simp only [show q = 8380417 from rfl] at *
  omega

end Crypto.MlDsa
