import Crypto.Hash.Function
import Crypto.Lattice.Sample
import Crypto.Lattice.Vectors

/-!
# ML-KEM

FIPS 203: the key encapsulation of module lattices with q = 3329 and n = 256, in its three parameter sets. NIST's list of potential
corrections (one of Mar 31 and one of Oct 17 2025) changes no algorithm. What is random is an argument (spec 063 FR14): d and z for the
keys, and m for a ciphertext. What the algorithms do for all inputs is proved in `Lattice/Decryption.lean`.
-/

namespace Crypto.MlKem

open Lattice (all? concat pack part unpack)

/-- The modulus (2.3). -/
abbrev q : Nat := 3329

/-- A polynomial of R_q, or an element of T_q (2.4.4). -/
abbrev Poly := Lattice.Poly q

/-- A parameter set (8, Table 2). -/
structure Params where
  (k eta1 eta2 du dv : Nat)

def mlKem512 : Params := ⟨2, 3, 2, 10, 4⟩
def mlKem768 : Params := ⟨3, 2, 2, 10, 4⟩
def mlKem1024 : Params := ⟨4, 2, 2, 11, 5⟩

/-- The lengths of the encapsulation key, the decapsulation key, the ciphertext and the shared secret (see FIPS 203, Algorithms 16 and 17). -/
def Params.sizes (P : Params) : Nat × Nat × Nat × Nat := (384 * P.k + 32, 768 * P.k + 96, 32 * (P.du * P.k + P.dv), 32)

/-- They are those of Table 3. -/
theorem sizes_eq : [mlKem512, mlKem768, mlKem1024].map Params.sizes = [(800, 1632, 768, 32), (1184, 2400, 1088, 32), (1568, 3168, 1568, 32)] := by decide

/-! ## Bytes (4.2.1)

ByteEncode_d and ByteDecode_d (Algorithms 5 and 6) for d below 12 are `pack` and `unpack`. -/

/-- Compress_d (4.7): the nearest number to 2^d / q · x, with halves rounded up (2.3), modulo 2^d. -/
def compress (d : Nat) (x : Field q) : Nat := (2 ^ (d + 1) * x.val + q) / (2 * q) % 2 ^ d

/-- Decompress_d (4.8): the nearest number to q / 2^d · y. -/
def decompress (d y : Nat) : Field q := ((2 * q * y + 2 ^ d) / 2 ^ (d + 1) : Nat)

/-- ByteEncode_12, of numbers modulo q. -/
def encode12 (f : Poly) : ByteArray := pack 12 (f.map (·.val))

/-- ByteDecode_12: each number of 12 bits is taken modulo q. -/
def decode12 (B : ByteArray) : Poly := (unpack 12 B).map fun (x : Nat) => (x : Field q)

/-- ByteEncode_d(Compress_d(f)). -/
def shorten (d : Nat) (f : Poly) : ByteArray := pack d (f.map (compress d))

/-- Decompress_d(ByteDecode_d(B)). -/
def lengthen (d : Nat) (B : ByteArray) : Poly := (unpack d B).map (decompress d)

/-! ## Sampling (4.2.2) -/

/-- The numbers below q among the two of 12 bits that 3 bytes are (Algorithm 7, steps 6 to 15), after those that are there. -/
def take3 (block : ByteArray) (i : Nat) (a : Array (Field q)) : Array (Field q) :=
  let c0 := block[i]!.toNat
  let c1 := block[i + 1]!.toNat
  let c2 := block[i + 2]!.toNat
  let d1 := c0 + 256 * (c1 % 16)
  let d2 := c1 / 16 + 16 * c2
  let a := if h : d1 < q then a.push ⟨d1, h⟩ else a
  if h : d2 < q ∧ a.size < 256 then a.push ⟨d2, h.1⟩ else a

/-- The loop of Algorithm 7 over a block of 168 bytes, 3 at a time, until there are 256 numbers. -/
def takeBlock (block : ByteArray) : (n i : Nat) → Array (Field q) → Array (Field q)
  | 0, _, a => a
  | n + 1, i, a => if 256 ≤ a.size then a else takeBlock block n (i + 3) (take3 block i a)

/-- SampleNTT (Algorithm 7), of 34 bytes. A block of SHAKE128's output has 56 times 3 bytes. -/
def sampleNtt (B : ByteArray) : Option Poly :=
  Lattice.sample 168 B (fun block a => takeBlock block 56 0 a) (fun a => if h : a.size = 256 then some ⟨a, h⟩ else none) (Array.mkEmpty 256)

/-- The bit `i` of a string of bytes (Algorithm 4). -/
def bit (B : ByteArray) (i : Nat) : Nat := B[i / 8]!.toNat >>> (i % 8) % 2

/-- SamplePolyCBD_η (Algorithm 8), of 64 η bytes. -/
def samplePolyCbd (eta : Nat) (B : ByteArray) : Poly :=
  Vector.ofFn fun i =>
    let sum (start : Nat) := (List.range eta).foldl (fun s j => s + bit B (start + j)) 0
    (sum (2 * i.val * eta) : Field q) - (sum (2 * i.val * eta + eta) : Field q)

/-! ## The number-theoretic transform (4.3) -/

/-- BitRev_7 (2.3): the 7 bits of a number, in the other order. -/
def bitRev7 (i : Nat) : Nat := (List.range 7).foldl (fun r j => 2 * r + (i >>> j) % 2) 0

/-- 17 is a primitive 256th root of 1 modulo q (2.3, 4.3), for its 128th power is -1. -/
theorem root_of_unity : (17 : Field q) ^ 128 = -1 := by decide +kernel

/-- Of all numbers modulo q, 128 are primitive 256th roots of 1, which are those whose 128th power is -1, and none is a primitive 512th root (4.3). -/
theorem roots_of_unity : ((List.range q).countP fun x => (Nat.cast x : Field q) ^ 128 == -1) = 128 ∧
    ((List.range q).all fun x => (Nat.cast x : Field q) ^ 256 != -1) = true := by decide +kernel

/-- (X² - γ) f, for the coefficients of f from that of X^0 on. -/
def timesFactor (gamma : Field q) (f : List (Field q)) : List (Field q) :=
  List.zipWith (fun a b => a - gamma * b) ([0, 0] ++ f) (f ++ [0, 0])

/-- X^256 + 1 is the product of the 128 polynomials X² - ζ^(2 BitRev_7(i) + 1) (4.10). -/
theorem factors : (List.range 128).foldl (fun f i => timesFactor ((17 : Field q) ^ (2 * bitRev7 i + 1)) f) [1] = 1 :: List.replicate 255 0 ++ [1] := by
  decide +kernel

/-- ζ^BitRev_7(i) modulo q, with ζ = 17 (4.3; Appendix A), whose first value is for i = 0 (FIPS 203, correction 1). -/
def zetas : Vector (Field q) 128 := Vector.ofFn fun i => (17 : Field q) ^ bitRev7 i.val

def zeta (i : Nat) : Field q := zetas.getD i 0

/-- NTT (Algorithm 9). -/
def ntt (f : Poly) : Poly := Lattice.transform zeta [128, 64, 32, 16, 8, 4, 2] f

/-- NTT⁻¹ (Algorithm 10); 3303 is the inverse of 128 (step 14). -/
def nttInverse (f : Poly) : Poly := (Lattice.inverse zeta [2, 4, 8, 16, 32, 64, 128] f).scale 3303

/-- MultiplyNTTs (Algorithm 11), with BaseCaseMultiply (Algorithm 12) modulo X² - γ, where γ = ζ^(2 BitRev_7(i) + 1). -/
def multiply (f g : Poly) : Poly :=
  Vector.ofFn fun j =>
    let i := j.val / 2
    let z := zeta i
    let (a0, a1, b0, b1) := (f.at (2 * i), f.at (2 * i + 1), g.at (2 * i), g.at (2 * i + 1))
    if j.val % 2 = 0 then a0 * b0 + a1 * b1 * (z * z * 17) else a0 * b1 + a1 * b0

/-- The product of two vectors of T_q, Σ a[j] ∘ b[j] (2.4.7). -/
def dot {k : Nat} (a b : Vector Poly k) : Poly := Lattice.Poly.sum k fun j => multiply (a.poly j) (b.poly j)

/-! ## Hash functions (4.1) -/

/-- PRF_η(s, b) = SHAKE256(s ‖ b, 8 · 64 · η) (4.3). -/
def prf (eta : Nat) (s : ByteArray) (b : Nat) : ByteArray := Sha3.shake256 (s.push b.toUInt8) (8 * (64 * eta))

/-- H = SHA3-256 (4.4). -/
def H (s : ByteArray) : ByteArray := Sha3.digest 32 s

/-- J(s) = SHAKE256(s, 8 · 32) (4.4). -/
def J (s : ByteArray) : ByteArray := Sha3.shake256 s (8 * 32)

/-- G = SHA3-512, as its two halves (4.5). -/
def G (s : ByteArray) : ByteArray × ByteArray := let c := Sha3.digest 64 s; (c.extract 0 32, c.extract 32 64)

/-! ## K-PKE (5) -/

/-- The matrix Â from ρ (Algorithm 13, steps 3 to 7): Â[i, j] is SampleNTT(ρ ‖ j ‖ i). -/
def sampleMatrix (k : Nat) (rho : ByteArray) : Option (Vector (Vector Poly k) k) :=
  all? fun i => all? fun j => sampleNtt ((rho.push j.val.toUInt8).push i.val.toUInt8)

/-- `k` polynomials from SamplePolyCBD_η(PRF_η(s, N)), for N from `start` on. -/
def sampleVector (k eta : Nat) (s : ByteArray) (start : Nat) : Vector Poly k :=
  Vector.ofFn fun i => samplePolyCbd eta (prf eta s (start + i.val))

/-- t̂ = Â ∘ ŝ + ê (Algorithm 13, steps 16 to 18). -/
def publicVector {k : Nat} (A : Vector (Vector Poly k) k) (s e : Vector Poly k) : Vector Poly k :=
  Vector.ofFn fun i => (dot A[i] (s.map ntt)).add (ntt e[i])

/-- K-PKE.KeyGen (Algorithm 13): the encryption key and the decryption key. -/
def pkeKeyGen (P : Params) (d : ByteArray) : Option (ByteArray × ByteArray) := do
  let (rho, sigma) := G (d.push P.k.toUInt8)
  let A ← sampleMatrix P.k rho
  let s := sampleVector P.k P.eta1 sigma 0
  let e := sampleVector P.k P.eta1 sigma P.k
  return (concat ((publicVector A s e).map encode12) ++ rho, concat ((s.map ntt).map encode12))

/-- u = NTT⁻¹(Âᵀ ∘ ŷ) + e₁ (Algorithm 14, steps 18 and 19). -/
def hidden {k : Nat} (A : Vector (Vector Poly k) k) (y e1 : Vector Poly k) : Vector Poly k :=
  Vector.ofFn fun i => (nttInverse (dot (A.map (·[i])) (y.map ntt))).add e1[i]

/-- v = NTT⁻¹(t̂ᵀ ∘ ŷ) + e₂ + μ (Algorithm 14, step 21). -/
def masked {k : Nat} (t y : Vector Poly k) (e2 mu : Poly) : Poly := ((nttInverse (dot t (y.map ntt))).add e2).add mu

/-- K-PKE.Encrypt (Algorithm 14). -/
def pkeEncrypt (P : Params) (ek m r : ByteArray) : Option ByteArray := do
  let t : Vector Poly P.k := Vector.ofFn fun i => decode12 (part ek 384 i.val)
  let rho := ek.extract (384 * P.k) (384 * P.k + 32)
  let A ← sampleMatrix P.k rho
  let y := sampleVector P.k P.eta1 r 0
  let e1 := sampleVector P.k P.eta2 r P.k
  let e2 := samplePolyCbd P.eta2 (prf P.eta2 r (2 * P.k))
  return concat ((hidden A y e1).map (shorten P.du)) ++ shorten P.dv (masked t y e2 (lengthen 1 m))

/-- w = v' - NTT⁻¹(ŝᵀ ∘ NTT(u')) (Algorithm 15, step 6). -/
def opened {k : Nat} (s u : Vector Poly k) (v : Poly) : Poly := v.sub (nttInverse (dot s (u.map ntt)))

/-- K-PKE.Decrypt (Algorithm 15), whose last step makes the message out of w (FIPS 203, correction 2). -/
def pkeDecrypt (P : Params) (dk c : ByteArray) : ByteArray :=
  let u : Vector Poly P.k := Vector.ofFn fun i => lengthen P.du (part c (32 * P.du) i.val)
  let v := lengthen P.dv (c.extract (32 * P.du * P.k) (32 * (P.du * P.k + P.dv)))
  let s : Vector Poly P.k := Vector.ofFn fun i => decode12 (part dk 384 i.val)
  shorten 1 (opened s u v)

/-! ## ML-KEM (6, 7) -/

/-- ML-KEM.KeyGen (Algorithms 16 and 19) from the random d and z, of 32 bytes each: the encapsulation key and the decapsulation key. -/
def keyGen (P : Params) (d z : ByteArray) : Option (ByteArray × ByteArray) := do
  if d.size = 32 ∧ z.size = 32 then
    let (ek, dkPke) ← pkeKeyGen P d
    return (ek, dkPke ++ ek ++ H ek ++ z)
  else none

/-- The checks of an encapsulation key (7.2): its length, and that every number in it is below q. -/
def isEncapsulationKey (P : Params) (ek : ByteArray) : Bool :=
  ek.size = 384 * P.k + 32 && (List.range P.k).all fun i => encode12 (decode12 (part ek 384 i)) == part ek 384 i

/-- The checks of a decapsulation key (7.3): its length, and the digest of the encapsulation key in it. -/
def isDecapsulationKey (P : Params) (dk : ByteArray) : Bool :=
  dk.size = 768 * P.k + 96 && H (dk.extract (384 * P.k) (768 * P.k + 32)) == dk.extract (768 * P.k + 32) (768 * P.k + 64)

/-- The length of a ciphertext: 32 (d_u k + d_v) bytes. -/
def Params.ciphertextSize (P : Params) : Nat := 32 * (P.du * P.k + P.dv)

/-- ML-KEM.Encaps (Algorithms 17 and 20) with the random m of 32 bytes: the shared secret and the ciphertext. `none` for a key that does not
pass the checks (7.2), or an m of another length. -/
def encaps (P : Params) (ek m : ByteArray) : Option (ByteArray × ByteArray) := do
  if isEncapsulationKey P ek ∧ m.size = 32 then
    let (K, r) := G (m ++ H ek)
    let c ← pkeEncrypt P ek m r
    return (K, c)
  else none

/-- ML-KEM.Decaps (Algorithms 18 and 21): the shared secret, or, when the ciphertext is not the one that its message encrypts to, one that the
key's z and the ciphertext make: the implicit rejection. `none` for a key or a ciphertext that does not pass the checks (7.3). -/
def decaps (P : Params) (dk c : ByteArray) : Option ByteArray := do
  if isDecapsulationKey P dk ∧ c.size = P.ciphertextSize then
    let dkPke := dk.extract 0 (384 * P.k)
    let ekPke := dk.extract (384 * P.k) (768 * P.k + 32)
    let h := dk.extract (768 * P.k + 32) (768 * P.k + 64)
    let z := dk.extract (768 * P.k + 64) (768 * P.k + 96)
    let m := pkeDecrypt P dkPke c
    let (K, r) := G (m ++ h)
    let again ← pkeEncrypt P ekPke m r
    return if c = again then K else J (z ++ c)
  else none

/-- The checks of a pair of keys that somebody else has made (7.1): the seed (d, z), where there is one, gives the same pair; each key passes its own checks; and
what is encapsulated with a random m of 32 bytes is decapsulated to the same secret. -/
def isKeyPair (P : Params) (ek dk : ByteArray) (seed : Option (ByteArray × ByteArray)) (m : ByteArray) : Bool :=
  seed.all (fun (d, z) => keyGen P d z == some (ek, dk)) && isEncapsulationKey P ek && isDecapsulationKey P dk &&
    match encaps P ek m with
    | some (K, c) => decaps P dk c == some K
    | none => false

/-! ## Whether a result is one that some random value gives -/

/-- Whether a shared secret and a ciphertext are what encapsulation gives for some m (spec 063 FR14): the decapsulation key finds the only m
that it can be, but for a failure of decryption. -/
def isEncapsulation (P : Params) (dk K c : ByteArray) : Bool :=
  encaps P (dk.extract (384 * P.k) (768 * P.k + 32)) (pkeDecrypt P (dk.extract 0 (384 * P.k)) c) == some (K, c)

end Crypto.MlKem
