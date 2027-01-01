import Crypto.Basic.Bytes
import Crypto.Number.Prime

/-!
# RSA's primitives

RFC 8017, 3 to 5: keys, the conversion between numbers and strings of bytes, and the four primitives. That each undoes the other, for
every private key that belongs to a public key (`Belongs`), whichever its form and however many primes it has, are `Rsa.dp_ep` and
`Rsa.ep_dp`.
-/

namespace Crypto.Rsa

/-- A public key (3.1): the modulus n and the exponent e. -/
structure PublicKey where
  (n e : Nat)
deriving DecidableEq

/-- What can be told of a public key without its primes: n is odd, for it "is a product of u distinct odd primes", and "the RSA public exponent e is an integer between 3 and n - 1 satisfying GCD(e,\lambda(n)) = 1", which makes
it odd as well, since \lambda(n) is even (RFC 8017, 3.1). -/
def PublicKey.canBeValid (key : PublicKey) : Bool := key.n % 2 = 1 && key.e % 2 = 1 && 3 ≤ key.e && key.e < key.n

/-- A private key (3.2), in the first form, (n, d), or in the second: the two first primes with their exponents and coefficient,
and a triplet (r, d, t) for each prime after them. -/
inductive PrivateKey where
  | exponent (n d : Nat)
  | crt (p q dP dQ qInv : Nat) (others : List (Nat × Nat × Nat))
deriving DecidableEq

/-- The modulus of a private key: n, or the product of its primes. -/
def PrivateKey.modulus : PrivateKey → Nat
  | .exponent n _ => n
  | .crt p q _ _ _ others => others.foldl (fun n (r, _, _) => n * r) (p * q)

/-- What can be told of a private key without knowing that its factors are primes, with e and d beside it (3.2): n and e can be those of a public key, d and the exponents of the factors undo e, each below what it is an exponent or a coefficient for, and the
coefficients are the inverses that the text says. -/
def PrivateKey.isConsistent (e d : Nat) (key : PrivateKey) : Bool := PublicKey.canBeValid ⟨key.modulus, e⟩ && 0 < d && d < key.modulus && match key with
  | .exponent _ own => own = d
  | .crt p q dP dQ qInv others =>
    isExponent p d && isExponent q d && dP < p && isExponent p dP && dQ < q && isExponent q dQ && qInv < p && q * qInv % p = 1 && go (p * q) others
where
  /-- An odd factor r, and a number that undoes e modulo r - 1. -/
  isExponent (r own : Nat) : Bool := 3 ≤ r && r % 2 = 1 && 0 < own && e * own % (r - 1) = 1
  /-- The factors behind the first two, with the product R of those before. -/
  go : (R : Nat) → List (Nat × Nat × Nat) → Bool
    | _, [] => true
    | R, (r, d', t) :: more => isExponent r d && d' < r && isExponent r d' && t < r && R * t % r = 1 && go (R * r) more

/-- k: how many bytes the modulus has. -/
def byteLength (n : Nat) : Nat := (n.log2 + 8) / 8

/-- I2OSP (4.1): `none` when x needs more than `xLen` bytes ("integer too large"). -/
def i2osp (x xLen : Nat) : Option ByteArray := if x < 256 ^ xLen then some (ofNatBE xLen x) else none

/-- OS2IP (4.2). -/
def os2ip (bytes : ByteArray) : Nat := toNatBE bytes

/-- RSAEP and RSAVP1 (5.1.1, 5.2.2): m^e mod n, for m below n ("out of range" otherwise). -/
def ep (k : PublicKey) (m : Nat) : Option Nat := if m < k.n then some (Nat.powMod m k.e k.n) else none

/-- The CRT's steps for the primes after the first two (5.1.2, step 2.b.v). -/
def crtRest (c : Nat) : (others : List (Nat × Nat × Nat)) → (R m : Nat) → Nat
  | [], _, m => m
  | (r, d, t) :: others, R, m =>
    let mi := Nat.powMod c d r
    -- h = (m_i - m) t mod r, with the difference taken modulo r.
    let h := ((mi + r - m % r) * t) % r
    crtRest c others (R * r) (m + R * h)

/-- RSADP and RSASP1 (5.1.2, 5.2.1), for c below the modulus. -/
def dp (k : PrivateKey) (c : Nat) : Option Nat :=
  if c < k.modulus then
    match k with
    | .exponent n d => some (Nat.powMod c d n)
    | .crt p q dP dQ qInv others =>
      let m1 := Nat.powMod c dP p
      let m2 := Nat.powMod c dQ q
      let h := ((m1 + p - m2 % p) * qInv) % p
      some (crtRest c others (p * q) (m2 + q * h))
  else none

/-! ## Keys from their primes -/

/-- λ(n) of n = p q (RFC 8017, 3.1): the least common multiple of p - 1 and q - 1. -/
def carmichael (p q : Nat) : Nat := Nat.lcm (p - 1) (q - 1)

/-- The inverse of `a` modulo `m`, if it has one: the coefficient that the extended Euclidean algorithm gives. -/
def inverse? (a m : Nat) : Option Nat :=
  let x := ((Nat.extendedGcd a m).coeffA % (m : Int)).toNat
  if 1 < m ∧ a * x % m = 1 then some x else none

/-- The private key in its second form for two different odd primes and e (3.2), with d for its first form: d is the inverse of e
modulo λ(n), dP and dQ those modulo p - 1 and q - 1, and qInv that of q modulo p. `none` when the primes are the same or even, or
when e is not odd, below 3 or without an inverse (3.1). That p and q are primes is for whoever chose them (spec 063 FR14). -/
def ofPrimes (p q e : Nat) : Option (PublicKey × Nat × PrivateKey) :=
  if p = q ∨ p % 2 = 0 ∨ q % 2 = 0 ∨ p < 3 ∨ q < 3 ∨ e < 3 ∨ p * q ≤ e then none
  else (inverse? e (carmichael p q)).bind fun d => (inverse? q p).map fun qInv =>
    (⟨p * q, e⟩, d, .crt p q (d % (p - 1)) (d % (q - 1)) qInv [])

/-! ## Decryption undoes encryption -/

/-- m^e is m modulo a prime r when e - 1 is a multiple of r - 1, by Fermat's little theorem. -/
theorem pow_exponent_mod {r m e : Nat} (hr : Prime r) (he : e % (r - 1) = 1 % (r - 1)) (pos : 0 < e) :
    m ^ e % r = m % r := by
  have two := hr.two_le
  -- e = 1 + j (r - 1).
  obtain ⟨j, hj⟩ : ∃ j, e = 1 + j * (r - 1) := by
    obtain ⟨j, hj⟩ := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq he)
    exact ⟨j, by rw [Nat.mul_comm] at hj; omega⟩
  subst hj
  by_cases dvd : r ∣ m
  · have power : m ∣ m ^ (1 + j * (r - 1)) := by
      have := Nat.pow_dvd_pow m (show 1 ≤ 1 + j * (r - 1) by omega)
      rwa [Nat.pow_one] at this
    rw [Nat.mod_eq_zero_of_dvd dvd, Nat.mod_eq_zero_of_dvd (Nat.dvd_trans dvd power)]
  · have fermat := hr.pow_sub_one_mod dvd
    rw [Nat.mul_comm j, Nat.pow_add, Nat.pow_one, Nat.pow_mul, Nat.mul_mod, Nat.pow_mod, fermat, Nat.one_pow,
      Nat.mod_eq_of_lt (show 1 < r by omega), Nat.mul_one, Nat.mod_mod]

/-- Two different primes have no common divisor. -/
theorem coprime_of_ne {p q : Nat} (hp : Prime p) (hq : Prime q) (ne : p ≠ q) : Nat.Coprime p q :=
  hp.coprime_of_not_dvd fun dvd => ne ((hq.eq_one_or_self p dvd).resolve_left (by have := hp.two_le; omega))

/-- What `inverse?` gives is an inverse. -/
theorem inverse?_spec {a m x : Nat} (h : inverse? a m = some x) : 1 < m ∧ a * x % m = 1 := by
  unfold inverse? at h
  dsimp only at h
  split at h
  · next ok => simp only [Option.some.injEq] at h; subst h; exact ok
  · simp at h

/-- Two numbers below p q with the same remainders by p and by q, which have no common divisor, are the same. -/
theorem eq_of_mod_eq {p q a b : Nat} (coprime : Nat.Coprime p q) (ha : a < p * q) (hb : b < p * q)
    (modp : a % p = b % p) (modq : a % q = b % q) : a = b := by
  have key : ∀ {a b : Nat}, a < p * q → a % p = b % p → a % q = b % q → b ≤ a → a = b := by
    intro a b ha modp modq le
    have both : p * q ∣ a - b := Nat.Coprime.mul_dvd_of_dvd_of_dvd coprime
      (Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq modp))
      (Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq modq))
    have := Nat.eq_zero_of_dvd_of_lt both (by omega)
    omega
  rcases Nat.le_total b a with le | le
  · exact key ha modp modq le
  · exact (key hb modp.symm modq.symm le).symm

/-- What `ofPrimes` gives: n = p q, and an exponent d with e d ≡ 1 modulo p - 1 and q - 1. -/
theorem ofPrimes_spec {p q e d : Nat} {k : PublicKey} {key : PrivateKey} (h : ofPrimes p q e = some (k, d, key)) :
    p ≠ q ∧ 3 ≤ p ∧ 3 ≤ q ∧ k = ⟨p * q, e⟩ ∧ 0 < e * d ∧ e * d % (p - 1) = 1 % (p - 1) ∧ e * d % (q - 1) = 1 % (q - 1) ∧
      ∃ qInv, q * qInv % p = 1 ∧ key = .crt p q (d % (p - 1)) (d % (q - 1)) qInv [] := by
  unfold ofPrimes at h
  split at h
  · simp at h
  next ok =>
  obtain ⟨d', hd, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨qInv, hi, h⟩ := Option.map_eq_some_iff.mp h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  have ⟨_, one⟩ := inverse?_spec hd
  have ⟨_, inv⟩ := inverse?_spec hi
  exact ⟨fun same => ok (Or.inl same), by omega, by omega, rfl,
    Nat.pos_of_ne_zero fun zero => by rw [zero, Nat.zero_mod] at one; omega,
    by rw [← Nat.mod_mod_of_dvd _ (Nat.dvd_lcm_left (p - 1) (q - 1)), ← carmichael, one],
    by rw [← Nat.mod_mod_of_dvd _ (Nat.dvd_lcm_right (p - 1) (q - 1)), ← carmichael, one], qInv, inv, rfl⟩

/-- An exponent that has an inverse modulo r - 1 is not 0 modulo r - 1. -/
theorem part_pos {r e d : Nat} (three : 3 ≤ r) (h : e * d % (r - 1) = 1 % (r - 1)) : 0 < d % (r - 1) :=
  Nat.pos_of_ne_zero fun zero => by
    rw [Nat.mul_mod, zero, Nat.mul_zero, Nat.zero_mod, Nat.mod_eq_of_lt (by omega)] at h
    omega

/-! ## Any number of primes -/

/-- An x with a x ≡ 1 modulo b, for b above 1, shows that a and b have no common divisor. -/
theorem coprime_of_inverse {a b x : Nat} (h : a * x % b = 1) : Nat.Coprime a b := by
  have : Nat.gcd a b ∣ a * x % b :=
    (Nat.dvd_mod_iff (Nat.gcd_dvd_right a b)).mpr (Nat.dvd_trans (Nat.gcd_dvd_left a b) (Nat.dvd_mul_right a x))
  rw [h] at this
  exact Nat.dvd_one.mp this

/-- One step of the CRT (5.1.2, steps 2.b.iii and iv, and 2.b.v): from m₁ below r and m below R, with R t ≡ 1 modulo r, the number below R r
that is m₁ modulo r and m modulo R. -/
theorem garner {r R t m1 m : Nat} (inv : R * t % r = 1) (h1 : m1 < r) (hm : m < R) :
    m + R * (((m1 + r - m % r) * t) % r) < R * r ∧ (m + R * (((m1 + r - m % r) * t) % r)) % r = m1 ∧
      (m + R * (((m1 + r - m % r) * t) % r)) % R = m := by
  have hr : 0 < r := by omega
  have h := Nat.mod_lt ((m1 + r - m % r) * t) hr
  refine ⟨?_, ?_, ?_⟩
  · calc m + R * ((m1 + r - m % r) * t % r) < R + R * ((m1 + r - m % r) * t % r) := by omega
      _ = R * ((m1 + r - m % r) * t % r + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
      _ ≤ R * r := Nat.mul_le_mul_left R h
  · have mul : R * ((m1 + r - m % r) * t % r) % r = (m1 + r - m % r) % r := by
      generalize m1 + r - m % r = X
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, show R * (X * t) = X * (R * t) by rw [← Nat.mul_assoc, Nat.mul_comm R X, Nat.mul_assoc],
        Nat.mul_mod, inv, Nat.mul_one, Nat.mod_mod]
    have le := Nat.mod_lt m hr
    rw [Nat.add_mod, mul, Nat.add_mod_mod, show m % r + (m1 + r - m % r) = m1 + r by omega, Nat.add_mod_right, Nat.mod_eq_of_lt h1]
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hm]

/-- An exponent for a prime r of the modulus: e d ≡ 1 modulo r - 1 (3.2). -/
def Exponent (e r d : Nat) : Prop := Prime r ∧ 0 < e * d ∧ e * d % (r - 1) = 1 % (r - 1)

/-- The triplets of the primes after the second (3.2), with R the product of the primes before them: each prime's exponent, and its
coefficient t with R t ≡ 1 modulo r. -/
def Others (e : Nat) : (R : Nat) → List (Nat × Nat × Nat) → Prop
  | _, [] => True
  | R, (r, d, t) :: others => Exponent e r d ∧ R * t % r = 1 ∧ Others e (R * r) others

/-- **A private key that belongs to a public key** (3.1, 3.2). In the first form, n is a product of different primes, and e d ≡ 1
modulo r - 1 for each of them, which is to say modulo λ(n). In the second, the exponents and coefficients are what 3.2 says. The text
also asks that there be two primes or more, all odd, that e be from 3 to n - 1, and that d be below n; what follows holds without
that. -/
def Belongs (k : PublicKey) : PrivateKey → Prop
  | .exponent n d => n = k.n ∧ ∃ primes : List Nat, primes.Nodup ∧ (∀ r ∈ primes, Exponent k.e r d) ∧ n = primes.prod
  | .crt p q dP dQ qInv others => (PrivateKey.crt p q dP dQ qInv others).modulus = k.n ∧ Exponent k.e p dP ∧ Exponent k.e q dQ ∧
      q * qInv % p = 1 ∧ Others k.e (p * q) others

/-- Primes with their exponents, which all divide n, and which say all about a number modulo n. -/
def Solves (e : Nat) (parts : List (Nat × Nat)) (n : Nat) : Prop :=
  (∀ x ∈ parts, Exponent e x.1 x.2 ∧ x.1 ∣ n) ∧ 0 < n ∧ ∀ a b, (∀ x ∈ parts, a % x.1 = b % x.1) → a % n = b % n

theorem crtRest_spec (e c : Nat) (others : List (Nat × Nat × Nat)) (R m : Nat) (h : Others e R others) (hm : m < R) :
    let n := others.foldl (fun n (r, _, _) => n * r) R
    crtRest c others R m < n ∧ R ∣ n ∧ crtRest c others R m % R = m ∧
      (∀ x ∈ others, crtRest c others R m % x.1 = c ^ x.2.1 % x.1 ∧ x.1 ∣ n) := by
  induction others generalizing R m with
  | nil => exact ⟨hm, Nat.dvd_refl _, Nat.mod_eq_of_lt hm, fun x hx => absurd hx List.not_mem_nil⟩
  | cons x others ih =>
    obtain ⟨r, d, t⟩ := x
    obtain ⟨⟨hr, _, _⟩, inv, rest⟩ := h
    have m1 : c ^ d % r < r := Nat.mod_lt _ hr.pos
    obtain ⟨small, modr, modR⟩ := garner inv m1 hm
    simp only [crtRest, Nat.powMod_def, List.foldl_cons]
    generalize m + R * (((c ^ d % r + r - m % r) * t) % r) = v at small modr modR ⊢
    obtain ⟨lt, dvd, back, each⟩ := ih (R * r) v rest small
    refine ⟨lt, Nat.dvd_trans (Nat.dvd_mul_right R r) dvd, ?_, fun x hx => ?_⟩
    · rw [← Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right R r), back, modR]
    · rcases List.mem_cons.mp hx with rfl | hx
      · refine ⟨?_, Nat.dvd_trans (Nat.dvd_mul_left r R) dvd⟩
        show crtRest c others (R * r) v % r = c ^ d % r
        rw [← Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left r R), back, modr]
      · exact each x hx

/-- Numbers that are the same modulo a and modulo b, which have no common divisor, are the same modulo a b. -/
theorem mod_mul_eq {a b x y : Nat} (ha : 0 < a) (hb : 0 < b) (coprime : Nat.Coprime a b) (moda : x % a = y % a) (modb : x % b = y % b) :
    x % (a * b) = y % (a * b) := by
  have pos := Nat.mul_pos ha hb
  refine eq_of_mod_eq coprime (Nat.mod_lt _ pos) (Nat.mod_lt _ pos) ?_ ?_
  · rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right a b), Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right a b), moda]
  · rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left b a), Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left b a), modb]

/-- A prime that is not in a list of primes has no common divisor with their product. -/
theorem coprime_prod {r : Nat} (hr : Prime r) (l : List Nat) (hl : ∀ x ∈ l, Prime x) (new : r ∉ l) : Nat.Coprime r l.prod := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.prod_cons]
    exact Nat.Coprime.mul_right (coprime_of_ne hr (hl x List.mem_cons_self) fun same => new (same ▸ List.mem_cons_self))
      (ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)) fun hy => new (List.mem_cons_of_mem _ hy))

theorem prod_pos (l : List Nat) (hl : ∀ x ∈ l, Prime x) : 0 < l.prod := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.prod_cons]
    exact Nat.mul_pos (hl x List.mem_cons_self).pos (ih fun y hy => hl y (List.mem_cons_of_mem _ hy))

theorem dvd_prod {r : Nat} (l : List Nat) (h : r ∈ l) : r ∣ l.prod := by
  induction l with
  | nil => exact absurd h List.not_mem_nil
  | cons x l ih =>
    rw [List.prod_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih h) (Nat.dvd_mul_left _ _)

/-- Numbers that are the same modulo each of some different primes are the same modulo their product. -/
theorem mod_prod_eq {a b : Nat} (l : List Nat) (nodup : l.Nodup) (hl : ∀ x ∈ l, Prime x) (h : ∀ x ∈ l, a % x = b % x) :
    a % l.prod = b % l.prod := by
  induction l with
  | nil => simp [Nat.mod_one]
  | cons x l ih =>
    obtain ⟨new, nodup⟩ := List.nodup_cons.mp nodup
    have tail := fun y hy => hl y (List.mem_cons_of_mem x hy)
    rw [List.prod_cons]
    exact mod_mul_eq (hl x List.mem_cons_self).pos (prod_pos l tail) (coprime_prod (hl x List.mem_cons_self) l tail new)
      (h x List.mem_cons_self) (ih nodup tail fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- The same for the primes of a key in its second form, from the product R of the first ones on. -/
theorem mod_others_eq {e a b : Nat} (others : List (Nat × Nat × Nat)) (R : Nat) (hR : 0 < R) (h : Others e R others) (first : a % R = b % R)
    (each : ∀ x ∈ others, a % x.1 = b % x.1) :
    0 < others.foldl (fun n (r, _, _) => n * r) R ∧
      a % others.foldl (fun n (r, _, _) => n * r) R = b % others.foldl (fun n (r, _, _) => n * r) R := by
  induction others generalizing R with
  | nil => exact ⟨hR, first⟩
  | cons x others ih =>
    obtain ⟨r, d, t⟩ := x
    obtain ⟨⟨hr, _, _⟩, inv, rest⟩ := h
    exact ih (R * r) (Nat.mul_pos hR hr.pos) rest
      (mod_mul_eq hR hr.pos (coprime_of_inverse inv) first (each _ List.mem_cons_self)) fun y hy => each y (List.mem_cons_of_mem _ hy)

theorem others_exponent {e : Nat} (others : List (Nat × Nat × Nat)) (R : Nat) (h : Others e R others) :
    ∀ x ∈ others, Exponent e x.1 x.2.1 := by
  induction others generalizing R with
  | nil => exact fun x hx => absurd hx List.not_mem_nil
  | cons y others ih =>
    obtain ⟨r, d, t⟩ := y
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact ih (R * r) h.2.2 x hx

/-- What a private key gives, in either form: for each prime of the modulus, with its exponent d, the result is c^d modulo that prime; and
numbers below n that are the same modulo each of these primes are the same. -/
theorem belongs_spec {k : PublicKey} {key : PrivateKey} (h : Belongs k key) :
    key.modulus = k.n ∧ ∃ parts : List (Nat × Nat), Solves k.e parts k.n ∧
      ∀ c < k.n, ∃ s, dp key c = some s ∧ s < k.n ∧ ∀ x ∈ parts, s % x.1 = c ^ x.2 % x.1 := by
  cases key with
  | exponent n d =>
    obtain ⟨hn, primes, nodup, all, product⟩ := h
    have prime := fun r hr => (all r hr).1
    subst hn
    refine ⟨rfl, primes.map (·, d), ⟨?_, by rw [product]; exact prod_pos primes prime, fun a b same => ?_⟩, fun c hc => ?_⟩
    · intro x hx
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
      exact ⟨all r hr, by rw [product]; exact dvd_prod primes hr⟩
    · rw [product]
      exact mod_prod_eq primes nodup prime fun r hr => same (r, d) (List.mem_map.mpr ⟨r, hr, rfl⟩)
    · refine ⟨c ^ d % k.n, ?_, Nat.mod_lt _ (by omega), fun x hx => ?_⟩
      · simp only [dp, PrivateKey.modulus, hc, ite_true, Nat.powMod_def]
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
        exact Nat.mod_mod_of_dvd _ (by rw [product]; exact dvd_prod primes hr)
  | crt p q dP dQ qInv others =>
    obtain ⟨hn, hp, hq, inv, rest⟩ := h
    have coprime : Nat.Coprime p q := (coprime_of_inverse inv).symm
    have pq := Nat.mul_pos hp.1.pos hq.1.pos
    obtain ⟨_, whole, _, divide⟩ := crtRest_spec k.e 0 others (p * q) 0 rest pq
    refine ⟨hn, (p, dP) :: (q, dQ) :: others.map fun x => (x.1, x.2.1), ⟨?_, ?_, fun a b same => ?_⟩, fun c hc => ?_⟩
    · intro x hx
      rw [← hn]
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨hp, Nat.dvd_trans (Nat.dvd_mul_right p q) whole⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨hq, Nat.dvd_trans (Nat.dvd_mul_left q p) whole⟩
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact ⟨others_exponent others _ rest y hy, (divide y hy).2⟩
    · rw [← hn]; exact (mod_others_eq (a := 0) (b := 0) others (p * q) pq rest rfl fun _ _ => rfl).1
    · rw [← hn]
      refine (mod_others_eq others (p * q) pq rest (mod_mul_eq hp.1.pos hq.1.pos coprime (same (p, dP) List.mem_cons_self)
        (same (q, dQ) (List.mem_cons_of_mem _ List.mem_cons_self))) fun x hx => ?_).2
      exact same (x.1, x.2.1) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x, hx, rfl⟩)))
    · have m1 : c ^ dP % p < p := Nat.mod_lt _ hp.1.pos
      have m2 : c ^ dQ % q < q := Nat.mod_lt _ hq.1.pos
      obtain ⟨small, modp, modq⟩ := garner (m := c ^ dQ % q) inv m1 m2
      rw [Nat.mul_comm q p] at small
      obtain ⟨lt, _, back, each⟩ := crtRest_spec k.e c others (p * q) _ rest small
      refine ⟨_, by simp only [dp, hn, hc, ite_true, Nat.powMod_def]; rfl, by rw [← hn]; exact lt, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · show _ % p = c ^ dP % p
        rw [← Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right p q), back, modp]
      rcases List.mem_cons.mp hx with rfl | hx
      · show _ % q = c ^ dQ % q
        rw [← Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left q p), back, modq]
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact (each y hy).1

/-- spec 063 FR5: **Decryption undoes encryption**, for every private key that belongs to the public key and every message
below n (5.1). -/
theorem dp_ep {k : PublicKey} {key : PrivateKey} (h : Belongs k key) {m : Nat} (hm : m < k.n) : (ep k m).bind (dp key) = some m := by
  obtain ⟨_, parts, ⟨exponents, pos, unique⟩, gives⟩ := belongs_spec h
  obtain ⟨s, hs, lt, each⟩ := gives (m ^ k.e % k.n) (Nat.mod_lt _ pos)
  have same : s % k.n = m % k.n := unique s m fun x hx => by
    obtain ⟨⟨hr, positive, one⟩, dvd⟩ := exponents x hx
    rw [each x hx, Nat.pow_mod, Nat.mod_mod_of_dvd _ dvd, ← Nat.pow_mod, ← Nat.pow_mul]
    exact pow_exponent_mod hr one positive
  rw [Nat.mod_eq_of_lt lt, Nat.mod_eq_of_lt hm] at same
  simp only [ep, hm, ite_true, Option.bind_some, Nat.powMod_def, hs, same]

/-- spec 063 FR5: **Verification undoes signing**, for the same keys: RSAVP1 opens what RSASP1 gives, for every message
below n (5.2). -/
theorem ep_dp {k : PublicKey} {key : PrivateKey} (h : Belongs k key) {m : Nat} (hm : m < k.n) : (dp key m).bind (ep k) = some m := by
  obtain ⟨_, parts, ⟨exponents, pos, unique⟩, gives⟩ := belongs_spec h
  obtain ⟨s, hs, lt, each⟩ := gives m hm
  have same : s ^ k.e % k.n = m % k.n := unique _ m fun x hx => by
    obtain ⟨⟨hr, positive, one⟩, _⟩ := exponents x hx
    rw [Nat.pow_mod, each x hx, ← Nat.pow_mod, ← Nat.pow_mul, Nat.mul_comm]
    exact pow_exponent_mod hr one positive
  rw [Nat.mod_eq_of_lt hm] at same
  rw [hs, Option.bind_some, ep, ite_eq_left lt, Nat.powMod_def, same]

/-- spec 063 FR5: **All the private keys of a public key compute the same**, whichever their form and however many primes they have,
for every number (5.1.2). -/
theorem dp_unique {k : PublicKey} {key key' : PrivateKey} (h : Belongs k key) (h' : Belongs k key') (c : Nat) : dp key c = dp key' c := by
  have hn := (belongs_spec h).1
  have hn' := (belongs_spec h').1
  by_cases hc : c < k.n
  · obtain ⟨_, _, _, gives⟩ := belongs_spec h'
    obtain ⟨s, hs, lt, _⟩ := gives c hc
    have opened := ep_dp h' hc
    rw [hs, Option.bind_some] at opened
    have back := dp_ep h lt
    rw [opened, Option.bind_some] at back
    rw [back, hs]
  · have none_ (key : PrivateKey) (hn : key.modulus = k.n) : dp key c = none := by unfold dp; rw [hn, ite_eq_right hc]
    rw [none_ key hn, none_ key' hn']

/-- spec 063 FR5: the private key that `ofPrimes` makes of two primes belongs to the public key, in both of its forms. -/
theorem ofPrimes_belongs {p q e d : Nat} {k : PublicKey} {key : PrivateKey} (hp : Prime p) (hq : Prime q)
    (h : ofPrimes p q e = some (k, d, key)) : Belongs k key ∧ Belongs k (.exponent k.n d) := by
  obtain ⟨ne, hp3, hq3, rfl, pos, hdp, hdq, qInv, inv, rfl⟩ := ofPrimes_spec h
  have part {r : Nat} (hr : Prime r) (three : 3 ≤ r) (hd : e * d % (r - 1) = 1 % (r - 1)) : Exponent e r (d % (r - 1)) := by
    have e0 : 0 < e := Nat.pos_of_ne_zero fun zero => by rw [zero, Nat.zero_mul] at pos; omega
    exact ⟨hr, Nat.mul_pos e0 (part_pos three hd), by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, hd]⟩
  refine ⟨⟨rfl, part hp hp3 hdp, part hq hq3 hdq, inv, trivial⟩, rfl, [p, q], by simp [ne], fun r hr => ?_, by simp⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · exact ⟨hp, pos, hdp⟩
  · rw [List.mem_singleton.mp hr]; exact ⟨hq, pos, hdq⟩

/-! ## When two primes make a key -/

/-- And it gives one for every number that has no common divisor with the modulus. -/
theorem inverse?_isSome {a m : Nat} (hm : 1 < m) : (inverse? a m).isSome ↔ Nat.Coprime a m := by
  constructor
  · intro some'
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp some'
    exact coprime_of_inverse (inverse?_spec hx).2
  · intro coprime
    have bezout : (1 : Int) = a * (Nat.extendedGcd a m).coeffA + m * (Nat.extendedGcd a m).coeffB := by
      have := Nat.extendedGcd_bezout a m
      rwa [coprime] at this
    unfold inverse?
    generalize (Nat.extendedGcd a m).coeffA = s at bezout ⊢
    generalize (Nat.extendedGcd a m).coeffB = t at bezout
    have nonneg := Int.emod_nonneg s (show (m : Int) ≠ 0 by omega)
    have key : ((a : Int) * (s % m)) % m = 1 := by
      rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod, ← Int.add_mul_emod_self_left (a * s) m t, ← bezout]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    have cast : ((a * (s % (m : Int)).toNat % m : Nat) : Int) = ((a : Int) * (s % m)) % m := by
      rw [Int.natCast_emod, Int.natCast_mul, Int.toNat_of_nonneg nonneg]
    have one : a * (s % (m : Int)).toNat % m = 1 := by exact_mod_cast cast.trans key
    dsimp only
    rw [ite_eq_left ⟨hm, one⟩]; rfl

/-- spec 063 FR5, FR15: **When two primes make a key** (3.1): they are different and odd, and e is from 3 to n - 1 and has no common
divisor with λ(n). -/
theorem ofPrimes_isSome {p q e : Nat} (hp : Prime p) (hq : Prime q) :
    (ofPrimes p q e).isSome ↔ p ≠ q ∧ p ≠ 2 ∧ q ≠ 2 ∧ 3 ≤ e ∧ e ≤ p * q - 1 ∧ Nat.Coprime e (carmichael p q) := by
  have odd {r : Nat} (hr : Prime r) : r ≠ 2 ↔ 3 ≤ r ∧ r % 2 ≠ 0 := by
    have two := hr.two_le
    constructor
    · intro ne
      exact ⟨by omega, fun even => (hr.eq_one_or_self 2 (Nat.dvd_of_mod_eq_zero even)).elim (by omega) (by omega)⟩
    · omega
  have pq : 0 < p * q := Nat.mul_pos hp.pos hq.pos
  rw [odd hp, odd hq]
  unfold ofPrimes
  split
  · next no => constructor <;> intro h <;> simp at h; omega
  · next ok =>
    have large : 1 < carmichael p q := by
      have : p - 1 ∣ carmichael p q := Nat.dvd_lcm_left _ _
      have : p - 1 ≤ carmichael p q := Nat.le_of_dvd (Nat.lcm_pos (by omega) (by omega)) this
      omega
    have coprime := coprime_of_ne hq hp (fun h => ok (Or.inl h.symm))
    obtain ⟨qInv, hi⟩ := Option.isSome_iff_exists.mp ((inverse?_isSome hp.two_le).mpr coprime)
    rw [← inverse?_isSome large, hi]
    simp only [Option.map_some]
    rw [show ((inverse? e (carmichael p q)).bind fun d =>
        some ((⟨p * q, e⟩ : PublicKey), d, PrivateKey.crt p q (d % (p - 1)) (d % (q - 1)) qInv [])).isSome =
          (inverse? e (carmichael p q)).isSome by
      cases inverse? e (carmichael p q) <;> rfl]
    constructor
    · exact fun h => ⟨by omega, by omega, by omega, by omega, by omega, h⟩
    · exact fun h => h.2.2.2.2.2
end Crypto.Rsa
