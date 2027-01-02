import Crypto.Curve.Ecdsa

/-!
# Verification of ECDSA accepts what signing gives

FIPS 186-5, 6.4: `verify_sign`. With s = k⁻¹ (e + r d) and Q = d·G, the verifier computes u·G + v·Q for u = e s⁻¹ and v = r s⁻¹.
That is (u + v d)·G, and u + v d is k modulo n, so it is the signer's point k·G, whose x-coordinate modulo n is r.

Three facts are hypotheses, each with its name:

- `hassoc`: addition of points is associative, for the multiples of a point to add up;
- `order`: n·G is the point at infinity, for the multiples of G to depend on their number modulo n only;
- `IsPrime c.n`: n is prime, for s and k to have inverses modulo n.
-/

namespace Crypto

namespace Point

variable {c : Curve}

/-- The point at infinity on the right adds nothing. On the left it adds nothing by definition. -/
private theorem add_infinity_right (q : Point c) : q + .infinity = q := by
  cases q <;> rfl

/-- Q added to itself k times, one at a time: what double-and-add is compared with. -/
private def times (q : Point c) : Nat → Point c
  | 0 => .infinity
  | k + 1 => times q k + q

private theorem times_add (hassoc : ∀ P Q R : Point c, P + Q + R = P + (Q + R)) (q : Point c) (a b : Nat) :
    times q (a + b) = times q a + times q b := by
  induction b with
  | zero => exact (add_infinity_right _).symm
  | succ b ih =>
    show times q (a + b) + q = times q a + (times q b + q)
    rw [ih, hassoc]

/-- Double-and-add for the n lowest bits of k, after j·Q, gives (j 2^n + k mod 2^n)·Q. -/
private theorem mulGo_times (hassoc : ∀ P Q R : Point c, P + Q + R = P + (Q + R)) (q : Point c) (k n j : Nat) :
    mulGo q k n (times q j) = times q (j * 2 ^ n + k % 2 ^ n) := by
  induction n generalizing j with
  | zero => simp [mulGo, Nat.mod_one]
  | succ n ih =>
    have step : (if k.testBit n then times q j + times q j + q else times q j + times q j) =
        times q (j + j + (k.testBit n).toNat) := by
      cases k.testBit n
      · exact (times_add hassoc q j j).symm
      · exact congrArg (· + q) (times_add hassoc q j j).symm
    show mulGo q k n (if k.testBit n then times q j + times q j + q else times q j + times q j) = _
    rw [step, ih, Nat.mod_pow_succ, ← Nat.toNat_testBit]
    congr 1
    grind

/-- Double-and-add gives what adding one at a time gives. -/
private theorem mul_eq_times (hassoc : ∀ P Q R : Point c, P + Q + R = P + (Q + R)) (k : Nat) (q : Point c) :
    mul k q = times q k := by
  have h := mulGo_times hassoc q k (k.log2 + 1) 0
  rw [Nat.zero_mul, Nat.zero_add, Nat.mod_eq_of_lt Nat.lt_log2_self] at h
  exact h

/-- spec 063 FR5: (a + b)·Q = a·Q + b·Q, when addition is associative. -/
theorem mul_add (hassoc : ∀ P Q R : Point c, P + Q + R = P + (Q + R)) (a b : Nat) (q : Point c) :
    mul (a + b) q = mul a q + mul b q := by
  simp only [mul_eq_times hassoc, times_add hassoc]

/-- spec 063 FR5: each multiple of a point is the one before it and the point once more. -/
theorem mul_succ (hassoc : ∀ P Q R : Point c, P + Q + R = P + (Q + R)) (k : Nat) (q : Point c) :
    -- [GB/T 32918.1: Part 1, 3.2.4/3 to 6; Part 1, A.3.1/3; SEC 1: 2.2.1/33]
    mul (k + 1) q = mul k q + q := by
  rw [mul_eq_times hassoc, mul_eq_times hassoc]; rfl

/-- spec 063 FR5: (a b)·Q = a·(b·Q), when addition is associative. -/
theorem mul_mul (hassoc : ∀ P Q R : Point c, P + Q + R = P + (Q + R)) (a b : Nat) (q : Point c) :
    mul (a * b) q = mul a (mul b q) := by
  simp only [mul_eq_times hassoc]
  induction a with
  | zero => rw [Nat.zero_mul]; rfl
  | succ a ih => rw [Nat.succ_mul, times_add hassoc, ih]; rfl

/-- Every multiple of the point at infinity is the point at infinity. -/
theorem mul_infinity (hassoc : ∀ P Q R : Point c, P + Q + R = P + (Q + R)) (k : Nat) :
    mul k (.infinity : Point c) = .infinity := by
  rw [mul_eq_times hassoc]
  induction k with
  | zero => rfl
  | succ k ih => show times .infinity k + .infinity = _; rw [ih]; rfl

/-- spec 063 FR5: the multiples of a point whose n-th multiple is the point at infinity depend on their number modulo n only. -/
theorem mul_mod (hassoc : ∀ P Q R : Point c, P + Q + R = P + (Q + R)) {n : Nat} {q : Point c} (order : mul n q = .infinity)
    (k : Nat) : mul (k % n) q = mul k q := by
  have split : mul (k / n * n + k % n) q = mul (k % n) q := by
    rw [mul_add hassoc, mul_mul hassoc, order, mul_infinity hassoc]; rfl
  rw [← split, Nat.div_add_mod']

end Point

namespace Ecdsa

/-- The number that the verifier multiplies G by is the signer's: for s = k⁻¹ (e + r d), which is not 0,
e s⁻¹ + r s⁻¹ d = k. -/
private theorem nonce_eq {n : Nat} [IsPrime n] {e r d k s : Field n} (hk : k ≠ 0) (hs : s ≠ 0)
    (signed : s = k⁻¹ * (e + r * d)) : e * s⁻¹ + r * s⁻¹ * d = k := by
  have inverse := Field.mul_inv hk
  have inverse' := Field.mul_inv hs
  have product : k * s = e + r * d := by
    rw [signed, ← Field.mul_assoc, inverse, Field.one_mul]
  calc e * s⁻¹ + r * s⁻¹ * d = (e + r * d) * s⁻¹ := by grind
    _ = k * (s * s⁻¹) := by rw [← product, Field.mul_assoc]
    _ = k := by rw [inverse', Field.mul_one]

/-- The element of a number that is an element's is that element. -/
private theorem natCast_val {n : Nat} [NeZero n] (a : Field n) : ((a.val : Nat) : Field n) = a :=
  Field.ext (Nat.mod_eq_of_lt a.lt)

/-- spec 063 FR5: `verifyNumber` accepts, with the public key d·G, every signature that `signNumber` gives with d. -/
theorem verifyNumber_signNumber {c : Curve} [IsPrime c.n] (hassoc : ∀ P Q R : Point c, P + Q + R = P + (Q + R))
    (order : (Point.base c).mul c.n = .infinity) {e d k r s : Nat} (signed : signNumber c e d k = some (r, s)) :
    verifyNumber c e ((Point.base c).mul d) r s = true := by
  unfold signNumber at signed
  split at signed
  case isFalse => simp at signed
  case isTrue bounds =>
  obtain ⟨-, -, kPos, kLt⟩ := bounds
  split at signed
  case h_1 => simp at signed
  case h_2 x y on point =>
  dsimp only at signed
  split at signed
  case isTrue => simp at signed
  case isFalse nonzero =>
  simp only [Option.some.injEq, Prod.mk.injEq] at signed
  obtain ⟨hr, hs⟩ := signed
  rw [hr] at nonzero hs
  generalize hS : (k : Field c.n)⁻¹ * ((e : Field c.n) + (r : Field c.n) * (d : Field c.n)) = S at nonzero hs
  have rNe : r ≠ 0 := fun zero => nonzero (.inl zero)
  have sNe : S ≠ 0 := fun zero => nonzero (.inr zero)
  have rLt : r < c.n := hr ▸ Nat.mod_lt _ (by omega)
  have sPos : 0 < s := Nat.pos_of_ne_zero fun zero => sNe (Field.ext (by rw [hs, zero, Field.val_zero]))
  have sLt : s < c.n := hs ▸ S.lt
  have kNe : (k : Field c.n) ≠ 0 := fun zero => by
    have := congrArg Field.val zero
    rw [Field.val_natCast, Field.val_zero, Nat.mod_eq_of_lt kLt] at this
    omega
  have sCast : (s : Field c.n) = S := by rw [← hs, natCast_val]
  unfold verifyNumber
  rw [ite_eq_left ⟨Nat.pos_of_ne_zero rNe, rLt, sPos, sLt⟩, sCast]
  dsimp only
  -- u·G + v·(d·G) = (u + v d)·G = k·G.
  have sum : (Point.base c).mul ((e : Field c.n) * S⁻¹).val + ((Point.base c).mul d).mul ((r : Field c.n) * S⁻¹).val =
      (Point.base c).mul k := by
    rw [← Point.mul_mul hassoc, ← Point.mul_add hassoc, ← Point.mul_mod hassoc order]
    congr 1
    have := congrArg Field.val (nonce_eq kNe sNe hS.symm)
    rw [Field.val_add, Field.val_mul _ (d : Field c.n), Field.val_natCast, Field.val_natCast, Nat.mod_eq_of_lt kLt] at this
    rw [← this, Nat.mul_mod_mod, Nat.add_mod_mod]
  rw [sum, point]
  exact beq_iff_eq.mpr hr

/-- spec 063 FR5: verification accepts, with the public key of a private key, every signature that signing gives with that private
key, for every hash function, message and number k. -/
theorem verify_sign {c : Curve} [IsPrime c.n] (hassoc : ∀ P Q R : Point c, P + Q + R = P + (Q + R))
    (order : (Point.base c).mul c.n = .infinity) {hash : Hash} {d k : Nat} {q : Point c} {message : ByteArray} {r s : Nat}
    (key : c.publicKey d = some q) (signed : sign c hash d k message = some (r, s)) :
    verify c hash q message r s = true := by
  unfold Curve.publicKey at key
  split at key
  · simp only [Option.some.injEq] at key
    subst key
    exact verifyNumber_signNumber hassoc order signed
  · simp at key

/-- spec 063 FR5: and so it accepts every signature of deterministic ECDSA. -/
theorem verify_signDeterministic {c : Curve} [IsPrime c.n] (hassoc : ∀ P Q R : Point c, P + Q + R = P + (Q + R))
    (order : (Point.base c).mul c.n = .infinity) {hash : Hash} {d : Nat} {q : Point c} {message : ByteArray} {r s : Nat}
    (key : c.publicKey d = some q) (signed : signDeterministic c hash d message = some (r, s)) :
    verify c hash q message r s = true := by
  obtain ⟨k, -, signed⟩ := Option.bind_eq_some_iff.mp signed
  exact verify_sign hassoc order key signed

end Ecdsa

end Crypto
