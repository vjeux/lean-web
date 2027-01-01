import Wasm.Steps.Bytes
import Wasm.Machine.Memories
import Wasm.Operators.Integers

/-!
# Lanes of integers as numbers

(spec 016 FR16)
-/

namespace Wasm.Machine

open Numbers

/-- Numbers of `n` bytes each, side by side. -/
def joined (n : Nat) : List Nat → Nat
  | [] => 0
  | v :: vs => v + 256 ^ n * joined n vs

theorem spelt_flatten {n : Nat} : ∀ {bss : List (List Byte)}, (∀ bs ∈ bss, bs.length = n) → spelt bss.flatten = joined n (bss.map spelt)
  | [], _ => rfl
  | bs :: bss, h => by
    rw [List.flatten_cons, spelt_append, h bs (.head _), spelt_flatten fun b m => h b (.tail _ m)]; rfl

/-- **A vector from lanes of integers** of `n` bytes each: their numbers side by side. -/
theorem join_lanes {n M : Nat} (size : 8 * n * M = 128) {is : List (iN (8 * n))} (len : is.length = M) {v : iN 128} :
    (is.mapM (Spec.ibytes_ (8 * n))).bind (fun bss => Spec.inv_ibytes_ 128 (Spec.concat_ bss)) = some v ↔ v.toNat = joined n (is.map BitVec.toNat) := by
  have all : ∀ {is : List (iN (8 * n))}, ∃ bss, is.mapM (Spec.ibytes_ (8 * n)) = some bss ∧ bss.length = is.length ∧ (∀ bs ∈ bss, bs.length = n) ∧ bss.map spelt = is.map BitVec.toNat := by
    intro is
    induction is with
    | nil => exact ⟨[], rfl, rfl, by simp, rfl⟩
    | cons i is ih =>
      obtain ⟨bss, e, l, each, s⟩ := ih
      obtain ⟨bs, hb, lb⟩ := ibytes_isSome (Nat.dvd_mul_right 8 n) i
      refine ⟨bs :: bss, by simp [List.mapM_cons, hb, e], by simp [l], ?_, by simp [s, (ibytes_spelt.mp hb).2]⟩
      intro b m
      rcases List.mem_cons.mp m with rfl | m
      · omega
      · exact each b m
  obtain ⟨bss, e, l, each, s⟩ := all (is := is)
  have total : bss.flatten.length = M * n := by
    have : ∀ {bss : List (List Byte)}, (∀ bs ∈ bss, bs.length = n) → bss.flatten.length = bss.length * n := by
      intro bss
      induction bss with
      | nil => intro _; simp
      | cons b bss ih => intro h; rw [List.flatten_cons, List.length_append, h b (.head _), ih fun b m => h b (.tail _ m), List.length_cons, Nat.succ_mul]; omega
    rw [this each, l, len]
  rw [e, Option.bind_some, inv_ibytes_iff, ibytes_spelt, concat_eq, spelt_flatten each, s, total]
  constructor
  · rintro ⟨_, h⟩; exact h.symm
  · intro h; exact ⟨by rw [Nat.mul_comm M n, ← Nat.mul_assoc]; exact size, h.symm⟩

theorem joined_sideBySide (n : Nat) : ∀ vs : List Nat, joined n vs = sideBySide (8 * n) vs
  | [] => rfl
  | v :: vs => by rw [joined, sideBySide, joined_sideBySide n vs, Nat.pow_mul]

theorem number_lane (jnn : Jnn) (l : Lane_ jnn.toLaneType) : laneNat _ l = (cast (Lane__of_Jnn jnn) l).toNat := by cases jnn <;> rfl

section
attribute [local irreducible] Spec.ibytes_ Spec.inv_ibytes_ Spec.concat_

/-- spec 016 FR16: **a vector from lanes of integers** is their numbers side by side, as many as the shape says. -/
theorem inv_lanes_iff (jnn : Jnn) {M : Dim} (ok : Shape.X_ok jnn.toLaneType M) {cs : List (Lane_ jnn.toLaneType)} {v : V128} :
    Spec.inv_lanes_ (.X jnn.toLaneType M ok) cs = some v ↔ cs.length = M.i ∧ v.toNat = sideBySide (Spec.lsize jnn.toLaneType) (cs.map (laneNat _)) := by
  have go {n : Nat} (size : 8 * n * M.i = 128) {cs : List (iN (8 * n))} : (if h : Dim.mk_ok cs.length then if Dim.mk cs.length h = M then (cs.mapM fun c => Spec.ibytes_ (8 * n) c).bind (fun bss => Spec.inv_ibytes_ 128 (Spec.concat_ bss)) else none else none) = some v ↔
      cs.length = M.i ∧ v.toNat = sideBySide (8 * n) (cs.map BitVec.toNat) := by
    constructor
    · intro h
      split at h
      · split at h
        · next e =>
          have len : cs.length = M.i := by rw [← e]
          exact ⟨len, by rw [← joined_sideBySide]; exact (join_lanes size len).mp h⟩
        · cases h
      · cases h
    · rintro ⟨len, h⟩
      have ok : Dim.mk_ok cs.length := len ▸ M.h
      have e : Dim.mk cs.length ok = M := by cases M; subst len; rfl
      rw [dite_eq_left ok, ite_eq_left e]
      exact (join_lanes size len).mpr (by rw [joined_sideBySide]; exact h)
  cases jnn with
  | I32 => exact go (n := 4) ok
  | I64 => exact go (n := 8) ok
  | I8 => exact go (n := 1) ok
  | I16 => exact go (n := 2) ok
end

/-- The digits of numbers side by side. -/
theorem sideBySide_digit {b : Nat} : ∀ {ns : List Nat} {j : Nat} {n : Nat}, (∀ m ∈ ns, m < 2 ^ b) → ns[j]? = some n → sideBySide b ns / 2 ^ (j * b) % 2 ^ b = n
  | n' :: ns, 0, n, h, e => by
    obtain rfl : n' = n := Option.some.inj e
    have := h n' (.head _)
    rw [sideBySide, Nat.zero_mul, Nat.pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt this]
  | n' :: ns, j + 1, n, h, e => by
    have small := h n' (.head _)
    have := sideBySide_digit (fun m k => h m (.tail _ k)) (show ns[j]? = some n from e)
    rw [sideBySide, Nat.succ_mul, Nat.add_comm (j * b) b, Nat.pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos b), Nat.div_eq_of_lt small, Nat.zero_add]
    exact this

theorem lane_small (jnn : Jnn) (l : Lane_ jnn.toLaneType) : laneNat _ l < 2 ^ Spec.lsize jnn.toLaneType := by cases jnn <;> exact BitVec.isLt _

/-- spec 016 FR16: **a lane of a vector** is so many bits of its number. -/
theorem lane_at (jnn : Jnn) {M : Dim} (ok : Shape.X_ok jnn.toLaneType M) {v : V128} {cs : List (Lane_ jnn.toLaneType)} (h : Spec.lanes_ (.X jnn.toLaneType M ok) v = some cs) {j : Nat} {l : Lane_ jnn.toLaneType} (e : cs[j]? = some l) :
    laneNat _ l = laneOf (Spec.lsize jnn.toLaneType) v j := by
  obtain ⟨_, n⟩ := (inv_lanes_iff jnn ok).mp (lanes_iff.mp h)
  unfold laneOf
  rw [n]
  exact (sideBySide_digit (fun m k => by obtain ⟨l, _, rfl⟩ := List.mem_map.mp k; exact lane_small jnn l) (by simp [e])).symm

theorem sideBySide_lt {b : Nat} : ∀ {ns : List Nat}, (∀ m ∈ ns, m < 2 ^ b) → sideBySide b ns < 2 ^ (ns.length * b)
  | [], _ => by simp [sideBySide]
  | n :: ns, h => by
    have small := h n (.head _)
    have rest := sideBySide_lt fun m k => h m (.tail _ k)
    rw [sideBySide, List.length_cons, Nat.succ_mul, Nat.add_comm _ b, Nat.pow_add]
    have := Nat.mul_le_mul_left (2 ^ b) rest
    rw [Nat.mul_succ] at this
    omega

/-- With another number at one place. -/
theorem sideBySide_set {b : Nat} : ∀ {ns : List Nat} {j : Nat} {n m : Nat}, ns[j]? = some n → sideBySide b (ns.set j m) + n * 2 ^ (j * b) = sideBySide b ns + m * 2 ^ (j * b)
  | n' :: ns, 0, n, m, e => by
    obtain rfl : n' = n := Option.some.inj e
    simp only [List.set_cons_zero, sideBySide, Nat.zero_mul, Nat.pow_zero, Nat.mul_one]; omega
  | n' :: ns, j + 1, n, m, e => by
    have := sideBySide_set (b := b) (m := m) (show ns[j]? = some n from e)
    simp only [List.set_cons_succ, sideBySide]
    have pow (x : Nat) : x * 2 ^ ((j + 1) * b) = 2 ^ b * (x * 2 ^ (j * b)) := by rw [Nat.succ_mul, Nat.add_comm (j * b) b, Nat.pow_add, Nat.mul_left_comm]
    rw [pow, pow, Nat.add_assoc, ← Nat.mul_add, this, Nat.mul_add, ← Nat.add_assoc]

end Wasm.Machine
