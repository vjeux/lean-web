import Wasm.Operators.Floats
import Wasm.Operators.Large

/-!
# What the notes of the chapter on numerics claim of the relaxed operations

What each of them is in the deterministic profile, and for which operands the choices of an implementation make a difference.
`Wasm.Operators.Integers` says what this is for.
-/

namespace Wasm.Sentences

open Numbers Integers Test

variable {N N' : Nat} {P : Choices}

/-! ## The deterministic profile -/

theorem subnorm_or_norm {p : FNMag N} (h : Spec.rational N p = true) : ∃ q, Spec.fmag_ N p = some q := by
  cases p with
  | NORM _ _ ok => exact norm_value ok
  | SUBNORM _ ok => exact subnorm_value ok
  | INF => cases h
  | NAN _ _ => cases h

theorem either_is_the_same {X : Type} (R : Relaxed2) (x : X) : Spec.relaxed2 P R x x = some x := by
  obtain ⟨i, hi⟩ := R
  unfold Spec.relaxed2
  split
  · rcases hi with rfl | rfl <;> rfl
  · rfl

theorem mapM_from {α β : Type} {f : α → Option β} : ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → ∀ y ∈ ys, ∃ x ∈ xs, f x = some y
  | [], ys, h => by simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h; subst h; simp
  | x :: xs, ys, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨y, hy, ys', hys, e⟩ := h
    cases e
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨x, by simp, hy⟩
    · obtain ⟨x', hx, e⟩ := mapM_from hys z hz; exact ⟨x', by simp [hx], e⟩

theorem mapM_some {α β : Type} {f : α → Option β} {g : α → β} : ∀ {xs : List α}, (∀ x ∈ xs, f x = some (g x)) → xs.mapM f = some (xs.map g)
  | [], _ => rfl
  | x :: xs, h => by rw [List.mapM_cons, h x (by simp), mapM_some fun y hy => h y (by simp [hy])]; rfl

/-- What a list is cut into is of the list. -/
theorem chunks_from {α : Type} {n : Nat} {xs : List α} {xss : List (List α)} (h : chunks? n xs = some xss) : ∀ ys ∈ xss, ∀ y ∈ ys, y ∈ xs := by
  have go : ∀ fuel (xs : List α) xss, chunks?.go n fuel xs = some xss → ∀ ys ∈ xss, ∀ y ∈ ys, y ∈ xs := by
    intro fuel
    induction fuel with
    | zero => intro xs xss h; cases xs with
      | nil => cases h; simp
      | cons => cases h
    | succ fuel ih => intro xs xss h; cases xs with
      | nil => cases h; simp
      | cons x xs =>
        simp only [chunks?.go] at h
        split at h
        · obtain ⟨rest, hr, rfl⟩ := Option.map_eq_some_iff.mp h
          intro ys hys y hy
          rcases List.mem_cons.mp hys with rfl | hys
          · exact List.mem_of_mem_take hy
          · exact List.mem_of_mem_drop (ih _ _ hr ys hys y hy)
        · cases h
  exact go _ _ _ h

/-- What `$irelaxed_laneselect_` chooses between: the mask, or its highest bit in all places. -/
theorem relaxed_select (h : 1 ≤ N) (i_1 i_2 i_3 : iN N) : Spec.irelaxed_laneselect_ P N i_1 i_2 i_3 =
    (Spec.relaxed2 P P.R_laneselect i_3 (if i_3.msb then BitVec.allOnes N else 0)).bind fun mask => (Spec.ibitselect_ N i_1 i_2 mask).map fun c => [c] := by
  -- The highest bit alone, and as many times as the lane has bits.
  have fits : uN.mk? N (N - 1) = some (BitVec.ofNat N (N - 1)) := count_fits (by omega)
  have shift : (BitVec.ofNat N (N - 1)).toNat % N = N - 1 := by
    rw [uN.mk?_eq_some.mp fits]; exact Nat.mod_eq_of_lt (by omega)
  have len : (Spec.ibits_ N i_3).length = N := highbits_length ..
  obtain ⟨b, hb, highest⟩ : ∃ b : Bit, (Spec.ibits_ N i_3).take 1 = [b] ∧ b.toNat = i_3.toNat / 2 ^ (N - 1) % 2 := by
    have e : Spec.ibits_ N i_3 = digit i_3.toNat (N - 1) :: Spec.highbits (N - 1) i_3.toNat := by
      rw [← highbits_succ, Nat.sub_add_cancel h]; rfl
    exact ⟨_, by rw [e]; rfl, digit_toNat ..⟩
  have bits : (List.replicate (N - 1) (0 : Bit) ++ [b]).length = N := by simp; omega
  obtain ⟨c, hc⟩ := bits_are_bijective.2.1 _ bits
  have top : Spec.ishr_ N .U i_3 (BitVec.ofNat N (N - 1)) = some c := by
    simp only [Spec.ishr_, shift, show N - (N - 1) = 1 by omega, hb]
    rw [ite_eq_left ⟨by omega, by omega⟩, ite_eq_left ⟨by simp; omega, by rw [List.length_drop, len]⟩, ite_eq_left (show [b].length = 1 from rfl)]
    exact inv_ibits_iff.mpr hc
  have small : c.toNat = b.toNat := by
    have e := (ibits_iff.mp hc).2
    rw [← e]
    have zeroes : ∀ k (bs : List Bit), Spec.number (List.replicate k (0 : Bit) ++ bs) = Spec.number bs := fun k bs => by
      induction k with
      | zero => rfl
      | succ k ih => rw [List.replicate_succ, List.cons_append, Spec.number, ih]; simp
    rw [zeroes]; simp [Spec.number]
  have one : uN.mk? 1 c.toNat = some b := by rw [small]; exact uN.mk?_eq_some.mpr rfl
  have spread : Spec.extend__ 1 N .S b = some (if i_3.msb then BitVec.allOnes N else 0) := by
    have whole : 2 ^ N = 2 * 2 ^ (N - 1) := by rw [← Nat.pow_succ', Nat.succ_eq_add_one, Nat.sub_add_cancel h]
    have p := Nat.two_pow_pos (N - 1)
    have lt := i_3.isLt
    have msb : i_3.msb = decide (2 ^ (N - 1) ≤ i_3.toNat) := BitVec.msb_eq_decide i_3
    rw [msb]
    by_cases s : 2 ^ (N - 1) ≤ i_3.toNat
    · have b1 : b = 1 := BitVec.eq_of_toNat_eq (by
        rw [highest, show i_3.toNat / 2 ^ (N - 1) = 1 from (Nat.div_eq_iff p).mpr ⟨by omega, by omega⟩]; rfl)
      have minus : Spec.inv_signed_ N (-1) = some (2 ^ N - 1) := by
        unfold Spec.inv_signed_
        rw [ite_eq_right (by omega), ite_eq_left ⟨h, by omega, by omega⟩, show (-1 : Int) + ((2 ^ N : Nat) : Int) = ((2 ^ N - 1 : Nat) : Int) by omega]; rfl
      rw [b1]
      simp only [Spec.extend__, show Spec.signed_ 1 (1 : Bit).toNat = some (-1) from rfl, Option.bind_eq_bind, Option.bind_some, minus, s, decide_true, ite_true]
      exact uN.mk?_eq_some.mpr (by simp)
    · have b0 : b = 0 := BitVec.eq_of_toNat_eq (by rw [highest, Nat.div_eq_of_lt (by omega)]; rfl)
      have none : Spec.inv_signed_ N 0 = some 0 := by unfold Spec.inv_signed_; rw [ite_eq_left ⟨by omega, h, by omega⟩]; rfl
      rw [b0]
      simp only [Spec.extend__, show Spec.signed_ 1 (0 : Bit).toNat = some 0 from rfl, Option.bind_eq_bind, Option.bind_some, none, s, decide_false]
      exact uN.mk?_eq_some.mpr (by simp)
  unfold Spec.irelaxed_laneselect_
  simp only [h, ite_true, Option.bind_eq_bind, fits, Option.bind_some, top, one, spread]
  cases Spec.relaxed2 P P.R_laneselect i_3 (if i_3.msb then BitVec.allOnes N else 0) with
  | none => rfl
  | some mask => simp only [Option.bind_some]; cases Spec.ibitselect_ N i_1 i_2 mask <;> rfl

section
variable (det : P.ND ≠ true)
include det

theorem first_choice {X : Type} (R : Relaxed2) (a b : X) : Spec.relaxed2 P R a b = some a := by simp [Spec.relaxed2, det]
theorem first_of_four {X : Type} (R : Relaxed4) (a b c d : X) : Spec.relaxed4 P R a b c d = some a := by simp [Spec.relaxed4, det]

/-- spec 016 FR1: "In the deterministic profile, the unfused behaviour is used": the sum of the product, rounded twice. -/
theorem madd_is_unfused {M E B : Nat} (w : Width N M E B) (z_1 z_2 z_3 : fN N) : Spec.frelaxed_madd_ P N z_1 z_2 z_3 =
    (Spec.fmul_ P N z_1 z_2).bind fun fs => (fs.mapM fun f => Spec.fadd_ P N f z_3).map List.flatten := by
  obtain ⟨out, e, _⟩ := there_is_a_result w (fma_gives (P := P) w z_1 z_2 z_3)
  unfold Spec.frelaxed_madd_
  simp only [Option.bind_eq_bind, e, Option.bind_some, first_choice det, concat_eq]
  cases Spec.fmul_ P N z_1 z_2 with
  | none => rfl
  | some fs => simp only [Option.bind_some]; cases fs.mapM fun f => Spec.fadd_ P N f z_3 <;> rfl

/-- spec 016 FR1: "… it behaves like regular fmin", and like regular `fmax`. -/
theorem relaxed_min_is_min (z_1 z_2 : fN N) : Spec.frelaxed_min_ P N z_1 z_2 = Spec.fmin_ P N z_1 z_2 ∧
    Spec.frelaxed_max_ P N z_1 z_2 = Spec.fmax_ P N z_1 z_2 := by
  constructor
  all_goals
    rcases z_1 with (_ | ⟨_ | _, _⟩ | _ | _) | (_ | ⟨_ | _, _⟩ | _ | _) <;> rcases z_2 with (_ | ⟨_ | _, _⟩ | _ | _) | (_ | ⟨_ | _, _⟩ | _ | _) <;>
      first | rfl | simp only [Spec.frelaxed_min_, Spec.frelaxed_max_, first_of_four det, Option.bind_eq_bind, Option.bind_fun_some]

/-- spec 016 FR1: "… it behaves like regular truncsatu", and like regular `truncsats`: in the range, what `trunc` gives is what `trunc_sat`
gives. -/
theorem relaxed_trunc_is_sat (h : 1 ≤ N') (sx : Sx) (z : fN N) :
    Spec.relaxed_trunc__ P N N' sx z = (Spec.trunc_sat__ N N' sx z).map Option.toList := by
  obtain ⟨us, hus⟩ : ∃ us, (List.range (2 ^ N')).mapM (fun i => uN.mk? N' i) = some us := by
    obtain ⟨us, hus, _⟩ := Nans.mapM_all (f := fun i => uN.mk? N' i) (xs := List.range (2 ^ N')) fun i hi =>
      ⟨BitVec.ofNat N' i, uN.mk?_eq_some.mpr (by simpa using Nat.mod_eq_of_lt (List.mem_range.mp hi))⟩
    exact ⟨us, hus⟩
  -- Out of the range the first choice is `trunc_sat` itself.
  have beyond (R : Relaxed2) : ((Spec.trunc_sat__ N N' sx z).bind fun i? => ((List.range (2 ^ N')).mapM fun i => uN.mk? N' i).bind fun us =>
      Spec.relaxed2 P R i?.toList us) = (Spec.trunc_sat__ N N' sx z).map Option.toList := by
    simp only [hus, Option.bind_some, first_choice det]
    cases Spec.trunc_sat__ N N' sx z <;> rfl
  -- In the range both cut off what is behind the point.
  have within {c : Prop} [Decidable c] {R : Relaxed2} (same : c → Spec.trunc__ N N' sx z = Spec.trunc_sat__ N N' sx z) :
      (if c then (Spec.trunc__ N N' sx z).bind fun i? => some i?.toList
        else (Spec.trunc_sat__ N N' sx z).bind fun i? => ((List.range (2 ^ N')).mapM fun i => uN.mk? N' i).bind fun us => Spec.relaxed2 P R i?.toList us) =
      (Spec.trunc_sat__ N N' sx z).map Option.toList := by
    split
    · next hc => rw [same hc]; cases Spec.trunc_sat__ N N' sx z <;> rfl
    · exact beyond R
  have p := Nat.two_pow_pos N'
  have p' := Nat.two_pow_pos (N' - 1)
  -- What both are for a number with a value, by the integer that it is cut off to.
  have unsigned {q : Rat} (low : 0 ≤ Spec.truncz q) (high : Spec.truncz q < ((2 ^ N' : Nat) : Int)) : ((Int.toNat? (Spec.truncz q)).bind fun n =>
      (uN.mk? N' n).bind fun c => some (some c)) = (Spec.sat_u_ N' (Spec.truncz q)).bind fun n => (uN.mk? N' n).bind fun c => some (some c) := by
    rw [show Spec.sat_u_ N' (Spec.truncz q) = Int.toNat? (Spec.truncz q) by unfold Spec.sat_u_; rw [ite_eq_right (by omega), ite_eq_right (by omega)]]
  have signed {q : Rat} (low : -((2 ^ (N' - 1) : Nat) : Int) ≤ Spec.truncz q) (high : Spec.truncz q < ((2 ^ (N' - 1) : Nat) : Int)) :
      Spec.sat_s_ N' (Spec.truncz q) = Spec.truncz q := by
    unfold Spec.sat_s_; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have wide {n : Int} (low : 0 ≤ n) (high : n < ((2 ^ N' : Nat) : Int)) : (-1) < n ∧ n < ((2 ^ N' : Nat) : Int) := ⟨by omega, high⟩
  rcases z with (⟨m, x, ok⟩ | ⟨m, ok⟩ | _ | ⟨n, ok⟩) | (⟨m, x, ok⟩ | ⟨m, ok⟩ | _ | ⟨n, ok⟩) <;> cases sx
  all_goals simp only [Spec.relaxed_trunc__, Option.bind_eq_bind]
  all_goals refine within fun hc => ?_
  all_goals first
    | (exfalso; simp [Spec.rational] at hc; done)
    | skip
  all_goals
    obtain ⟨q, hq⟩ := subnorm_or_norm hc.1
  all_goals
    simp only [hq, Option.mem_some_iff, exists_eq_left'] at hc
    simp only [Spec.trunc__, Spec.trunc_sat__, Spec.fval_, hq, Option.bind_eq_bind, Option.bind_some, Option.mem_some_iff, exists_eq_left']
  all_goals first
    | (rw [ite_eq_left (wide hc.2.1 hc.2.2)]; exact unsigned hc.2.1 hc.2.2)
    | (rw [ite_eq_left ⟨h, by have := hc.2.2.1; omega, hc.2.2.2⟩, signed hc.2.2.1 hc.2.2.2])

/-- spec 016 FR1: "… it behaves like signed dot product." -/
theorem relaxed_dot_is_dot (is_1 is_2 : List (iN N)) (h : 1 ≤ N) : Spec.ivrelaxed_dot_ P N is_1 is_2 = Spec.ivdot_ N is_1 is_2 := by
  have sums : ∀ xs : List (iN N × iN N), ∃ out, (xs.mapM fun (a, b) => Spec.iadd_sat_ N .S a b) = some out := fun xs => by
    obtain ⟨out, e, _⟩ := Nans.mapM_all (f := fun (x : iN N × iN N) => Spec.iadd_sat_ N .S x.1 x.2) (xs := xs) fun x _ => by
      obtain ⟨n, e, small⟩ := sat_s_fits h (x.1.toInt + x.2.toInt)
      exact ⟨BitVec.ofNat N n, by
        simp only [Spec.iadd_sat_, signed_eq h, Option.bind_eq_bind, Option.bind_some, e]
        exact uN.mk?_eq_some.mpr (by simpa using Nat.mod_eq_of_lt small)⟩
    exact ⟨out, e⟩
  unfold Spec.ivrelaxed_dot_ Spec.ivdot_ Spec.ivdot_sat_
  simp only [Option.bind_eq_bind, first_choice det]
  split
  · cases chunks? 2 ((List.zip is_1 is_2).map fun (i_1, i_2) => Spec.imul_ N i_1 i_2) with
    | none => rfl
    | some chunks =>
      simp only [Option.bind_some]
      cases (chunks.mapM fun is => match is with | [j_1, j_2] => some j_1 | _ => none) with
      | none => rfl
      | some xs =>
        simp only [Option.bind_some]
        cases (chunks.mapM fun is => match is with | [j_1, j_2] => some j_2 | _ => none) with
        | none => rfl
        | some ys =>
          simp only [Option.bind_some]
          split
          · obtain ⟨out, e⟩ := sums (List.zip xs ys)
            rw [Option.bind_some, e]; rfl
          · rfl
  · rfl

/-- spec 016 FR1: "… it behaves like regular ivswizzle." -/
theorem relaxed_swizzle_is_swizzle (cs : List (iN N)) (some_lane : cs ≠ []) (i : iN N) :
    Spec.irelaxed_swizzle_lane_ P N cs i = Spec.iswizzle_lane_ N cs i := by
  rw [relaxed_swizzle_lane]
  unfold Spec.iswizzle_lane_
  have zero : uN.mk? N 0 = some 0 := ite_eq_left (Nat.two_pow_pos N)
  obtain ⟨c, hc⟩ : ∃ c, cs[i.toNat % cs.length]? = some c :=
    ⟨_, List.getElem?_eq_getElem (Nat.mod_lt _ (List.length_pos_iff.mpr some_lane))⟩
  simp only [some_lane, hc, Option.bind_some, first_choice det, zero, ite_false, ite_self]

/-- spec 016 FR1: "… it behaves like ibitselect." -/
theorem relaxed_select_is_select (h : 1 ≤ N) (i_1 i_2 i_3 : iN N) :
    Spec.irelaxed_laneselect_ P N i_1 i_2 i_3 = (Spec.ibitselect_ N i_1 i_2 i_3).map fun c => [c] := by
  rw [relaxed_select h, first_choice det]; rfl

/-- spec 016 FR1: "… it behaves like regular iq15mulrsats", for lanes of 16 bits, which are the ones that it has. -/
theorem relaxed_q15_is_q15 (i_1 i_2 : iN 16) : Spec.irelaxed_q15mulr_ P 16 .S i_1 i_2 = (Spec.iq15mulr_sat_ 16 .S i_1 i_2).map fun c => [c] := by
  have low : Spec.inv_signed_ 16 (-((2 ^ (16 - 1) : Nat) : Int)) = some 0x8000 := rfl
  simp only [Spec.irelaxed_q15mulr_, low, Option.mem_some_iff, exists_eq_left', Option.bind_eq_bind, Option.bind_some]
  split
  · next h =>
    have e_1 : i_1 = 0x8000 := BitVec.eq_of_toNat_eq h.2.1
    have e_2 : i_2 = 0x8000 := BitVec.eq_of_toNat_eq h.2.2
    rw [e_1, e_2, largest_product, ite_eq_left (by decide), show uN.mk? 16 (2 ^ (16 - 1) - 1) = some 0x7FFF from rfl,
      show uN.mk? 16 0x8000 = some 0x8000 from rfl]
    simp only [Option.bind_some, first_choice det]; rfl
  · cases Spec.iq15mulr_sat_ 16 .S i_1 i_2 <;> rfl

end

/-! And which operands the choice makes a difference for: for all others there is one result, whatever was chosen. -/

/-- spec 016 FR1: "Relaxed minimum is implementation-dependent for NaNs and for zeroes with different signs", and so is the maximum. -/
theorem relaxed_min_depends {z_1 z_2 : fN N} (n_1 : ¬Nans.IsNan z_1) (n_2 : ¬Nans.IsNan z_2)
    (h : ∀ ok ok', ¬(z_1 = .POS (.SUBNORM 0 ok) ∧ z_2 = .NEG (.SUBNORM 0 ok'))) (h' : ∀ ok ok', ¬(z_1 = .NEG (.SUBNORM 0 ok) ∧ z_2 = .POS (.SUBNORM 0 ok'))) :
    Spec.frelaxed_min_ P N z_1 z_2 = Spec.fmin_ P N z_1 z_2 ∧ Spec.frelaxed_max_ P N z_1 z_2 = Spec.fmax_ P N z_1 z_2 := by
  rcases z_1 with (_ | ⟨_ | _, a⟩ | _ | _) | (_ | ⟨_ | _, a⟩ | _ | _) <;> first | (exfalso; exact n_1 trivial; done) | skip
  all_goals
    rcases z_2 with (_ | ⟨_ | _, b⟩ | _ | _) | (_ | ⟨_ | _, b⟩ | _ | _) <;> first | (exfalso; exact n_2 trivial; done) | skip
  all_goals first
    | exact ⟨rfl, rfl⟩
    | (exfalso; exact h a b ⟨rfl, rfl⟩)
    | (exfalso; exact h' a b ⟨rfl, rfl⟩)

/-- spec 016 FR1: "Relaxed Q15 multiplication is implementation-dependent when the result overflows": that is where both are the smallest
number. -/
theorem relaxed_q15_depends (h : 1 ≤ N) {i_1 i_2 : iN N} (other : ¬(i_1.toInt = -2 ^ (N - 1) ∧ i_2.toInt = -2 ^ (N - 1))) :
    Spec.irelaxed_q15mulr_ P N .S i_1 i_2 = (Spec.iq15mulr_sat_ N .S i_1 i_2).map fun c => [c] := by
  simp only [Spec.irelaxed_q15mulr_, Option.bind_eq_bind]
  rw [ite_eq_right]
  · cases Spec.iq15mulr_sat_ N .S i_1 i_2 <;> rfl
  · rintro ⟨_, n, low, e_1, e_2⟩
    have value := ((signed_is_bijective h).2.2 _ _).mpr low
    have p : ((2 ^ (N - 1) : Nat) : Int) = 2 ^ (N - 1) := Int.natCast_pow 2 (N - 1)
    refine other ⟨?_, ?_⟩
    · rw [← e_1, signed_eq h, p] at value; exact Option.some.inj value
    · rw [← e_2, signed_eq h, p] at value; exact Option.some.inj value

/-- spec 016 FR1: "Relaxed unsigned truncation is non-deterministic for NaNs and out-of-range values", and so is the signed one: where
`trunc` has a result, it is the only one. -/
theorem relaxed_trunc_depends {sx : Sx} {z : fN N} {c : iN N'} (h : Spec.trunc__ N N' sx z = some (some c)) :
    Spec.relaxed_trunc__ P N N' sx z = some [c] := by
  have taken {cond : Prop} [Decidable cond] {other : Option (List (iN N'))} (within : cond) :
      (if cond then (Spec.trunc__ N N' sx z).bind fun i? => some i?.toList else other) = some [c] := by rw [ite_eq_left within, h]; rfl
  rcases z with (⟨m, x, ok⟩ | ⟨m, ok⟩ | _ | ⟨n, ok⟩) | (⟨m, x, ok⟩ | ⟨m, ok⟩ | _ | ⟨n, ok⟩) <;> cases sx <;> first | (exfalso; cases h; done) | skip
  all_goals
    simp only [Spec.relaxed_trunc__, Option.bind_eq_bind]
    refine taken ?_
    simp only [Spec.trunc__] at h
    split at h
    · next within => first
        | exact ⟨rfl, within.imp fun q hq => ⟨hq.1, by omega, hq.2.2⟩⟩
        | exact ⟨rfl, within.1, within.2.imp fun q hq => ⟨hq.1, by omega, hq.2.2⟩⟩
    · cases h

/-- spec 016 FR1: "Relaxed swizzle is implementation-dependent if the signed interpretation of any of the 8-bit indices in j^n is larger
than or equal to 16." -/
theorem relaxed_swizzle_depends {cs : List (iN 8)} (lanes : cs.length = 16) {i : iN 8} (small : i.toInt < 16) :
    Spec.irelaxed_swizzle_lane_ P 8 cs i = Spec.iswizzle_lane_ 8 cs i := by
  rw [relaxed_swizzle_lane]
  unfold Spec.iswizzle_lane_
  split
  · rfl
  · next h =>
    have : i.toInt < 0 := by rw [BitVec.toInt_eq_toNat_cond] at small ⊢; split at small <;> omega
    rw [ite_eq_left this]; rfl

/-- What a lane of 8 bits becomes with 16 bits, by its sign and without. -/
theorem extended_byte (i : iN 8) : ∃ a b, Spec.extend__ 8 16 .S i = some a ∧ Spec.extend__ 8 16 .U i = some b ∧ a.toInt = i.toInt ∧ b.toInt = i.toNat := by
  obtain ⟨a, ha⟩ := extend_defined (N' := 16) (by decide) (by decide) .S i
  obtain ⟨b, hb⟩ := extend_defined (N' := 16) (by decide) (by decide) .U i
  refine ⟨a, b, ha, hb, ?_, ?_⟩
  · simp only [Spec.extend__, signed_eq (by decide : 1 ≤ 8), Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at ha
    obtain ⟨n, hn, hc⟩ := ha
    have e := ((signed_is_bijective (by decide : 1 ≤ 16)).2.2 _ _).mpr hn
    rw [← uN.mk?_eq_some.mp hc, signed_eq (by decide)] at e
    exact Option.some.inj e
  · have e := unsigned_extension_keeps_the_value hb
    have := i.isLt
    rw [BitVec.toInt_eq_toNat_cond, ite_eq_left (by omega), e]

/-- spec 016 FR1: "Relaxed dot product is implementation-dependent when the second operand is negative in a signed interpretation": where it
is not, it is the same number with and without a sign, and the sum of two products is no larger than a lane of 16 bits can hold. -/
theorem relaxed_dot_depends {is_1 is_2 : List (iN 8)} (positive : ∀ i ∈ is_2, 0 ≤ i.toInt) :
    is_2.mapM (Spec.extend__ 8 16 .S) = is_2.mapM (Spec.extend__ 8 16 .U) ∧ ∀ xs ys, is_1.mapM (Spec.extend__ 8 16 .S) = some xs →
      is_2.mapM (Spec.extend__ 8 16 .S) = some ys → Spec.ivrelaxed_dot_ P 16 xs ys = Spec.ivdot_ 16 xs ys := by
  refine ⟨mapM_congr fun i hi => ?_, fun xs ys hx hy => ?_⟩
  · obtain ⟨a, b, ha, hb, va, vb⟩ := extended_byte i
    have := positive i hi
    rw [ha, hb, BitVec.toInt_inj.mp (va.trans (by rw [vb]; rw [BitVec.toInt_eq_toNat_cond] at this ⊢; split at this <;> omega))]
  have from_1 : ∀ x ∈ xs, -128 ≤ x.toInt ∧ x.toInt ≤ 127 := fun x hx' => by
    obtain ⟨i, _, e⟩ := mapM_from hx x hx'
    obtain ⟨a, _, ha, _, va, _⟩ := extended_byte i
    rw [ha] at e; cases e; rw [va]
    have := BitVec.le_toInt i; have := BitVec.toInt_lt (x := i); omega
  have from_2 : ∀ y ∈ ys, 0 ≤ y.toInt ∧ y.toInt ≤ 127 := fun y hy' => by
    obtain ⟨i, hi, e⟩ := mapM_from hy y hy'
    obtain ⟨a, _, ha, _, va, _⟩ := extended_byte i
    rw [ha] at e; cases e; rw [va]
    have := positive i hi; have := BitVec.toInt_lt (x := i); omega
  -- A product of two such numbers, and a sum of two such products.
  have product : ∀ j ∈ (List.zip xs ys).map (fun (x, y) => Spec.imul_ 16 x y), -16256 ≤ j.toInt ∧ j.toInt ≤ 16129 := fun j hj => by
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := List.mem_map.mp hj
    have b_1 := from_1 x (List.of_mem_zip hxy).1
    have b_2 := from_2 y (List.of_mem_zip hxy).2
    have low : -128 * 127 ≤ x.toInt * y.toInt := by
      have := Int.mul_le_mul_of_nonneg_right (by omega : -128 ≤ x.toInt) b_2.1; omega
    have high : x.toInt * y.toInt ≤ 127 * 127 := by
      have := Int.mul_le_mul_of_nonneg_right b_1.2 b_2.1; omega
    have e : (Spec.imul_ 16 x y).toInt = x.toInt * y.toInt := by
      rw [show Spec.imul_ 16 x y = x * y from rfl, BitVec.toInt_mul]
      exact Int.bmod_eq_of_le (by omega) (by omega)
    rw [e]; omega
  have sum {j_1 j_2 : iN 16} (h_1 : -16256 ≤ j_1.toInt ∧ j_1.toInt ≤ 16129) (h_2 : -16256 ≤ j_2.toInt ∧ j_2.toInt ≤ 16129) :
      Spec.iadd_sat_ 16 .S j_1 j_2 = some (Spec.iadd_ 16 j_1 j_2) := by
    have inside : Spec.sat_s_ 16 (j_1.toInt + j_2.toInt) = j_1.toInt + j_2.toInt := by
      unfold Spec.sat_s_; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    obtain ⟨n, e, small⟩ := inv_signed_fits (N := 16) (by decide) (i := j_1.toInt + j_2.toInt) (by omega) (by omega)
    simp only [Spec.iadd_sat_, signed_eq (by decide : 1 ≤ 16), Option.bind_eq_bind, Option.bind_some, inside, e]
    have fits : uN.mk? 16 n = some (BitVec.ofNat 16 n) := uN.mk?_eq_some.mpr (by simpa using Nat.mod_eq_of_lt small)
    rw [fits]
    refine congrArg some (BitVec.toInt_inj.mp ?_)
    have v := ((signed_is_bijective (by decide : 1 ≤ 16)).2.2 _ _).mpr e
    rw [← uN.mk?_eq_some.mp fits, signed_eq (by decide)] at v
    rw [Option.some.inj v, show Spec.iadd_ 16 j_1 j_2 = j_1 + j_2 from rfl, BitVec.toInt_add]
    exact (Int.bmod_eq_of_le (by omega) (by omega)).symm
  have same : Spec.ivdot_sat_ 16 xs ys = Spec.ivdot_ 16 xs ys := by
    unfold Spec.ivdot_ Spec.ivdot_sat_
    simp only [Option.bind_eq_bind]
    split
    · cases e : chunks? 2 ((List.zip xs ys).map fun (x, y) => Spec.imul_ 16 x y) with
      | none => rfl
      | some chunks =>
        have inside : ∀ is ∈ chunks, ∀ j ∈ is, -16256 ≤ j.toInt ∧ j.toInt ≤ 16129 := fun is h j hj => product j (chunks_from e is h j hj)
        simp only [Option.bind_some]
        refine Option.bind_congr fun js e_1 => Option.bind_congr fun js' e_2 => ?_
        split
        · refine mapM_some fun p hp => sum ?_ ?_
          · obtain ⟨is, h, e⟩ := mapM_from e_1 p.1 (List.of_mem_zip hp).1
            split at e
            · cases e; exact inside _ h _ (by simp)
            · cases e
          · obtain ⟨is, h, e⟩ := mapM_from e_2 p.2 (List.of_mem_zip hp).2
            split at e
            · cases e; exact inside _ h _ (by simp)
            · cases e
        · rfl
    · rfl
  have both (R : Relaxed2) (x : List (iN 16)) : Spec.relaxed2 P R x x = some x := either_is_the_same R x
  unfold Spec.ivrelaxed_dot_
  rw [same]
  cases Spec.ivdot_ 16 xs ys with
  | none => rfl
  | some out => exact both _ _

/-- spec 016 FR1: "Relaxed lane selection is non-deterministic when the mask mixes set and cleared bits, since the value of the high bit may
or may not be expanded to all bits." -/
theorem relaxed_select_depends (h : 1 ≤ N) (i_1 i_2 : iN N) {i_3 : iN N} (same : i_3 = 0 ∨ i_3 = BitVec.allOnes N) :
    Spec.irelaxed_laneselect_ P N i_1 i_2 i_3 = (Spec.ibitselect_ N i_1 i_2 i_3).map fun c => [c] := by
  have e : (if i_3.msb then BitVec.allOnes N else 0) = i_3 := by
    rcases same with rfl | rfl
    · simp
    · simp [BitVec.msb_allOnes (by omega : 0 < N)]
  rw [relaxed_select h, e, either_is_the_same]; rfl

end Wasm.Sentences
