import Wasm.Validation.Sequences

/-!
# What instructions ask for besides their operands

Alignments, offsets, lanes, atomic accesses, defaults, packed fields and the top of a hierarchy: each test of the algorithm is the condition of the rule (spec 016 FR16).
-/

namespace Wasm.Validation

open Types

variable {C : Wasm.Context} {cs : List DefType} {K : Context}

/-! ## Numbers and vectors stay as they are -/

@[simp] theorem close_num (nt : NumType) : close cs nt.toValType = nt.toValType := num_subst nt _
@[simp] theorem close_vec (vt : VecType) : close cs vt.toValType = vt.toValType := vec_subst vt _
@[simp] theorem close_addr (at_ : AddrType) : close cs at_.toValType = at_.toValType := by cases at_ <;> rfl
@[simp] theorem close_i32 : close cs .I32 = .I32 := rfl
@[simp] theorem close_i64 : close cs .I64 = .I64 := rfl
@[simp] theorem close_v128 : close cs .V128 = .V128 := rfl
theorem close_abs {n : Option Null} {ht : HeapType} (h : isAbstract ht = true) : close cs (.REF n ht) = .REF n ht := by cases ht <;> first | rfl | cases h

theorem good_num (nt : NumType) : Good C nt.toValType := by cases nt <;> trivial
theorem good_vec (vt : VecType) : Good C vt.toValType := by cases vt; trivial
theorem good_addr (at_ : AddrType) : Good C at_.toValType := by cases at_ <;> trivial
theorem goodHeap_abs {ht : HeapType} (h : isAbstract ht = true) : GoodHeap C ht := ⟨abstract_ok h, (closed_abstract (cs := []) h).fit⟩
theorem good_abs {n : Option Null} {ht : HeapType} (h : isAbstract ht = true) : Good C (.REF n ht) := goodHeap_abs h

/-- What a value of a storage type is on the stack. -/
theorem close_unpack (zt : StorageType) : Spec.unpack (zt.subst (closing cs)) = close cs (Spec.unpack zt) := by cases zt <;> rfl

theorem good_unpack {zt : StorageType} (h : zt.Every (GoodHeap C)) : Good C (Spec.unpack zt) := by cases zt <;> first | exact h | trivial

/-! ## Fractions -/

theorem le_quotient (a N : Nat) : ((a : Nat) : Rat) ≤ (N : Rat) / (8 : Rat) ↔ a ≤ N / 8 := by
  rw [← Rat.not_lt, Rat.div_lt_iff (by decide), Nat.le_div_iff_mul_le (by decide), ← Nat.not_lt, show ((a : Nat) : Rat) * 8 = ((a * 8 : Nat) : Rat) by rw [Rat.natCast_mul]; rfl, Rat.natCast_lt_natCast]

theorem eq_quotient {a N : Nat} (h : 8 ∣ N) : ((a : Nat) : Rat) = (N : Rat) / (8 : Rat) ↔ a = N / 8 := by
  obtain ⟨k, rfl⟩ := h
  have : ((8 * k : Nat) : Rat) / (8 : Rat) = (k : Rat) := by rw [Nat.mul_comm, Rat.natCast_mul]; exact Rat.mul_div_cancel (by decide)
  rw [this, Nat.mul_div_cancel_left k (by decide), Rat.natCast_inj]

theorem lt_lanes {i N : Nat} (h : N ∣ 128) (n : N ≠ 0) : (i : Rat) < (128 : Rat) / (N : Rat) ↔ i < 128 / N := by
  obtain ⟨k, e⟩ := h
  have : (128 : Rat) / (N : Rat) = (k : Rat) := by
    rw [show (128 : Rat) = ((128 : Nat) : Rat) from rfl, e, Nat.mul_comm, Rat.natCast_mul]
    exact Rat.mul_div_cancel (by exact_mod_cast n)
  rw [this, e, Nat.mul_div_cancel_left k (Nat.pos_of_ne_zero n), Rat.natCast_lt_natCast]

/-! ## Memories -/

theorem memarg_iff {ao : MemArg} {at_ : AddrType} {N : Nat} : Spec.Memarg_ok ao at_ N ↔ 2 ^ ao.ALIGN.toNat ≤ N / 8 ∧ ao.OFFSET.toNat < 2 ^ Spec.size at_.toNumType := by
  constructor
  · intro h; cases h with | mk a b => exact ⟨(le_quotient _ _).mp a, b⟩
  · obtain ⟨a, o⟩ := ao; exact fun ⟨h, k⟩ => .mk ((le_quotient _ _).mpr h) k

theorem memarg_atomic_iff {ao : MemArg} {at_ : AddrType} {N : Nat} (d : 8 ∣ N) : Spec.Memarg_ok_atomic ao at_ N ↔ 2 ^ ao.ALIGN.toNat = N / 8 ∧ ao.OFFSET.toNat < 2 ^ Spec.size at_.toNumType := by
  constructor
  · intro h; cases h with | mk a b => exact ⟨(eq_quotient d).mp a, b⟩
  · obtain ⟨a, o⟩ := ao; exact fun ⟨h, k⟩ => .mk ((eq_quotient d).mpr h) k

theorem access_ok (s : Stands C cs K) {x : MemIdx} {ao : MemArg} {N : Nat} {t : ValType} : access K x ao N = .ok t ↔
    ∃ at_ lim sh, C.MEMS[x.toNat]? = some (.PAGE at_ lim sh) ∧ Spec.Memarg_ok ao at_ N ∧ t = at_.toValType := by
  have e : access K x ao N = (look "memory" K.mems x).bind fun mt => if 2 ^ ao.ALIGN.toNat > N / 8 then .error .alignment else if ao.OFFSET.toNat ≥ 2 ^ Spec.size mt.addrtype.toNumType then .error .offset else .ok mt.addrtype.toValType := by
    unfold access
    cases look "memory" K.mems x with
    | error _ => rfl
    | ok mt => simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw, pure, Except.pure]; repeat' split
  rw [e, bind_ok]
  constructor
  · rintro ⟨⟨at_, lim, sh⟩, m, h⟩
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i a b; cases h; exact ⟨at_, lim, sh, s.mem.mp m, memarg_iff.mpr ⟨Nat.not_lt.mp a, Nat.not_le.mp b⟩, rfl⟩
  · rintro ⟨at_, lim, sh, m, ok, rfl⟩
    obtain ⟨a, b⟩ := memarg_iff.mp ok
    exact ⟨_, s.mem.mpr m, by rw [ite_eq_right (Nat.not_lt.mpr a), ite_eq_right (Nat.not_le.mpr b)]⟩

theorem atomic_ok (s : Stands C cs K) {x : MemIdx} {ao : MemArg} {nt : NumType} {N : Nat} {t : ValType} (d : 8 ∣ N) : atomic K x ao nt N = .ok t ↔
    (∃ inn : Inn, nt = inn.toNumType) ∧ ∃ at_ lim sh, C.MEMS[x.toNat]? = some (.PAGE at_ lim sh) ∧ Spec.Memarg_ok_atomic ao at_ N ∧ t = at_.toValType := by
  have e : atomic K x ao nt N = (look "memory" K.mems x).bind fun mt => if nt = .F32 ∨ nt = .F64 then .error (.mismatch "an atomic access is one of integers") else
      if 2 ^ ao.ALIGN.toNat ≠ N / 8 then .error .atomicAlignment else if ao.OFFSET.toNat ≥ 2 ^ Spec.size mt.addrtype.toNumType then .error .offset else .ok mt.addrtype.toValType := by
    unfold atomic
    cases look "memory" K.mems x with
    | error _ => rfl
    | ok mt => simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw, pure, Except.pure]; repeat' split
  have int : (∃ inn : Inn, nt = inn.toNumType) ↔ ¬(nt = .F32 ∨ nt = .F64) := by
    cases nt
    · exact ⟨fun _ => by simp, fun _ => ⟨.I32, rfl⟩⟩
    · exact ⟨fun _ => by simp, fun _ => ⟨.I64, rfl⟩⟩
    · exact ⟨fun ⟨inn, e⟩ => (by cases inn <;> cases e), fun h => absurd (.inl rfl) h⟩
    · exact ⟨fun ⟨inn, e⟩ => (by cases inn <;> cases e), fun h => absurd (.inr rfl) h⟩
  rw [e, bind_ok, int]
  constructor
  · rintro ⟨⟨at_, lim, sh⟩, m, h⟩
    split at h
    · cases h
    · rename_i i
      split at h
      · cases h
      · split at h
        · cases h
        · rename_i a b; cases h; exact ⟨i, at_, lim, sh, s.mem.mp m, (memarg_atomic_iff d).mpr ⟨Decidable.not_not.mp a, Nat.not_le.mp b⟩, rfl⟩
  · rintro ⟨i, at_, lim, sh, m, ok, rfl⟩
    obtain ⟨a, b⟩ := (memarg_atomic_iff d).mp ok
    exact ⟨_, s.mem.mpr m, by rw [ite_eq_right i, ite_eq_right (fun n => n a), ite_eq_right (Nat.not_le.mpr b)]⟩

theorem lane_ok {i n : Nat} : lane i n = .ok () ↔ i < n := by
  unfold lane; split
  · rename_i h; exact ⟨fun _ => h, fun _ => rfl⟩
  · rename_i h; exact ⟨fun e => (by cases e), fun e => absurd e h⟩

theorem sz_cases (sz : Sz) : sz.i ∣ 128 ∧ sz.i ≠ 0 ∧ 8 ∣ sz.i := by
  obtain ⟨i, h⟩ := sz
  rcases h with ((rfl | rfl) | rfl) | rfl <;> exact ⟨by decide, by decide, by decide⟩

theorem size_cases (nt : NumType) : 8 ∣ Spec.size nt := by cases nt <;> decide

theorem storeBits_cases (nt : NumType) (op : Option (StoreOp nt)) : 8 ∣ storeBits nt op := by
  cases op with
  | none => exact size_cases nt
  | some op => cases nt with
    | I32 => exact (sz_cases (StoreOp.Inn.sz op)).2.2
    | I64 => exact (sz_cases (StoreOp.Inn.sz op)).2.2
    | F32 => exact nomatch op
    | F64 => exact nomatch op

/-! ## Defaults and packed fields -/

theorem defaultable_iff {t : ValType} (n : t ≠ .BOT) : Spec.Defaultable t ↔ defaultable t = true := by
  have zero (N : Nat) (h : N = 32 ∨ N = 64) : ∃ z, Spec.fzero N = some z := by
    rcases h with rfl | rfl <;> exact Option.isSome_iff_exists.mp rfl
  constructor
  · intro h
    cases h with
    | mk e d => cases t with
      | REF null? ht => cases null? with
        | none => cases e; exact absurd rfl d
        | some _ => rfl
      | _ => rfl
  · intro h
    cases t with
    | BOT => exact absurd rfl n
    | F32 => obtain ⟨z, e⟩ := zero 32 (.inl rfl); exact .mk (val? := some (.CONST .F32 z)) (by simp only [Spec.default_, Spec.size, e, Option.bind_eq_bind, Option.bind_some]) (by simp)
    | F64 => obtain ⟨z, e⟩ := zero 64 (.inr rfl); exact .mk (val? := some (.CONST .F64 z)) (by simp only [Spec.default_, Spec.size, e, Option.bind_eq_bind, Option.bind_some]) (by simp)
    | REF null? ht => cases null? with
      | none => cases h
      | some _ => exact .mk rfl (by simp)
    | _ => exact .mk rfl (by simp)

theorem defaultable_close (t : ValType) : defaultable (close cs t) = defaultable t := by
  cases t with
  | REF n ht => cases n <;> rfl
  | _ => rfl

theorem numeric_iff {zt : StorageType} : (∃ (nt : NumType) (vt : VecType), Spec.unpack zt = nt.toValType ∨ Spec.unpack zt = vt.toValType) ↔ isNumeric zt = true := by
  constructor
  · rintro ⟨nt, vt, h⟩; cases zt <;> first | rfl | (rcases h with h | h <;> cases nt <;> cases vt <;> cases h)
  · intro h
    cases zt <;> first | exact ⟨.I32, .V128, .inl rfl⟩ | exact ⟨.I64, .V128, .inl rfl⟩ | exact ⟨.F32, .V128, .inl rfl⟩ | exact ⟨.F64, .V128, .inl rfl⟩ | exact ⟨.I32, .V128, .inr rfl⟩ | cases h

theorem numeric_close (zt : StorageType) : isNumeric (zt.subst (closing cs)) = isNumeric zt := by cases zt <;> rfl

theorem signed_ok {sx? : Option Sx} {zt : StorageType} {t : ValType} : signed sx? zt = .ok t ↔ (sx? ≠ none ↔ Spec.is_packtype zt = true) ∧ t = Spec.unpack zt := by
  have pack : Spec.is_packtype zt = true ↔ zt = .I8 ∨ zt = .I16 := by cases zt <;> simp [Spec.is_packtype, Spec.unpack, ValType.toStorageType]
  rw [pack]
  cases zt <;> cases sx? <;> simp [signed, eq_comm]

theorem packed_close (zt : StorageType) : Spec.is_packtype (zt.subst (closing cs)) = Spec.is_packtype zt := by cases zt <;> simp [Spec.is_packtype, Spec.unpack, ValType.toStorageType, StorageType.subst]

/-! ## Hierarchies -/

/-- The top that the algorithm takes is that of the hierarchy. -/
theorem top_of (r : Ready C cs) {a : HeapType} (f : Fit C a) (n : a ≠ .BOT) : ∃ t : Hierarchy, hierarchy? C a = some t ∧ topOf (a.subst (closing cs)) = t.top := by
  rcases f.split r.closed with ⟨h, e⟩ | ⟨d, s, _, e, sh, ct, x, k⟩
  · rw [show a.subst (closing cs) = a from e]
    cases a <;> first | exact absurd rfl n | exact ⟨_, rfl, rfl⟩ | cases h
  · refine ⟨s.hierarchy, hierarchy_of_shape sh, ?_⟩
    rw [show a.subst (closing cs) = d.toHeapType from e]
    subst k
    obtain ⟨rt, i⟩ := d
    cases ct <;> simp [topOf, DefType.toHeapType, isAny, isFunc, x, shapeOf, Shape.hierarchy, Hierarchy.top]

/-- spec 016 FR16: what a type matches matches the top of its hierarchy, and so does the type. -/
theorem above_below_top (r : Ready C cs) {a : HeapType} (g : GoodHeap C a) (n : a ≠ .BOT) : isAbstract (topOf (a.subst (closing cs))) = true ∧ Spec.Heaptype_sub C a (topOf (a.subst (closing cs))) ∧
    ∀ b, Spec.Heaptype_ok C b → Spec.Heaptype_sub C a b → Spec.Heaptype_sub C b (topOf (a.subst (closing cs))) := by
  obtain ⟨t, h, e⟩ := top_of r g.2 n
  have c := chainedContext r.valid
  have top : Known C t.top := .inl (by cases t <;> rfl)
  let K := keys r.closed
  have up {b : HeapType} (kb : Known C b) (nb : b ≠ .BOT) (hb : hierarchy? C b = some t) : Spec.Heaptype_sub C b t.top := by
    obtain ⟨t', h', b', _⟩ := in_hierarchy K kb nb
    cases hb.symm.trans h'
    exact sub_of_below c (goodRecs r.valid) b' kb top
  rw [e]
  refine ⟨by cases t <;> rfl, up g.2.known n h, fun b ok s => ?_⟩
  have kb := chained_of_ok c ok
  have below := below_of_sub s K c g.2.known kb
  obtain ⟨t', h₁, h₂⟩ := hierarchy_of_below below n
  cases h.symm.trans h₁
  exact up kb (fun e => n (below_bot (e ▸ below))) h₂

end Wasm.Validation
