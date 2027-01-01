import Wasm.Validation.Blocks

/-!
# Constant expressions and external types

An expression that gives a value while a module is instantiated has only constant instructions. The types of memories, tables, globals, tags and functions are checked and closed, and each condition of the algorithm is
that of its rule (spec 016 FR16).
-/

namespace Wasm.Validation

open Types

variable {C : Wasm.Context} {cs : List DefType} {K : Context}

/-! ## Constant instructions -/

theorem constant_ok (s : Stands C cs K) (i : Instr) : constant K i = .ok () ↔ Spec.Instr_const C i := by
  have arith {inn : Inn} {op : BinOp.Inn inn} : (op = .ADD ∨ op = .SUB ∨ op = .MUL) ↔ cast (BinOp_of_Inn inn) op ∈ [cast (BinOp_of_Inn inn) BinOp.Inn.ADD, cast (BinOp_of_Inn inn) BinOp.Inn.SUB, cast (BinOp_of_Inn inn) BinOp.Inn.MUL] := by
    cases inn with
    | I32 => show _ ↔ op ∈ [BinOp.Inn.ADD, BinOp.Inn.SUB, BinOp.Inn.MUL]; simp
    | I64 => show _ ↔ op ∈ [BinOp.Inn.ADD, BinOp.Inn.SUB, BinOp.Inn.MUL]; simp
  cases i with
  | GLOBAL_GET x =>
    show (look "global" K.globals x >>= fun gt => if gt.mut?.isNone then pure () else throw Invalid.constant) = _ ↔ _
    rw [do_ok]
    constructor
    · rintro ⟨_, e, h⟩
      obtain ⟨m, t, here, _, rfl⟩ := s.global_.mp e
      obtain ⟨n, _⟩ := if_ok.mp h
      cases m with
      | none => exact .global_get here
      | some _ => cases n
    · intro h; cases h with | global_get here => exact ⟨_, s.global_.mpr ⟨_, _, here, s.goodGlobals _ (List.mem_of_getElem? here), rfl⟩, rfl⟩
  | BINOP nt op => cases nt with
    | I32 =>
      show (if op = BinOp.Inn.ADD ∨ op = BinOp.Inn.SUB ∨ op = BinOp.Inn.MUL then pure () else throw Invalid.constant) = _ ↔ _
      rw [if_ok]
      constructor
      · rintro ⟨h, _⟩; exact .binop (inn := .I32) (by simp) (arith.mp h)
      · intro h
        generalize e : Instr.BINOP .I32 op = i at h
        cases h with
        | @binop inn op' _ m => cases inn with
          | I32 => cases e; exact ⟨(arith (inn := .I32)).mpr m, rfl⟩
          | I64 => cases e
        | _ => cases e
    | I64 =>
      show (if op = BinOp.Inn.ADD ∨ op = BinOp.Inn.SUB ∨ op = BinOp.Inn.MUL then pure () else throw Invalid.constant) = _ ↔ _
      rw [if_ok]
      constructor
      · rintro ⟨h, _⟩; exact .binop (inn := .I64) (by simp) (arith.mp h)
      · intro h
        generalize e : Instr.BINOP .I64 op = i at h
        cases h with
        | @binop inn op' _ m => cases inn with
          | I32 => cases e
          | I64 => cases e; exact ⟨(arith (inn := .I64)).mpr m, rfl⟩
        | _ => cases e
    | F32 | F64 =>
      refine ⟨fun h => (by cases h), fun h => ?_⟩
      generalize e : Instr.BINOP _ op = i at h
      cases h with
      | @binop inn => cases inn <;> cases e
      | _ => cases e
  | CONST nt c => exact ⟨fun _ => .const, fun _ => by cases nt <;> rfl⟩
  | VCONST vt c => exact ⟨fun _ => .vconst, fun _ => rfl⟩
  | REF_NULL ht => exact ⟨fun _ => .ref_null, fun _ => rfl⟩
  | REF_I31 => exact ⟨fun _ => .ref_i31, fun _ => rfl⟩
  | REF_FUNC x => exact ⟨fun _ => .ref_func, fun _ => rfl⟩
  | STRUCT_NEW x => exact ⟨fun _ => .struct_new, fun _ => rfl⟩
  | STRUCT_NEW_DEFAULT x => exact ⟨fun _ => .struct_new_default, fun _ => rfl⟩
  | ARRAY_NEW x => exact ⟨fun _ => .array_new, fun _ => rfl⟩
  | ARRAY_NEW_DEFAULT x => exact ⟨fun _ => .array_new_default, fun _ => rfl⟩
  | ARRAY_NEW_FIXED x n => exact ⟨fun _ => .array_new_fixed, fun _ => rfl⟩
  | ANY_CONVERT_EXTERN => exact ⟨fun _ => .any_convert_extern, fun _ => rfl⟩
  | EXTERN_CONVERT_ANY => exact ⟨fun _ => .extern_convert_any, fun _ => rfl⟩
  | _ => exact ⟨fun h => (by cases h), fun h => (by cases h)⟩

/-! ## Expressions -/

/-- spec 016 FR16: an expression without parameters, with the locals that have a value. -/
theorem expr_ok (s : Stands C cs K) {e : Expr} (w : AllWritten e) {us : List ValType} (gu : ∀ t ∈ us, Good C t) {inits : Array Bool} (size : inits.size = C.LOCALS.length)
    (set : ∀ x : Nat, inits[x]? = some true ↔ ∃ t, C.LOCALS[x]? = some ⟨.SET, t⟩) : expr K e (us.map (close cs)) inits = .ok () ↔ Spec.Expr_ok C e us := by
  have h := instrs_iff s w (ts := []) good_none gu size set
  have oku := (goodAll s.ready gu).1
  refine (show expr K e (us.map (close cs)) inits = .ok () ↔ _ from h).trans ⟨fun ⟨xs, d⟩ => .mk ?_, fun d => by cases d with | mk d => exact ⟨_, d⟩⟩
  -- which locals have a value at the end is forgotten
  exact .sub d (.mk (xs := []) (ts := []) subs_nil (subs_refl us) rfl rfl (by simp)) (out_ok okAll_nil oku)

/-- spec 016 FR16: `Expr_ok_const`, the same of an expression whose instructions have to be constant. -/
theorem constantExpr_ok (s : Stands C cs K) {e : Expr} (w : AllWritten e) {t : ValType} (g : Good C t) (none_ : C.LOCALS = []) : constantExpr K e (close cs t) = .ok () ↔ Spec.Expr_ok_const C e t := by
  show (e.forM (constant K) >>= fun _ => expr K e [close cs t]) = .ok () ↔ _
  have ex := expr_ok s w (us := [t]) (good_one g) (inits := #[]) (by rw [none_]; rfl) fun x => by rw [none_]; simp
  rw [do_ok]
  constructor
  · rintro ⟨_, h, h'⟩; exact .mk (ex.mp h') (.mk fun i m => (constant_ok s i).mp (forM_ok.mp h i m))
  · intro h
    cases h with
    | mk h k => cases k with | mk k => exact ⟨(), forM_ok.mpr fun i m => (constant_ok s i).mpr (k i m), ex.mpr h⟩

/-! ## External types -/

theorem limits_ok {lim : Limits} {k : Nat} {why : Invalid} : limits lim k why = .ok () ↔ Spec.Limits_ok C lim k := by
  obtain ⟨n, m?⟩ := lim
  have run : limits ⟨n, m?⟩ k why = (if n.toNat > k then throw why else match m? with
    | none => pure ()
    | some m => if m.toNat > k then throw why else if n.toNat > m.toNat then throw .minimum else pure () : V Unit) := by
    unfold limits; simp only []; split <;> rfl
  rw [run]
  constructor
  · intro h
    split at h
    · exact (throw_ok.mp h).elim
    · rename_i a
      cases m? with
      | none => exact .mk (m? := none) rfl (Nat.not_lt.mp a) (fun _ h => by cases h)
      | some m =>
        simp only at h
        split at h
        · exact (throw_ok.mp h).elim
        · rename_i b
          split at h
          · exact (throw_ok.mp h).elim
          · rename_i c
            exact .mk (m? := some m.toNat) (by simp [uN.mk?_eq_some.mpr rfl]) (Nat.not_lt.mp a) fun _ h => by cases h; exact ⟨Nat.not_lt.mp c, Nat.not_lt.mp b⟩
  · intro h
    cases h with
    | @mk _ m₀? _ _ e a b =>
      rw [ite_eq_right (Nat.not_lt.mpr a)]
      cases m₀? with
      | none => cases e; rfl
      | some m₀ =>
        obtain ⟨m, em, rfl⟩ : ∃ m, uN.mk? 64 m₀ = some m ∧ m? = some m := by
          cases em : uN.mk? 64 m₀ with
          | none => simp [Option.mapM, em] at e
          | some m => simp [Option.mapM, em] at e; exact ⟨m, rfl, e.symm⟩
        have same : m.toNat = m₀ := uN.mk?_eq_some.mp em
        obtain ⟨c, d⟩ := b m₀ rfl
        simp only
        rw [same, ite_eq_right (Nat.not_lt.mpr d), ite_eq_right (Nat.not_lt.mpr c)]; rfl

theorem memtype_ok {mt mt' : MemType} : memtype mt = .ok mt' ↔ Spec.Memtype_ok C mt ∧ mt' = mt := by
  obtain ⟨a, ⟨n, m?⟩, sh⟩ := mt
  have run : memtype ⟨a, ⟨n, m?⟩, sh⟩ = (limits ⟨n, m?⟩ (2 ^ (Spec.size a.toNumType - 16)) .memorySize >>= fun _ => if sh.isSome = true ∧ m?.isNone = true then throw Invalid.noMaximum else pure ⟨a, ⟨n, m?⟩, sh⟩) := by
    unfold memtype; simp only []; congr 1
  have big : 16 ≤ Spec.size a.toNumType := by cases a <;> decide
  rw [run, do_ok]
  constructor
  · rintro ⟨_, h, h'⟩
    split at h'
    · exact (throw_ok.mp h').elim
    · rename_i c
      refine ⟨.mk big ((limits_ok (C := C)).mp h) ?_, pure_ok.mp h'⟩
      cases sh with
      | none => exact .inl rfl
      | some _ => cases m? with
        | none => exact absurd ⟨rfl, rfl⟩ c
        | some _ => exact .inr (by simp)
  · rintro ⟨h, rfl⟩
    cases h with
    | mk _ h c =>
      refine ⟨(), limits_ok.mpr h, ?_⟩
      rw [ite_eq_right]; rfl
      rintro ⟨a, b⟩
      rcases c with rfl | c
      · cases a
      · cases m? with
        | none => exact c rfl
        | some _ => cases b

theorem tabletype_ok (s : Stands C cs K) {tt tt' : TableType} (w : SyntaxOnly tt.reftype.heaptype) : tabletype K tt = .ok tt' ↔
    Spec.Tabletype_ok C tt ∧ tt' = ⟨tt.addrtype, tt.limits, ⟨tt.reftype.null?, tt.reftype.heaptype.subst (closing cs)⟩⟩ := by
  obtain ⟨a, l, rt⟩ := tt
  show (limits l (2 ^ Spec.size a.toNumType - 1) .tableSize >>= fun _ => reftype K rt >>= fun rt => pure (TableType.mk a l rt)) = _ ↔ _
  simp only [do_ok]
  constructor
  · rintro ⟨_, h, _, h', e⟩
    obtain ⟨ok, rfl⟩ := (reftype_eq s w).mp h'
    exact ⟨.mk (Nat.one_le_two_pow) (limits_ok.mp h) ok, pure_ok.mp e⟩
  · rintro ⟨h, rfl⟩
    cases h with | mk _ h ok => exact ⟨(), limits_ok.mpr h, _, (reftype_eq s w).mpr ⟨ok, rfl⟩, rfl⟩

theorem globaltype_ok (s : Stands C cs K) {gt gt' : GlobalType} (w : gt.valtype.Every SyntaxOnly) : globaltype K gt = .ok gt' ↔ Spec.Globaltype_ok C gt ∧ gt' = ⟨gt.mut?, close cs gt.valtype⟩ := by
  obtain ⟨m, t⟩ := gt
  show (valtype K t >>= fun t => pure (GlobalType.mk m t)) = _ ↔ _
  rw [do_ok]
  constructor
  · rintro ⟨_, h, e⟩; obtain ⟨ok, rfl⟩ := (valtype_eq s w).mp h; exact ⟨.mk ok, pure_ok.mp e⟩
  · rintro ⟨h, rfl⟩; cases h with | mk ok => exact ⟨_, (valtype_eq s w).mpr ⟨ok, rfl⟩, rfl⟩

/-- The type of a tag: a function type without results. -/
theorem tagtype_ok (s : Stands C cs K) {x : TypeIdx} {d' : DefType} {ts' : List ValType} : tagtype K (.IDX x) = .ok (d', ts') ↔
    ∃ d ts, C.TYPES[x.toNat]? = some d ∧ Parts C cs d ts [] ∧ d' = d.subst (closing cs) ∧ ts' = ts.map (close cs) := by
  show (functype K x >>= fun (ts, us) => if us.isEmpty then look "type" K.types x >>= fun d => pure (d, ts) else throw Invalid.tagResults) = _ ↔ _
  rw [do_ok]
  constructor
  · rintro ⟨⟨_, _⟩, h, h'⟩
    obtain ⟨d, ts, us, t, p, rfl, rfl⟩ := (functype_ok s).mp h
    cases us with
    | nil =>
      obtain ⟨_, h'', e'⟩ := do_ok.mp (show (look "type" K.types x >>= fun d => pure (d, ts.map (close cs))) = _ from h')
      obtain ⟨d₁, t₁, rfl⟩ := s.type.mp h''
      cases t.symm.trans t₁
      cases pure_ok.mp e'
      exact ⟨d, ts, t, p, rfl, rfl⟩
    | cons => exact (throw_ok.mp (show throw _ = _ from h')).elim
  · rintro ⟨d, ts, t, p, rfl, rfl⟩
    exact ⟨_, (functype_ok s).mpr ⟨d, ts, [], t, p, rfl, rfl⟩, do_ok.mpr ⟨_, s.type.mpr ⟨d, t, rfl⟩, rfl⟩⟩

end Wasm.Validation
