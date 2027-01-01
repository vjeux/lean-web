import Wasm.Validation.Values

/-!
# Every instruction

Blocks are checked with a stack of their own, and so are the clauses of a legacy `try`. With them each instruction of a module is accepted exactly where the rules derive a type for it (`every`), and so is every sequence
(`instrs_iff`; spec 016 FR16).
-/

namespace Wasm.Validation

open Types

variable {cs : List DefType}

section
variable {C : Wasm.Context} {K : Context}

/-! ## The instructions with fixed types, all at once -/

/-- Instructions whose types `plain` gives. Those that no module has are among them: `plain` refuses them, and no rule is for them. -/
def isPlain : Instr → Bool
  | .UNREACHABLE | .DROP | .SELECT _ | .BLOCK _ _ | .LOOP _ _ | .IF_ELSE _ _ _ | .BR _ | .BR_IF _ | .BR_TABLE _ _ | .BR_ON_NULL _ | .BR_ON_NON_NULL _ | .BR_ON_CAST _ _ _ | .BR_ON_CAST_FAIL _ _ _ | .RETURN
  | .RETURN_CALL _ | .RETURN_CALL_REF _ | .RETURN_CALL_INDIRECT _ _ | .THROW _ | .THROW_REF | .TRY_TABLE _ _ _ | .TRY _ _ _ | .TRY_DELEGATE _ _ _ | .RETHROW _ | .REF_IS_NULL | .REF_AS_NON_NULL | .REF_TEST _ | .REF_CAST _
  | .LOCAL_GET _ | .LOCAL_SET _ | .LOCAL_TEE _ | .EXTERN_CONVERT_ANY | .ANY_CONVERT_EXTERN => false
  | _ => true

theorem run_plain {i : Instr} (p : isPlain i = true) (st : Stack) : instr K i st = (plain K i >>= fun (ts, us) => st.take ts >>= fun st => pure (st.give us)) := by
  cases i <;> first | rfl | exact absurd p Bool.false_ne_true

/-- No rule is for an instruction that only runs have. -/
theorem plain_none {i : Instr} (h : ∀ ts us, ¬Spec.Instr_ok C i ⟨ts, [], us⟩) (e : plain K i = throw (Invalid.mismatch "an instruction that no module has")) : Plain C cs K i := by
  intro ts' us'
  rw [e, throw_ok]
  exact ⟨False.elim, fun ⟨ts, us, o, _⟩ => h ts us o⟩

theorem plain_all (s : Stands C cs K) {i : Instr} (w : Written i) (p : isPlain i = true) : Plain C cs K i := by
  cases i with
  | NOP => exact plain_nop
  | CALL x => exact plain_call_ s x
  | CALL_REF tu => obtain ⟨x, rfl⟩ := w; exact plain_call_ref_ s x
  | CALL_INDIRECT x tu => obtain ⟨y, rfl⟩ := w; exact plain_call_indirect_ s x y
  | GLOBAL_GET x => exact plain_global_get s x
  | GLOBAL_SET x => exact plain_global_set s x
  | TABLE_GET x => exact plain_table_get s x
  | TABLE_SET x => exact plain_table_set s x
  | TABLE_SIZE x => exact plain_table_size s x
  | TABLE_GROW x => exact plain_table_grow s x
  | TABLE_FILL x => exact plain_table_fill s x
  | TABLE_COPY x y => exact plain_table_copy s x y
  | TABLE_INIT x y => exact plain_table_init s x y
  | ELEM_DROP y => exact plain_elem_drop s y
  | LOAD nt op x ao => exact plain_load s nt op x ao
  | STORE nt op x ao => exact plain_store s nt op x ao
  | VLOAD vt op x ao => exact plain_vload s vt op x ao
  | VLOAD_LANE vt sz x ao i => exact plain_vload_lane s vt sz x ao i
  | VSTORE vt x ao => exact plain_vstore s vt x ao
  | VSTORE_LANE vt sz x ao i => exact plain_vstore_lane s vt sz x ao i
  | MEMORY_SIZE x => exact plain_memory_size s x
  | MEMORY_GROW x => exact plain_memory_grow s x
  | MEMORY_FILL x => exact plain_memory_fill s x
  | MEMORY_COPY x y => exact plain_memory_copy s x y
  | MEMORY_INIT x y => exact plain_memory_init s x y
  | ATOMIC_LOAD nt op x ao => exact plain_atomic_load s nt op x ao
  | ATOMIC_STORE nt op x ao => exact plain_atomic_store s nt op x ao
  | ATOMIC_RMW nt op a x ao => exact plain_atomic_rmw s nt op a x ao
  | ATOMIC_CMPXCHG nt op x ao => exact plain_atomic_cmpxchg s nt op x ao
  | MEMORY_NOTIFY x ao => exact plain_memory_notify s x ao
  | MEMORY_WAIT nt x ao => exact plain_memory_wait s nt x ao
  | ATOMIC_FENCE => exact plain_fence
  | DATA_DROP y => exact plain_data_drop s y
  | REF_NULL ht => exact plain_ref_null s w
  | REF_EQ => exact plain_ref_eq
  | REF_FUNC x => exact plain_ref_func s x
  | REF_I31 => exact plain_ref_i31
  | I31_GET sx => exact plain_i31_get sx
  | STRUCT_NEW x => exact plain_struct_new s x
  | STRUCT_NEW_DEFAULT x => exact plain_struct_new_default s x
  | STRUCT_GET sx x i => exact plain_struct_get s sx x i
  | STRUCT_SET x i => exact plain_struct_set s x i
  | ARRAY_NEW x => exact plain_array_new s x
  | ARRAY_NEW_DEFAULT x => exact plain_array_new_default s x
  | ARRAY_NEW_FIXED x n => exact plain_array_new_fixed s x n
  | ARRAY_NEW_DATA x y => exact plain_array_new_data s x y
  | ARRAY_NEW_ELEM x y => exact plain_array_new_elem s x y
  | ARRAY_GET sx x => exact plain_array_get s sx x
  | ARRAY_SET x => exact plain_array_set s x
  | ARRAY_LEN => exact plain_array_len
  | ARRAY_FILL x => exact plain_array_fill s x
  | ARRAY_COPY x y => exact plain_array_copy s x y
  | ARRAY_INIT_DATA x y => exact plain_array_init_data s x y
  | ARRAY_INIT_ELEM x y => exact plain_array_init_elem s x y
  | CONST nt c => exact plain_const nt c
  | UNOP nt op => exact plain_unop nt op
  | BINOP nt op => exact plain_binop nt op
  | TESTOP nt op => exact plain_testop nt op
  | RELOP nt op => exact plain_relop nt op
  | CVTOP a b op => exact plain_cvtop a b op
  | WIDEOP nt op => exact plain_wideop nt op
  | EXTWIDEOP nt op => exact plain_extwideop nt op
  | VCONST vt c => exact plain_vconst vt c
  | VVUNOP vt op => exact plain_vvunop vt op
  | VVBINOP vt op => exact plain_vvbinop vt op
  | VVTERNOP vt op => exact plain_vvternop vt op
  | VVTESTOP vt op => exact plain_vvtestop vt op
  | VUNOP sh op => exact plain_vunop sh op
  | VBINOP sh op => exact plain_vbinop sh op
  | VTERNOP sh op => exact plain_vternop sh op
  | VTESTOP sh op => exact plain_vtestop sh op
  | VRELOP sh op => exact plain_vrelop sh op
  | VSHIFTOP sh op => exact plain_vshiftop sh op
  | VBITMASK sh => exact plain_vbitmask sh
  | VSWIZZLOP sh op => exact plain_vswizzlop sh op
  | VSHUFFLE sh is h => exact plain_shuffle sh is h
  | VEXTUNOP a b op => exact plain_vextunop a b op
  | VEXTBINOP a b op => exact plain_vextbinop a b op
  | VEXTTERNOP a b op => exact plain_vextternop a b op
  | VNARROW a b sx h => exact plain_vnarrow a b sx h
  | VCVTOP a b op => exact plain_vcvtop a b op
  | VSPLAT sh => exact plain_vsplat sh
  | VEXTRACT_LANE sh sx i h => exact plain_extract sh sx i h
  | VREPLACE_LANE sh i => exact plain_replace sh i
  | _ => first | exact absurd p Bool.false_ne_true | exact plain_none (fun _ _ o => by cases o) rfl

/-- The rules of these instructions have good types, and set no local. -/
theorem good_rule (s : Stands C cs K) {i : Instr} (w : Written i) (p : isPlain i = true) {ts us : List ValType} {xs : List LocalIdx} (h : Spec.Instr_ok C i ⟨ts, xs, us⟩) :
    xs = [] ∧ (∀ t ∈ ts, Good C t) ∧ ∀ t ∈ us, Good C t := by
  have r := s.ready
  have idx {x : TypeIdx} {d : DefType} {n : Option Null} (t : C.TYPES[x.toNat]? = some d) : Good C (.REF n (.IDX x)) := good_index r t
  have tab {x : TableIdx} {a : AddrType} {l : Limits} {rt : RefType} (t : C.TABLES[x.toNat]? = some ⟨a, l, rt⟩) : Good C rt.toValType := good_ref (s.goodTables _ (List.mem_of_getElem? t))
  have arr {x : TypeIdx} {d : DefType} {m : Option Mut} {zt : StorageType} (t : C.TYPES[x.toNat]? = some d) (e : Spec.Expand d (.ARRAY (.mk m zt))) : Good C (Spec.unpack zt) := good_unpack (zt := zt) (array_of s t e).1
  have fld {x : TypeIdx} {d : DefType} {fts : List FieldType} {i : Nat} {m : Option Mut} {zt : StorageType} (t : C.TYPES[x.toNat]? = some d) (e : Spec.Expand d (.STRUCT fts)) (f : fts[i]? = some (.mk m zt)) : Good C (Spec.unpack zt) :=
    good_unpack (zt := zt) (struct_of s t e _ (List.mem_of_getElem? f)).1
  have inn (i : Inn) : Good C i.toValType := inn_val i ▸ good_num _
  cases h with
  | call t e => obtain ⟨_, _, _, e', p, q, _⟩ := s.funcs _ _ t; cases expand_unique e e'; exact ⟨rfl, p, q⟩
  | call_ref t e => have p := parts_of s t e; exact ⟨rfl, good_append p.params (good_one (idx t)), p.results⟩
  | call_indirect _ _ t e => have p := parts_of s t e; exact ⟨rfl, good_append p.params (good_one (good_addr _)), p.results⟩
  | ref_func t _ => exact ⟨rfl, good_none, good_one (s.funcs _ _ t).1⟩
  | ref_null ok => exact ⟨rfl, good_none, good_one (show Good C (.REF (some .NULL) _) from good_written r (show WrittenHeap _ from w).1 ok)⟩
  | global_get t => exact ⟨rfl, good_none, good_one (s.goodGlobals _ (List.mem_of_getElem? t))⟩
  | global_set t => exact ⟨rfl, good_one (s.goodGlobals _ (List.mem_of_getElem? t)), good_none⟩
  | table_get t => exact ⟨rfl, good_one (good_addr _), good_one (tab t)⟩
  | table_set t => exact ⟨rfl, good_two (good_addr _) (tab t), good_none⟩
  | table_grow t => exact ⟨rfl, good_two (tab t) (good_addr _), good_one (good_addr _)⟩
  | table_fill t => exact ⟨rfl, good_cons (good_addr _) (good_two (tab t) (good_addr _)), good_none⟩
  | struct_new t l e =>
    have := good_fields (struct_of s t e)
    have same := congrArg (List.map Spec.unpack) (zip_fields l)
    rw [List.map_map] at same
    exact ⟨rfl, same ▸ (by simpa [Function.comp_def] using this), good_one (idx t)⟩
  | struct_new_default t => exact ⟨rfl, good_none, good_one (idx t)⟩
  | struct_get t e f => exact ⟨rfl, good_one (idx t), good_one (fld t e f)⟩
  | struct_set t e f => exact ⟨rfl, good_two (idx t) (fld t e f), good_none⟩
  | array_new t e => exact ⟨rfl, good_two (arr t e) trivial, good_one (idx t)⟩
  | array_new_default t | array_new_elem t | array_new_data t => exact ⟨rfl, by first | exact good_one trivial | exact good_two trivial trivial, good_one (idx t)⟩
  | array_new_fixed t e => exact ⟨rfl, fun t m => by rw [(List.mem_replicate.mp m).2]; exact arr ‹_› e, good_one (idx t)⟩
  | array_get t e => exact ⟨rfl, good_two (idx t) trivial, good_one (arr t e)⟩
  | array_set t e => exact ⟨rfl, good_cons (idx t) (good_two trivial (arr t e)), good_none⟩
  | array_fill t e => exact ⟨rfl, good_cons (idx t) (good_cons trivial (good_two (arr t e) trivial)), good_none⟩
  | array_copy t _ t' => exact ⟨rfl, good_cons (idx t) (good_cons trivial (good_cons (idx t') (good_two trivial trivial))), good_none⟩
  | array_init_elem t | array_init_data t => exact ⟨rfl, good_cons (idx t) (good_cons trivial (good_two trivial trivial)), good_none⟩
  | nop | atomic_fence | elem_drop | data_drop => exact ⟨rfl, good_none, good_none⟩
  | const => exact ⟨rfl, good_none, good_one (good_num _)⟩
  | unop => exact ⟨rfl, good_one (good_num _), good_one (good_num _)⟩
  | binop => exact ⟨rfl, good_two (good_num _) (good_num _), good_one (good_num _)⟩
  | testop => exact ⟨rfl, good_one (good_num _), good_one trivial⟩
  | relop => exact ⟨rfl, good_two (good_num _) (good_num _), good_one trivial⟩
  | cvtop => exact ⟨rfl, good_one (good_num _), good_one (good_num _)⟩
  | wideop => exact ⟨rfl, good_cons (good_num _) (good_cons (good_num _) (good_two (good_num _) (good_num _))), good_two (good_num _) (good_num _)⟩
  | extwideop => exact ⟨rfl, good_two (good_num _) (good_num _), good_two (good_num _) (good_num _)⟩
  | ref_i31 => exact ⟨rfl, good_one trivial, good_one (good_abs rfl)⟩
  | i31_get | array_len => exact ⟨rfl, good_one (good_abs rfl), good_one trivial⟩
  | ref_eq => exact ⟨rfl, good_two (good_abs rfl) (good_abs rfl), good_one trivial⟩
  | table_size | memory_size => exact ⟨rfl, good_none, good_one (good_addr _)⟩
  | table_copy | memory_copy => exact ⟨rfl, good_cons (good_addr _) (good_two (good_addr _) (good_addr _)), good_none⟩
  | table_init | memory_init => exact ⟨rfl, good_cons (good_addr _) (good_two trivial trivial), good_none⟩
  | memory_grow => exact ⟨rfl, good_one (good_addr _), good_one (good_addr _)⟩
  | memory_fill => exact ⟨rfl, good_cons (good_addr _) (good_two trivial (good_addr _)), good_none⟩
  | memory_notify => exact ⟨rfl, good_two (good_addr _) trivial, good_one trivial⟩
  | memory_wait => exact ⟨rfl, good_cons (good_addr _) (good_two (inn _) trivial), good_one trivial⟩
  | atomic_load_num | atomic_load_pack | load_pack => exact ⟨rfl, good_one (good_addr _), good_one (inn _)⟩
  | atomic_store_num | atomic_store_pack | store_pack => exact ⟨rfl, good_two (good_addr _) (inn _), good_none⟩
  | atomic_rmw_num | atomic_rmw_pack => exact ⟨rfl, good_two (good_addr _) (inn _), good_one (inn _)⟩
  | atomic_cmpxchg_num | atomic_cmpxchg_pack => exact ⟨rfl, good_cons (good_addr _) (good_two (inn _) (inn _)), good_one (inn _)⟩
  | load_num => exact ⟨rfl, good_one (good_addr _), good_one (good_num _)⟩
  | store_num => exact ⟨rfl, good_two (good_addr _) (good_num _), good_none⟩
  | vload_num | vload_pack | vload_splat | vload_zero => exact ⟨rfl, good_one (good_addr _), good_one trivial⟩
  | vload_lane => exact ⟨rfl, good_two (good_addr _) trivial, good_one trivial⟩
  | vstore | vstore_lane => exact ⟨rfl, good_two (good_addr _) trivial, good_none⟩
  | vconst => exact ⟨rfl, good_none, good_one trivial⟩
  | vvunop | vunop | vextunop | vcvtop | vvtestop | vtestop | vbitmask => exact ⟨rfl, good_one trivial, good_one trivial⟩
  | vvbinop | vbinop | vrelop | vswizzlop | vextbinop | vnarrow | vshiftop | vshuffle => exact ⟨rfl, good_two trivial trivial, good_one trivial⟩
  | vvternop | vternop | vextternop => exact ⟨rfl, good_cons trivial (good_two trivial trivial), good_one trivial⟩
  | vsplat => exact ⟨rfl, good_one (good_num _), good_one trivial⟩
  | vextract_lane => exact ⟨rfl, good_one trivial, good_one (good_num _)⟩
  | vreplace_lane => exact ⟨rfl, good_two trivial (good_num _), good_one trivial⟩
  | _ => exact absurd p Bool.false_ne_true

theorem step_plain (s : Stands C cs K) {i : Instr} (w : Written i) (p : isPlain i = true) : CompleteIn C cs K i ∧ SoundIn C cs K i := fixed_step s (fixedBy_plain (plain_all s w p) fun _ _ _ => good_rule s w p) (run_plain p)

/-- Each instruction without instructions in it. -/
theorem step_simple (s : Stands C cs K) {i : Instr} (w : Written i) (n : (∀ bt is, i ≠ .BLOCK bt is) ∧ (∀ bt is, i ≠ .LOOP bt is) ∧ (∀ bt is is', i ≠ .IF_ELSE bt is is') ∧ (∀ bt c is, i ≠ .TRY_TABLE bt c is) ∧
    (∀ bt is c, i ≠ .TRY bt is c) ∧ ∀ bt is l, i ≠ .TRY_DELEGATE bt is l) : CompleteIn C cs K i ∧ SoundIn C cs K i := by
  obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆⟩ := n
  cases i with
  | UNREACHABLE => exact step_unreachable
  | DROP => exact step_drop
  | SELECT ts => cases ts with
    | none => exact step_select s
    | some ts => exact step_select_expl s w
  | BLOCK bt is => exact absurd rfl (n₁ bt is)
  | LOOP bt is => exact absurd rfl (n₂ bt is)
  | IF_ELSE bt is is' => exact absurd rfl (n₃ bt is is')
  | TRY_TABLE bt c is => exact absurd rfl (n₄ bt c is)
  | TRY bt is c => exact absurd rfl (n₅ bt is c)
  | TRY_DELEGATE bt is l => exact absurd rfl (n₆ bt is l)
  | BR l => exact step_br s l
  | BR_IF l => exact step_br_if s l
  | BR_TABLE ls l => exact step_br_table s ls l
  | BR_ON_NULL l => exact step_br_on_null s l
  | BR_ON_NON_NULL l => exact step_br_on_non_null s l
  | BR_ON_CAST l a b => exact step_br_on_cast s l w.1 w.2
  | BR_ON_CAST_FAIL l a b => exact step_br_on_cast_fail s l w.1 w.2
  | RETURN => exact step_return s
  | RETURN_CALL x => exact step_return_call s x
  | RETURN_CALL_REF tu => obtain ⟨x, rfl⟩ := w; exact step_return_call_ref s x
  | RETURN_CALL_INDIRECT x tu => obtain ⟨y, rfl⟩ := w; exact step_return_call_indirect s x y
  | THROW x => exact step_throw s x
  | THROW_REF => exact step_throw_ref s
  | RETHROW l => exact step_rethrow s l
  | REF_IS_NULL => exact step_ref_is_null
  | REF_AS_NON_NULL => exact step_ref_as_non_null
  | REF_TEST rt => exact step_ref_test s w
  | REF_CAST rt => exact step_ref_cast s w
  | LOCAL_GET x => exact step_local_get s x
  | LOCAL_SET x => exact step_local_set s x
  | LOCAL_TEE x => exact step_local_tee s x
  | EXTERN_CONVERT_ANY => exact step_extern_convert_any s
  | ANY_CONVERT_EXTERN => exact step_any_convert_extern s
  | _ => exact step_plain s w rfl

end

/-! ## Blocks -/

section
variable {C : Wasm.Context} {K : Context}

/-- The type of a block: what it takes and gives. -/
theorem blocktype_ok (s : Stands C cs K) {bt : BlockType} (w : BlockWritten bt) {ts' us' : List ValType} : blocktype K bt = .ok (ts', us') ↔
    ∃ ts us, Spec.Blocktype_ok C bt ⟨ts, [], us⟩ ∧ (∀ t ∈ ts, Good C t) ∧ (∀ t ∈ us, Good C t) ∧ ts' = ts.map (close cs) ∧ us' = us.map (close cs) := by
  cases bt with
  | IDX x =>
    show functype K x = _ ↔ _
    rw [functype_ok s]
    constructor
    · rintro ⟨d, ts, us, t, p, rfl, rfl⟩; exact ⟨ts, us, .typeidx t p.expand, p.params, p.results, rfl, rfl⟩
    · rintro ⟨ts, us, o, _, _, rfl, rfl⟩; cases o with | typeidx t e => exact ⟨_, _, _, t, parts_of s t e, rfl, rfl⟩
  | RESULT t? => cases t? with
    | none =>
      show (pure ([], []) : V _) = _ ↔ _
      rw [pure_ok]
      constructor
      · intro e; cases e; exact ⟨[], [], .valtype (valtype? := none) (fun _ h => by cases h), good_none, good_none, rfl, rfl⟩
      · rintro ⟨ts, us, o, _, _, rfl, rfl⟩; cases o; rfl
    | some t =>
      have w' : t.Every SyntaxOnly := (w t rfl).imp fun _ h => h.1
      show (valtype K t >>= fun t => pure ([], [t])) = _ ↔ _
      rw [do_ok]
      constructor
      · rintro ⟨_, e, p⟩; obtain ⟨ok, rfl⟩ := (valtype_eq s w').mp e; cases pure_ok.mp p
        exact ⟨[], [t], .valtype (valtype? := some t) (fun u h => by cases h; exact ok), good_none, good_one (goodVal_written s.ready w' ok), rfl, rfl⟩
      · rintro ⟨ts, us, o, _, _, rfl, rfl⟩
        cases o with
        | valtype h => exact ⟨_, (valtype_eq s w').mpr ⟨h t rfl, rfl⟩, rfl⟩

theorem blocktype_good (s : Stands C cs K) {bt : BlockType} (w : BlockWritten bt) {ts us : List ValType} {xs : List LocalIdx} (h : Spec.Blocktype_ok C bt ⟨ts, xs, us⟩) : (∀ t ∈ ts, Good C t) ∧ ∀ t ∈ us, Good C t := by
  cases h with
  | typeidx t e => have p := parts_of s t e; exact ⟨p.params, p.results⟩
  | @valtype t? h =>
    refine ⟨good_none, fun t m => ?_⟩
    cases t? with
    | none => cases m
    | some u =>
      obtain rfl : t = u := by simpa using m
      exact goodVal_written s.ready ((w t rfl).imp fun _ h => h.1) (h t rfl)

/-- The stack that the instructions of a block begin with. -/
theorem inner_stack {ts : List ValType} (g : ClosedAll C cs (ts.map (close cs))) (inits : Array Bool) :
    Stack.Closed C cs { vals := (ts.map (close cs)).reverse, inits := inits } ∧ Stack.types { vals := (ts.map (close cs)).reverse, inits := inits } = ts.map (close cs) := by
  have e : Stack.types { vals := (ts.map (close cs)).reverse, inits := inits } = ts.map (close cs) := by simp [Stack.types]
  exact ⟨by show ClosedAll C cs _; rw [e]; exact g, e⟩

/-- Instructions with a stack of their own, which begins with the types `ts'` and has to end with `us'`. -/
def own (K : Context) (is : List Instr) (ts' us' : List ValType) (inits : Array Bool) : V Unit := instrs K is { vals := ts'.reverse, inits := inits } >>= fun inner => inner.finish us'

/-- spec 016 FR16: a sequence with its own stack is accepted if the rules give it this type. -/
theorem own_complete {is : List Instr} (each : ∀ i ∈ is, Complete cs i) (w : ∀ i ∈ is, Written i) (s : Stands C cs K) {ts us : List ValType} (gt : ∀ t ∈ ts, Good C t) (gu : ∀ t ∈ us, Good C t) {inits : Array Bool}
    (n : Sets C { inits := inits }) {xs : List LocalIdx} (d : Spec.Instrs_ok C is ⟨ts, xs, us⟩) : own K is (ts.map (close cs)) (us.map (close cs)) inits = .ok () := by
  have r := s.ready
  obtain ⟨okt, ct, to, fr⟩ := goodAll r gt
  obtain ⟨oku, cu, tou, fru⟩ := goodAll r gu
  obtain ⟨c, e⟩ := inner_stack ct inits
  have has : Has C { vals := (ts.map (close cs)).reverse, inits := inits } ([] ++ ts) := ⟨[], ts, rfl, by rw [e]; exact fr, .inl rfl⟩
  obtain ⟨_, st, e₁, c₁, has₁, _⟩ := instrs_complete each d s w c (n.inits rfl) has
  exact do_ok.mpr ⟨st, e₁, finish_complete r c₁ has₁ oku tou cu⟩

/-- And only then. -/
theorem own_sound {is : List Instr} (each : ∀ i ∈ is, Sound cs i) (w : ∀ i ∈ is, Written i) (s : Stands C cs K) {ts us : List ValType} (gt : ∀ t ∈ ts, Good C t) (gu : ∀ t ∈ us, Good C t) {inits : Array Bool}
    (o : Only C { inits := inits }) (h : own K is (ts.map (close cs)) (us.map (close cs)) inits = .ok ()) : ∃ xs, Spec.Instrs_ok C is ⟨ts, xs, us⟩ := by
  have r := s.ready
  obtain ⟨okt, ct, to, fr⟩ := goodAll r gt
  obtain ⟨oku, cu, tou, fru⟩ := goodAll r gu
  obtain ⟨c, e⟩ := inner_stack ct inits
  obtain ⟨st, e₁, e₂⟩ := do_ok.mp h
  obtain ⟨c₁, xs, vx, _, back⟩ := instrs_sound each s w c (o.inits rfl) e₁
  obtain ⟨vs, g, sub⟩ := finish_sound r c₁ cu e₂
  obtain ⟨in_, ⟨lo, rfl, _, un⟩, d⟩ := back vs g
  obtain rfl : lo = [] := un.resolve_right (by simp)
  rw [List.nil_append, e] at d
  exact ⟨xs, instrs_sub d vx okt oku to (subs_trans cu.ok sub fru)⟩

/-- The instructions of a block begin with the locals that have a value around it. -/
theorem inits_sets {st : Stack} (h : Sets C st) {C' : Wasm.Context} (l : C'.LOCALS = C.LOCALS) : Sets C' { inits := st.inits } := ⟨by rw [l]; exact h.1, fun x t e => h.2 x t (by rw [← l]; exact e)⟩

theorem inits_only {st : Stack} (h : Only C st) {C' : Wasm.Context} (l : C'.LOCALS = C.LOCALS) : Only C' { inits := st.inits } := fun x e => by rw [l]; exact h x e

/-- How a block is checked: what it takes, `more` beside its parameters, what is inside, and what it gives. -/
def blockRun (K : Context) (bt : BlockType) (more : List ValType) (inside : List ValType → List ValType → Array Bool → V Unit) (st : Stack) : V Stack :=
  blocktype K bt >>= fun p => st.take (p.1 ++ more) >>= fun st => inside p.1 p.2 st.inits >>= fun _ => pure (st.give p.2)

/-- spec 016 FR16: a block is accepted exactly where its rule derives it, if what is inside is accepted exactly where the other premises of the rule, `Rule`, are derived. -/
theorem block_step (s : Stands C cs K) {i : Instr} {bt : BlockType} (w : BlockWritten bt) {more : List ValType} (plainMore : (∀ t ∈ more, Good C t) ∧ more.map (close cs) = more)
    {inside : List ValType → List ValType → Array Bool → V Unit} {Rule : List ValType → List ValType → Prop}
    (complete : ∀ ts us inits, (∀ t ∈ ts, Good C t) → (∀ t ∈ us, Good C t) → Sets C { inits := inits } → Rule ts us → inside (ts.map (close cs)) (us.map (close cs)) inits = .ok ())
    (sound : ∀ ts us inits, (∀ t ∈ ts, Good C t) → (∀ t ∈ us, Good C t) → Only C { inits := inits } → inside (ts.map (close cs)) (us.map (close cs)) inits = .ok () → Rule ts us)
    (rule : ∀ ts us, Spec.Blocktype_ok C bt ⟨ts, [], us⟩ → Rule ts us → Spec.Instr_ok C i ⟨ts ++ more, [], us⟩)
    (only : ∀ ts xs us, Spec.Instr_ok C i ⟨ts, xs, us⟩ → ∃ ts₀, ts = ts₀ ++ more ∧ xs = [] ∧ Spec.Blocktype_ok C bt ⟨ts₀, [], us⟩ ∧ Rule ts₀ us)
    (run : ∀ st, instr K i st = blockRun K bt more inside st) : CompleteIn C cs K i ∧ SoundIn C cs K i := by
  have r := s.ready
  obtain ⟨gm, cm⟩ := plainMore
  constructor
  · intro st c n pre ts us xs o has
    obtain ⟨ts₀, rfl, rfl, b, rest⟩ := only _ _ _ o
    obtain ⟨gt, gu⟩ := blocktype_good s w b
    obtain ⟨okt, ct, to, _⟩ := goodAll r (good_append gt gm)
    obtain ⟨oku, cu, _, fru⟩ := goodAll r gu
    obtain ⟨st₁, e₁, c₁, has₁, i₁⟩ := take_complete r c has okt to ct
    rw [List.map_append, cm] at e₁
    refine complete_plain (st₁ := st₁.give (us.map (close cs))) oku ?_ (give_closed c₁ cu) (give_complete has₁ fru) (n.inits i₁)
    rw [run, blockRun]
    simp only [do_ok]
    exact ⟨_, (blocktype_ok s w).mpr ⟨ts₀, us, b, gt, gu, rfl, rfl⟩, st₁, e₁, (), complete ts₀ us st₁.inits gt gu (inits_sets (n.inits i₁) rfl) rest, rfl⟩
  · intro st st₂ c n e
    rw [run, blockRun] at e
    simp only [do_ok] at e
    obtain ⟨⟨_, _⟩, e₀, st₁, e₁, _, e₂, e₃⟩ := e
    obtain ⟨ts, us, b, gt, gu, rfl, rfl⟩ := (blocktype_ok s w).mp e₀
    cases pure_ok.mp e₃
    obtain ⟨okt, ct, _, frt⟩ := goodAll r (good_append gt gm)
    obtain ⟨oku, cu, tou, _⟩ := goodAll r gu
    have e₁ : st.take ((ts ++ more).map (close cs)) = .ok st₁ := by rw [List.map_append, cm]; exact e₁
    obtain ⟨c₁, i₁, _, sub₁, back₁⟩ := take_sound r c ct e₁
    have o := rule ts us b (sound ts us st₁.inits gt gu (inits_only (n.inits i₁) rfl) e₂)
    refine sound_plain (give_closed c₁ cu) (n.inits i₁) fun out g => ?_
    obtain ⟨below, rfl, g₁⟩ := give_sound g
    have g' := back₁ below g₁
    obtain ⟨okb, oko⟩ := okAll_append.mp (g'.ok c)
    exact ⟨_, g', instr_framed o no_locals okb oko cu.ok (subs_trans ct.ok sub₁ frt) tou⟩

theorem no_more : (∀ t ∈ ([] : List ValType), Good C t) ∧ ([] : List ValType).map (close cs) = [] := ⟨good_none, rfl⟩

/-- What holds of instructions in the context behind a block's label. -/
theorem good_block {us ts : List ValType} (h : ∀ t ∈ ts, Good C t) : ∀ t ∈ ts, Good { C with LABELS := [us] ++ C.LABELS } t :=
  have same : SameTypes { C with LABELS := [us] ++ C.LABELS } C := ⟨rfl, rfl⟩
  fun t m => (h t m).congr same

theorem good_clause {us ts : List ValType} {n : Nat} (h : ∀ t ∈ ts, Good C t) : ∀ t ∈ ts, Good { C with LABELS := [us] ++ C.LABELS, CATCHES := [n] ++ C.CATCHES } t :=
  have same : SameTypes { C with LABELS := [us] ++ C.LABELS, CATCHES := [n] ++ C.CATCHES } C := ⟨rfl, rfl⟩
  fun t m => (h t m).congr same

theorem step_block (s : Stands C cs K) {bt : BlockType} {is : List Instr} (w : BlockWritten bt) (wi : ∀ i ∈ is, Written i) (each : ∀ i ∈ is, Complete cs i ∧ Sound cs i) : CompleteIn C cs K (.BLOCK bt is) ∧ SoundIn C cs K (.BLOCK bt is) := by
  refine block_step s w (more := []) no_more (inside := fun ts' us' inits => own { K with labels := us' :: K.labels } is ts' us' inits)
    (Rule := fun ts us => ∃ xs, Spec.Instrs_ok { C with LABELS := [us] ++ C.LABELS } is ⟨ts, xs, us⟩) (fun ts us inits gt gu n ⟨xs, d⟩ => ?_) (fun ts us inits gt gu o h => ?_) (fun ts us b ⟨xs, d⟩ => ?_) (fun ts xs us o => ?_) fun st => ?_
  · exact own_complete (fun i m => (each i m).1) wi (s.block gu) (good_block gt) (good_block gu) (inits_sets n rfl) d
  · exact own_sound (fun i m => (each i m).2) wi (s.block gu) (good_block gt) (good_block gu) (inits_only o rfl) h
  · rw [List.append_nil]; exact .block b d
  · cases o with | block b d => exact ⟨_, (List.append_nil _).symm, rfl, b, _, d⟩
  · show (blocktype K bt >>= fun (ts, us) => st.take ts >>= fun st => instrs { K with labels := us :: K.labels } is { vals := ts.reverse, inits := st.inits } >>= fun inner => inner.finish us >>= fun _ => pure (st.give us)) = _
    simp only [blockRun, own, bind_assoc, List.append_nil]

theorem step_loop (s : Stands C cs K) {bt : BlockType} {is : List Instr} (w : BlockWritten bt) (wi : ∀ i ∈ is, Written i) (each : ∀ i ∈ is, Complete cs i ∧ Sound cs i) : CompleteIn C cs K (.LOOP bt is) ∧ SoundIn C cs K (.LOOP bt is) := by
  refine block_step s w (more := []) no_more (inside := fun ts' us' inits => own { K with labels := ts' :: K.labels } is ts' us' inits)
    (Rule := fun ts us => ∃ xs, Spec.Instrs_ok { C with LABELS := [ts] ++ C.LABELS } is ⟨ts, xs, us⟩) (fun ts us inits gt gu n ⟨xs, d⟩ => ?_) (fun ts us inits gt gu o h => ?_) (fun ts us b ⟨xs, d⟩ => ?_) (fun ts xs us o => ?_) fun st => ?_
  · exact own_complete (fun i m => (each i m).1) wi (s.block gt) (good_block gt) (good_block gu) (inits_sets n rfl) d
  · exact own_sound (fun i m => (each i m).2) wi (s.block gt) (good_block gt) (good_block gu) (inits_only o rfl) h
  · rw [List.append_nil]; exact .loop b d
  · cases o with | loop b d => exact ⟨_, (List.append_nil _).symm, rfl, b, _, d⟩
  · show (blocktype K bt >>= fun (ts, us) => st.take ts >>= fun st => instrs { K with labels := ts :: K.labels } is { vals := ts.reverse, inits := st.inits } >>= fun inner => inner.finish us >>= fun _ => pure (st.give us)) = _
    simp only [blockRun, own, bind_assoc, List.append_nil]

theorem step_if (s : Stands C cs K) {bt : BlockType} {is is' : List Instr} (w : BlockWritten bt) (wi : ∀ i ∈ is, Written i) (wi' : ∀ i ∈ is', Written i) (each : ∀ i ∈ is, Complete cs i ∧ Sound cs i) (each' : ∀ i ∈ is', Complete cs i ∧ Sound cs i) :
    CompleteIn C cs K (.IF_ELSE bt is is') ∧ SoundIn C cs K (.IF_ELSE bt is is') := by
  refine block_step s w (more := [.I32]) ⟨good_one trivial, rfl⟩ (inside := fun ts' us' inits => own { K with labels := us' :: K.labels } is ts' us' inits >>= fun _ => own { K with labels := us' :: K.labels } is' ts' us' inits)
    (Rule := fun ts us => (∃ xs, Spec.Instrs_ok { C with LABELS := [us] ++ C.LABELS } is ⟨ts, xs, us⟩) ∧ ∃ xs, Spec.Instrs_ok { C with LABELS := [us] ++ C.LABELS } is' ⟨ts, xs, us⟩)
    (fun ts us inits gt gu n ⟨⟨xs, d⟩, xs', d'⟩ => ?_) (fun ts us inits gt gu o h => ?_) (fun ts us b ⟨⟨xs, d⟩, xs', d'⟩ => ?_) (fun ts xs us o => ?_) fun st => ?_
  · exact do_ok.mpr ⟨(), own_complete (fun i m => (each i m).1) wi (s.block gu) (good_block gt) (good_block gu) (inits_sets n rfl) d, own_complete (fun i m => (each' i m).1) wi' (s.block gu) (good_block gt) (good_block gu) (inits_sets n rfl) d'⟩
  · obtain ⟨_, h, h'⟩ := do_ok.mp h
    exact ⟨own_sound (fun i m => (each i m).2) wi (s.block gu) (good_block gt) (good_block gu) (inits_only o rfl) h, own_sound (fun i m => (each' i m).2) wi' (s.block gu) (good_block gt) (good_block gu) (inits_only o rfl) h'⟩
  · exact .if_ b d d'
  · cases o with | if_ b d d' => exact ⟨_, rfl, rfl, b, ⟨_, d⟩, _, d'⟩
  · show (blocktype K bt >>= fun (ts, us) => st.take (ts ++ [.I32]) >>= fun st => instrs { K with labels := us :: K.labels } is { vals := ts.reverse, inits := st.inits } >>= fun first => first.finish us >>= fun _ =>
      instrs { K with labels := us :: K.labels } is' { vals := ts.reverse, inits := st.inits } >>= fun second => second.finish us >>= fun _ => pure (st.give us)) = _
    simp only [blockRun, own, bind_assoc]

/-! ### Clauses -/

/-- `Catch_ok` -/
theorem catching_ok (s : Stands C cs K) (c : Catch) : catching K c = .ok () ↔ Spec.Catch_ok C c := by
  have r := s.ready
  have all {ts us : List ValType} (gt : ∀ t ∈ ts, Good C t) (gu : ∀ t ∈ us, Good C t) : matchesAll (ts.map (close cs)) (us.map (close cs)) = true ↔ Spec.Resulttype_sub C ts us := by
    have := all_iff r.valid.comparable r.closed (fun t m => (gt t m).fit) fun t m => (gu t m).fit
    rwa [valuesSubst_eq, valuesSubst_eq] at this
  have exn : ∀ t ∈ [ValType.REF none .EXN], Good C t := good_one (good_abs rfl)
  -- the types that a clause gives, and its label
  have last {ts : List ValType} {l : LabelIdx} (gt : ∀ t ∈ ts, Good C t) {msg : List ValType → Invalid} :
      (label K l >>= fun us => if matchesAll (ts.map (close cs)) us then pure () else throw (msg us)) = .ok () ↔ ∃ us, C.LABELS[l.toNat]? = some us ∧ Spec.Resulttype_sub C ts us := by
    rw [do_ok]
    constructor
    · rintro ⟨_, e, h⟩; obtain ⟨us, here, gu, rfl⟩ := s.label.mp e; exact ⟨us, here, (all gt gu).mp (if_ok.mp h).1⟩
    · rintro ⟨us, here, h⟩; have gu := s.goodLabels _ (List.mem_of_getElem? here); exact ⟨_, s.label.mpr ⟨us, here, gu, rfl⟩, if_ok.mpr ⟨(all gt gu).mpr h, rfl⟩⟩
  cases c with
  | CATCH x l =>
    show (look "tag" K.tags x >>= fun ts => pure (ts, l) >>= fun (ts, l) => label K l >>= fun us => if matchesAll ts us then pure () else throw (.mismatch s!"the clause gives {listText ts}, and its label takes {listText us}")) = _ ↔ _
    simp only [pure_bind]
    rw [do_ok]
    constructor
    · rintro ⟨_, e, h⟩; obtain ⟨tu, d, ts, t, a, ex, g, rfl⟩ := s.tag.mp e; obtain ⟨us, here, sub⟩ := (last g).mp h; exact .catch_ t a ex here sub
    · intro h
      cases h with
      | catch_ t a ex here sub => obtain ⟨_, ts, a', ex', g, _⟩ := s.tags _ _ t; cases a.symm.trans a'; cases expand_unique ex ex'; exact ⟨_, s.tag.mpr ⟨_, _, _, t, a, ex, g, rfl⟩, (last g).mpr ⟨_, here, sub⟩⟩
  | CATCH_REF x l =>
    show (look "tag" K.tags x >>= fun ts => pure (ts ++ [.REF none .EXN], l) >>= fun (ts, l) => label K l >>= fun us => if matchesAll ts us then pure () else throw (.mismatch s!"the clause gives {listText ts}, and its label takes {listText us}")) = _ ↔ _
    simp only [pure_bind]
    rw [do_ok]
    have e' (ts : List ValType) : ts.map (close cs) ++ [.REF none .EXN] = (ts ++ [ValType.REF none .EXN]).map (close cs) := by simp; rfl
    constructor
    · rintro ⟨_, e, h⟩; obtain ⟨tu, d, ts, t, a, ex, g, rfl⟩ := s.tag.mp e; rw [e'] at h; obtain ⟨us, here, sub⟩ := (last (good_append g exn)).mp h; exact .catch_ref t a ex here sub
    · intro h
      cases h with
      | catch_ref t a ex here sub =>
        obtain ⟨_, ts, a', ex', g, _⟩ := s.tags _ _ t; cases a.symm.trans a'; cases expand_unique ex ex'
        exact ⟨_, s.tag.mpr ⟨_, _, _, t, a, ex, g, rfl⟩, by rw [e']; exact (last (good_append g exn)).mpr ⟨_, here, sub⟩⟩
  | CATCH_ALL l =>
    refine (last (ts := []) good_none (msg := fun us => .mismatch s!"the clause gives {listText []}, and its label takes {listText us}")).trans ⟨fun ⟨us, here, sub⟩ => .catch_all here sub, fun h => ?_⟩
    cases h with | catch_all here sub => exact ⟨_, here, sub⟩
  | CATCH_ALL_REF l =>
    refine (last (ts := [.REF none .EXN]) exn (msg := fun us => .mismatch s!"the clause gives {listText [.REF none .EXN]}, and its label takes {listText us}")).trans ⟨fun ⟨us, here, sub⟩ => .catch_all_ref here sub, fun h => ?_⟩
    cases h with | catch_all_ref here sub => exact ⟨_, here, sub⟩

theorem step_try_table (s : Stands C cs K) {bt : BlockType} {is : List Instr} {cl : List Catch} (w : BlockWritten bt) (wi : ∀ i ∈ is, Written i) (each : ∀ i ∈ is, Complete cs i ∧ Sound cs i) :
    CompleteIn C cs K (.TRY_TABLE bt cl is) ∧ SoundIn C cs K (.TRY_TABLE bt cl is) := by
  refine block_step s w (more := []) no_more (inside := fun ts' us' inits => cl.forM (catching K) >>= fun _ => own { K with labels := us' :: K.labels } is ts' us' inits)
    (Rule := fun ts us => (∀ c ∈ cl, Spec.Catch_ok C c) ∧ ∃ xs, Spec.Instrs_ok { C with LABELS := [us] ++ C.LABELS } is ⟨ts, xs, us⟩) (fun ts us inits gt gu n ⟨k, xs, d⟩ => ?_) (fun ts us inits gt gu o h => ?_) (fun ts us b ⟨k, xs, d⟩ => ?_)
    (fun ts xs us o => ?_) fun st => ?_
  · exact do_ok.mpr ⟨(), forM_ok.mpr fun c m => (catching_ok s c).mpr (k c m), own_complete (fun i m => (each i m).1) wi (s.block gu) (good_block gt) (good_block gu) (inits_sets n rfl) d⟩
  · obtain ⟨_, h, h'⟩ := do_ok.mp h
    exact ⟨fun c m => (catching_ok s c).mp (forM_ok.mp h c m), own_sound (fun i m => (each i m).2) wi (s.block gu) (good_block gt) (good_block gu) (inits_only o rfl) h'⟩
  · rw [List.append_nil]; exact .try_table b d k
  · cases o with | try_table b d k => exact ⟨_, (List.append_nil _).symm, rfl, b, k, _, d⟩
  · show (blocktype K bt >>= fun (ts, us) => st.take ts >>= fun st => cl.forM (catching K) >>= fun _ => instrs { K with labels := us :: K.labels } is { vals := ts.reverse, inits := st.inits } >>= fun inner => inner.finish us >>= fun _ =>
      pure (st.give us)) = _
    simp only [blockRun, own, bind_assoc, List.append_nil]

theorem step_try_delegate (s : Stands C cs K) {bt : BlockType} {is : List Instr} {l : LabelIdx} (w : BlockWritten bt) (wi : ∀ i ∈ is, Written i) (each : ∀ i ∈ is, Complete cs i ∧ Sound cs i) :
    CompleteIn C cs K (.TRY_DELEGATE bt is l) ∧ SoundIn C cs K (.TRY_DELEGATE bt is l) := by
  refine block_step s w (more := []) no_more (inside := fun ts' us' inits => own { K with labels := us' :: K.labels } is ts' us' inits >>= fun _ => label K l >>= fun _ => pure ())
    (Rule := fun ts us => (∃ xs, Spec.Instrs_ok { C with LABELS := [us] ++ C.LABELS } is ⟨ts, xs, us⟩) ∧ ∃ ts, C.LABELS[l.toNat]? = some ts) (fun ts us inits gt gu n ⟨⟨xs, d⟩, vs, here⟩ => ?_) (fun ts us inits gt gu o h => ?_)
    (fun ts us b ⟨⟨xs, d⟩, vs, here⟩ => ?_) (fun ts xs us o => ?_) fun st => ?_
  · simp only [do_ok]
    exact ⟨(), own_complete (fun i m => (each i m).1) wi (s.block gu) (good_block gt) (good_block gu) (inits_sets n rfl) d, _, s.label.mpr ⟨vs, here, s.goodLabels _ (List.mem_of_getElem? here), rfl⟩, rfl⟩
  · simp only [do_ok] at h
    obtain ⟨_, h, _, e, _⟩ := h
    obtain ⟨vs, here, _⟩ := s.label.mp e
    exact ⟨own_sound (fun i m => (each i m).2) wi (s.block gu) (good_block gt) (good_block gu) (inits_only o rfl) h, vs, here⟩
  · rw [List.append_nil]; exact .try_delegate b d here
  · cases o with | try_delegate b d here => exact ⟨_, (List.append_nil _).symm, rfl, b, ⟨_, d⟩, _, here⟩
  · show (blocktype K bt >>= fun (ts, us) => st.take ts >>= fun st => instrs { K with labels := us :: K.labels } is { vals := ts.reverse, inits := st.inits } >>= fun inner => inner.finish us >>= fun _ => label K l >>= fun _ =>
      pure (st.give us)) = _
    simp only [blockRun, own, bind_assoc, List.append_nil, pure_bind]

/-! ### The clauses of a legacy `try` -/

/-- What a clause needs of its instructions. -/
def clauseInstrs : Clause → List Instr
  | .CATCH _ is | .CATCH_ALL is => is

theorem clause_step (s : Stands C cs K) {c : Clause} (wi : ∀ i ∈ clauseInstrs c, Written i) (each : ∀ i ∈ clauseInstrs c, Complete cs i ∧ Sound cs i) {us : List ValType} (gu : ∀ t ∈ us, Good C t) {inits : Array Bool} :
    (Sets C { inits := inits } → Spec.Clause_ok C c us → clause K (us.map (close cs)) inits c = .ok ()) ∧ (Only C { inits := inits } → clause K (us.map (close cs)) inits c = .ok () → Spec.Clause_ok C c us) := by
  have s' := s.clause gu
  cases c with
  | CATCH x is =>
    have run : clause K (us.map (close cs)) inits (.CATCH x is) = (look "tag" K.tags x >>= fun ts => own { K with labels := us.map (close cs) :: K.labels, catches := K.labels.length :: K.catches } is ts (us.map (close cs)) inits) := rfl
    rw [run, do_ok]
    constructor
    · intro n h
      cases h with
      | catch_ t a ex e d =>
        subst e
        obtain ⟨_, ts, a', ex', g, _⟩ := s.tags _ _ t; cases a.symm.trans a'; cases expand_unique ex ex'
        exact ⟨_, s.tag.mpr ⟨_, _, _, t, a, ex, g, rfl⟩, own_complete (fun i m => (each i m).1) wi s' (good_clause g) (good_clause gu) (inits_sets n rfl) d⟩
    · rintro o ⟨_, e, h⟩
      obtain ⟨tu, d, ts, t, a, ex, g, rfl⟩ := s.tag.mp e
      obtain ⟨xs, d⟩ := own_sound (fun i m => (each i m).2) wi s' (good_clause g) (good_clause gu) (inits_only o rfl) h
      exact .catch_ t a ex rfl d
  | CATCH_ALL is =>
    have run : clause K (us.map (close cs)) inits (.CATCH_ALL is) = own { K with labels := us.map (close cs) :: K.labels, catches := K.labels.length :: K.catches } is (([] : List ValType).map (close cs)) (us.map (close cs)) inits := rfl
    rw [run]
    constructor
    · intro n h; cases h with | catch_all e d => subst e; exact own_complete (fun i m => (each i m).1) wi s' good_none (good_clause gu) (inits_sets n rfl) d
    · intro o h; obtain ⟨xs, d⟩ := own_sound (fun i m => (each i m).2) wi s' good_none (good_clause gu) (inits_only o rfl) h; exact .catch_all rfl d

theorem clauses_ok {us : List ValType} {inits : Array Bool} : {cl : List Clause} → clauses K us inits cl = .ok () ↔ ∀ c ∈ cl, clause K us inits c = .ok ()
  | [] => by simp [clauses, pure, Except.pure]
  | c :: cl => by
    rw [show clauses K us inits (c :: cl) = (clause K us inits c >>= fun _ => clauses K us inits cl) from rfl, do_ok, List.forall_mem_cons, clauses_ok (cl := cl)]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨(), h⟩⟩

theorem clausesWritten_iff : {cl : List Clause} → ClausesWritten cl ↔ ∀ c ∈ cl, ∀ i ∈ clauseInstrs c, Written i
  | [] => by simp [ClausesWritten]
  | c :: cl => by
    rw [show ClausesWritten (c :: cl) = (ClauseWritten c ∧ ClausesWritten cl) from rfl, List.forall_mem_cons, clausesWritten_iff (cl := cl)]
    refine and_congr_left fun _ => ?_
    cases c <;> exact allWritten_iff

theorem step_try (s : Stands C cs K) {bt : BlockType} {is : List Instr} {cl : List Clause} (w : BlockWritten bt) (wi : ∀ i ∈ is, Written i) (wc : ∀ c ∈ cl, ∀ i ∈ clauseInstrs c, Written i) (each : ∀ i ∈ is, Complete cs i ∧ Sound cs i)
    (each' : ∀ c ∈ cl, ∀ i ∈ clauseInstrs c, Complete cs i ∧ Sound cs i) : CompleteIn C cs K (.TRY bt is cl) ∧ SoundIn C cs K (.TRY bt is cl) := by
  refine block_step s w (more := []) no_more (inside := fun ts' us' inits => own { K with labels := us' :: K.labels } is ts' us' inits >>= fun _ => clauses K us' inits cl)
    (Rule := fun ts us => (∃ xs, Spec.Instrs_ok { C with LABELS := [us] ++ C.LABELS } is ⟨ts, xs, us⟩) ∧ ∀ c ∈ cl, Spec.Clause_ok C c us) (fun ts us inits gt gu n ⟨⟨xs, d⟩, k⟩ => ?_) (fun ts us inits gt gu o h => ?_) (fun ts us b ⟨⟨xs, d⟩, k⟩ => ?_)
    (fun ts xs us o => ?_) fun st => ?_
  · exact do_ok.mpr ⟨(), own_complete (fun i m => (each i m).1) wi (s.block gu) (good_block gt) (good_block gu) (inits_sets n rfl) d, clauses_ok.mpr fun c m => (clause_step s (wc c m) (each' c m) gu).1 n (k c m)⟩
  · obtain ⟨_, h, h'⟩ := do_ok.mp h
    exact ⟨own_sound (fun i m => (each i m).2) wi (s.block gu) (good_block gt) (good_block gu) (inits_only o rfl) h, fun c m => (clause_step s (wc c m) (each' c m) gu).2 o (clauses_ok.mp h' c m)⟩
  · rw [List.append_nil]; exact .try_ b d k
  · cases o with | try_ b d k => exact ⟨_, (List.append_nil _).symm, rfl, b, ⟨_, d⟩, k⟩
  · show (blocktype K bt >>= fun (ts, us) => st.take ts >>= fun st => instrs { K with labels := us :: K.labels } is { vals := ts.reverse, inits := st.inits } >>= fun inner => inner.finish us >>= fun _ => clauses K us st.inits cl >>= fun _ =>
      pure (st.give us)) = _
    simp only [blockRun, own, bind_assoc, List.append_nil]

end

/-! ## All instructions -/

/-- What is shown of an instruction, in every context. -/
structure Shown (cs : List DefType) (i : Instr) : Prop where
  complete : Complete cs i
  sound : Sound cs i

theorem shown {i : Instr} (h : ∀ {C : Wasm.Context} {K : Context}, Stands C cs K → Written i → CompleteIn C cs K i ∧ SoundIn C cs K i) : Shown cs i := ⟨fun s w => (h s w).1, fun s w => (h s w).2⟩

/-- Instructions with instructions in them. -/
def hasOthers : Instr → Bool
  | .BLOCK _ _ | .LOOP _ _ | .IF_ELSE _ _ _ | .TRY_TABLE _ _ _ | .TRY _ _ _ | .TRY_DELEGATE _ _ _ => true
  | _ => false

theorem shown_simple {i : Instr} (n : hasOthers i = false) : Shown cs i := shown fun s w =>
  step_simple s w (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intros; intro e; subst e; exact absurd n.symm Bool.false_ne_true))

theorem clause_size {c : Clause} {cl : List Clause} (m : c ∈ cl) {i : Instr} (m' : i ∈ clauseInstrs c) : sizeOf i < sizeOf cl := by
  have h := List.sizeOf_lt_of_mem m
  cases c <;> (have h' := List.sizeOf_lt_of_mem (show i ∈ _ from m'); simp at h; simp [clauseInstrs] at h'; omega)

/-- spec 016 FR16: every instruction of a module is accepted exactly where the rules derive a type for it. -/
theorem every (i : Instr) : Shown cs i := by
  have smaller {is : List Instr} (l : sizeOf is < sizeOf i) : ∀ j ∈ is, Complete cs j ∧ Sound cs j := fun j m => by
    have := List.sizeOf_lt_of_mem m
    exact ⟨(every j).complete, (every j).sound⟩
  by_cases n : hasOthers i = false
  · exact shown_simple n
  cases i with
  | BLOCK bt is => exact shown fun s w => step_block s w.1 (allWritten_iff.mp w.2) (smaller (by simp; omega))
  | LOOP bt is => exact shown fun s w => step_loop s w.1 (allWritten_iff.mp w.2) (smaller (by simp; omega))
  | IF_ELSE bt is is' => exact shown fun s w => step_if s w.1 (allWritten_iff.mp w.2.1) (allWritten_iff.mp w.2.2) (smaller (by simp; omega)) (smaller (by simp; omega))
  | TRY_TABLE bt c is => exact shown fun s w => step_try_table s w.1 (allWritten_iff.mp w.2) (smaller (by simp; omega))
  | TRY bt is cl =>
    exact shown fun s w => step_try s w.1 (allWritten_iff.mp w.2.1) (clausesWritten_iff.mp w.2.2) (smaller (by simp; omega)) fun c m j m' => by
      have := clause_size m m'
      exact ⟨(every j).complete, (every j).sound⟩
  | TRY_DELEGATE bt is l => exact shown fun s w => step_try_delegate s w.1 (allWritten_iff.mp w.2) (smaller (by simp; omega))
  | _ => exact absurd rfl n
termination_by sizeOf i
decreasing_by all_goals (first | omega | (simp; omega))

/-! ## Expressions -/

/-- spec 016 FR16: a sequence of instructions as a module has it is accepted with a stack of its own exactly if the rules give it this type: what it begins with, and what it ends with. -/
theorem instrs_iff {C : Wasm.Context} {K : Context} (s : Stands C cs K) {is : List Instr} (w : AllWritten is) {ts us : List ValType} (gt : ∀ t ∈ ts, Good C t) (gu : ∀ t ∈ us, Good C t) {inits : Array Bool}
    (size : inits.size = C.LOCALS.length) (set : ∀ x : Nat, inits[x]? = some true ↔ ∃ t, C.LOCALS[x]? = some ⟨.SET, t⟩) :
    own K is (ts.map (close cs)) (us.map (close cs)) inits = .ok () ↔ ∃ xs, Spec.Instrs_ok C is ⟨ts, xs, us⟩ :=
  ⟨own_sound (fun i _ => (every i).sound) (allWritten_iff.mp w) s gt gu fun x e => (set x).mp e,
    fun ⟨_, d⟩ => own_complete (fun i _ => (every i).complete) (allWritten_iff.mp w) s gt gu ⟨size, fun x t e => (set x).mpr ⟨t, e⟩⟩ d⟩

end Wasm.Validation
