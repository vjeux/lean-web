import Wasm.Validation.Plain

/-!
# Instructions with fixed types: globals, tables, references, structures and arrays

The other half of `plain` (spec 016 FR16).
-/

namespace Wasm.Validation

open Types

variable {C : Wasm.Context} {cs : List DefType} {K : Context}

theorem good_ref {rt : RefType} (h : GoodHeap C rt.heaptype) : Good C rt.toValType := by obtain ⟨⟩ := rt; exact h

@[simp] theorem close_ref (n : Option Null) (ht : HeapType) : close cs (RefType.REF n ht).toValType = .REF n (ht.subst (closing cs)) := rfl

/-! ## Calls -/

theorem plain_call_ (s : Stands C cs K) (x : FuncIdx) : Plain C cs K (.CALL x) := by
  intro ts' us'
  rw [plain_call s]
  constructor
  · rintro ⟨d, ts, us, t, p, rfl, rfl⟩; exact ⟨ts, us, .call t p.expand, p.params, p.results, rfl, rfl⟩
  · rintro ⟨_, _, o, _, _, rfl, rfl⟩
    cases o with
    | call t e =>
      obtain ⟨_, ts, us, e', p, q, _⟩ := s.funcs _ _ t
      cases expand_unique e e'
      exact ⟨_, _, _, t, ⟨e, p, q⟩, rfl, rfl⟩

/-- A function type of the context has good types. -/
theorem parts_of (s : Stands C cs K) {x : TypeIdx} {d : DefType} {ts us : List ValType} (t : C.TYPES[x.toNat]? = some d) (e : Spec.Expand d (.FUNC ts us)) : Parts C cs d ts us := by
  obtain ⟨ct, e', g, _⟩ := s.shapes _ d t
  cases expand_unique e e'
  exact ⟨e, g.1, g.2⟩

theorem plain_call_ref_ (s : Stands C cs K) (x : TypeIdx) : Plain C cs K (.CALL_REF (.IDX x)) := by
  intro ts' us'
  rw [plain_call_ref s]
  constructor
  · rintro ⟨d, ts, us, t, p, rfl, rfl⟩; exact ⟨_, us, .call_ref t p.expand, good_append p.params (good_one (good_index s.ready t)), p.results, rfl, rfl⟩
  · rintro ⟨_, _, o, _, _, rfl, rfl⟩
    cases o with | call_ref t e => exact ⟨_, _, _, t, parts_of s t e, rfl, rfl⟩

theorem plain_call_indirect_ (s : Stands C cs K) (x : TableIdx) (y : TypeIdx) : Plain C cs K (.CALL_INDIRECT x (.IDX y)) := by
  intro ts' us'
  rw [plain_call_indirect s]
  constructor
  · rintro ⟨at_, lim, rt, d, ts, us, t, m, t', p, rfl, rfl⟩; exact ⟨_, us, .call_indirect t m t' p.expand, good_append p.params (good_one (good_addr _)), p.results, rfl, rfl⟩
  · rintro ⟨_, _, o, _, _, rfl, rfl⟩
    cases o with | call_indirect t m t' e => exact ⟨_, _, _, _, _, _, t, m, t', parts_of s t' e, rfl, rfl⟩

/-! ## Globals and tables -/

theorem plain_global_get (s : Stands C cs K) (x : GlobalIdx) : Plain C cs K (.GLOBAL_GET x) := by
  intro ts' us'
  show (look "global" K.globals x >>= fun gt => pure ([], [gt.valtype])) = _ ↔ _
  rw [do_ok]
  constructor
  · rintro ⟨_, e, p⟩; obtain ⟨m, t, here, g, rfl⟩ := s.global_.mp e; cases pure_ok.mp p
    exact ⟨_, _, .global_get here, good_none, good_one g, rfl, rfl⟩
  · rintro ⟨_, _, o, _, g, rfl, rfl⟩
    cases o with | global_get here => exact ⟨_, s.global_.mpr ⟨_, _, here, g _ (by simp), rfl⟩, rfl⟩

theorem plain_global_set (s : Stands C cs K) (x : GlobalIdx) : Plain C cs K (.GLOBAL_SET x) := by
  intro ts' us'
  show (look "global" K.globals x >>= fun gt => if gt.mut?.isSome then pure ([gt.valtype], []) else throw _) = _ ↔ _
  rw [do_ok]
  constructor
  · rintro ⟨_, e, p⟩; obtain ⟨m, t, here, g, rfl⟩ := s.global_.mp e; obtain ⟨i, p⟩ := if_ok.mp p; cases p
    cases m with
    | none => cases i
    | some m => exact ⟨_, _, .global_set here, good_one g, good_none, rfl, rfl⟩
  · rintro ⟨_, _, o, g, _, rfl, rfl⟩
    cases o with | global_set here => exact ⟨_, s.global_.mpr ⟨_, _, here, g _ (by simp), rfl⟩, rfl⟩

theorem plain_table_get (s : Stands C cs K) (x : TableIdx) : Plain C cs K (.TABLE_GET x) := by
  intro ts' us'
  show (look "table" K.tables x >>= fun tt => pure ([tt.addrtype.toValType], [tt.reftype.toValType])) = _ ↔ _
  rw [do_ok]
  constructor
  · rintro ⟨_, e, p⟩; obtain ⟨at_, lim, n, ht, here, g, rfl⟩ := s.table.mp e; cases pure_ok.mp p
    exact ⟨_, _, .table_get here, good_one (good_addr _), good_one g, by simp, by simp; rfl⟩
  · rintro ⟨_, _, o, _, _, rfl, rfl⟩
    cases o with | @table_get _ _ at_ rt lim here => obtain ⟨n, ht⟩ := rt; exact ⟨_, s.table.mpr ⟨_, _, _, _, here, s.goodTables _ (List.mem_of_getElem? here), rfl⟩, by simp [pure, Except.pure]; rfl⟩

theorem plain_table_set (s : Stands C cs K) (x : TableIdx) : Plain C cs K (.TABLE_SET x) := by
  intro ts' us'
  show (look "table" K.tables x >>= fun tt => pure ([tt.addrtype.toValType, tt.reftype.toValType], [])) = _ ↔ _
  rw [do_ok]
  constructor
  · rintro ⟨_, e, p⟩; obtain ⟨at_, lim, n, ht, here, g, rfl⟩ := s.table.mp e; cases pure_ok.mp p
    exact ⟨_, _, .table_set here, good_two (good_addr _) g, good_none, by simp; rfl, rfl⟩
  · rintro ⟨_, _, o, _, _, rfl, rfl⟩
    cases o with | @table_set _ _ at_ rt lim here => obtain ⟨n, ht⟩ := rt; exact ⟨_, s.table.mpr ⟨_, _, _, _, here, s.goodTables _ (List.mem_of_getElem? here), rfl⟩, by simp [pure, Except.pure]; rfl⟩

theorem plain_table_size (s : Stands C cs K) (x : TableIdx) : Plain C cs K (.TABLE_SIZE x) := by
  intro ts' us'
  show (look "table" K.tables x >>= fun tt => pure ([], [tt.addrtype.toValType])) = _ ↔ _
  rw [do_ok]
  constructor
  · rintro ⟨_, e, p⟩; obtain ⟨at_, lim, n, ht, here, g, rfl⟩ := s.table.mp e; cases pure_ok.mp p
    exact ⟨_, _, .table_size here, good_none, good_one (good_addr _), rfl, by simp⟩
  · rintro ⟨_, _, o, _, _, rfl, rfl⟩
    cases o with | @table_size _ _ at_ lim rt here => obtain ⟨n, ht⟩ := rt; exact ⟨_, s.table.mpr ⟨_, _, _, _, here, s.goodTables _ (List.mem_of_getElem? here), rfl⟩, by simp [pure, Except.pure]⟩

theorem plain_table_grow (s : Stands C cs K) (x : TableIdx) : Plain C cs K (.TABLE_GROW x) := by
  intro ts' us'
  show (look "table" K.tables x >>= fun tt => pure ([tt.reftype.toValType, tt.addrtype.toValType], [tt.addrtype.toValType])) = _ ↔ _
  rw [do_ok]
  constructor
  · rintro ⟨_, e, p⟩; obtain ⟨at_, lim, n, ht, here, g, rfl⟩ := s.table.mp e; cases pure_ok.mp p
    exact ⟨_, _, .table_grow here, good_two g (good_addr _), good_one (good_addr _), by simp; rfl, by simp⟩
  · rintro ⟨_, _, o, _, _, rfl, rfl⟩
    cases o with | @table_grow _ _ rt at_ lim here => obtain ⟨n, ht⟩ := rt; exact ⟨_, s.table.mpr ⟨_, _, _, _, here, s.goodTables _ (List.mem_of_getElem? here), rfl⟩, by simp [pure, Except.pure]; rfl⟩

theorem plain_table_fill (s : Stands C cs K) (x : TableIdx) : Plain C cs K (.TABLE_FILL x) := by
  intro ts' us'
  show (look "table" K.tables x >>= fun tt => pure ([tt.addrtype.toValType, tt.reftype.toValType, tt.addrtype.toValType], [])) = _ ↔ _
  rw [do_ok]
  constructor
  · rintro ⟨_, e, p⟩; obtain ⟨at_, lim, n, ht, here, g, rfl⟩ := s.table.mp e; cases pure_ok.mp p
    exact ⟨_, _, .table_fill here, good_cons (good_addr _) (good_two g (good_addr _)), good_none, by simp; rfl, rfl⟩
  · rintro ⟨_, _, o, _, _, rfl, rfl⟩
    cases o with | @table_fill _ _ at_ rt lim here => obtain ⟨n, ht⟩ := rt; exact ⟨_, s.table.mpr ⟨_, _, _, _, here, s.goodTables _ (List.mem_of_getElem? here), rfl⟩, by simp [pure, Except.pure]; rfl⟩

theorem plain_table_copy (s : Stands C cs K) (x y : TableIdx) : Plain C cs K (.TABLE_COPY x y) := by
  intro ts' us'
  show (look "table" K.tables x >>= fun tt_1 => look "table" K.tables y >>= fun tt_2 => if matchesRef tt_2.reftype tt_1.reftype then
    pure ([tt_1.addrtype.toValType, tt_2.addrtype.toValType, (Spec.minat tt_1.addrtype tt_2.addrtype).toValType], []) else throw _) = _ ↔ _
  simp only [do_ok]
  constructor
  · rintro ⟨_, e, _, e', p⟩
    obtain ⟨a, l, n, ht, here, g, rfl⟩ := s.table.mp e
    obtain ⟨a', l', n', ht', here', g', rfl⟩ := s.table.mp e'
    obtain ⟨m, p⟩ := if_ok.mp p; cases p
    exact ⟨_, _, .table_copy here here' ((ref_sub_iff s.ready g' g).mp m), good_cons (good_addr _) (good_two (good_addr _) (good_addr _)), good_none, by simp, rfl⟩
  · rintro ⟨_, _, o, _, _, rfl, rfl⟩
    cases o with
    | @table_copy _ _ _ a a' l rt l' rt' here here' m =>
      obtain ⟨n, ht⟩ := rt
      obtain ⟨n', ht'⟩ := rt'
      have g := s.goodTables _ (List.mem_of_getElem? here)
      have g' := s.goodTables _ (List.mem_of_getElem? here')
      exact ⟨_, s.table.mpr ⟨_, _, _, _, here, g, rfl⟩, _, s.table.mpr ⟨_, _, _, _, here', g', rfl⟩, if_ok.mpr ⟨(ref_sub_iff s.ready g' g).mpr m, by simp⟩⟩

theorem plain_table_init (s : Stands C cs K) (x : TableIdx) (y : ElemIdx) : Plain C cs K (.TABLE_INIT x y) := by
  intro ts' us'
  show (look "table" K.tables x >>= fun tt => look "element segment" K.elems y >>= fun rt => if matchesRef rt tt.reftype then pure ([tt.addrtype.toValType, .I32, .I32], []) else throw _) = _ ↔ _
  simp only [do_ok]
  constructor
  · rintro ⟨_, e, _, e', p⟩
    obtain ⟨a, l, n, ht, here, g, rfl⟩ := s.table.mp e
    obtain ⟨n', ht', here', g', rfl⟩ := s.elem.mp e'
    obtain ⟨m, p⟩ := if_ok.mp p; cases p
    exact ⟨_, _, .table_init here here' ((ref_sub_iff s.ready g' g).mp m), good_cons (good_addr _) (good_two trivial trivial), good_none, by simp, rfl⟩
  · rintro ⟨_, _, o, _, _, rfl, rfl⟩
    cases o with
    | @table_init _ _ _ a l rt rt' here here' m =>
      obtain ⟨n, ht⟩ := rt
      obtain ⟨n', ht'⟩ := rt'
      have g := s.goodTables _ (List.mem_of_getElem? here)
      have g' := s.goodElems _ (List.mem_of_getElem? here')
      exact ⟨_, s.table.mpr ⟨_, _, _, _, here, g, rfl⟩, _, s.elem.mpr ⟨_, _, here', g', rfl⟩, if_ok.mpr ⟨(ref_sub_iff s.ready g' g).mpr m, by simp⟩⟩

theorem plain_elem_drop (s : Stands C cs K) (y : ElemIdx) : Plain C cs K (.ELEM_DROP y) := by
  intro ts' us'
  show (look "element segment" K.elems y >>= fun _ => pure ([], [])) = _ ↔ _
  rw [do_ok]
  constructor
  · rintro ⟨_, e, p⟩; obtain ⟨n, ht, here, g, rfl⟩ := s.elem.mp e; cases pure_ok.mp p; exact ⟨_, _, .elem_drop here, good_none, good_none, rfl, rfl⟩
  · rintro ⟨_, _, o, _, _, rfl, rfl⟩
    cases o with | @elem_drop _ _ rt here => obtain ⟨n, ht⟩ := rt; exact ⟨_, s.elem.mpr ⟨_, _, here, s.goodElems _ (List.mem_of_getElem? here), rfl⟩, rfl⟩

/-! ## References -/

theorem plain_ref_null (s : Stands C cs K) {ht : HeapType} (w : WrittenHeap ht) : Plain C cs K (.REF_NULL ht) := by
  intro ts' us'
  show (heaptype K ht >>= fun ht => pure ([], [ValType.REF (some .NULL) ht])) = _ ↔ _
  rw [do_ok]
  constructor
  · rintro ⟨_, e, p⟩; obtain ⟨ok, rfl⟩ := (heaptype_eq s w.1).mp e; cases pure_ok.mp p
    exact ⟨_, _, .ref_null ok, good_none, good_one (good_written s.ready w.1 ok), rfl, rfl⟩
  · rintro ⟨_, _, o, _, _, rfl, rfl⟩
    cases o with | ref_null ok => exact ⟨_, (heaptype_eq s w.1).mpr ⟨ok, rfl⟩, rfl⟩

theorem plain_ref_func (s : Stands C cs K) (x : FuncIdx) : Plain C cs K (.REF_FUNC x) := by
  intro ts' us'
  show (look "function" K.funcs x >>= fun (dt, _) => if K.refs.contains x.toNat then pure ([], [ValType.REF none dt.toHeapType]) else throw _) = _ ↔ _
  rw [do_ok]
  constructor
  · rintro ⟨⟨_, _, _⟩, e, p⟩; obtain ⟨d, ts, us, here, g, _, rfl, _, _⟩ := s.func.mp e; obtain ⟨m, p⟩ := if_ok.mp p; cases p
    exact ⟨_, _, .ref_func here ((s.refs x).mp m), good_none, good_one g, rfl, by simp [close, ValType.subst, def_subst]⟩
  · rintro ⟨_, _, o, _, _, rfl, rfl⟩
    cases o with
    | ref_func here m =>
      obtain ⟨g, ts, us, e, p, q, h⟩ := s.funcs _ _ here
      exact ⟨_, s.func.mpr ⟨_, ts, us, here, g, ⟨e, p, q⟩, rfl, rfl, rfl⟩, if_ok.mpr ⟨(s.refs x).mpr m, by simp [close, ValType.subst, def_subst]⟩⟩

/-! ## Structures -/

/-- The fields of a structure, as the rules for instructions write them. -/
theorem fields_zip (fts : List FieldType) : ∃ (ms : List (Option Mut)) (zts : List StorageType), ms.length = zts.length ∧ fts = (List.zip ms zts).map (fun (m, z) => FieldType.mk m z) ∧ zts.map Spec.unpack = fts.map fun | .mk _ zt => Spec.unpack zt := by
  induction fts with
  | nil => exact ⟨[], [], rfl, rfl, rfl⟩
  | cons ft fts ih =>
    obtain ⟨m, z⟩ := ft
    obtain ⟨ms, zts, l, e, u⟩ := ih
    exact ⟨m :: ms, z :: zts, by simp [l], by simp [← e], by simp [u]⟩

theorem zip_fields : {ms : List (Option Mut)} → {zts : List StorageType} → ms.length = zts.length → ((List.zip ms zts).map fun (m, z) => FieldType.mk m z).map (fun | .mk _ zt => zt) = zts
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | _ :: ms, _ :: zts, h => by simp [zip_fields (ms := ms) (zts := zts) (by simpa using h)]

theorem close_fields (fts : List FieldType) : ((fts.map (closeField cs)).map fun | .mk _ zt => Spec.unpack zt) = (fts.map fun | .mk _ zt => Spec.unpack zt).map (close cs) := by
  simp only [List.map_map]
  refine List.map_congr_left fun ft _ => ?_
  obtain ⟨m, z⟩ := ft
  exact close_unpack z

/-- A structure type of the context. -/
theorem struct_of (s : Stands C cs K) {x : TypeIdx} {d : DefType} {fts : List FieldType} (t : C.TYPES[x.toNat]? = some d) (e : Spec.Expand d (.STRUCT fts)) : ∀ ft ∈ fts, ft.Every (GoodHeap C) ∧ ft.NoBot := by
  obtain ⟨ct, e', g, n, _⟩ := s.shapes _ d t
  cases expand_unique e e'
  exact fun ft m => ⟨g ft m, n ft m⟩

theorem array_of (s : Stands C cs K) {x : TypeIdx} {d : DefType} {ft : FieldType} (t : C.TYPES[x.toNat]? = some d) (e : Spec.Expand d (.ARRAY ft)) : ft.Every (GoodHeap C) ∧ ft.NoBot := by
  obtain ⟨ct, e', g, n, _⟩ := s.shapes _ d t
  cases expand_unique e e'
  exact ⟨g, n⟩

theorem good_fields {fts : List FieldType} (g : ∀ ft ∈ fts, ft.Every (GoodHeap C) ∧ ft.NoBot) : ∀ t ∈ fts.map (fun | .mk _ zt => Spec.unpack zt), Good C t := by
  intro t m
  obtain ⟨⟨n, z⟩, m', rfl⟩ := List.mem_map.mp m
  exact good_unpack (zt := z) (g _ m').1

theorem plain_struct_new (s : Stands C cs K) (x : TypeIdx) : Plain C cs K (.STRUCT_NEW x) := by
  intro ts' us'
  show (structtype K x >>= fun fts => refTo K x none >>= fun t => pure (fts.map (fun | .mk _ zt => Spec.unpack zt), [t])) = _ ↔ _
  simp only [do_ok]
  constructor
  · rintro ⟨_, e, _, e', p⟩
    obtain ⟨d, fts, t, ex, g, rfl⟩ := (structtype_ok s).mp e
    obtain ⟨_, rfl⟩ := (refTo_ok s).mp e'
    cases pure_ok.mp p
    obtain ⟨ms, zts, l, rfl, u⟩ := fields_zip fts
    exact ⟨_, _, .struct_new t l ex, u ▸ good_fields g, good_one (good_index s.ready t), by rw [u]; exact close_fields _, rfl⟩
  · rintro ⟨_, _, o, _, _, rfl, rfl⟩
    cases o with
    | @struct_new _ _ zts ms d t l e =>
      refine ⟨_, (structtype_ok s).mpr ⟨_, _, t, e, struct_of s t e, rfl⟩, _, (refTo_ok s).mpr ⟨⟨_, t⟩, rfl⟩, ?_⟩
      rw [pure_ok, close_fields]
      have := congrArg (List.map Spec.unpack) (zip_fields l)
      simp only [List.map_map] at this ⊢
      rw [← List.map_map (g := close cs), ← this]
      simp [Function.comp_def]

theorem plain_struct_new_default (s : Stands C cs K) (x : TypeIdx) : Plain C cs K (.STRUCT_NEW_DEFAULT x) := by
  intro ts' us'
  show (structtype K x >>= fun fts => if fts.all (fun | .mk _ zt => defaultable (Spec.unpack zt)) then refTo K x none >>= fun t => pure ([], [t]) else throw _) = _ ↔ _
  rw [do_ok]
  have all (fts : List FieldType) : ((fts.map (closeField cs)).all fun | .mk _ zt => defaultable (Spec.unpack zt)) = fts.all fun | .mk _ zt => defaultable (Spec.unpack zt) := by
    rw [List.all_map]
    refine congrArg (fts.all ·) (funext fun ft => ?_)
    obtain ⟨m, z⟩ := ft
    show defaultable (Spec.unpack (z.subst (closing cs))) = _
    rw [close_unpack, defaultable_close]
  have each {fts : List FieldType} (g : ∀ ft ∈ fts, ft.Every (GoodHeap C) ∧ ft.NoBot) {ms : List (Option Mut)} {zts : List StorageType} (l : ms.length = zts.length) (e : fts = (List.zip ms zts).map fun (m, z) => FieldType.mk m z) :
      (fts.all fun | .mk _ zt => defaultable (Spec.unpack zt)) = true ↔ ∀ z ∈ zts, Spec.Defaultable (Spec.unpack z) := by
    have zs := zip_fields l
    rw [← e] at zs
    rw [List.all_eq_true, ← zs, List.forall_mem_map]
    refine forall_congr' fun ft => forall_congr' fun m => ?_
    obtain ⟨m', z⟩ := ft
    exact (defaultable_iff fun h => (g _ m).2 (by cases z <;> cases h; rfl)).symm
  constructor
  · rintro ⟨_, e, p⟩
    obtain ⟨d, fts, t, ex, g, rfl⟩ := (structtype_ok s).mp e
    split at p
    · rename_i a
      rw [do_ok] at p
      obtain ⟨_, e', p⟩ := p
      obtain ⟨_, rfl⟩ := (refTo_ok s).mp e'
      cases pure_ok.mp p
      obtain ⟨ms, zts, l, e₁, _⟩ := fields_zip fts
      exact ⟨_, _, .struct_new_default t l (e₁ ▸ ex) ((each g l e₁).mp (by rw [← all]; exact a)), good_none, good_one (good_index s.ready t), rfl, rfl⟩
    · rw [throw_ok] at p; cases p
  · rintro ⟨_, _, o, _, _, rfl, rfl⟩
    cases o with
    | @struct_new_default _ _ ms zts d t l e z =>
      have g := struct_of s t e
      refine ⟨_, (structtype_ok s).mpr ⟨_, _, t, e, g, rfl⟩, ?_⟩
      rw [ite_eq_left (by rw [all]; exact (each g l rfl).mpr z), do_ok]
      exact ⟨_, (refTo_ok s).mpr ⟨⟨_, t⟩, rfl⟩, rfl⟩

theorem field_close (fts : List FieldType) (i : Nat) : (fts.map (closeField cs))[i]? = fts[i]?.map (closeField cs) := by simp

theorem plain_struct_get (s : Stands C cs K) (sx? : Option Sx) (x : TypeIdx) (i : FieldIdx) : Plain C cs K (.STRUCT_GET sx? x i) := by
  intro ts' us'
  show (structtype K x >>= fun fts => match fts[i.toNat]? with
    | some (.mk _ zt) => refTo K x (some .NULL) >>= fun t => signed sx? zt >>= fun u => pure ([t], [u])
    | none => throw _) = _ ↔ _
  rw [do_ok]
  constructor
  · rintro ⟨_, e, p⟩
    obtain ⟨d, fts, t, ex, g, rfl⟩ := (structtype_ok s).mp e
    rw [field_close] at p
    cases f : fts[i.toNat]? with
    | none => rw [f] at p; rw [show Option.map (closeField cs) none = none from rfl] at p; exact absurd p (by rw [throw_ok]; exact id)
    | some ft =>
      obtain ⟨m, zt⟩ := ft
      rw [f] at p
      simp only [Option.map_some, closeField, FieldType.subst, do_ok] at p
      obtain ⟨_, e', _, e'', p⟩ := p
      obtain ⟨_, rfl⟩ := (refTo_ok s).mp e'
      obtain ⟨si, rfl⟩ := signed_ok.mp e''
      cases pure_ok.mp p
      rw [packed_close] at si
      exact ⟨_, _, .struct_get t ex f si, good_one (good_index s.ready t), good_one (good_unpack (g _ (List.mem_of_getElem? f)).1), rfl, by rw [close_unpack]; rfl⟩
  · rintro ⟨_, _, o, _, _, rfl, rfl⟩
    cases o with
    | struct_get t e f si =>
      refine ⟨_, (structtype_ok s).mpr ⟨_, _, t, e, struct_of s t e, rfl⟩, ?_⟩
      rw [field_close, f]
      simp only [Option.map_some, closeField, FieldType.subst, do_ok]
      exact ⟨_, (refTo_ok s).mpr ⟨⟨_, t⟩, rfl⟩, _, signed_ok.mpr ⟨by rw [packed_close]; exact si, rfl⟩, by rw [close_unpack]; rfl⟩

theorem plain_struct_set (s : Stands C cs K) (x : TypeIdx) (i : FieldIdx) : Plain C cs K (.STRUCT_SET x i) := by
  intro ts' us'
  show (structtype K x >>= fun fts => match fts[i.toNat]? with
    | some (.mk (some _) zt) => refTo K x (some .NULL) >>= fun t => pure ([t, Spec.unpack zt], [])
    | some _ => throw _
    | none => throw _) = _ ↔ _
  rw [do_ok]
  constructor
  · rintro ⟨_, e, p⟩
    obtain ⟨d, fts, t, ex, g, rfl⟩ := (structtype_ok s).mp e
    rw [field_close] at p
    cases f : fts[i.toNat]? with
    | none => rw [f] at p; rw [show Option.map (closeField cs) none = none from rfl] at p; exact absurd p (by rw [throw_ok]; exact id)
    | some ft =>
      obtain ⟨m, zt⟩ := ft
      rw [f] at p
      cases m with
      | none => simp only [Option.map_some, closeField, FieldType.subst, throw_ok] at p
      | some m =>
        simp only [Option.map_some, closeField, FieldType.subst, do_ok] at p
        obtain ⟨_, e', p⟩ := p
        obtain ⟨_, rfl⟩ := (refTo_ok s).mp e'
        cases pure_ok.mp p
        exact ⟨_, _, .struct_set t ex f, good_two (good_index s.ready t) (good_unpack (g _ (List.mem_of_getElem? f)).1), good_none, by rw [close_unpack]; rfl, rfl⟩
  · rintro ⟨_, _, o, _, _, rfl, rfl⟩
    cases o with
    | struct_set t e f =>
      refine ⟨_, (structtype_ok s).mpr ⟨_, _, t, e, struct_of s t e, rfl⟩, ?_⟩
      rw [field_close, f]
      simp only [Option.map_some, closeField, FieldType.subst, do_ok]
      exact ⟨_, (refTo_ok s).mpr ⟨⟨_, t⟩, rfl⟩, by rw [close_unpack]; rfl⟩

/-! ## Arrays -/

theorem plain_array_new (s : Stands C cs K) (x : TypeIdx) : Plain C cs K (.ARRAY_NEW x) := by
  intro ts' us'
  show (arraytype K x >>= fun ft => match ft with | .mk _ zt => refTo K x none >>= fun t => pure ([Spec.unpack zt, .I32], [t])) = _ ↔ _
  rw [do_ok]
  constructor
  · rintro ⟨_, e, p⟩
    obtain ⟨d, ⟨m, zt⟩, t, ex, g, rfl⟩ := (arraytype_ok s).mp e
    simp only [closeField, FieldType.subst, do_ok] at p
    obtain ⟨_, e', p⟩ := p
    obtain ⟨_, rfl⟩ := (refTo_ok s).mp e'
    cases pure_ok.mp p
    exact ⟨_, _, .array_new t ex, good_two (good_unpack (zt := zt) g.1) trivial, good_one (good_index s.ready t), by rw [close_unpack]; rfl, rfl⟩
  · rintro ⟨_, _, o, _, _, rfl, rfl⟩
    cases o with
    | array_new t e =>
      refine ⟨_, (arraytype_ok s).mpr ⟨_, _, t, e, array_of s t e, rfl⟩, ?_⟩
      simp only [closeField, FieldType.subst, do_ok]
      exact ⟨_, (refTo_ok s).mpr ⟨⟨_, t⟩, rfl⟩, by rw [close_unpack]; rfl⟩

theorem plain_array_new_default (s : Stands C cs K) (x : TypeIdx) : Plain C cs K (.ARRAY_NEW_DEFAULT x) := by
  intro ts' us'
  show (arraytype K x >>= fun ft => match ft with | .mk _ zt => if defaultable (Spec.unpack zt) then refTo K x none >>= fun t => pure ([ValType.I32], [t]) else throw _) = _ ↔ _
  rw [do_ok]
  have iff_ {m : Option Mut} {zt : StorageType} (n : (FieldType.mk m zt).NoBot) : Spec.Defaultable (Spec.unpack zt) ↔ defaultable (Spec.unpack (zt.subst (closing cs))) = true := by
    rw [close_unpack, defaultable_close]
    exact defaultable_iff fun h => n (by cases zt <;> cases h; rfl)
  constructor
  · rintro ⟨_, e, p⟩
    obtain ⟨d, ⟨m, zt⟩, t, ex, g, rfl⟩ := (arraytype_ok s).mp e
    simp only [closeField, FieldType.subst] at p
    split at p
    · rename_i a
      rw [do_ok] at p
      obtain ⟨_, e', p⟩ := p
      obtain ⟨_, rfl⟩ := (refTo_ok s).mp e'
      cases pure_ok.mp p
      exact ⟨_, _, .array_new_default t ex ((iff_ g.2).mpr a), good_one trivial, good_one (good_index s.ready t), rfl, rfl⟩
    · rw [throw_ok] at p; cases p
  · rintro ⟨_, _, o, _, _, rfl, rfl⟩
    cases o with
    | array_new_default t e z =>
      have g := array_of s t e
      refine ⟨_, (arraytype_ok s).mpr ⟨_, _, t, e, g, rfl⟩, ?_⟩
      simp only [closeField, FieldType.subst]
      rw [ite_eq_left ((iff_ g.2).mp z), do_ok]
      exact ⟨_, (refTo_ok s).mpr ⟨⟨_, t⟩, rfl⟩, rfl⟩

theorem plain_array_new_fixed (s : Stands C cs K) (x : TypeIdx) (n : U32) : Plain C cs K (.ARRAY_NEW_FIXED x n) := by
  intro ts' us'
  show (arraytype K x >>= fun ft => match ft with | .mk _ zt => refTo K x none >>= fun t => pure (List.replicate n.toNat (Spec.unpack zt), [t])) = _ ↔ _
  rw [do_ok]
  constructor
  · rintro ⟨_, e, p⟩
    obtain ⟨d, ⟨m, zt⟩, t, ex, g, rfl⟩ := (arraytype_ok s).mp e
    simp only [closeField, FieldType.subst, do_ok] at p
    obtain ⟨_, e', p⟩ := p
    obtain ⟨_, rfl⟩ := (refTo_ok s).mp e'
    cases pure_ok.mp p
    exact ⟨_, _, .array_new_fixed t ex, fun t m => by rw [(List.mem_replicate.mp m).2]; exact good_unpack (zt := zt) g.1, good_one (good_index s.ready t), by rw [close_unpack, List.map_replicate], rfl⟩
  · rintro ⟨_, _, o, _, _, rfl, rfl⟩
    cases o with
    | array_new_fixed t e =>
      refine ⟨_, (arraytype_ok s).mpr ⟨_, _, t, e, array_of s t e, rfl⟩, ?_⟩
      simp only [closeField, FieldType.subst, do_ok]
      exact ⟨_, (refTo_ok s).mpr ⟨⟨_, t⟩, rfl⟩, by rw [close_unpack, List.map_replicate]; rfl⟩

theorem toStorage_subst (rt : RefType) (σ : Subst) : rt.toStorageType.subst σ = (RefType.REF rt.null? (rt.heaptype.subst σ)).toStorageType := by obtain ⟨⟩ := rt; rfl

theorem good_storage_ref {rt : RefType} (g : GoodHeap C rt.heaptype) : FitStorage C rt.toStorageType ∧ rt.toStorageType.Every (GoodHeap C) := by obtain ⟨⟩ := rt; exact ⟨g.2, g⟩

theorem fit_storage {zt : StorageType} (g : zt.Every (GoodHeap C)) : FitStorage C zt := by cases zt <;> first | exact And.right g | trivial

/-- An element segment matches a storage type only if that is a type of references: so the rule that says it of the storage type and the one that says it of a type of references ask the same. -/
theorem elem_storage {rt : RefType} {zt : StorageType} (h : Spec.Storagetype_sub C rt.toStorageType zt) : ∃ rt' : RefType, zt = rt'.toStorageType ∧ Spec.Reftype_sub C rt rt' := by
  obtain ⟨n, ht⟩ := rt
  generalize e : (RefType.REF n ht).toStorageType = a at h
  cases h with
  | @val _ v v' h =>
    cases v with
    | REF m k =>
      cases e
      rcases val_cases.mp h with h | ⟨_, no⟩ | ⟨_, _, n', h', e, rfl, c, s⟩
      · cases h
      · exact absurd rfl (no _ _)
      · cases e
        refine ⟨.REF n' h', rfl, ?_⟩
        cases n' with
        | none => cases c.resolve_right (fun h => h rfl); exact .nonnull s
        | some _ => exact .null s
    | _ => cases e
  | @pack _ p _ _ => cases p <;> cases e

theorem storage_elem {rt rt' : RefType} (h : Spec.Reftype_sub C rt rt') : Spec.Storagetype_sub C rt.toStorageType rt'.toStorageType := by
  have e (rt : RefType) : rt.toStorageType = rt.toValType.toStorageType := by obtain ⟨⟩ := rt; rfl
  rw [e, e]; exact .val (.ref h)

theorem elem_matches (s : Stands C cs K) {rt : RefType} {zt : StorageType} (g : GoodHeap C rt.heaptype) (g' : zt.Every (GoodHeap C)) :
    matchesStorage (RefType.REF rt.null? (rt.heaptype.subst (closing cs))).toStorageType (zt.subst (closing cs)) = true ↔ Spec.Storagetype_sub C rt.toStorageType zt := by
  rw [← toStorage_subst]; exact storage_iff s.ready.valid.comparable s.ready.closed (good_storage_ref g).1 (fit_storage g')

theorem plain_array_new_elem (s : Stands C cs K) (x : TypeIdx) (y : ElemIdx) : Plain C cs K (.ARRAY_NEW_ELEM x y) := by
  intro ts' us'
  show (arraytype K x >>= fun ft => match ft with | .mk _ zt => look "element segment" K.elems y >>= fun rt => if matchesStorage rt.toStorageType zt then refTo K x none >>= fun t => pure ([ValType.I32, ValType.I32], [t]) else throw _) = _ ↔ _
  rw [do_ok]
  constructor
  · rintro ⟨_, e, p⟩
    obtain ⟨d, ⟨m, zt⟩, t, ex, g, rfl⟩ := (arraytype_ok s).mp e
    simp only [closeField, FieldType.subst, do_ok] at p
    obtain ⟨_, e', p⟩ := p
    obtain ⟨n, ht, here, g', rfl⟩ := s.elem.mp e'
    split at p
    · rename_i a
      rw [do_ok] at p
      obtain ⟨_, e', p⟩ := p
      obtain ⟨_, rfl⟩ := (refTo_ok s).mp e'
      cases pure_ok.mp p
      obtain ⟨rt', rfl, sub⟩ := elem_storage ((elem_matches s (rt := .REF n ht) g' g.1).mp a)
      exact ⟨_, _, .array_new_elem t ex here sub, good_two trivial trivial, good_one (good_index s.ready t), rfl, rfl⟩
    · rw [throw_ok] at p; cases p
  · rintro ⟨_, _, o, _, _, rfl, rfl⟩
    cases o with
    | @array_new_elem _ _ _ m rt' d rt t e here sub =>
      obtain ⟨n, ht⟩ := rt
      have g := array_of s t e
      have g' := s.goodElems _ (List.mem_of_getElem? here)
      refine ⟨_, (arraytype_ok s).mpr ⟨_, _, t, e, g, rfl⟩, ?_⟩
      simp only [closeField, FieldType.subst, do_ok]
      refine ⟨_, s.elem.mpr ⟨_, _, here, g', rfl⟩, ?_⟩
      rw [ite_eq_left ((elem_matches s (rt := .REF n ht) (zt := rt'.toStorageType) g' g.1).mpr (storage_elem sub)), do_ok]
      exact ⟨_, (refTo_ok s).mpr ⟨⟨_, t⟩, rfl⟩, rfl⟩

theorem numeric_of {zt : StorageType} {nt : NumType} {vt : VecType} (h : Spec.unpack zt = nt.toValType ∨ Spec.unpack zt = vt.toValType) : isNumeric (zt.subst (closing cs)) = true := by
  rw [numeric_close]; exact numeric_iff.mp ⟨nt, vt, h⟩

theorem plain_array_new_data (s : Stands C cs K) (x : TypeIdx) (y : DataIdx) : Plain C cs K (.ARRAY_NEW_DATA x y) := by
  intro ts' us'
  show (arraytype K x >>= fun ft => match ft with | .mk _ zt => data K y >>= fun _ => if isNumeric zt then refTo K x none >>= fun t => pure ([ValType.I32, ValType.I32], [t]) else throw _) = _ ↔ _
  rw [do_ok]
  constructor
  · rintro ⟨_, e, p⟩
    obtain ⟨d, ⟨m, zt⟩, t, ex, g, rfl⟩ := (arraytype_ok s).mp e
    simp only [closeField, FieldType.subst, do_ok] at p
    obtain ⟨_, e', p⟩ := p
    split at p
    · rename_i a
      rw [do_ok] at p
      obtain ⟨_, e'', p⟩ := p
      obtain ⟨_, rfl⟩ := (refTo_ok s).mp e''
      cases pure_ok.mp p
      obtain ⟨nt, vt, h⟩ := numeric_iff.mpr (by rw [← numeric_close (cs := cs)]; exact a)
      exact ⟨_, _, .array_new_data t ex h ((data_unit s).mp e'), good_two trivial trivial, good_one (good_index s.ready t), rfl, rfl⟩
    · rw [throw_ok] at p; cases p
  · rintro ⟨_, _, o, _, _, rfl, rfl⟩
    cases o with
    | array_new_data t e h dat =>
      refine ⟨_, (arraytype_ok s).mpr ⟨_, _, t, e, array_of s t e, rfl⟩, ?_⟩
      simp only [closeField, FieldType.subst, do_ok]
      refine ⟨(), (data_unit s).mpr dat, ?_⟩
      rw [ite_eq_left (numeric_of h), do_ok]
      exact ⟨_, (refTo_ok s).mpr ⟨⟨_, t⟩, rfl⟩, rfl⟩

theorem plain_array_get (s : Stands C cs K) (sx? : Option Sx) (x : TypeIdx) : Plain C cs K (.ARRAY_GET sx? x) := by
  intro ts' us'
  show (arraytype K x >>= fun ft => match ft with | .mk _ zt => refTo K x (some .NULL) >>= fun t => signed sx? zt >>= fun u => pure ([t, .I32], [u])) = _ ↔ _
  rw [do_ok]
  constructor
  · rintro ⟨_, e, p⟩
    obtain ⟨d, ⟨m, zt⟩, t, ex, g, rfl⟩ := (arraytype_ok s).mp e
    simp only [closeField, FieldType.subst, do_ok] at p
    obtain ⟨_, e', _, e'', p⟩ := p
    obtain ⟨_, rfl⟩ := (refTo_ok s).mp e'
    obtain ⟨si, rfl⟩ := signed_ok.mp e''
    cases pure_ok.mp p
    rw [packed_close] at si
    exact ⟨_, _, .array_get t ex si, good_two (good_index s.ready t) trivial, good_one (good_unpack (zt := zt) g.1), rfl, by rw [close_unpack]; rfl⟩
  · rintro ⟨_, _, o, _, _, rfl, rfl⟩
    cases o with
    | array_get t e si =>
      refine ⟨_, (arraytype_ok s).mpr ⟨_, _, t, e, array_of s t e, rfl⟩, ?_⟩
      simp only [closeField, FieldType.subst, do_ok]
      exact ⟨_, (refTo_ok s).mpr ⟨⟨_, t⟩, rfl⟩, _, signed_ok.mpr ⟨by rw [packed_close]; exact si, rfl⟩, by rw [close_unpack]; rfl⟩

theorem plain_array_set (s : Stands C cs K) (x : TypeIdx) : Plain C cs K (.ARRAY_SET x) := by
  intro ts' us'
  show (arraytype K x >>= fun ft => match ft with | .mk (some _) zt => refTo K x (some .NULL) >>= fun t => pure ([t, .I32, Spec.unpack zt], []) | _ => throw _) = _ ↔ _
  rw [do_ok]
  constructor
  · rintro ⟨_, e, p⟩
    obtain ⟨d, ⟨m, zt⟩, t, ex, g, rfl⟩ := (arraytype_ok s).mp e
    cases m with
    | none => simp only [closeField, FieldType.subst, throw_ok] at p
    | some m =>
      simp only [closeField, FieldType.subst, do_ok] at p
      obtain ⟨_, e', p⟩ := p
      obtain ⟨_, rfl⟩ := (refTo_ok s).mp e'
      cases pure_ok.mp p
      exact ⟨_, _, .array_set t ex, good_cons (good_index s.ready t) (good_two trivial (good_unpack (zt := zt) g.1)), good_none, by rw [close_unpack]; rfl, rfl⟩
  · rintro ⟨_, _, o, _, _, rfl, rfl⟩
    cases o with
    | array_set t e =>
      refine ⟨_, (arraytype_ok s).mpr ⟨_, _, t, e, array_of s t e, rfl⟩, ?_⟩
      simp only [closeField, FieldType.subst, do_ok]
      exact ⟨_, (refTo_ok s).mpr ⟨⟨_, t⟩, rfl⟩, by rw [close_unpack]; rfl⟩

theorem plain_array_fill (s : Stands C cs K) (x : TypeIdx) : Plain C cs K (.ARRAY_FILL x) := by
  intro ts' us'
  show (arraytype K x >>= fun ft => match ft with | .mk (some _) zt => refTo K x (some .NULL) >>= fun t => pure ([t, .I32, Spec.unpack zt, .I32], []) | _ => throw _) = _ ↔ _
  rw [do_ok]
  constructor
  · rintro ⟨_, e, p⟩
    obtain ⟨d, ⟨m, zt⟩, t, ex, g, rfl⟩ := (arraytype_ok s).mp e
    cases m with
    | none => simp only [closeField, FieldType.subst, throw_ok] at p
    | some m =>
      simp only [closeField, FieldType.subst, do_ok] at p
      obtain ⟨_, e', p⟩ := p
      obtain ⟨_, rfl⟩ := (refTo_ok s).mp e'
      cases pure_ok.mp p
      exact ⟨_, _, .array_fill t ex, good_cons (good_index s.ready t) (good_cons trivial (good_two (good_unpack (zt := zt) g.1) trivial)), good_none, by rw [close_unpack]; rfl, rfl⟩
  · rintro ⟨_, _, o, _, _, rfl, rfl⟩
    cases o with
    | array_fill t e =>
      refine ⟨_, (arraytype_ok s).mpr ⟨_, _, t, e, array_of s t e, rfl⟩, ?_⟩
      simp only [closeField, FieldType.subst, do_ok]
      exact ⟨_, (refTo_ok s).mpr ⟨⟨_, t⟩, rfl⟩, by rw [close_unpack]; rfl⟩

theorem plain_array_copy (s : Stands C cs K) (x y : TypeIdx) : Plain C cs K (.ARRAY_COPY x y) := by
  intro ts' us'
  show (arraytype K x >>= fun ft => arraytype K y >>= fun ft' => match ft' with | .mk _ zt_2 => match ft with
    | .mk (some _) zt_1 => if matchesStorage zt_2 zt_1 then refTo K x (some .NULL) >>= fun t => refTo K y (some .NULL) >>= fun t' => pure ([t, .I32, t', .I32, .I32], []) else throw _
    | _ => throw _) = _ ↔ _
  simp only [do_ok]
  constructor
  · rintro ⟨_, e, _, e', p⟩
    obtain ⟨d, ⟨m, zt⟩, t, ex, g, rfl⟩ := (arraytype_ok s).mp e
    obtain ⟨d', ⟨m', zt'⟩, t', ex', g', rfl⟩ := (arraytype_ok s).mp e'
    cases m with
    | none => simp only [closeField, FieldType.subst, throw_ok] at p
    | some m =>
      simp only [closeField, FieldType.subst] at p
      split at p
      · rename_i a
        simp only [do_ok] at p
        obtain ⟨_, e', _, e'', p⟩ := p
        obtain ⟨_, rfl⟩ := (refTo_ok s).mp e'
        obtain ⟨_, rfl⟩ := (refTo_ok s).mp e''
        cases pure_ok.mp p
        exact ⟨_, _, .array_copy t ex t' ex' ((storage_iff s.ready.valid.comparable s.ready.closed (fit_storage g'.1) (fit_storage g.1)).mp a),
          good_cons (good_index s.ready t) (good_cons trivial (good_cons (good_index s.ready t') (good_two trivial trivial))), good_none, rfl, rfl⟩
      · rw [throw_ok] at p; cases p
  · rintro ⟨_, _, o, _, _, rfl, rfl⟩
    cases o with
    | array_copy t e t' e' sub =>
      have g := array_of s t e
      have g' := array_of s t' e'
      refine ⟨_, (arraytype_ok s).mpr ⟨_, _, t, e, g, rfl⟩, _, (arraytype_ok s).mpr ⟨_, _, t', e', g', rfl⟩, ?_⟩
      simp only [closeField, FieldType.subst]
      rw [ite_eq_left ((storage_iff s.ready.valid.comparable s.ready.closed (fit_storage g'.1) (fit_storage g.1)).mpr sub)]
      simp only [do_ok]
      exact ⟨_, (refTo_ok s).mpr ⟨⟨_, t⟩, rfl⟩, _, (refTo_ok s).mpr ⟨⟨_, t'⟩, rfl⟩, rfl⟩

theorem plain_array_init_data (s : Stands C cs K) (x : TypeIdx) (y : DataIdx) : Plain C cs K (.ARRAY_INIT_DATA x y) := by
  intro ts' us'
  show (arraytype K x >>= fun ft => data K y >>= fun _ => match ft with
    | .mk (some _) zt => if isNumeric zt then refTo K x (some .NULL) >>= fun t => pure ([t, .I32, .I32, .I32], []) else throw _
    | _ => throw _) = _ ↔ _
  simp only [do_ok]
  constructor
  · rintro ⟨_, e, _, e', p⟩
    obtain ⟨d, ⟨m, zt⟩, t, ex, g, rfl⟩ := (arraytype_ok s).mp e
    cases m with
    | none => simp only [closeField, FieldType.subst, throw_ok] at p
    | some m =>
      simp only [closeField, FieldType.subst] at p
      split at p
      · rename_i a
        simp only [do_ok] at p
        obtain ⟨_, e'', p⟩ := p
        obtain ⟨_, rfl⟩ := (refTo_ok s).mp e''
        cases pure_ok.mp p
        obtain ⟨nt, vt, h⟩ := numeric_iff.mpr (by rw [← numeric_close (cs := cs)]; exact a)
        exact ⟨_, _, .array_init_data t ex h ((data_unit s).mp e'), good_cons (good_index s.ready t) (good_cons trivial (good_two trivial trivial)), good_none, rfl, rfl⟩
      · rw [throw_ok] at p; cases p
  · rintro ⟨_, _, o, _, _, rfl, rfl⟩
    cases o with
    | array_init_data t e h dat =>
      refine ⟨_, (arraytype_ok s).mpr ⟨_, _, t, e, array_of s t e, rfl⟩, (), (data_unit s).mpr dat, ?_⟩
      simp only [closeField, FieldType.subst]
      rw [ite_eq_left (numeric_of h), do_ok]
      exact ⟨_, (refTo_ok s).mpr ⟨⟨_, t⟩, rfl⟩, rfl⟩

theorem plain_array_init_elem (s : Stands C cs K) (x : TypeIdx) (y : ElemIdx) : Plain C cs K (.ARRAY_INIT_ELEM x y) := by
  intro ts' us'
  show (arraytype K x >>= fun ft => look "element segment" K.elems y >>= fun rt => match ft with
    | .mk (some _) zt => if matchesStorage rt.toStorageType zt then refTo K x (some .NULL) >>= fun t => pure ([t, .I32, .I32, .I32], []) else throw _
    | _ => throw _) = _ ↔ _
  simp only [do_ok]
  constructor
  · rintro ⟨_, e, _, e', p⟩
    obtain ⟨d, ⟨m, zt⟩, t, ex, g, rfl⟩ := (arraytype_ok s).mp e
    obtain ⟨n, ht, here, g', rfl⟩ := s.elem.mp e'
    cases m with
    | none => simp only [closeField, FieldType.subst, throw_ok] at p
    | some m =>
      simp only [closeField, FieldType.subst] at p
      split at p
      · rename_i a
        simp only [do_ok] at p
        obtain ⟨_, e'', p⟩ := p
        obtain ⟨_, rfl⟩ := (refTo_ok s).mp e''
        cases pure_ok.mp p
        exact ⟨_, _, .array_init_elem t ex here ((elem_matches s (rt := .REF n ht) g' g.1).mp a), good_cons (good_index s.ready t) (good_cons trivial (good_two trivial trivial)), good_none, rfl, rfl⟩
      · rw [throw_ok] at p; cases p
  · rintro ⟨_, _, o, _, _, rfl, rfl⟩
    cases o with
    | @array_init_elem _ _ _ zt d rt t e here sub =>
      obtain ⟨n, ht⟩ := rt
      have g := array_of s t e
      have g' := s.goodElems _ (List.mem_of_getElem? here)
      refine ⟨_, (arraytype_ok s).mpr ⟨_, _, t, e, g, rfl⟩, _, s.elem.mpr ⟨_, _, here, g', rfl⟩, ?_⟩
      simp only [closeField, FieldType.subst]
      rw [ite_eq_left ((elem_matches s (rt := .REF n ht) g' g.1).mpr sub), do_ok]
      exact ⟨_, (refTo_ok s).mpr ⟨⟨_, t⟩, rfl⟩, rfl⟩

end Wasm.Validation
