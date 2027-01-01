import Wasm.Binary.TypeNames
import Wasm.Validation.Correct

/-!
# A module that is read is as the theorem on validation asks for it

The binary format has abstract types and indices where a heap type stands, and indices where a type use stands. It has no `BOT`, no recursive index and no defined type, and no instruction that only a run has. So
`Validation.validate_iff` is about every module that the binary grammar derives (spec 016 FR16).
-/

namespace Wasm.Validation

open Types Binary

/-! ## Types -/

theorem heaptype_written {bs : List Byte} {ht : HeapType} (h : Spec.Bheaptype bs ht) : WrittenHeap ht := by
  refine ⟨heaptype_syntax h, ?_⟩
  cases h with
  | absheaptype h => cases h <;> nofun
  | IDX => nofun

theorem reftype_written {bs : List Byte} {rt : RefType} (h : Spec.Breftype bs rt) : WrittenHeap rt.heaptype := by
  refine ⟨reftype_syntax h, ?_⟩
  cases h with
  | REF_NULL h | REF h => exact (heaptype_written h).2
  | REF_NULL_2 h => cases h <;> nofun

theorem valtype_written {bs : List Byte} {t : ValType} (h : Spec.Bvaltype bs t) : WrittenVal t := by
  cases h with
  | reftype h => rename_i rt; have := reftype_written h; cases rt; exact ⟨this, nofun⟩
  | numtype => rename_i n _; cases n <;> exact ⟨trivial, nofun⟩
  | vectype => rename_i v _; cases v; exact ⟨trivial, nofun⟩

theorem fieldtype_written {bs : List Byte} {t : FieldType} (h : Spec.Bfieldtype bs t) : t.Every WrittenHeap ∧ t.NoBot := by
  cases h with
  | mk h => cases h with
    | valtype h => rename_i t; obtain ⟨w, n⟩ := valtype_written h; cases t <;> first | exact absurd rfl n | exact ⟨w, fun e => (by cases e)⟩
    | packtype => rename_i p _; cases p <;> exact ⟨trivial, fun e => (by cases e)⟩

theorem values_written {bs : List Byte} {ts : List ValType} (h : Spec.Blist Spec.Bvaltype bs ts) : ∀ t ∈ ts, WrittenVal t := list_each (fun _ _ h => valtype_written h) h

theorem comptype_written {bs : List Byte} {ct : CompType} (h : Spec.Bcomptype bs ct) : ct.Every WrittenHeap ∧ NoBottom ct := by
  cases h with
  | ARRAY h => exact fieldtype_written h
  | STRUCT h => have each := list_each (fun _ _ h => fieldtype_written h) h; exact ⟨fun ft m => (each ft m).1, fun ft m => (each ft m).2⟩
  | FUNC h h' => cases h with | mk h => cases h' with | mk h' => exact ⟨⟨fun t m => (values_written h t m).1, fun t m => (values_written h' t m).1⟩, trivial⟩

theorem subtype_written {bs : List Byte} {st : SubType} (h : Spec.Bsubtype bs st) : SubWritten st := by
  cases h with
  | SUB_FINAL_IDX _ h | SUB_IDX _ h => have := comptype_written h; exact ⟨fun tu m => by obtain ⟨x, _, rfl⟩ := List.mem_map.mp m; exact ⟨x, rfl⟩, this.1, this.2⟩
  | SUB_FINAL h => have := comptype_written h; exact ⟨fun tu m => (by cases m), this.1, this.2⟩

theorem type_written {bs : List Byte} {t : TypeDef} (h : Spec.Btype bs t) : ∀ sts, t = .TYPE (.REC sts) → ∀ st ∈ sts, SubWritten st := by
  intro sts e
  cases h with
  | mk h => cases h with
    | REC h => cases e; exact list_each (fun _ _ h => subtype_written h) h
    | REC_2 h => cases e; intro st m; obtain rfl := List.mem_singleton.mp m; exact subtype_written h

/-- What every element of a section is. -/
theorem section_each {α : Type} {BX : List Byte → α → Prop} {P : α → Prop} (each : ∀ bs x, BX bs x → P x) {N : Nat} {bs : List Byte} {xs : List α} (h : Spec.Bsection_ (Spec.Blist BX) N bs xs) : ∀ x ∈ xs, P x := by
  cases h with
  | mk => intro x m; cases m
  | X _ _ _ h => exact list_each each h

/-! ## Instructions -/

theorem allWritten_of_zip {is : List Instr} {bss : List (List Byte)} (same : is.length = bss.length) (h : ∀ i bs, (i, bs) ∈ List.zip is bss → Written i) : AllWritten is := by
  refine allWritten_iff.mpr fun i m => ?_
  obtain ⟨j, e⟩ := List.getElem?_of_mem m
  have l := (List.getElem?_eq_some_iff.mp e).1
  exact h i bss[j] (List.mem_of_getElem? (i := j) (by rw [List.getElem?_zip_eq_some]; exact ⟨e, List.getElem?_eq_getElem (same ▸ l)⟩))

theorem tagged_written {iss : List (List Instr)} {xs : List TagIdx} {bsss : List (List (List Byte))} {last : List Clause} (same : iss.length = bsss.length) (each : ∀ is bss, (is, bss) ∈ List.zip iss bsss → is.length = bss.length)
    (h : ∀ is bss, (is, bss) ∈ List.zip iss bsss → ∀ i bs, (i, bs) ∈ List.zip is bss → Written i) (behind : ClausesWritten last) : ClausesWritten (((List.zip iss xs).map fun (is, x) => Clause.CATCH x is) ++ last) := by
  induction iss generalizing xs bsss with
  | nil => simpa using behind
  | cons is iss ih => cases xs with
    | nil => simpa using behind
    | cons x xs => cases bsss with
      | nil => cases same
      | cons bss bsss =>
        simp only [List.zip_cons_cons, List.map_cons, List.cons_append]
        exact ⟨allWritten_of_zip (each is bss (by simp)) (h is bss (by simp)), ih (by simpa using same) (fun i b m => each i b (by simp [m])) fun i b m => h i b (by simp [m])⟩

theorem blocktype_written {bs : List Byte} {bt : BlockType} (h : Spec.Bblocktype bs bt) : BlockWritten bt := by
  cases h with
  | RESULT => intro t e; cases e
  | RESULT_2 h => intro t e; cases e; exact (valtype_written h).1
  | IDX => trivial

/-- spec 016 FR16: the instructions of the binary format are what the theorem on validation is about. -/
theorem instr_written {bs : List Byte} {i : Instr} (g : Spec.Binstr bs i) : Written i := by
  induction g with
  | BLOCK b same _ ih | LOOP b same _ ih | TRY_TABLE b _ same _ ih | TRY_DELEGATE b same _ _ ih => exact ⟨blocktype_written b, allWritten_of_zip same ih⟩
  | TRY_CATCH b same _ _ _ s _ e _ ih ih' => exact ⟨blocktype_written b, allWritten_of_zip same ih, by simpa using tagged_written (last := []) s e ih' trivial⟩
  | TRY_CATCH_CATCH_ALL b same _ _ _ s _ e _ s' _ ih ih' ih'' => exact ⟨blocktype_written b, allWritten_of_zip same ih, tagged_written s e ih' ⟨allWritten_of_zip s' ih'', trivial⟩⟩
  | IF_ELSE b same _ ih => exact ⟨blocktype_written b, allWritten_of_zip same ih, trivial⟩
  | IF_ELSE_2 b same _ same' _ ih ih' => exact ⟨blocktype_written b, allWritten_of_zip same ih, allWritten_of_zip same' ih'⟩
  | SELECT_2 h => exact fun t m => (values_written h t m).1
  | CALL_INDIRECT_IDX | RETURN_CALL_INDIRECT_IDX | CALL_REF_IDX | RETURN_CALL_REF_IDX => exact ⟨_, rfl⟩
  | BR_ON_CAST_REF_REF _ _ _ h h' | BR_ON_CAST_FAIL_REF_REF _ _ _ h h' => exact ⟨heaptype_written h, heaptype_written h'⟩
  | REF_NULL h => exact heaptype_written h
  | REF_TEST_REF _ h | REF_TEST_REF_NULL _ h | REF_CAST_REF _ h | REF_CAST_REF_NULL _ h => exact heaptype_written h
  | _ => trivial

theorem expr_written {bs : List Byte} {e : Expr} (g : Spec.Bexpr bs e) : AllWritten e := by
  obtain ⟨same, each⟩ := g
  exact allWritten_of_zip same fun i bs h => instr_written (each i bs h)

/-! ## The parts of a module -/

theorem mem_concat {α : Type} {x : α} : {xss : List (List α)} → x ∈ Spec.concat_ xss → ∃ xs ∈ xss, x ∈ xs
  | [], m => by cases m
  | xs :: xss, m => by
    rcases List.mem_append.mp (show x ∈ xs ++ Spec.concat_ xss from m) with m | m
    · exact ⟨xs, by simp, m⟩
    · obtain ⟨ys, my, m⟩ := mem_concat m; exact ⟨ys, by simp [my], m⟩

theorem globaltype_written {bs : List Byte} {gt : GlobalType} (h : Spec.Bglobaltype bs gt) : gt.valtype.Every WrittenHeap := by cases h with | mk h => exact (valtype_written h).1

theorem tabletype_written {bs : List Byte} {tt : TableType} (h : Spec.Btabletype bs tt) : WrittenHeap tt.reftype.heaptype := by cases h with | mk h => exact reftype_written h

theorem externtype_written {bs : List Byte} {xt : ExternType} (h : Spec.Bexterntype bs xt) : ExternWritten xt := by
  cases h with
  | FUNC_IDX => exact ⟨_, rfl⟩
  | TABLE h => exact tabletype_written h
  | MEM => trivial
  | GLOBAL h => exact globaltype_written h
  | TAG h => cases h; exact ⟨_, rfl⟩

theorem import_written {bs : List Byte} {i : Import} (h : Spec.Bimport bs i) : ExternWritten i.externtype := by cases h with | mk _ _ h => exact externtype_written h

/-- The import section of release 3.0 and that of the proposal of compact imports. -/
theorem imports_written {compact : Bool} {bs : List Byte} {is : List Import} (h : Imports compact bs is) : ∀ i ∈ is, ExternWritten i.externtype := by
  cases compact with
  | false => cases (show Spec.Bimportsec bs is from h) with | mk h => exact section_each (fun _ _ h => import_written h) h
  | true =>
    cases (show Spec.Bcompactimportsec bs is from h) with
    | mk h₁ =>
      have each := section_each (P := fun is => ∀ i ∈ is, ExternWritten (Import.externtype i)) (fun _ is h => by
        cases h with
        | import_ h => intro i m; obtain rfl := List.mem_singleton.mp m; exact import_written h
        | IMPORT _ _ _ h =>
          intro i m
          obtain ⟨⟨n, xt⟩, m', rfl⟩ := List.mem_map.mp m
          have := list_each (P := fun p => ExternWritten p.2) (fun _ _ h => by cases h with | mk _ h => exact externtype_written h) h
          exact this (n, xt) (List.mem_map.mpr ⟨(n, xt), m', rfl⟩)
        | IMPORT_2 _ _ h => intro i m; obtain ⟨n, _, rfl⟩ := List.mem_map.mp m; exact externtype_written h) h₁
      intro i m
      obtain ⟨is, mi, m⟩ := mem_concat m
      exact each is mi i m

theorem table_written {bs : List Byte} {t : Table} (h : Spec.Btable bs t) : (WrittenHeap t.tabletype.reftype.heaptype ∧ AllWritten t.expr) ∧ allAreStatic t.expr = true := by
  cases h with
  | TABLE_REF_NULL h e => subst e; have := tabletype_written h; exact ⟨⟨this, this, trivial⟩, rfl⟩
  | TABLE h h' => exact ⟨⟨tabletype_written h, expr_written h'⟩, expr_is_static h'⟩

theorem funcs_written {es : List Expr} {ys : List FuncIdx} (same : es.length = ys.length) (h : ∀ e y, (e, y) ∈ List.zip es ys → e = [.REF_FUNC y]) : ∀ e ∈ es, AllWritten e ∧ allAreStatic e = true := fun e m => by
  obtain ⟨j, at_⟩ := List.getElem?_of_mem m
  have l := (List.getElem?_eq_some_iff.mp at_).1
  have := h e ys[j] (List.mem_of_getElem? (i := j) (by rw [List.getElem?_zip_eq_some]; exact ⟨at_, List.getElem?_eq_getElem (same ▸ l)⟩))
  subst this
  exact ⟨⟨trivial, trivial⟩, rfl⟩

theorem exprs_written {bs : List Byte} {es : List Expr} (h : Spec.Blist Spec.Bexpr bs es) : ∀ e ∈ es, AllWritten e ∧ allAreStatic e = true := list_each (fun _ _ h => ⟨expr_written h, expr_is_static h⟩) h

/-- What an element segment has. -/
def ElemWritten (e : Elem) : Prop := WrittenHeap e.reftype.heaptype ∧ (∀ ex ∈ e.exprs, AllWritten ex ∧ allAreStatic ex = true) ∧ ∀ x o, e.elemmode = .ACTIVE x o → AllWritten o ∧ allAreStatic o = true

theorem elem_written {bs : List Byte} {e : Elem} (h : Spec.Belem bs e) : ElemWritten e := by
  have func : WrittenHeap .FUNC := ⟨.inl rfl, nofun⟩
  have kind {bs : List Byte} {rt : RefType} (h : Spec.Belemkind bs rt) : WrittenHeap rt.heaptype := by cases h; exact func
  have one {bs : List Byte} {e : Expr} (h : Spec.Bexpr bs e) : AllWritten e ∧ allAreStatic e = true := ⟨expr_written h, expr_is_static h⟩
  cases h with
  | ELEM_REF_FUNC_ACTIVE_0 _ o _ s h => exact ⟨func, funcs_written s h, fun _ _ e => by cases e; exact one o⟩
  | ELEM_PASSIVE _ k _ s h | ELEM_DECLARE _ k _ s h => exact ⟨kind k, funcs_written s h, fun _ _ e => by cases e⟩
  | ELEM_ACTIVE _ _ o k _ s h => exact ⟨kind k, funcs_written s h, fun _ _ e => by cases e; exact one o⟩
  | ELEM_REF_NULL_FUNC_ACTIVE_0 _ o h => exact ⟨func, exprs_written h, fun _ _ e => by cases e; exact one o⟩
  | ELEM_PASSIVE_2 _ k h | ELEM_DECLARE_2 _ k h => exact ⟨reftype_written k, exprs_written h, fun _ _ e => by cases e⟩
  | ELEM_ACTIVE_2 _ _ o k h => exact ⟨reftype_written k, exprs_written h, fun _ _ e => by cases e; exact one o⟩

theorem data_written {bs : List Byte} {d : Data} (h : Spec.Bdata bs d) : ∀ x e, d.datamode = .ACTIVE x e → AllWritten e := by
  cases h with
  | DATA_ACTIVE_0 _ h | DATA_ACTIVE _ _ h => intro _ _ e; cases e; exact expr_written h
  | DATA_PASSIVE => intro _ _ e; cases e

theorem code_written {bs : List Byte} {c : Code} (h : Spec.Bcode bs c) : (∀ l ∈ c.1, WrittenVal l.valtype) ∧ AllWritten c.2 := by
  cases h with
  | mk _ h => cases h with
    | mk ls e =>
      refine ⟨fun l m => ?_, expr_written e⟩
      obtain ⟨g, mg, m⟩ := mem_concat m
      have := list_each (P := fun g => ∀ l ∈ g, WrittenVal (Local.valtype l)) (fun _ _ h => by cases h with | mk _ h => intro l m; rw [(List.mem_replicate.mp m).2]; exact valtype_written h) ls
      exact this g mg l m

/-- The entry of a function in the code section. -/
theorem func_entry {es : List Expr} {fs : List Func} {lss : List (List Local)} {xs : List TypeIdx} (lf : es.length = fs.length) (same : es.length = lss.length) (lx : es.length = xs.length)
    (each : ∀ e f ls x, (e, f, ls, x) ∈ List.zip es (List.zip fs (List.zip lss xs)) → f = .FUNC x ls e) {f : Func} (m : f ∈ fs) : (f.locals, f.expr) ∈ (List.zip es lss).map fun (e, ls) => (ls, e) := by
  obtain ⟨j, at_⟩ := List.getElem?_of_mem m
  have l := (List.getElem?_eq_some_iff.mp at_).1
  have e₁ : es[j]? = some es[j] := List.getElem?_eq_getElem (by omega)
  have e₂ : lss[j]? = some lss[j] := List.getElem?_eq_getElem (by omega)
  have e₃ : xs[j]? = some xs[j] := List.getElem?_eq_getElem (by omega)
  have h := each es[j] f lss[j] xs[j] (List.mem_of_getElem? (i := j) (by rw [List.getElem?_zip_eq_some, List.getElem?_zip_eq_some, List.getElem?_zip_eq_some]; exact ⟨e₁, at_, e₂, e₃⟩))
  refine List.mem_map.mpr ⟨(es[j], lss[j]), List.mem_of_getElem? (i := j) (by rw [List.getElem?_zip_eq_some]; exact ⟨e₁, e₂⟩), ?_⟩
  rw [h]

/-- spec 016 FR16: every module that the binary grammar derives is as the theorem on validation asks for it, with both import sections. -/
theorem module_read {compact : Bool} {bs : List Byte} {m : Module} (h : Spec.Bmodule_ (Imports compact) bs m) : AsRead m := by
  cases h with
  | mk _ _ _ types_ _ imports_ _ _ _ tables_ _ _ _ tags_ _ globals_ _ _ _ _ _ elems_ _ _ _ _ same codes _ datas_ _ _ _ _ lf lx each =>
    cases types_ with | mk types_ => cases tables_ with | mk tables_ => cases tags_ with | mk tags_ => cases globals_ with | mk globals_ => cases elems_ with | mk elems_ => cases codes with | mk codes => cases datas_ with | mk datas_ =>
    have tb := section_each (fun _ _ h => table_written h) tables_
    have gl := section_each (P := fun g => (g.globaltype.valtype.Every WrittenHeap ∧ AllWritten g.expr) ∧ allAreStatic g.expr = true) (fun _ _ h => by cases h with | mk h h' => exact ⟨⟨globaltype_written h, expr_written h'⟩, expr_is_static h'⟩) globals_
    have el := section_each (fun _ _ h => elem_written h) elems_
    have cd := section_each (fun _ _ h => code_written h) codes
    refine ⟨fun sts m => section_each (fun _ _ h => type_written h) types_ _ m sts rfl, imports_written imports_, section_each (fun _ _ h => by cases h with | mk h => cases h; exact ⟨_, rfl⟩) tags_, fun g m => (gl g m).1, fun t m => (tb t m).1, fun f m => ?_,
      section_each (fun _ _ h => data_written h) datas_, fun e m => ?_, fun g m => (gl g m).2, fun t m => (tb t m).2, fun e m => ?_⟩
    · -- a function has the locals and the body of its entry in the code section
      exact cd _ (func_entry lf same lx each m)
    · obtain ⟨a, b, c⟩ := el e m; exact ⟨a, fun ex m => (b ex m).1, fun x o h => (c x o h).1⟩
    · obtain ⟨_, b, c⟩ := el e m; exact ⟨fun ex m => (b ex m).2, fun x o h => (c x o h).2⟩

end Wasm.Validation

namespace Wasm

/-- spec 016 FR16: **the validator accepts exactly the valid modules, with their types.** A module that the decoder gives has, where the proposals that it uses are on and it mixes no legacy instruction for exceptions with what
came after release 3.0, the type that `validate` answers if and only if the rules derive this type for it. -/
theorem validate_spec {a : ByteArray} {limits : Binary.Limits} {f g : Features} {m : Module} {mt : ModuleType} (read : Binary.decode a limits f = .ok m) : validate m g = .ok mt ↔ Spec.Module_ok m mt ∧ g.Allow m ∧ m.legacyBeside = none := by
  have w := Validation.module_read (Binary.decode_within.mp read).1.1
  rw [← Validation.validate_iff w, ← Features.missing_iff]
  unfold validate
  cases g.missing m with
  | some p => exact ⟨fun h => (by cases h), fun h => (by cases h.2.1)⟩
  | none => cases m.legacyBeside with
    | some what => exact ⟨fun h => (by cases h), fun h => (by cases h.2.2)⟩
    | none => exact ⟨fun h => ⟨h, rfl, rfl⟩, fun h => h.1⟩

end Wasm
