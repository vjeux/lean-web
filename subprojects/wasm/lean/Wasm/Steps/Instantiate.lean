import Wasm.Steps.Allocate

/-!
# Instances

`$instantiate` has one rule, with every list of the module in it. The machine goes through them in their order. Both give the same configuration, for the same modules and imports (spec 016 FR16).
-/

namespace Wasm.Machine

open Steps Types Validation

variable {H : Host} {P : Profile}

/-! ## Segments and the start function -/

/-- The source counts the segments, and the machine has a number beside each. -/
theorem by_number {α β : Type} (f : uN 32 → α → Option β) (xs : List α) :
    ((List.range xs.length).mapM fun i => (uN.mk? 32 i).bind fun c => (xs[i]?).bind fun x => f c x) = xs.zipIdx.mapM fun p => (uN.mk? 32 p.2).bind fun c => f c p.1 := by
  suffices ∀ (ys : List α) (k : Nat), ys = xs.drop k → (List.range' k ys.length).mapM (fun i => (uN.mk? 32 i).bind fun c => (xs[i]?).bind fun x => f c x) = (ys.zipIdx k).mapM fun p => (uN.mk? 32 p.2).bind fun c => f c p.1 by
    have := this xs 0 (by simp)
    rwa [← List.range_eq_range'] at this
  intro ys
  induction ys with
  | nil => intro k _; rfl
  | cons y ys ih =>
    intro k e
    have at_ : xs[k]? = some y := by
      have := congrArg (·[0]?) e
      simp at this; exact this.symm
    have rest : ys = xs.drop (k + 1) := by
      have := congrArg List.tail e
      simpa using this
    rw [List.length_cons, List.range'_succ, List.mapM_cons, List.zipIdx_cons, List.mapM_cons, ih (k + 1) rest]
    simp only [at_, Option.bind_some]

theorem startCode_eq (m : Module) : startCode m =
    ((List.range m.elems.length).mapM fun i => (uN.mk? 32 i).bind fun c => (m.elems[i]?).bind fun e => Spec.runelem_ c e).bind fun es =>
      ((List.range m.datas.length).mapM fun i => (uN.mk? 32 i).bind fun c => (m.datas[i]?).bind fun d => Spec.rundata_ c d).bind fun ds =>
        some (Spec.concat_ es ++ (Spec.concat_ ds ++ ((m.start?.map fun s => s.funcidx).map Instr.CALL).toList)) := by
  rw [by_number, by_number]
  unfold startCode
  simp only [Option.bind_eq_bind, concat_eq]
  cases m.start? <;> simp [List.append_assoc]

/-! ## The lists of a module, apart -/

theorem parts_left {α β γ : Type} {f : α → β → γ} {g : γ → α} (h : ∀ a b, g (f a b) = a) : ∀ {as : List α} {bs : List β}, as.length = bs.length → as = ((as.zip bs).map fun (a, b) => f a b).map g
  | [], [], _ => rfl
  | [], _ :: _, e => by cases e
  | _ :: _, [], e => by cases e
  | a :: as, b :: bs, e => by
    have := parts_left h (as := as) (bs := bs) (by simpa using e)
    simp only [List.zip_cons_cons, List.map_cons, h, ← this]

theorem parts_right {α β γ : Type} {f : α → β → γ} {g : γ → β} (h : ∀ a b, g (f a b) = b) : ∀ {as : List α} {bs : List β}, as.length = bs.length → bs = ((as.zip bs).map fun (a, b) => f a b).map g
  | [], [], _ => rfl
  | [], _ :: _, e => by cases e
  | _ :: _, [], e => by cases e
  | a :: as, b :: bs, e => by
    have := parts_right h (as := as) (bs := bs) (by simpa using e)
    simp only [List.zip_cons_cons, List.map_cons, h, ← this]

theorem parts_back {α β γ : Type} {f : α → β → γ} {g : γ → α} {h : γ → β} (e : ∀ x, f (g x) (h x) = x) (xs : List γ) : (((xs.map g).zip (xs.map h)).map fun (a, b) => f a b) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.zip_cons_cons, e, ih]

/-! ## Imports -/

theorem each_ok {α : Type} {f : α → Except LinkError Unit} : ∀ {xs : List α}, xs.forM f = .ok () ↔ ∀ x ∈ xs, f x = .ok ()
  | [] => by simp [pure, Except.pure]
  | x :: xs => by
    rw [show (x :: xs).forM f = (f x >>= fun _ => xs.forM f) from rfl, Machine.bind_ok, List.forall_mem_cons]
    exact ⟨fun ⟨_, h, k⟩ => ⟨h, each_ok.mp k⟩, fun ⟨h, k⟩ => ⟨_, h, each_ok.mpr k⟩⟩

variable {C : Wasm.Context} {cs : List DefType}

/-- The type of an import, closed, is valid on its own, and it is what the machine has. -/
theorem extern_alone (r : Ready C cs) {xt : ExternType} (w : ExternWritten xt) (ok : Spec.Externtype_ok C xt) :
    ClosedExtern (closeExtern cs xt) ∧ Spec.Externtype_ok Embed.empty (closeExtern cs xt) ∧ Types.closeExtern cs.toArray xt = some (closeExtern cs xt) := by
  have k := r.closed
  have ce := closes_empty r.valid k r.alone
  have heaps {a : HeapType} (w : WrittenHeap a) (ok : Spec.Heaptype_ok C a) : closeHeap cs.toArray a = some (a.subst (closing cs)) ∧ ClosedHeap (a.subst (closing cs)) :=
    have f := fit_written r.fit w.1 ok
    ⟨closeHeap_eq k.small f.known k, closed_alone r ok f⟩
  have defs {x : TypeIdx} {ct : CompType} (h : Spec.Typeuse_ok C (.IDX x) ∧ Spec.Expand_use (.IDX x) C ct) : ∃ d : DefType, closing cs (.IDX x) = d.toTypeUse ∧ ClosedHeap d.toHeapType ∧ Spec.Typeuse_ok Embed.empty d.toTypeUse ∧
      Spec.Expand_use d.toTypeUse Embed.empty (ct.subst (closing cs)) ∧ closeUse cs.toArray (.IDX x) = some d := by
    obtain ⟨d, t, ex⟩ := index_expands.mp h
    have g := good_def r (x := x.toNat) t
    exact ⟨d.subst (closing cs), closing_index k t, def_subst d (closing cs) ▸ closed_alone r g.1 g.2, .deftype (ce.types x d t).2, .deftype (expand_subst ce ex), by simp only [closeUse, List.getElem?_toArray, k.index t]⟩
  cases xt with
  | TAG tu =>
    obtain ⟨x, rfl⟩ := w
    cases ok with
    | tag ok => cases ok with
      | mk a b =>
        obtain ⟨d, e, c, o, ex, u⟩ := defs ⟨a, b⟩
        have e' : closeExtern cs (.TAG (.IDX x)) = .TAG d.toTypeUse := congrArg ExternType.TAG e
        rw [e']
        exact ⟨⟨d, rfl, c⟩, .tag (.mk o (by simpa only [CompType.subst, valuesSubst] using ex)), by simp only [Types.closeExtern, u, Option.map_some]⟩
  | FUNC tu =>
    obtain ⟨x, rfl⟩ := w
    cases ok with
    | func a b =>
      obtain ⟨d, e, c, o, ex, u⟩ := defs ⟨a, b⟩
      have e' : closeExtern cs (.FUNC (.IDX x)) = .FUNC d.toTypeUse := congrArg ExternType.FUNC e
      rw [e']
      exact ⟨⟨d, rfl, c⟩, .func o (by simpa only [CompType.subst] using ex), by simp only [Types.closeExtern, u, Option.map_some]⟩
  | GLOBAL gt =>
    obtain ⟨m, t⟩ := gt
    have ok : Spec.Valtype_ok C t := by cases ok with | global_ ok => cases ok with | mk ok => exact ok
    have all : closeVal cs.toArray t = some (t.subst (closing cs)) ∧ (t.subst (closing cs)).Every ClosedHeap := by
      cases t with
      | REF n a => obtain ⟨e, c⟩ := heaps w (valtype_every (t := .REF n a) ok); exact ⟨by simp only [closeVal, e, Option.map_some, ValType.subst], c⟩
      | _ => exact ⟨rfl, trivial⟩
    exact ⟨all.2, .global_ (.mk (ClosedVal.ok (C := Embed.empty) (cs := []) all.2)), by simp only [Types.closeExtern, closeGlobal, all.1, Option.map_some]; rfl⟩
  | MEM mt =>
    refine ⟨trivial, .mem ?_, rfl⟩
    cases ok with | mem ok => cases ok with | mk a b c => exact .mk a (by cases b with | mk x y z => exact .mk x y z) c
  | TABLE tt =>
    obtain ⟨a, l, ⟨n, ht⟩⟩ := tt
    cases ok with
    | table ok => cases ok with
      | mk h lim ok => cases ok with
        | mk ok =>
          obtain ⟨e, c⟩ := heaps w ok
          exact ⟨c, .table (.mk h (by cases lim with | mk x y z => exact .mk x y z) (.mk c.ok)), by simp only [Types.closeExtern, Types.closeTable, closeRef, e, Option.map_some]; rfl⟩

/-- spec 016 FR16: **whether the imports of a module are given** is decided as the rules say: one external address for each, of its type. -/
theorem linked_spec {s : Store} (k : StoreKept s) {m : Module} {dts cs : List DefType} (w : AsRead m) (r : Ready (withTypes dts) cs) (ok : ∀ i ∈ m.imports, Spec.Externtype_ok (withTypes dts) i.externtype) (imports : List ExternAddr) :
    linked s cs.toArray m imports = .ok () ↔ imports.length = m.imports.length ∧ ∀ x xt, (x, xt) ∈ imports.zip (importsOf cs m) → Spec.Externaddr_ok s.spec x xt := by
  have one (i : Import) (mem : i ∈ m.imports) (x : ExternAddr) (n : Nat) : (match typeOfExtern s x, Types.closeExtern cs.toArray i.externtype with
      | some a, some b => if matchesExtern a b then pure () else throw (.incompatible n)
      | _, _ => throw (.incompatible n) : Except LinkError Unit) = .ok () ↔ Spec.Externaddr_ok s.spec x (closeExtern cs i.externtype) := by
    obtain ⟨c, o, e⟩ := extern_alone r (w.imports i mem) (ok i mem)
    rw [linked_iff k.types k.externs k.alone c o, e]
    cases typeOfExtern s x with
    | none => exact ⟨fun h => (by cases h), fun ⟨_, h, _⟩ => (by cases h)⟩
    | some a =>
      simp only [Option.some.injEq, exists_eq_left']
      by_cases h : matchesExtern a (closeExtern cs i.externtype) = true
      · simp [h, pure, Except.pure]
      · simp [h, throw, throwThe, MonadExceptOf.throw]
  have run : linked s cs.toArray m imports = (if imports.length ≠ m.imports.length then throw .missing else pure () : Except LinkError Unit) >>= fun _ => (m.imports.zip imports).zipIdx.forM fun p =>
      match typeOfExtern s p.1.2, Types.closeExtern cs.toArray p.1.1.externtype with
      | some a, some b => if matchesExtern a b then pure () else throw (.incompatible p.2)
      | _, _ => throw (.incompatible p.2) := by
    unfold linked
    by_cases l : imports.length = m.imports.length <;> simp only [l, ne_eq, not_true_eq_false, not_false_eq_true, ite_true, ite_false] <;> rfl
  rw [run, Machine.bind_ok]
  constructor
  · rintro ⟨_, h, all⟩
    have len : imports.length = m.imports.length := by
      by_cases l : imports.length = m.imports.length
      · exact l
      · rw [ite_eq_left l] at h; cases h
    refine ⟨len, fun x xt mem => ?_⟩
    obtain ⟨n, e⟩ := List.getElem?_of_mem mem
    obtain ⟨e₁, e₂⟩ := List.getElem?_zip_eq_some.mp e
    simp only [importsOf, List.getElem?_map, Option.map_eq_some_iff] at e₂
    obtain ⟨i, e₂, rfl⟩ := e₂
    exact (one i (List.mem_of_getElem? e₂) x n).mp (each_ok.mp all ((i, x), n) (List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_zip_eq_some.mpr ⟨e₂, e₁⟩)))
  · rintro ⟨len, all⟩
    refine ⟨(), by rw [ite_eq_right (by simpa using len)]; rfl, each_ok.mpr ?_⟩
    rintro ⟨⟨i, x⟩, n⟩ mem
    have e := List.mem_zipIdx_iff_getElem?.mp mem
    obtain ⟨e₁, e₂⟩ := List.getElem?_zip_eq_some.mp e
    exact (one i (List.mem_of_getElem? e₁) x n).mpr (all x _ (List.mem_of_getElem? (i := n) (List.getElem?_zip_eq_some.mpr ⟨e₂, by simp only [importsOf, List.getElem?_map]; rw [show m.imports[n]? = some i from e₁]; rfl⟩)))

/-! ## Instances -/

/-- What constant expressions see: the source has the same of the instance that is made. -/
theorem early_spec (s : Store) (m : Module) (cs : List DefType) (shapes : Array CompType) (imports : List ExternAddr) : stateOf s (early s m cs.toArray shapes imports) =
    ⟨s.spec, { LOCALS := [], MODULE := { TYPES := cs, TAGS := [], GLOBALS := Spec.globalsxa imports, MEMS := [], TABLES := [], FUNCS := List.append (Spec.funcsxa imports) ((List.range m.funcs.length).map fun i => s.spec.FUNCS.length + i), DATAS := [], ELEMS := [], EXPORTS := [] } }⟩ := by
  have l : s.spec.FUNCS.length = s.funcs.size := by simp [Store.spec]
  simp [stateOf, early, importing_eq, Instance.spec, from_, l, length_range]

/-! ## The source's rule, without what it leaves to the module -/

theorem nothing_done : ∀ {actss : List (List Act)}, (∀ acts ∈ actss, acts = []) → Spec.concat_ (actss.map Spec.perform) = []
  | [], _ => rfl
  | a :: as, h => by
    obtain rfl := h a (.head _)
    simp only [List.map_cons, Spec.perform, Spec.concat_, List.nil_append]
    exact nothing_done fun x m => h x (.tail _ m)

/-- No memory of its own asks for more than its place. -/
theorem no_acts {mts : List MemType} (h : ∀ mt ∈ mts, mt.share? = none) (k n : Nat) (l : n = mts.length) : ((List.range n).mapM fun i => (mts[i]?).bind fun mt => some (Spec.memacts (k + i) mt)) = some ((List.range n).map fun _ => []) := by
  refine mapM_some _ _ _ fun i mem => ?_
  have less : i < mts.length := by rw [← l]; exact List.mem_range.mp mem
  rw [List.getElem?_eq_getElem less, Option.bind_some]
  have no := h _ (List.getElem_mem less)
  revert no
  generalize mts[i] = mt
  obtain ⟨a, ⟨n, j⟩, sh⟩ := mt
  rintro rfl; rfl

theorem empty_acts (n : Nat) : Spec.perform (Spec.concat_ ((List.range n).map fun _ => ([] : List Act))) = [] := by
  have : ∀ xs : List Nat, Spec.concat_ (xs.map fun _ => ([] : List Act)) = [] := fun xs => by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, Spec.concat_, ih, List.append_nil]
  rw [this]; rfl

/-- What the source's constant expressions see. -/
def earlyInst (S : Wasm.Store) (m : Module) (cs : List DefType) (imports : List ExternAddr) : ModuleInst :=
  { TYPES := cs, TAGS := [], GLOBALS := Spec.globalsxa imports, MEMS := [], TABLES := [], FUNCS := List.append (Spec.funcsxa imports) ((List.range m.funcs.length).map fun i => S.FUNCS.length + i), DATAS := [], ELEMS := [], EXPORTS := [] }

/-- `$instantiate` of a module without threads, each list given by the module. -/
theorem instantiate_iff {s : Store} (alone : Alone s) {m : Module} (mems : ∀ mem ∈ m.mems, mem.memtype.share? = none) (imports : List ExternAddr) (D : Wasm.Config) {P : Choices} : Spec.instantiate H P s.spec m imports D ↔
    ∃ is es cs, Spec.Module_ok m (.mk is es) ∧ (imports.length = is.length ∧ ∀ x xt, (x, xt) ∈ imports.zip is → Spec.Externaddr_ok s.spec x xt) ∧ Spec.alloctypes m.types = some cs ∧
      ∃ v v₁ v₂ out ec dc, Spec.evalglobals H P ⟨s.spec, ⟨[], earlyInst s.spec m cs imports⟩⟩ (m.globals.map (·.globaltype)) (m.globals.map (·.expr)) v ∧ Spec.evalexprs H P v.1 (m.tables.map (·.expr)) v₁ ∧
        Spec.evalexprss H P v₁.1 (m.elems.map (·.exprs)) v₂ ∧ Spec.allocmodule v₂.1.store m imports v.2 v₁.2 v₂.2 = some out ∧
        ((List.range m.elems.length).mapM fun i => (uN.mk? 32 i).bind fun c => (m.elems[i]?).bind fun e => Spec.runelem_ c e) = some ec ∧
        ((List.range m.datas.length).mapM fun i => (uN.mk? 32 i).bind fun c => (m.datas[i]?).bind fun d => Spec.rundata_ c d) = some dc ∧
        D = ⟨⟨out.1, ⟨[], out.2⟩⟩, Spec.concat_ ec ++ (Spec.concat_ dc ++ ((m.start?.map fun s => s.funcidx).map Instr.CALL).toList)⟩ := by
  obtain ⟨types, is, tags, globals, ms, tables, funcs, datas, elems, start?, exports⟩ := m
  constructor
  · intro h
    cases h with
    | @clause_1 S' mi isI isM isE isD isS xI xE actss types' imports' tags' globals' mems' tables' funcs' datas' elems' start' exports' exG gts exT tts bss dms ems exE rts x? mi₀ z z' valG z'' refT z''' refE S₃ f iD iE mts iM cs v v₁ v₂ dsI esI msI ok la lx
        acts em lg eg lt et ld ed le₁ le₂ ee est ty mi' zE ev e₁ evt e₂ eve e₃ z₃ al hd dsE he esE sE memsE isE' hm msE =>
      cases em
      have g₁ : globals.map Global.expr = exG := by rw [eg]; exact (parts_left (f := fun (e : Expr) (gt : GlobalType) => Global.GLOBAL gt e) (fun _ _ => rfl) lg).symm
      have g₂ : globals.map Global.globaltype = gts := by rw [eg]; exact (parts_right (f := fun (e : Expr) (gt : GlobalType) => Global.GLOBAL gt e) (fun _ _ => rfl) lg).symm
      have t₁ : tables.map Table.expr = exT := by rw [et]; exact (parts_left (f := fun (e : Expr) (tt : TableType) => Table.TABLE tt e) (fun _ _ => rfl) lt).symm
      have e₀ : elems.map Elem.exprs = exE := by
        have both := (parts_right (f := fun (a : ElemMode) (b : List Expr × RefType) => Elem.ELEM b.2 b.1 a) (g := fun e => (e.exprs, e.reftype)) (fun _ _ => rfl) (as := ems) (bs := exE.zip rts) (by rw [List.length_zip]; omega)).symm
        have both : elems.map (fun e => (e.exprs, e.reftype)) = exE.zip rts := by rw [ee]; exact both
        have := congrArg (List.map Prod.fst) both
        rw [List.map_map, List.map_fst_zip (by omega)] at this
        exact this
      subst g₁; subst g₂; subst t₁; subst e₀
      have quiet : ∀ a ∈ actss, a = [] := fun a mem => by
        obtain ⟨n, e⟩ := List.getElem?_of_mem mem
        have n₁ : n < imports.length := by rw [← la]; exact (List.getElem?_eq_some_iff.mp e).1
        have n₂ : n < xI.length := by rw [← lx]; exact (List.getElem?_eq_some_iff.mp e).1
        exact ((act_iff alone).mp (acts a imports[n] xI[n] (List.mem_of_getElem? (i := n) (List.getElem?_zip_eq_some.mpr ⟨e, List.getElem?_zip_eq_some.mpr ⟨List.getElem?_eq_getElem n₁, List.getElem?_eq_getElem n₂⟩⟩)))).1
      refine ⟨xI, xE, cs, ok, ⟨la.symm.trans lx, fun x xt mem => ?_⟩, ty, v, v₁, v₂, (S', mi), esI, dsI, ?_, ?_, ?_, ?_, he, hd, ?_⟩
      · obtain ⟨n, e⟩ := List.getElem?_of_mem mem
        have n₁ : n < actss.length := by rw [la]; exact (List.getElem?_eq_some_iff.mp (List.getElem?_zip_eq_some.mp e).1).1
        exact ((act_iff alone).mp (acts actss[n] x xt (List.mem_of_getElem? (i := n) (List.getElem?_zip_eq_some.mpr ⟨List.getElem?_eq_getElem n₁, e⟩)))).2
      · rw [zE, mi'] at ev; exact ev
      · rw [← e₁]; exact evt
      · rw [← e₂]; exact eve
      · rw [← e₁, ← e₂, ← e₃, z₃]; exact al
      · have hm' : mts = ms.map Mem.memtype := by rw [memsE, List.map_map]; exact (List.map_id' mts).symm
        have shared : ∀ mt ∈ mts, mt.share? = none := fun mt mem => by
          rw [hm'] at mem; obtain ⟨x, mem', rfl⟩ := List.mem_map.mp mem; exact mems x mem'
        have hm := hm.symm.trans (no_acts shared _ _ (by rw [hm', List.length_map]))
        have starts : start?.map (fun s => s.funcidx) = x? := by rw [est]; cases x? <;> rfl
        rw [isE', nothing_done quiet, msE, Option.some.inj hm, empty_acts, esE, dsE, sE, List.nil_append, List.nil_append, ← starts]
  · rintro ⟨xI, xE, cs, ok, ⟨len, acts⟩, ty, v, v₁, v₂, out, ec, dc, ev, evt, eve, al, he, hd, rfl⟩
    have mt : ∀ mt ∈ ms.map Mem.memtype, mt.share? = none := fun mt mem => by obtain ⟨x, mem', rfl⟩ := List.mem_map.mp mem; exact mems x mem'
    refine cast ?_ (Spec.instantiate.clause_1 (H := H) (P := P) (actss := List.replicate imports.length []) (i_D := 0) (i_E := 0) (i_M := 0) (memtypes := ms.map Mem.memtype) (expr_Gs := globals.map Global.expr) (globaltypes := globals.map Global.globaltype)
      (expr_Ts := tables.map Table.expr) (tabletypes := tables.map Table.tabletype) (bytess := datas.map Data.bytes) (datamodes := datas.map Data.datamode) (elemmodes := elems.map Elem.elemmode) (expr_Ess := elems.map Elem.exprs) (reftypes := elems.map Elem.reftype)
      (x? := start?.map fun s => s.funcidx) ok (by simp) (by simp [len]) ?_ rfl (by simp) (parts_back (f := fun (e : Expr) (gt : GlobalType) => Global.GLOBAL gt e) (g := Global.expr) (h := Global.globaltype) (fun _ => rfl) globals).symm (by simp)
      (parts_back (f := fun (e : Expr) (tt : TableType) => Table.TABLE tt e) (g := Table.expr) (h := Table.tabletype) (fun _ => rfl) tables).symm (by simp) (parts_back (f := fun (b : List Byte) (d : DataMode) => Data.DATA b d) (g := Data.bytes) (h := Data.datamode) (fun _ => rfl) datas).symm (by simp) (by simp) ?_ ?_ ty rfl rfl ev rfl evt rfl
      eve rfl rfl al hd rfl he rfl rfl ?_ rfl (no_acts mt _ _ (by simp)) rfl)
    · rw [nothing_done (fun a mem => List.eq_of_mem_replicate mem), empty_acts]; rfl
    · intro a x xt mem
      obtain ⟨n, e⟩ := List.getElem?_of_mem mem
      obtain ⟨e₁, e₂⟩ := List.getElem?_zip_eq_some.mp e
      obtain rfl := List.eq_of_mem_replicate (List.mem_of_getElem? e₁)
      exact .unshared (acts x xt (List.mem_of_getElem? e₂))
    · rw [List.zip_map']
      have := parts_back (f := fun (a : ElemMode) (b : List Expr × RefType) => Elem.ELEM b.2 b.1 a) (g := Elem.elemmode) (h := fun e => (e.exprs, e.reftype)) (fun _ => rfl) elems
      exact this.symm
    · cases start? <;> rfl
    · rw [List.map_map]; exact (List.map_id' ms).symm

/-! ## Both -/

/-- Without limits there is room for every memory and table. -/
theorem room (u : Unlimited P) (m : Module) : roomFor P m = .ok () := by
  have a : (m.mems.any fun mem => exceeds mem.memtype.limits.u64.toNat P.pages) = false := by rw [List.any_eq_false]; intro x _; simp [exceeds, u.pages]
  have b : (m.tables.any fun t => exceeds t.tabletype.limits.u64.toNat P.entries) = false := by rw [List.any_eq_false]; intro x _; simp [exceeds, u.entries]
  unfold roomFor
  simp only [a, b, Bool.false_eq_true, ite_false]; rfl

/-- A module without threads: no memory of its own is shared, and no function has a fence. What belongs to several threads is another theorem (FR7). -/
structure OneThread (m : Module) : Prop where
  mems : ∀ mem ∈ m.mems, mem.memtype.share? = none
  funcs : ∀ f ∈ m.funcs, NoFences f.expr

/-- The machine's way, part by part. -/
theorem instantiate_run (u : Unlimited P) {s : Store} {m : Module} {imports : List ExternAddr} {types : Array DefType} {shapes : Array CompType} (made : typesOf m = some (types, shapes)) {i : Nat} {c : Config} : instantiate P s m imports = .ok (i, c) ↔
    linked s types m imports = .ok () ∧ ∃ s₁ home vals, globalValues P s (early s m types shapes imports) m.globals = .ok (s₁, home, vals) ∧ ∃ s₂ refs, refValues P s₁ home (m.tables.map (·.expr)) = .ok (s₂, refs) ∧
      ∃ s₃ segments, segmentValues P s₂ home (m.elems.map (·.exprs)) = .ok (s₃, segments) ∧ ∃ s₄ own, allocate s₃ m types shapes imports vals refs segments = some (s₄, own) ∧
        ∃ code, startCode m = some code ∧ i = s₃.instances.size ∧ c = { store := s₄, frame := { arity := 0, home := own, code := code } } := by
  unfold instantiate
  simp only [Machine.bind_ok, given_ok, made, room u]
  constructor
  · rintro ⟨_, e, _, l, _, _, ⟨s₁, home, vals⟩, g, ⟨s₂, refs⟩, r, ⟨s₃, segments⟩, sg, ⟨s₄, own⟩, al, code, st, e'⟩
    cases e; cases e'
    exact ⟨l, s₁, home, vals, g, s₂, refs, r, s₃, segments, sg, s₄, own, al, code, st, rfl, rfl⟩
  · rintro ⟨l, s₁, home, vals, g, s₂, refs, r, s₃, segments, sg, s₄, own, al, code, st, rfl, rfl⟩
    exact ⟨(types, shapes), rfl, (), l, (), trivial, _, g, _, r, _, sg, _, al, code, st, rfl⟩

/-- spec 016 FR16: **instances.** The machine makes an instance of a valid module with these external addresses exactly where `$instantiate` does, and both go on with the same configuration: the same store, the same instance, and the same instructions for
the segments and the start function. -/
theorem instantiate_spec (u : Unlimited P) {s : Store} (k : StoreKept s) {m : Module} (w : AsRead m) (a : OneThread m) (ok : ∃ mt, Spec.Module_ok m mt) (imports : List ExternAddr) (D : Wasm.Config) :
    Spec.instantiate H P.choices s.spec m imports D ↔ ∃ i c, instantiate P s m imports = .ok (i, c) ∧ D = c.spec := by
  obtain ⟨mt, ok⟩ := ok
  obtain ⟨dts, cs, c⟩ := (module_ok_iff w).mp ok
  obtain ⟨cs', shapes, types, made, r, own⟩ := types_of w.types c.types
  cases Option.some.inj (r.closed.clos.symm.trans c.closures)
  have sane := sane_of w c r own a.mems a.funcs
  have room₂ : P.pages = none ∧ P.entries = none := ⟨u.pages, u.entries⟩
  let home := early s m cs.toArray shapes imports
  have th : TypesOf home := ⟨own.small, own.closed, own.shapes⟩
  have links := linked_spec k w r c.imports imports
  have begins : stateOf s home = ⟨s.spec, ⟨[], earlyInst s.spec m cs imports⟩⟩ := early_spec s m cs shapes imports
  have tables : ∀ e ∈ m.tables.map (·.expr), ConstantCode e := fun e mem => by obtain ⟨t, mem', rfl⟩ := List.mem_map.mp mem; exact sane.tableCode t mem'
  have elems : ∀ es ∈ m.elems.map (·.exprs), ∀ e ∈ es, ConstantCode e := fun es mem => by obtain ⟨t, mem', rfl⟩ := List.mem_map.mp mem; exact (sane.elemCode t mem').1
  rw [instantiate_iff k.alone a.mems]
  simp only [instantiate_run u made]
  have ends (s₄ : Store) (own : Instance) (code : List Instr) : Config.spec { store := s₄, frame := { arity := 0, home := own, code := code } } = ⟨⟨s₄.spec, ⟨[], own.spec⟩⟩, code⟩ := rfl
  constructor
  · rintro ⟨is, es, cs', ok', at_, types', v, v₁, v₂, out, ec, dc, ev, evt, eve, al, he, hd, rfl⟩
    cases types.symm.trans types'
    -- the types of the imports are those of the module
    obtain ⟨dts', cs₂, c'⟩ := (module_ok_iff w).mp ok'
    obtain ⟨cs₃, _, types₃, _, r', _⟩ := types_of w.types c'.types
    cases types.symm.trans types₃
    cases Option.some.inj (r'.closed.clos.symm.trans c'.closures)
    have same : is = importsOf cs m := (ModuleType.mk.inj c'.type_).1
    subst same
    rw [← begins] at ev
    obtain ⟨s₁, h₁, vals, e₁, k₁, t₁, rfl⟩ := (globals_spec room₂ m.globals k th sane.globalCode #[] v).mp ev
    obtain ⟨s₂, refs, e₂, rfl⟩ := (refValues_ok room₂ t₁ k₁ tables v₁).mp evt
    obtain ⟨_, l₂', l₂, k₂⟩ := refs_more room₂ t₁ _ k₁ tables e₂
    obtain ⟨s₃, segments, e₃, rfl⟩ := (segments_spec room₂ t₁ _ k₂ elems (Array.emptyWithCapacity (m.elems.map Elem.exprs).length) v₂).mp eve
    obtain ⟨more, l₃', l₃, k₃⟩ := segments_more room₂ t₁ _ k₂ elems e₃
    obtain ⟨more', l₁', l₁⟩ := globals_more _ e₁
    have lv : (#[] ++ vals.toArray).size = m.globals.length := by rw [l₁']; simpa using l₁
    have lr : refs.size = m.tables.length := by rw [l₂']; simpa using l₂
    have ls : (Array.emptyWithCapacity (m.elems.map Elem.exprs).length ++ segments.toArray).size = m.elems.length := by rw [l₃']; simpa using l₃
    have al' := allocate_spec (s := s₃) sane types imports lv lr ls k₃.functions
    have al : Spec.allocmodule s₃.spec m imports (#[] ++ vals.toArray).toList refs.toList ((Array.emptyWithCapacity (m.elems.map Elem.exprs).length ++ segments.toArray).toList.map Array.toList) = some out := by
      have al : Spec.allocmodule s₃.spec m imports vals refs.toList (segments.map Array.toList) = some out := al
      simpa using al
    rw [al] at al'
    obtain ⟨⟨s₄, own'⟩, e₄, rfl⟩ := Option.map_eq_some_iff.mp al'.symm
    have code := startCode_eq m
    rw [he, hd] at code
    exact ⟨_, _, ⟨links.mpr ⟨by simpa [importsOf] using at_.1, at_.2⟩, s₁, h₁, _, e₁, s₂, refs, e₂, s₃, _, e₃, s₄, own', e₄, _, code, rfl, rfl⟩, ends _ _ _⟩
  · rintro ⟨i, _, ⟨l, s₁, h₁, vals, e₁, s₂, refs, e₂, s₃, segments, e₃, s₄, own', e₄, code, st, rfl, rfl⟩, rfl⟩
    obtain ⟨more', l₁', l₁⟩ := globals_more _ e₁
    subst l₁'
    obtain ⟨k₁, t₁⟩ := globals_kept room₂ m.globals k th sane.globalCode e₁
    obtain ⟨_, l₂', l₂, k₂⟩ := refs_more room₂ t₁ _ k₁ tables e₂
    obtain ⟨more, l₃', l₃, k₃⟩ := segments_more room₂ t₁ _ k₂ elems e₃
    have lv : (#[] ++ more'.toArray).size = m.globals.length := by simpa using l₁
    have lr : refs.size = m.tables.length := by rw [l₂']; simpa using l₂
    have ls : segments.size = m.elems.length := by rw [l₃']; simpa using l₃
    have al := allocate_spec (s := s₃) sane types imports lv lr ls k₃.functions
    rw [e₄, Option.map_some] at al
    rw [startCode_eq] at st
    obtain ⟨ec, he, st⟩ := Option.bind_eq_some_iff.mp st
    obtain ⟨dc, hd, st⟩ := Option.bind_eq_some_iff.mp st
    obtain rfl := Option.some.inj st
    have ok' : Spec.Module_ok m (.mk (importsOf cs m) (m.exports.map fun e => closeExtern cs (externOf (wholeContext m dts cs) e.externidx))) := c.type_ ▸ ok
    refine ⟨importsOf cs m, _, cs, ok', ?_, types, (stateOf s₁ h₁, more'), (stateOf s₂ h₁, refs.toList), (stateOf s₃ h₁, segments.toList.map Array.toList), (s₄.spec, own'.spec), ec, dc, ?_, ?_, ?_, ?_, he, hd, ends _ _ _⟩
    · have := links.mp l
      exact ⟨by simpa [importsOf] using this.1, this.2⟩
    · rw [← begins]
      exact (globals_spec room₂ m.globals k th sane.globalCode #[] _).mpr ⟨s₁, h₁, more', e₁, k₁, t₁, rfl⟩
    · exact (refValues_ok room₂ t₁ k₁ tables _).mpr ⟨s₂, refs, e₂, rfl⟩
    · refine (segments_spec room₂ t₁ _ k₂ elems (Array.emptyWithCapacity (m.elems.map Elem.exprs).length) _).mpr ⟨s₃, segments.toList, ?_, rfl⟩
      rw [show (Array.emptyWithCapacity (m.elems.map Elem.exprs).length ++ segments.toList.toArray) = segments by simp]; exact e₃
    · have al : Spec.allocmodule s₃.spec m imports more' refs.toList (segments.toList.map Array.toList) = some (s₄.spec, own'.spec) := by simpa using al
      exact al

/-! ## What the theorem about whole runs asks of an instance -/

theorem get_append {α : Type} {xs : Array α} {ys : List α} {a : Nat} {y : α} (h : (xs ++ ys.toArray)[a]? = some y) : xs[a]? = some y ∨ y ∈ ys := by
  rw [Array.getElem?_append] at h
  split at h
  · exact .inl h
  · exact .inr (List.mem_of_getElem? (by simpa using h))

theorem functionAt_of {m : Module} {cs : List DefType} {shapes : Array CompType} (sane : Sane m cs shapes) (self : Nat) {f : Func} (mem : f ∈ m.funcs) :
    ∃ (d : DefType) (ts us : List ValType), functionAt cs self f = ⟨d, ts.length, us.length, self, f.toFuncCode⟩ ∧ expand d = some (.FUNC ts us) ∧ ClosedHeap d.toHeapType ∧ ∀ t ∈ ts, t.Every ClosedHeap := by
  obtain ⟨d, ts, us, e, ex, c, p⟩ := sane.funcs f mem
  exact ⟨d, ts, us, by simp only [functionAt, e, ex], ex, c, p⟩

/-- The store with a module's own is as good as the one before. -/
theorem storeOf_kept {s : Store} (k : StoreKept s) {m : Module} {cs : List DefType} {shapes : Array CompType} (sane : Sane m cs shapes) (vals : List Val) (refs : List Ref) (segments : List (Array Ref)) {home : Instance} (t : TypesOf home) :
    StoreKept (storeOf s m cs vals refs segments home) := by
  have funcs {a : Nat} {f : Function} (e : (storeOf s m cs vals refs segments home).funcs[a]? = some f) : s.funcs[a]? = some f ∨ ∃ g ∈ m.funcs, f = functionAt cs s.instances.size g := by
    rcases get_append e with e | mem
    · exact .inl e
    · obtain ⟨g, here, rfl⟩ := List.mem_map.mp mem; exact .inr ⟨g, here, rfl⟩
  have insts (a : Nat) : (storeOf s m cs vals refs segments home).instances[a]? = if a = s.instances.size then some home else s.instances[a]? := Array.getElem?_push
  refine ⟨⟨fun a f e => ?_, fun a f x ls body e code => ?_⟩, ⟨fun a f e => ?_, k.types.structs, k.types.arrays⟩, fun a mem e => ?_, ⟨fun a d e => ?_, fun a g e => ?_, fun a t' e => ?_⟩, fun a i e => ?_, fun a f as bs e ex => ?_, fun a f x ls body e code => ?_⟩
  · rcases funcs e with e | ⟨g, mem, rfl⟩
    · exact k.functions.shape a f e
    · obtain ⟨d, ts, us, same, ex, _⟩ := functionAt_of sane s.instances.size mem
      rw [same]; exact ⟨ts, us, ex, rfl, rfl⟩
  · rw [insts]
    rcases funcs e with e | ⟨g, mem, rfl⟩
    · obtain ⟨i, e'⟩ := k.functions.home a f x ls body e code
      have : f.home ≠ s.instances.size := Nat.ne_of_lt (Array.getElem?_eq_some_iff.mp e').1
      exact ⟨i, by rw [ite_eq_right this]; exact e'⟩
    · obtain ⟨d, ts, us, same, _⟩ := functionAt_of sane s.instances.size mem
      rw [same]; exact ⟨home, ite_eq_left rfl⟩
  · rcases funcs e with e | ⟨g, mem, rfl⟩
    · exact k.types.funcs a f e
    · obtain ⟨d, ts, us, same, ex, c, _⟩ := functionAt_of sane s.instances.size mem
      rw [same]; exact ⟨c, ts, us, ex⟩
  · rcases get_append e with e | mem'
    · exact k.alone a mem e
    · obtain ⟨g, here, rfl⟩ := List.mem_map.mp mem'; exact sane.mems g here
  · rcases get_append e with e | mem
    · exact k.externs.tags a d e
    · obtain ⟨g, here, rfl⟩ := List.mem_map.mp mem
      obtain ⟨d, e', _, c⟩ := sane.tags g here
      simpa [useOf, e'] using c
  · rcases get_append e with e | mem
    · exact k.externs.globals a g e
    · obtain ⟨⟨g', v⟩, here, rfl⟩ := List.mem_map.mp mem
      exact (sane.globals g' (List.of_mem_zip here).1).2.imp fun _ c => .inl c
  · rcases get_append e with e | mem
    · exact k.externs.tables a t' e
    · obtain ⟨⟨g, r⟩, here, rfl⟩ := List.mem_map.mp mem
      exact (sane.tables g (List.of_mem_zip here).1).2
  · rw [insts] at e
    split at e
    · cases e; exact t
    · exact k.instances a i e
  · rcases funcs e with e | ⟨g, mem, rfl⟩
    · exact k.params a f as bs e ex
    · obtain ⟨d, ts, us, same, ex', _, p⟩ := functionAt_of sane s.instances.size mem
      rw [same] at ex
      cases ex'.symm.trans ex
      exact p
  · rcases funcs e with e | ⟨g, mem, rfl⟩
    · exact k.bodies a f x ls body e code
    · obtain ⟨d, ts, us, same, _⟩ := functionAt_of sane s.instances.size mem
      rw [same] at code
      have b := sane.bodies g mem
      cases g
      cases code
      exact b

theorem code_flatten {iss : List (List Instr)} (h : ∀ is ∈ iss, Code is) : Code iss.flatten := fun i m => by obtain ⟨is, m, m'⟩ := List.mem_flatten.mp m; exact h is m i m'

theorem code_constant {e : Expr} (h : ConstantCode e) : Code e := fun i m => ⟨.written (allWritten_iff.mp h.written i m), constant_noFence (h.constant i m)⟩

theorem mapM_mem {α β : Type} {f : α → Option β} : ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → ∀ y ∈ ys, ∃ x ∈ xs, f x = some y
  | [], ys, h, y, m => by cases h; cases m
  | x :: xs, ys, h, y, m => by
    rw [List.mapM_cons] at h
    obtain ⟨y₁, e₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ys₁, e₂, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨x, .head _, e₁⟩
    · obtain ⟨x', m', e⟩ := mapM_mem e₂ y m; exact ⟨x', .tail _ m', e⟩

/-- What runs of an instance first can stand in the code. -/
theorem startCode_code {m : Module} {cs : List DefType} {shapes : Array CompType} (sane : Sane m cs shapes) {code : List Instr} (h : startCode m = some code) : Code code := by
  unfold startCode at h
  simp only [Option.bind_eq_bind] at h
  obtain ⟨es, he, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ds, hd, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  refine code_append (code_append (code_flatten fun is m => ?_) (code_flatten fun is m => ?_)) ?_
  · obtain ⟨⟨⟨rt, exs, em⟩, n⟩, mem, e⟩ := mapM_mem he is m
    obtain ⟨x, _, e⟩ := Option.bind_eq_some_iff.mp e
    have inside : Elem.ELEM rt exs em ∈ _ := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp mem)
    cases em with
    | PASSIVE => cases e; exact code_nil
    | DECLARE => cases e; simple_code
    | ACTIVE y o =>
      obtain ⟨c, _, e⟩ := Option.bind_eq_some_iff.mp e
      cases e
      exact code_append (code_constant ((sane.elemCode _ inside).2 y o rfl)) (by simple_code)
  · obtain ⟨⟨⟨bs, dm⟩, n⟩, mem, e⟩ := mapM_mem hd is m
    obtain ⟨x, _, e⟩ := Option.bind_eq_some_iff.mp e
    have inside : Data.DATA bs dm ∈ _ := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp mem)
    cases dm with
    | PASSIVE => cases e; exact code_nil
    | ACTIVE y o =>
      obtain ⟨c, _, e⟩ := Option.bind_eq_some_iff.mp e
      cases e
      exact code_append (code_constant (sane.dataCode _ inside y o rfl)) (by simple_code)
  · cases m.start? with
    | none => exact code_nil
    | some st => simple_code

/-- spec 016 FR16: **what an instance goes on with is a configuration that `run_spec` is about**, so that its segments, its start function and every call after them run as the rules say. -/
theorem instantiate_kept (u : Unlimited P) {s : Store} (k : StoreKept s) {m : Module} (w : AsRead m) (a : OneThread m) (ok : ∃ mt, Spec.Module_ok m mt) {imports : List ExternAddr} {i : Nat} {c : Config} (h : instantiate P s m imports = .ok (i, c)) : Kept c := by
  obtain ⟨mt, ok⟩ := ok
  obtain ⟨dts, cs, c⟩ := (module_ok_iff w).mp ok
  obtain ⟨cs', shapes, types, made, r, own⟩ := types_of w.types c.types
  cases Option.some.inj (r.closed.clos.symm.trans c.closures)
  have sane := sane_of w c r own a.mems a.funcs
  have room₂ : P.pages = none ∧ P.entries = none := ⟨u.pages, u.entries⟩
  have th : TypesOf (early s m cs.toArray shapes imports) := ⟨own.small, own.closed, own.shapes⟩
  have tables : ∀ e ∈ m.tables.map (·.expr), ConstantCode e := fun e mem => by obtain ⟨t, mem', rfl⟩ := List.mem_map.mp mem; exact sane.tableCode t mem'
  have elems : ∀ es ∈ m.elems.map (·.exprs), ∀ e ∈ es, ConstantCode e := fun es mem => by obtain ⟨t, mem', rfl⟩ := List.mem_map.mp mem; exact (sane.elemCode t mem').1
  obtain ⟨_, s₁, h₁, vals, e₁, s₂, refs, e₂, s₃, segments, e₃, s₄, own', e₄, code, st, rfl, rfl⟩ := (instantiate_run u made).mp h
  obtain ⟨more', l₁', l₁⟩ := globals_more _ e₁
  obtain ⟨k₁, t₁⟩ := globals_kept room₂ m.globals k th sane.globalCode e₁
  obtain ⟨_, l₂', l₂, k₂⟩ := refs_more room₂ t₁ _ k₁ tables e₂
  obtain ⟨more, l₃', l₃, k₃⟩ := segments_more room₂ t₁ _ k₂ elems e₃
  rw [allocate_eq sane imports (by rw [l₁']; simpa using l₁) (by rw [l₂']; simpa using l₂) (by rw [l₃']; simpa using l₃)] at e₄
  obtain ⟨exports, _, e₄⟩ := Option.map_eq_some_iff.mp e₄
  cases e₄
  have t' : TypesOf { homeOf s₃ m cs shapes imports with exports := exports } := ⟨own.small, own.closed, own.shapes⟩
  exact ⟨storeOf_kept k₃ sane _ _ _ t', ⟨t', fun b m => (by cases m), startCode_code sane st⟩, fun f m => (by cases m), rfl⟩

/-- spec 016 FR16: and so is what a call from outside goes on with. -/
theorem invoke_kept {s : Store} (k : StoreKept s) {a : FuncAddr} {args : List Val} {c : Config} (h : invoke s a args = some c) : Kept c := by
  unfold invoke at h
  simp only [Option.bind_eq_bind] at h
  obtain ⟨f, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ct, _, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · split at h
    · cases h
      exact ⟨k, ⟨⟨by simp, fun x dt e => (by simp at e), fun x => by simp⟩, fun b m => (by cases m), code_cons (runs_value (.REF_FUNC_ADDR a)) (code_cons (runs_invoked _) code_nil)⟩, fun f m => (by cases m), rfl⟩
    · cases h
  · cases h

end Wasm.Machine
