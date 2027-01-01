import Wasm.Binary.DataIndices
import Wasm.Validation.Externs

/-!
# The parts of a module, each by itself

Globals, tables, functions, data and element segments, the start function and exports: `validate` accepts each exactly where its rule is derived (spec 016 FR16).
-/

namespace Wasm.Validation

open Types

variable {C : Wasm.Context} {cs : List DefType} {K : Context}

/-! ## Globals -/

/-- `Global_ok`, one after the other: each sees those before it. -/
theorem addGlobals_ok : (gs : List Global) → {C : Wasm.Context} → {K : Context} → Stands C cs K → C.LOCALS = [] → (∀ g ∈ gs, g.globaltype.valtype.Every WrittenHeap ∧ AllWritten g.expr) →
    (∀ K', gs.foldlM addGlobal K = .ok K' → ∃ gts, Spec.Globals_ok C gs gts) ∧
      ∀ gts, Spec.Globals_ok C gs gts → ∃ K', gs.foldlM addGlobal K = .ok K' ∧ Stands { C with GLOBALS := C.GLOBALS ++ gts } cs K' ∧ ∃ globals, K' = { K with globals := globals }
  | [], C, K, s, _, _ => by
    refine ⟨fun _ _ => ⟨[], .empty⟩, fun gts ok => ?_⟩
    cases ok
    have : { C with GLOBALS := C.GLOBALS ++ [] } = C := by simp
    exact ⟨K, rfl, by rw [this]; exact s, K.globals, rfl⟩
  | g :: gs, C, K, s, loc, w => by
    obtain ⟨gt, e⟩ := g
    obtain ⟨wt, we⟩ := w (.GLOBAL gt e) (by simp)
    have wt' : gt.valtype.Every SyntaxOnly := ValType.Every.imp (fun _ h => h.1) wt
    have run : addGlobal K (.GLOBAL gt e) = (globaltype K gt >>= fun gt => constantExpr K e gt.valtype >>= fun _ => pure { K with globals := K.globals.push gt }) := rfl
    have w' : ∀ g ∈ gs, g.globaltype.valtype.Every WrittenHeap ∧ AllWritten g.expr := fun g m => w g (by simp [m])
    -- one global
    have one : (∀ K₁, addGlobal K (.GLOBAL gt e) = .ok K₁ → Spec.Global_ok C (.GLOBAL gt e) gt) ∧
        (Spec.Global_ok C (.GLOBAL gt e) gt → ∃ K₁, addGlobal K (.GLOBAL gt e) = .ok K₁ ∧ Stands { C with GLOBALS := C.GLOBALS ++ [gt] } cs K₁ ∧ ∃ globals, K₁ = { K with globals := globals }) := by
      constructor
      · intro K₁ h
        rw [run, do_ok] at h
        obtain ⟨_, h₁, h⟩ := h
        obtain ⟨ok, rfl⟩ := (globaltype_ok s wt').mp h₁
        obtain ⟨_, h₂, _⟩ := do_ok.mp h
        have g : Good C gt.valtype := by cases ok with | mk ok => exact goodVal_written s.ready wt' ok
        exact .mk ok rfl ((constantExpr_ok s we g loc).mp h₂)
      · intro h
        cases h with
        | mk ok e₁ ex =>
          cases e₁
          have g := goodVal_written s.ready wt' (by cases ok with | mk ok => exact ok)
          refine ⟨_, by rw [run]; simp only [do_ok]; exact ⟨_, (globaltype_ok s wt').mpr ⟨ok, rfl⟩, (), (constantExpr_ok s we g loc).mpr ex, rfl⟩, ?_, _, rfl⟩
          simpa using s.add_globals (gts := [_]) fun gt' m => by rw [List.mem_singleton.mp m]; exact g
    have run' : (Global.GLOBAL gt e :: gs).foldlM addGlobal K = (addGlobal K (.GLOBAL gt e) >>= fun K => gs.foldlM addGlobal K) := List.foldlM_cons
    constructor
    · intro K' h
      rw [run', do_ok] at h
      obtain ⟨K₁, h₁, h₂⟩ := h
      have ok := one.1 K₁ h₁
      obtain ⟨_, e', s₁, _⟩ := one.2 ok
      cases h₁.symm.trans e'
      obtain ⟨gts, rest⟩ := (addGlobals_ok gs s₁ loc w').1 K' h₂
      exact ⟨_, .cons ok rest⟩
    · intro gts ok
      obtain ⟨gts', rfl, ok, rest⟩ : ∃ gts', gts = gt :: gts' ∧ Spec.Global_ok C (.GLOBAL gt e) gt ∧ Spec.Globals_ok { C with GLOBALS := C.GLOBALS ++ [gt] } gs gts' := by
        generalize e' : Global.GLOBAL gt e :: gs = all at ok
        cases ok with
        | empty => cases e'
        | cons one rest =>
          cases e'
          have same := one
          cases same
          exact ⟨_, rfl, one, rest⟩
      obtain ⟨K₁, e', s₁, globals, rfl⟩ := one.2 ok
      obtain ⟨K₂, e₂, s₂, globals', rfl⟩ := (addGlobals_ok gs s₁ loc w').2 gts' rest
      exact ⟨_, by rw [run', e']; exact e₂, by simpa [List.append_assoc] using s₂, globals', rfl⟩

/-! ## Lists of parts -/

theorem mapM_ok {α β : Type} {f : α → V β} : {as : List α} → {bs : List β} → as.mapM f = .ok bs ↔ as.length = bs.length ∧ ∀ a b, (a, b) ∈ as.zip bs → f a = .ok b
  | [], bs => by
    constructor
    · intro h; cases h; simp
    · rintro ⟨l, _⟩; cases bs with | nil => rfl | cons => simp at l
  | a :: as, bs => by
    rw [List.mapM_cons]
    simp only [do_ok]
    constructor
    · rintro ⟨b, h₁, bs', h₂, h⟩
      cases pure_ok.mp h
      obtain ⟨l, each⟩ := mapM_ok.mp h₂
      refine ⟨by simp [l], fun a' b' m => ?_⟩
      rcases List.mem_cons.mp (show (a', b') ∈ (a, b) :: as.zip bs' from m) with e | m
      · cases e; exact h₁
      · exact each a' b' m
    · rintro ⟨l, each⟩
      cases bs with
      | nil => simp at l
      | cons b bs => exact ⟨b, each a b (by simp), bs, mapM_ok.mpr ⟨by simpa using l, fun a' b' m => each a' b' (by simp [m])⟩, rfl⟩

/-- Two lists beside each other, where the relation of their elements is that of a function: the second list is that of the first. -/
theorem zip_each {α β : Type} {R : α → β → Prop} {P : α → Prop} {g : α → β} {as : List α} {bs : List β} (one : ∀ a ∈ as, ∀ b, R a b ↔ P a ∧ b = g a) :
    (as.length = bs.length ∧ ∀ a b, (a, b) ∈ as.zip bs → R a b) ↔ (∀ a ∈ as, P a) ∧ bs = as.map g := by
  constructor
  · rintro ⟨l, each⟩
    have get (i : Nat) (a : α) (e : as[i]? = some a) : ∃ b, bs[i]? = some b ∧ R a b := by
      have li : i < bs.length := by rw [← l]; exact (List.getElem?_eq_some_iff.mp e).1
      have e' : bs[i]? = some bs[i] := List.getElem?_eq_getElem li
      exact ⟨_, e', each _ _ (List.mem_iff_getElem?.mpr ⟨i, List.getElem?_zip_eq_some.mpr ⟨e, e'⟩⟩)⟩
    refine ⟨fun a m => ?_, ?_⟩
    · obtain ⟨i, e⟩ := List.mem_iff_getElem?.mp m
      obtain ⟨b, _, h⟩ := get i a e
      exact ((one a m b).mp h).1
    · refine List.ext_getElem? fun i => ?_
      rw [List.getElem?_map]
      cases e : as[i]? with
      | none => rw [List.getElem?_eq_none_iff] at e; simp; omega
      | some a => obtain ⟨b, e', h⟩ := get i a e; rw [e', ((one a (List.mem_of_getElem? e) b).mp h).2]; rfl
  · rintro ⟨each, rfl⟩
    refine ⟨by simp, fun a b m => ?_⟩
    obtain ⟨i, e⟩ := List.mem_iff_getElem?.mp m
    rw [List.getElem?_zip_eq_some, List.getElem?_map] at e
    obtain ⟨e, e'⟩ := e
    rw [e, Option.map_some] at e'
    have m := List.mem_of_getElem? e
    exact (one a m _).mpr ⟨each a m, (Option.some.inj e').symm⟩

theorem zip_swap {α β : Type} {as : List α} {bs : List β} {a : α} {b : β} : (b, a) ∈ bs.zip as ↔ (a, b) ∈ as.zip bs := by
  simp only [List.mem_iff_getElem?, List.getElem?_zip_eq_some, and_comm]

/-- The same where the second list stands first. -/
theorem zip_each' {α β : Type} {R : α → β → Prop} {P : α → Prop} {g : α → β} {as : List α} {bs : List β} (one : ∀ a ∈ as, ∀ b, R a b ↔ P a ∧ b = g a) :
    (bs.length = as.length ∧ ∀ b a, (b, a) ∈ bs.zip as → R a b) ↔ (∀ a ∈ as, P a) ∧ bs = as.map g := by
  rw [← zip_each one]
  exact ⟨fun ⟨l, h⟩ => ⟨l.symm, fun a b m => h b a (zip_swap.mpr m)⟩, fun ⟨l, h⟩ => ⟨l.symm, fun b a m => h a b (zip_swap.mp m)⟩⟩

/-- A list whose elements are all accepted, each with its closed type `g a`. -/
theorem mapM_each {α β : Type} {f : α → V β} {g : α → β} {P : α → Prop} {as : List α} (one : ∀ a ∈ as, ∀ b, f a = .ok b ↔ P a ∧ b = g a) {bs : List β} : as.mapM f = .ok bs ↔ (∀ a ∈ as, P a) ∧ bs = as.map g :=
  mapM_ok.trans (zip_each one)

/-! ## Tables -/

abbrev closeTable (cs : List DefType) (tt : TableType) : TableType := ⟨tt.addrtype, tt.limits, ⟨tt.reftype.null?, tt.reftype.heaptype.subst (closing cs)⟩⟩

/-- `Table_ok` -/
theorem table_ok (s : Stands C cs K) (loc : C.LOCALS = []) {t : Table} (w : WrittenHeap t.tabletype.reftype.heaptype ∧ AllWritten t.expr) {tt' : TableType} : table K t = .ok tt' ↔ Spec.Table_ok C t t.tabletype ∧ tt' = closeTable cs t.tabletype := by
  obtain ⟨tt, e⟩ := t
  have run : table K (.TABLE tt e) = (tabletype K tt >>= fun tt => constantExpr K e tt.reftype.toValType >>= fun _ => pure tt) := rfl
  rw [run]
  simp only [do_ok, tabletype_ok s w.1.1]
  constructor
  · rintro ⟨_, ⟨ok, rfl⟩, _, h, h'⟩
    cases pure_ok.mp h'
    have g : Good C tt.reftype.toValType := by cases ok with | mk _ _ ok => exact good_ref (good_written s.ready w.1.1 (ref_ok'.mp ok))
    refine ⟨.mk ok rfl ((constantExpr_ok s w.2 g loc).mp ?_), rfl⟩
    rw [← close_refval]; exact h
  · rintro ⟨h, rfl⟩
    cases h with
    | @mk _ _ _ _ rt ok e₁ ex =>
      cases e₁
      have g : Good C rt.toValType := by cases ok with | mk _ _ ok => exact good_ref (good_written s.ready w.1.1 (ref_ok'.mp ok))
      refine ⟨_, ⟨ok, rfl⟩, (), ?_, rfl⟩
      have := (constantExpr_ok s w.2 g loc).mpr ex
      rw [← close_refval] at this; exact this

/-! ## Segments -/

/-- `Data_ok` -/
theorem dataSegment_ok (s : Stands C cs K) (loc : C.LOCALS = []) {d : Data} (w : ∀ x e, d.datamode = .ACTIVE x e → AllWritten e) : dataSegment K d = .ok () ↔ Spec.Data_ok C d .OK := by
  obtain ⟨bs, m⟩ := d
  cases m with
  | PASSIVE => exact ⟨fun _ => .mk .passive, fun _ => rfl⟩
  | ACTIVE x e =>
    show (look "memory" K.mems x >>= fun mt => constantExpr K e mt.addrtype.toValType) = _ ↔ _
    rw [do_ok]
    have g (a : AddrType) : Good C a.toValType := good_addr a
    have c (a : AddrType) : close cs a.toValType = a.toValType := by cases a <;> rfl
    constructor
    · rintro ⟨⟨a, lim, sh⟩, h, h'⟩
      exact .mk (.active (s.mem.mp h) ((constantExpr_ok s (w x e rfl) (g a) loc).mp (by rw [c]; exact h')))
    · intro h
      cases h with
      | mk h => cases h with
        | active h ex => exact ⟨_, s.mem.mpr h, by have := (constantExpr_ok s (w x e rfl) (g _) loc).mpr ex; rwa [c] at this⟩

/-- `Elem_ok` -/
theorem elemSegment_ok (s : Stands C cs K) (loc : C.LOCALS = []) {e : Elem} (wt : WrittenHeap e.reftype.heaptype) (we : ∀ ex ∈ e.exprs, AllWritten ex) (wm : ∀ x o, e.elemmode = .ACTIVE x o → AllWritten o) :
    elemSegment K e = .ok () ↔ Spec.Elem_ok C e e.reftype := by
  have r := s.ready
  obtain ⟨rt, es, m⟩ := e
  have run : elemSegment K (.ELEM rt es m) = (reftype K rt >>= fun rt => es.forM (constantExpr K · rt.toValType) >>= fun _ => match m with
    | .PASSIVE | .DECLARE => pure ()
    | .ACTIVE x o => look "table" K.tables x >>= fun tt => if ¬matchesRef rt tt.reftype then throw (.mismatch "element segment of another type than its table") else constantExpr K o tt.addrtype.toValType) := by
    unfold elemSegment; simp only []; congr 1
  rw [run]
  simp only [do_ok, reftype_eq s wt.1]
  constructor
  · rintro ⟨_, ⟨ok, rfl⟩, _, h₁, h₂⟩
    have gh := good_written r wt.1 (ref_ok'.mp ok)
    have g : Good C rt.toValType := good_ref gh
    rw [forM_ok, close_refval] at h₁
    refine .mk ok (fun ex mem => (constantExpr_ok s (we ex mem) g loc).mp (h₁ ex mem)) ?_
    cases m with
    | PASSIVE => exact .passive
    | DECLARE => exact .declare
    | ACTIVE x o =>
      obtain ⟨tt, h, h₂⟩ := do_ok.mp h₂
      obtain ⟨at_, lim, n, ht, here, g', rfl⟩ := s.table.mp h
      obtain ⟨n₀, ht₀⟩ := rt
      split at h₂
      · exact (throw_ok.mp h₂).elim
      · rename_i ma
        refine .active here ((ref_sub_iff r gh g').mp (Decidable.not_not.mp ma)) ((constantExpr_ok s (wm x o rfl) (good_addr at_) loc).mp ?_)
        rw [show close cs at_.toValType = at_.toValType by cases at_ <;> rfl]; exact h₂
  · intro h
    cases h with
    | mk ok exs mode =>
      have gh := good_written r wt.1 (ref_ok'.mp ok)
      have g : Good C rt.toValType := good_ref gh
      refine ⟨_, ⟨ok, rfl⟩, (), forM_ok.mpr fun ex mem => by rw [close_refval]; exact (constantExpr_ok s (we ex mem) g loc).mpr (exs ex mem), ?_⟩
      cases mode with
      | passive => rfl
      | declare => rfl
      | @active x o _ at_ lim rt' here sub ex =>
        obtain ⟨n₀, ht₀⟩ := rt
        obtain ⟨n, ht⟩ := rt'
        have g' := s.goodTables _ (List.mem_of_getElem? here)
        refine do_ok.mpr ⟨_, s.table.mpr ⟨at_, lim, n, ht, here, g', rfl⟩, ?_⟩
        rw [ite_eq_right (Decidable.not_not.mpr ((ref_sub_iff r gh g').mpr sub))]
        have := (constantExpr_ok s (wm x o rfl) (good_addr at_) loc).mpr ex
        rwa [show close cs at_.toValType = at_.toValType by cases at_ <;> rfl] at this

/-! ## The start function -/

/-- `Start_ok` -/
theorem startFunction_ok (s : Stands C cs K) {st : Start} : startFunction K st = .ok () ↔ Spec.Start_ok C st := by
  obtain ⟨x⟩ := st
  show (look "function" K.funcs x >>= fun (_, ts, us) => if ts.isEmpty ∧ us.isEmpty then pure () else throw .start) = _ ↔ _
  rw [do_ok]
  constructor
  · rintro ⟨⟨_, _, _⟩, h, h'⟩
    obtain ⟨d, ts, us, t, _, p, _, rfl, rfl⟩ := s.func.mp h
    obtain ⟨⟨a, b⟩, _⟩ := if_ok.mp h'
    obtain rfl : ts = [] := by cases ts with | nil => rfl | cons => cases a
    obtain rfl : us = [] := by cases us with | nil => rfl | cons => cases b
    exact .mk t p.expand
  · intro h
    cases h with
    | mk t ex =>
      obtain ⟨g, ts, us, ex', p, q, _⟩ := s.funcs _ _ t
      cases expand_unique ex ex'
      exact ⟨_, s.func.mpr ⟨_, [], [], t, g, ⟨ex, p, q⟩, rfl, rfl, rfl⟩, rfl⟩

/-! ## Functions -/

/-- What the rules make of a local: whether it has a value from the beginning. -/
def localSpec (t : ValType) : LocalType := ⟨if defaultable t = true then .SET else .UNSET, t⟩

theorem nondefaultable_iff {t : ValType} (n : t ≠ .BOT) : Spec.Nondefaultable t ↔ defaultable t = false := by
  constructor
  · intro h
    cases h with
    | mk e =>
      refine Bool.eq_false_iff.mpr fun d => ?_
      cases (defaultable_iff n).mpr d with
      | mk e' some_ => cases e.symm.trans e'; exact some_ rfl
  · intro h
    cases t with
    | BOT => exact absurd rfl n
    | REF null? ht => cases null? with
      | none => exact .mk rfl
      | some _ => cases h
    | _ => cases h

theorem local_ok {t : ValType} (n : t ≠ .BOT) {lct : LocalType} : Spec.Local_ok C (.LOCAL t) lct ↔ Spec.Valtype_ok C t ∧ lct = localSpec t := by
  constructor
  · intro h
    cases h with
    | set ok h => exact ⟨ok, by rw [localSpec, ite_eq_left ((defaultable_iff n).mp h)]⟩
    | unset ok h => exact ⟨ok, by rw [localSpec, (nondefaultable_iff n).mp h]; rfl⟩
  · rintro ⟨ok, rfl⟩
    unfold localSpec
    split
    · rename_i h; exact .set ok ((defaultable_iff n).mpr h)
    · rename_i h; exact .unset ok ((nondefaultable_iff n).mpr (Bool.eq_false_iff.mpr h))

/-- What the rules have for the locals of a function: its parameters with a value, and its locals with one if their type has a default. -/
def localsSpec (ts more : List ValType) : List LocalType := ts.map (fun t => ⟨.SET, t⟩) ++ more.map localSpec

theorem localsSpec_types (ts more : List ValType) : (localsSpec ts more).map (·.valtype) = ts ++ more := by
  simp [localsSpec, localSpec, Function.comp_def]

/-- Validation keeps which locals have a value, and these are those that are `SET` in the rules. -/
theorem localsSpec_set (ts more : List ValType) : (ts.map (fun _ => true) ++ more.map defaultable).length = (localsSpec ts more).length ∧
    ∀ x : Nat, (ts.map (fun _ => true) ++ more.map defaultable)[x]? = some true ↔ ∃ t, (localsSpec ts more)[x]? = some ⟨.SET, t⟩ := by
  refine ⟨by simp [localsSpec], fun x => ?_⟩
  by_cases l : x < ts.length
  · simp [localsSpec, List.getElem?_append_left, l]
  · simp only [localsSpec, List.getElem?_append_right (show (ts.map _).length ≤ x by simpa using Nat.not_lt.mp l), List.length_map, List.getElem?_map]
    cases more[x - ts.length]? with
    | none => simp
    | some t => simp [localSpec]

/-- The context of a function's body: its locals, one label and its results. -/
theorem Stands.body (s : Stands C cs K) (loc : C.LOCALS = []) (lab : C.LABELS = []) {ts us more : List ValType} (gt : ∀ t ∈ ts, Good C t) (gu : ∀ t ∈ us, Good C t) (gm : ∀ t ∈ more, Good C t) :
    Stands { C with LOCALS := C.LOCALS ++ localsSpec ts more, LABELS := C.LABELS ++ [us], RETURN := some us } cs
      { K with locals := (ts.map (close cs) ++ more.map (close cs)).toArray, labels := [us.map (close cs)], results := some (us.map (close cs)) } := by
  have h := s.change (labels := C.LABELS ++ [us]) (catches := C.CATCHES) (locals := C.LOCALS ++ localsSpec ts more) (results := some us) (fun vs m => (show vs = us by simpa [lab] using m) ▸ gu)
    (fun lt m => by
      rw [loc, List.nil_append] at m
      have : lt.valtype ∈ ts ++ more := localsSpec_types ts more ▸ List.mem_map_of_mem m
      exact (List.mem_append.mp this).elim (gt _) (gm _)) fun vs m => by cases m; exact gu
  have locals : ((C.LOCALS ++ localsSpec ts more).map fun lt => close cs lt.valtype) = ts.map (close cs) ++ more.map (close cs) := by
    rw [loc, List.nil_append, ← List.map_append, ← localsSpec_types ts more, List.map_map]; rfl
  rw [locals] at h
  simpa [lab, s.catches] using h

/-- `Func_ok` -/
theorem function_ok (s : Stands C cs K) (loc : C.LOCALS = []) (lab : C.LABELS = []) (ret : C.RETURN = none) {f : Func} (wl : ∀ l ∈ f.locals, WrittenVal l.valtype) (we : AllWritten f.expr) :
    function K f = .ok () ↔ ∃ d, C.TYPES[f.typeidx.toNat]? = some d ∧ Spec.Func_ok C f d := by
  have r := s.ready
  obtain ⟨x, ls, e⟩ := f
  have run : function K (.FUNC x ls e) = (functype K x >>= fun (ts, us) => (ls.mapM fun l => valtype K l.valtype) >>= fun more =>
      expr { K with locals := (ts ++ more).toArray, labels := [us], results := some us } e us (ts.map (fun _ => true) ++ more.map defaultable).toArray) := rfl
  have wl' : ∀ l ∈ ls, l.valtype.Every SyntaxOnly := fun l m => (wl l m).1.imp fun _ h => h.1
  have locals {more : List ValType} : (ls.mapM fun l => valtype K l.valtype) = .ok more ↔ (∀ l ∈ ls, Spec.Valtype_ok C l.valtype) ∧ more = ls.map fun l => close cs l.valtype :=
    mapM_each fun l m b => valtype_eq s (wl' l m)
  -- the body, for the types of the function
  have body {ts us : List ValType} (gt : ∀ t ∈ ts, Good C t) (gu : ∀ t ∈ us, Good C t) (ok : ∀ l ∈ ls, Spec.Valtype_ok C l.valtype) :
      expr { K with locals := (ts.map (close cs) ++ (ls.map (·.valtype)).map (close cs)).toArray, labels := [us.map (close cs)], results := some (us.map (close cs)) } e (us.map (close cs))
        (ts.map (fun _ => true) ++ (ls.map (·.valtype)).map defaultable).toArray = .ok () ↔
      Spec.Expr_ok { C with LOCALS := C.LOCALS ++ localsSpec ts (ls.map (·.valtype)), LABELS := C.LABELS ++ [us], RETURN := some us } e us := by
    have gm : ∀ t ∈ ls.map (·.valtype), Good C t := fun t m => by obtain ⟨l, m', rfl⟩ := List.mem_map.mp m; exact goodVal_written r (wl' l m') (ok l m')
    have same : SameTypes { C with LOCALS := C.LOCALS ++ localsSpec ts (ls.map (·.valtype)), LABELS := C.LABELS ++ [us], RETURN := some us } C := ⟨rfl, rfl⟩
    obtain ⟨size, set⟩ := localsSpec_set ts (ls.map (·.valtype))
    exact expr_ok (s.body loc lab gt gu gm) we (fun t m => (gu t m).congr same) (by simpa [loc] using size) fun y => by simpa [loc] using set y
  rw [run]
  simp only [do_ok]
  constructor
  · rintro ⟨⟨_, _⟩, h₁, more, h₂, h₃⟩
    obtain ⟨d, ts, us, t, p, rfl, rfl⟩ := (functype_ok s).mp h₁
    obtain ⟨ok, rfl⟩ := locals.mp h₂
    refine ⟨d, t, .mk (lcts := ls.map fun l => localSpec l.valtype) t p.expand (by simp) (fun lct l m => ?_) ret ?_⟩
    · obtain ⟨i, e'⟩ := List.mem_iff_getElem?.mp m
      rw [List.getElem?_zip_eq_some, List.getElem?_map] at e'
      obtain ⟨e₁, e₂⟩ := e'
      rw [e₂] at e₁
      have m := List.mem_of_getElem? e₂
      obtain ⟨t⟩ := l
      exact (local_ok (wl _ m).2).mpr ⟨ok _ m, (Option.some.inj e₁).symm⟩
    · have := (body p.params p.results ok).mp (by
        have e₁ : (List.map (close cs) ts).map (fun _ => true) = ts.map fun _ => true := by simp [Function.comp_def]
        have e₂ : (ls.map fun l => close cs l.valtype).map defaultable = (ls.map (·.valtype)).map defaultable := by simp [Function.comp_def, defaultable_close]
        have e₃ : (ls.map (·.valtype)).map (close cs) = ls.map fun l => close cs l.valtype := by simp [Function.comp_def]
        rw [e₃, ← e₁, ← e₂]; exact h₃)
      simpa [localsSpec, Function.comp_def] using this
  · rintro ⟨d, t, h⟩
    generalize e₀ : Func.FUNC x ls e = f at h
    cases h with
    | @mk x' ls' e' ts us lcts _ t' ex len each _ body_ok =>
      cases e₀
      have p := parts_of s t' ex
      have each' : ∀ (i : Nat) (l : Local), ls[i]? = some l → Spec.Valtype_ok C l.valtype ∧ lcts[i]? = some (localSpec l.valtype) := fun i l e₂ => by
        have li : i < lcts.length := by rw [len]; exact (List.getElem?_eq_some_iff.mp e₂).1
        have e₁ : lcts[i]? = some lcts[i] := List.getElem?_eq_getElem li
        have h := each _ _ (List.mem_iff_getElem?.mpr ⟨i, List.getElem?_zip_eq_some.mpr ⟨e₁, e₂⟩⟩)
        have m := List.mem_of_getElem? e₂
        obtain ⟨t⟩ := l
        obtain ⟨ok, e₃⟩ := (local_ok (wl _ m).2).mp h
        exact ⟨ok, by rw [e₁, e₃]⟩
      have ok : ∀ l ∈ ls, Spec.Valtype_ok C l.valtype := fun l m => by obtain ⟨i, e₂⟩ := List.mem_iff_getElem?.mp m; exact (each' i l e₂).1
      have same : lcts = ls.map fun l => localSpec l.valtype := by
        refine List.ext_getElem? fun i => ?_
        rw [List.getElem?_map]
        cases e₂ : ls[i]? with
        | none => rw [List.getElem?_eq_none_iff] at e₂; simp; omega
        | some l => rw [(each' i l e₂).2]; rfl
      refine ⟨_, (functype_ok s).mpr ⟨_, ts, us, t', p, rfl, rfl⟩, _, locals.mpr ⟨ok, rfl⟩, ?_⟩
      have := (body p.params p.results ok).mpr (by rw [same] at body_ok; simpa [localsSpec, Function.comp_def] using body_ok)
      have e₁ : (List.map (close cs) ts).map (fun _ => true) = ts.map fun _ => true := by simp [Function.comp_def]
      have e₂ : (ls.map fun l => close cs l.valtype).map defaultable = (ls.map (·.valtype)).map defaultable := by simp [Function.comp_def, defaultable_close]
      have e₃ : (ls.map (·.valtype)).map (close cs) = ls.map fun l => close cs l.valtype := by simp [Function.comp_def]
      rw [e₁, e₂, ← e₃]; exact this

/-! ## Exports -/

/-- `Externidx_ok`: an export has the type that the context has for it, closed. The types of tags stand beside the context in validation. -/
theorem exportType_ok (s : Stands C cs K) {tags : Array DefType} (ht : C.TAGS.map (·.subst (closing cs)) = tags.toList.map DefType.toTypeUse) {x : ExternIdx} {xt' : ExternType} :
    exportType K tags x = .ok xt' ↔ ∃ xt, Spec.Externidx_ok C x xt ∧ xt' = closeExtern cs xt := by
  cases x with
  | TAG x =>
    show (look "tag" tags x >>= fun d => pure (ExternType.TAG d.toTypeUse)) = _ ↔ _
    rw [do_ok]
    have at_ : C.TAGS[x.toNat]?.map (·.subst (closing cs)) = tags[x.toNat]?.map DefType.toTypeUse := by
      have := congrArg (·[x.toNat]?) ht
      simpa using this
    constructor
    · rintro ⟨d, h, h'⟩
      rw [look_ok.mp h] at at_
      obtain ⟨tu, e, e'⟩ := Option.map_eq_some_iff.mp at_
      cases pure_ok.mp h'
      exact ⟨_, .tag e, by rw [closeExtern, ExternType.subst, e']⟩
    · rintro ⟨_, h, rfl⟩
      cases h with
      | tag h =>
        rw [h] at at_
        obtain ⟨d, e, e'⟩ := Option.map_eq_some_iff.mp at_.symm
        exact ⟨d, look_ok.mpr e, by rw [closeExtern, ExternType.subst, e']; rfl⟩
  | GLOBAL x =>
    show (look "global" K.globals x >>= fun d => pure (ExternType.GLOBAL d)) = _ ↔ _
    rw [do_ok]
    constructor
    · rintro ⟨_, h, h'⟩; obtain ⟨m, t, here, _, rfl⟩ := s.global_.mp h; cases pure_ok.mp h'; exact ⟨_, .global_ here, rfl⟩
    · rintro ⟨_, h, rfl⟩; cases h with | global_ h => exact ⟨_, s.global_.mpr ⟨_, _, h, s.goodGlobals _ (List.mem_of_getElem? h), rfl⟩, rfl⟩
  | MEM x =>
    show (look "memory" K.mems x >>= fun d => pure (ExternType.MEM d)) = _ ↔ _
    rw [do_ok]
    constructor
    · rintro ⟨_, h, h'⟩; cases pure_ok.mp h'; exact ⟨_, .mem (s.mem.mp h), rfl⟩
    · rintro ⟨_, h, rfl⟩; cases h with | mem h => exact ⟨_, s.mem.mpr h, rfl⟩
  | TABLE x =>
    show (look "table" K.tables x >>= fun d => pure (ExternType.TABLE d)) = _ ↔ _
    rw [do_ok]
    constructor
    · rintro ⟨_, h, h'⟩; obtain ⟨a, l, n, ht, here, _, rfl⟩ := s.table.mp h; cases pure_ok.mp h'; exact ⟨_, .table here, rfl⟩
    · rintro ⟨_, h, rfl⟩
      cases h with
      | @table _ tt h => obtain ⟨a, l, ⟨n, ht⟩⟩ := tt; exact ⟨_, s.table.mpr ⟨a, l, n, ht, h, s.goodTables _ (List.mem_of_getElem? h), rfl⟩, rfl⟩
  | FUNC x =>
    show (look "function" K.funcs x >>= fun d => pure (ExternType.FUNC d.1.toTypeUse)) = _ ↔ _
    rw [do_ok]
    have c (d : DefType) : closeExtern cs (.FUNC d.toTypeUse) = .FUNC (d.subst (closing cs)).toTypeUse := by rw [closeExtern, ExternType.subst, def_use_subst]
    constructor
    · rintro ⟨⟨_, _, _⟩, h, h'⟩; obtain ⟨d, _, _, here, _, _, rfl, _⟩ := s.func.mp h; cases pure_ok.mp h'; exact ⟨_, .func here, (c d).symm⟩
    · rintro ⟨_, h, rfl⟩
      cases h with
      | func h => obtain ⟨g, ts, us, ex, p, q, _⟩ := s.funcs _ _ h; exact ⟨_, s.func.mpr ⟨_, ts, us, h, g, ⟨ex, p, q⟩, rfl, rfl, rfl⟩, by rw [c]; rfl⟩

/-! ## Names that are there twice -/

theorem chars_inj {a b : List Char} (h : String.ofList a = String.ofList b) : a = b := by simpa using congrArg String.toList h

theorem repeated_none {seen : Std.HashSet String} : {es : List Export} → repeated seen es = none ↔ (∀ e ∈ es, seen.contains (String.ofList e.name) = false) ∧ Spec.disjoint_ (es.map (·.name)) = true
  | [] => by simp [repeated, Spec.disjoint_]
  | e :: es => by
    have run : repeated seen (e :: es) = if seen.contains (String.ofList e.name) then some e.name else repeated (seen.insert (String.ofList e.name)) es := rfl
    rw [run]
    by_cases h : seen.contains (String.ofList e.name) = true
    · rw [ite_eq_left h]; exact ⟨fun h' => (by cases h'), fun ⟨a, _⟩ => absurd h (by rw [a e (by simp)]; exact Bool.false_ne_true)⟩
    · rw [ite_eq_right h, repeated_none (es := es)]
      have h : seen.contains (String.ofList e.name) = false := Bool.eq_false_iff.mpr h
      simp only [Std.HashSet.contains_insert, Bool.or_eq_false_iff, beq_eq_false_iff_ne, List.forall_mem_cons, h, true_and, List.map_cons, Spec.disjoint_, decide_eq_true_eq, List.mem_map, not_exists, not_and]
      constructor
      · rintro ⟨a, d⟩; exact ⟨fun e' m => (a e' m).2, fun e' m same => (a e' m).1 (by rw [same]), d⟩
      · rintro ⟨a, b, d⟩; exact ⟨fun e' m => ⟨fun same => b e' m (chars_inj same).symm, a e' m⟩, d⟩

/-! ## The functions that a module names outside of functions -/

theorem mapM_there {α β : Type} {f : α → Option β} : {as : List α} → (∀ a ∈ as, ∃ b, f a = some b) → ∃ bs, as.mapM f = some bs
  | [], _ => ⟨[], rfl⟩
  | a :: as, h => by
    obtain ⟨b, e⟩ := h a (by simp)
    obtain ⟨bs, e'⟩ := mapM_there (as := as) fun a m => h a (by simp [m])
    exact ⟨b :: bs, by rw [List.mapM_cons, e, e']; rfl⟩

theorem expr_there {e : Expr} (h : Binary.allAreStatic e = true) : ∃ f, Spec.free_expr e = some f := by
  obtain ⟨fs, e', _⟩ := Binary.frees_static e h
  exact ⟨_, by unfold Spec.free_expr; rw [Binary.free_each, e']; rfl⟩

/-- spec 016 FR16: for what a module has, the source's list of these indices is there. -/
theorem refs_there {gs : List Global} {ms : List Mem} {ts : List Table} {es : List Elem} {xs : List Export} (hg : ∀ g ∈ gs, Binary.allAreStatic g.expr = true) (ht : ∀ t ∈ ts, Binary.allAreStatic t.expr = true)
    (he : ∀ e ∈ es, (∀ ex ∈ e.exprs, Binary.allAreStatic ex = true) ∧ ∀ x o, e.elemmode = .ACTIVE x o → Binary.allAreStatic o = true) : ∃ refs, Spec.funcidx_nonfuncs (.mk gs ms ts es xs) = some refs := by
  obtain ⟨_, e₁⟩ : ∃ fs, (gs.mapM fun g => Spec.free_global g) = some fs := mapM_there fun g m => by
    obtain ⟨gt, e⟩ := g
    obtain ⟨f, h⟩ := expr_there (hg _ m)
    exact ⟨_, by simp only [Spec.free_global, show Spec.free_expr e = _ from h, Option.bind_eq_bind, Option.bind_some]; rfl⟩
  obtain ⟨_, e₂⟩ : ∃ fs, (ts.mapM fun t => Spec.free_table t) = some fs := mapM_there fun t m => by
    obtain ⟨tt, e⟩ := t
    obtain ⟨f, h⟩ := expr_there (ht _ m)
    exact ⟨_, by simp only [Spec.free_table, show Spec.free_expr e = _ from h, Option.bind_eq_bind, Option.bind_some]; rfl⟩
  obtain ⟨_, e₃⟩ : ∃ fs, (es.mapM fun e => Spec.free_elem e) = some fs := mapM_there fun e m => by
    obtain ⟨rt, exs, mode⟩ := e
    obtain ⟨a, b⟩ := he _ m
    obtain ⟨_, h⟩ := mapM_there (f := fun ex => Spec.free_expr ex) fun ex mem => expr_there (a ex mem)
    obtain ⟨_, h'⟩ : ∃ f, Spec.free_elemmode mode = some f := by
      cases mode with
      | ACTIVE x o => obtain ⟨f, h⟩ := expr_there (b x o rfl); exact ⟨_, by simp only [Spec.free_elemmode, h, Option.bind_eq_bind, Option.bind_some]; rfl⟩
      | PASSIVE | DECLARE => exact ⟨_, rfl⟩
    exact ⟨_, by simp only [Spec.free_elem, show (exs.mapM fun ex => Spec.free_expr ex) = some _ from h, h', Option.bind_eq_bind, Option.bind_some]; rfl⟩
  exact ⟨_, by simp only [Spec.funcidx_nonfuncs, Spec.funcidx_module, Spec.free_module, e₁, e₂, e₃, List.mapM_nil, Option.bind_eq_bind, Option.bind_some, Option.pure_def]; rfl⟩

end Wasm.Validation
