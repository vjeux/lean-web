import Wasm.Steps.Alone
import Wasm.Steps.Constants
import Wasm.Steps.Invoke

/-!
# What a module has of its own in the store

The source allocates one thing after the other, and the machine all of a kind at once. Both say the same (spec 016 FR16).
-/

namespace Wasm.Machine

open Steps Types Validation

variable {H : Host} {P : Profile}

/-! ## The source's functions, all at once -/

theorem concat_eq {α : Type} : ∀ xss : List (List α), Spec.concat_ xss = xss.flatten
  | [] => rfl
  | xs :: xss => by simp only [Spec.concat_, concat_eq xss, List.flatten_cons]

theorem from_succ (k n : Nat) : List.range' k (n + 1) = k :: List.range' (k + 1) n := by rw [List.range'_succ]

theorem alloctags_eq : ∀ (tts : List TagType) (s : Wasm.Store), Spec.alloctags s tts = ({ s with TAGS := s.TAGS ++ tts.map (⟨·⟩) }, List.range' s.TAGS.length tts.length)
  | [], s => by simp [Spec.alloctags]
  | t :: ts, s => by
    simp only [Spec.alloctags, Spec.alloctag, alloctags_eq ts, List.length_append, List.length_cons, List.length_nil, List.map_cons, List.append_assoc, List.cons_append, List.nil_append, from_succ]

theorem allocglobals_eq : ∀ (gts : List GlobalType) (vals : List Val) (s : Wasm.Store), Spec.allocglobals s gts vals =
    if gts.length = vals.length then some ({ s with GLOBALS := s.GLOBALS ++ (gts.zip vals).map fun (gt, v) => ⟨gt, v⟩ }, List.range' s.GLOBALS.length gts.length) else none
  | [], [], s => by simp [Spec.allocglobals]
  | [], _ :: _, s => by simp [Spec.allocglobals]
  | _ :: _, [], s => by simp [Spec.allocglobals]
  | gt :: gts, v :: vs, s => by
    simp only [Spec.allocglobals, Spec.allocglobal, allocglobals_eq gts, List.length_cons, Nat.add_right_cancel_iff]
    by_cases h : gts.length = vs.length
    · simp only [h, ite_true, Option.bind_eq_bind, Option.bind_some, List.length_append, List.length_cons, List.length_nil, List.zip_cons_cons, List.map_cons, List.append_assoc, List.cons_append, List.nil_append, from_succ]
    · simp only [h, ite_false]; rfl

/-- A new memory that nobody shares. -/
def newMem (mt : MemType) : MemInst := ⟨mt, List.replicate (mt.limits.u64.toNat * 65536) 0⟩

theorem allocmems_eq : ∀ (mts : List MemType) (s : Wasm.Store), (∀ mt ∈ mts, mt.share? = none) → Spec.allocmems s mts = ({ s with MEMS := s.MEMS ++ mts.map newMem }, List.range' s.MEMS.length mts.length)
  | [], s, _ => by simp [Spec.allocmems]
  | mt :: mts, s, h => by
    obtain ⟨at_, ⟨i, j?⟩, share?⟩ := mt
    obtain rfl : share? = none := h _ (.head _)
    simp only [Spec.allocmems, Spec.allocmem, allocmems_eq mts _ fun mt m => h mt (.tail _ m), List.length_append, List.length_cons, List.length_nil, List.map_cons, List.append_assoc, List.cons_append, List.nil_append, from_succ]
    rfl

theorem alloctables_eq : ∀ (tts : List TableType) (refs : List Ref) (s : Wasm.Store), Spec.alloctables s tts refs =
    if tts.length = refs.length then some ({ s with TABLES := s.TABLES ++ (tts.zip refs).map fun (tt, r) => ⟨tt, List.replicate tt.limits.u64.toNat r⟩ }, List.range' s.TABLES.length tts.length) else none
  | [], [], s => by simp [Spec.alloctables]
  | [], _ :: _, s => by simp [Spec.alloctables]
  | _ :: _, [], s => by simp [Spec.alloctables]
  | tt :: tts, r :: rs, s => by
    obtain ⟨at_, ⟨i, j?⟩, rt⟩ := tt
    simp only [Spec.alloctables, Spec.alloctable, alloctables_eq tts, List.length_cons, Nat.add_right_cancel_iff]
    by_cases h : tts.length = rs.length
    · simp only [h, ite_true, Option.bind_eq_bind, Option.bind_some, List.length_append, List.length_cons, List.length_nil, List.zip_cons_cons, List.map_cons, List.append_assoc, List.cons_append, List.nil_append, from_succ]
    · simp only [h, ite_false]; rfl

theorem allocdatas_eq : ∀ (bss : List (List Byte)) (s : Wasm.Store), Spec.allocdatas s (List.replicate bss.length .OK) bss = some ({ s with DATAS := s.DATAS ++ bss.map (⟨·⟩) }, List.range' s.DATAS.length bss.length)
  | [], s => by simp [Spec.allocdatas]
  | bs :: bss, s => by
    simp only [List.length_cons, List.replicate_succ, Spec.allocdatas, Spec.allocdata, allocdatas_eq bss, Option.bind_eq_bind, Option.bind_some, List.length_append, List.length_nil, List.map_cons, List.append_assoc, List.cons_append, List.nil_append,
      from_succ]

theorem allocelems_eq : ∀ (rts : List RefType) (rss : List (List Ref)) (s : Wasm.Store), Spec.allocelems s rts rss =
    if rts.length = rss.length then some ({ s with ELEMS := s.ELEMS ++ (rts.zip rss).map fun (rt, rs) => ⟨rt, rs⟩ }, List.range' s.ELEMS.length rts.length) else none
  | [], [], s => by simp [Spec.allocelems]
  | [], _ :: _, s => by simp [Spec.allocelems]
  | _ :: _, [], s => by simp [Spec.allocelems]
  | rt :: rts, rs :: rss, s => by
    simp only [Spec.allocelems, Spec.allocelem, allocelems_eq rts, List.length_cons, Nat.add_right_cancel_iff]
    by_cases h : rts.length = rss.length
    · simp only [h, ite_true, Option.bind_eq_bind, Option.bind_some, List.length_append, List.length_cons, List.length_nil, List.zip_cons_cons, List.map_cons, List.append_assoc, List.cons_append, List.nil_append, from_succ]
    · simp only [h, ite_false]; rfl

theorem allocfuncs_eq (mi : ModuleInst) : ∀ (dts : List DefType) (codes : List FuncCode) (s : Wasm.Store), dts.length = codes.length → Spec.allocfuncs s dts codes (List.replicate codes.length mi) =
    some ({ s with FUNCS := s.FUNCS ++ (dts.zip codes).map fun (dt, code) => ⟨dt, mi, code⟩ }, List.range' s.FUNCS.length dts.length)
  | [], [], s, _ => by simp [Spec.allocfuncs]
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | dt :: dts, code :: codes, s, h => by
    have h : dts.length = codes.length := by simpa using h
    simp only [List.length_cons, List.replicate_succ, Spec.allocfuncs, Spec.allocfunc, allocfuncs_eq mi dts codes _ h, Option.bind_eq_bind, Option.bind_some, List.length_append, List.length_nil, List.zip_cons_cons, List.map_cons, List.append_assoc,
      List.cons_append, List.nil_append, from_succ]

/-! ## The types of a module -/

theorem alloc_last (types : List TypeDef) (t : TypeDef) : Spec.alloctypes (types ++ [t]) = (Spec.alloctypes types).bind fun cs => (uN.mk? 32 cs.length).bind fun x => (Spec.rolldt x t.rectype).bind fun ds => (Spec.subst_all_deftypes ds (cs.map DefType.toTypeUse)).bind fun ds => some (cs ++ ds) := by
  unfold Spec.alloctypes
  rw [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
  simp only [Spec.alloctypes_rev, Option.bind_eq_bind]

/-- What the source has of the types of a module, group by group, is what validation and the machine have: their closures. -/
theorem alloctypes_from : ∀ (types : List TypeDef) {C : Wasm.Context} {cs dts : List DefType} (before : List TypeDef), Typed C cs → Spec.alloctypes before = some cs → Spec.Types_ok C types dts → TypesAsWritten types →
    ∃ cs', Typed { C with TYPES := C.TYPES ++ dts } cs' ∧ Spec.alloctypes (before ++ types) = some cs'
  | [], C, cs, dts, before, h, e, ok, _ => by
    cases ok
    have : { C with TYPES := C.TYPES ++ [] } = C := by simp
    exact ⟨cs, by rw [this]; exact h, by rw [List.append_nil]; exact e⟩
  | .TYPE (.REC sts) :: types, C, cs, dts, before, h, e, ok, w => by
    generalize e' : TypeDef.TYPE (.REC sts) :: types = all at ok
    cases ok with
    | empty => cases e'
    | @cons _ _ _ dts₁ dts₂ one rest =>
      cases e'
      have syn : ∀ f tus ct, SubType.SUB f tus ct ∈ sts → ct.Every SyntaxOnly := fun f tus ct m => w sts (by simp) f tus ct m
      obtain ⟨_, less, _⟩ := group_of_ok h one syn
      obtain ⟨rfl, small, group⟩ := typed_group h one syn
      have len : cs.length = C.TYPES.length := by rw [h.closed.each]; simp
      have next_ : Spec.alloctypes (before ++ [.TYPE (.REC sts)]) = some (closures' C.TYPES.length sts cs) := by
        have l : cs.length < 2 ^ 32 := by omega
        have at_ : (BitVec.ofNat 32 cs.length).toNat = cs.length := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt l]
        have x : uN.mk? 32 cs.length = some (BitVec.ofNat 32 cs.length) := uN.mk?_eq_some.mpr at_
        rw [alloc_last, e]
        simp only [Option.bind_some, x]
        rw [rolldt_eq, at_, ite_eq_left (.inr (by omega)), Option.bind_some, subst_all_eq (by omega), Option.bind_some, len]
        rfl
      obtain ⟨cs', typed, same⟩ := alloctypes_from _ (before ++ [.TYPE (.REC sts)]) (group { C with TYPES := C.TYPES ++ defined C.TYPES.length sts } rfl h.alone) next_ rest fun sts m => w sts (by simp at m ⊢; exact .inr m)
      exact ⟨cs', by simpa [List.append_assoc] using typed, by simpa using same⟩

/-- What the machine makes of the types of a valid module, and that the source has the same. -/
theorem types_of {m : Module} {dts : List DefType} (w : TypesWritten m.types) (ok : Spec.Types_ok (withTypes []) m.types dts) :
    ∃ cs shapes, Spec.alloctypes m.types = some cs ∧ typesOf m = some (cs.toArray, shapes) ∧ Ready (withTypes dts) cs ∧ TypesOf { types := cs.toArray, shapes := shapes } := by
  have syn : TypesAsWritten m.types := fun sts mem f tus ct m' => (w sts mem _ m').2.1.imp fun _ h => h.1
  have start : Typed (withTypes []) [] := typed_empty rfl rfl
  obtain ⟨cs, typed, run⟩ := typed_types m.types start ok syn
  obtain ⟨cs', typed', run'⟩ := alloctypes_from m.types [] start rfl ok syn
  have same : { withTypes [] with TYPES := (withTypes []).TYPES ++ dts } = withTypes dts := rfl
  rw [same] at typed typed'
  obtain ⟨cs₂, _, _, _, s⟩ := types_there w ok
  have r := s.ready
  cases Option.some.inj (r.closed.clos.symm.trans typed.closed.clos)
  cases Option.some.inj (typed'.closed.clos.symm.trans typed.closed.clos)
  have each : ∀ (x : Nat) (dt : DefType), cs[x]? = some dt → ClosedHeap dt.toHeapType ∧ ∃ ct, expand dt = some ct := by
    intro x dt e
    rw [r.closed.each, List.getElem?_map] at e
    obtain ⟨d, at_, rfl⟩ := Option.map_eq_some_iff.mp e
    have g := good_def r (x := x) at_
    obtain ⟨ct, ex, _⟩ := s.shapes x d at_
    have ex := expand_subst (closes r.valid r.closed r.alone) ex
    exact ⟨def_subst d (closing cs) ▸ closed_alone r g.1 g.2, _, expand_iff.mp ex⟩
  obtain ⟨shapes, e, all⟩ : ∃ shapes : List CompType, cs.mapM expand = some shapes ∧ ∀ x : Nat, shapes[x]? = (cs[x]?).bind expand := by
    have : ∀ cs : List DefType, (∀ dt ∈ cs, ∃ ct, expand dt = some ct) → ∃ shapes : List CompType, cs.mapM expand = some shapes ∧ ∀ x : Nat, shapes[x]? = (cs[x]?).bind expand := by
      intro cs h
      induction cs with
      | nil => exact ⟨[], rfl, fun x => by simp⟩
      | cons d ds ih =>
        obtain ⟨ct, e⟩ := h d (.head _)
        obtain ⟨cts, es, all⟩ := ih fun dt m => h dt (.tail _ m)
        refine ⟨ct :: cts, by rw [List.mapM_cons, e, es]; rfl, fun x => ?_⟩
        cases x with
        | zero => exact e.symm
        | succ x => exact all x
    exact this cs fun dt m => by obtain ⟨x, e⟩ := List.getElem?_of_mem m; exact (each x dt e).2
  refine ⟨cs, shapes.toArray, run', ?_, r, ⟨by simpa using r.closed.small, fun x dt e => (each x dt (by simpa using e)).1, fun x => by simpa using all x⟩⟩
  have first : (m.types.foldlM (init := #[]) fun ts t => Types.addType ts t.rectype) = some cs.toArray := run
  unfold typesOf
  simp only [Option.bind_eq_bind, first, Option.bind_some]
  rw [List.mapM_toArray, e]; rfl

/-! ## The values that are found first -/

theorem bind_ok {α β : Type} {x : Except LinkError α} {f : α → Except LinkError β} {b : β} : (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error _ => exact ⟨fun h => (by cases h), fun ⟨_, h, _⟩ => (by cases h)⟩
  | ok a => exact ⟨fun h => ⟨a, rfl, h⟩, fun ⟨_, h, h'⟩ => (by cases h; exact h')⟩

/-- One global more in the store: what the theorems ask stays so, if its type is one that is written in a module. -/
theorem StoreKept.pushGlobal {s : Store} (k : StoreKept s) (g : GlobalInst) (h : g.TYPE.valtype.Every Named) : StoreKept { s with globals := s.globals.push g } := by
  refine k.change rfl rfl k.types.structs k.types.arrays k.alone ⟨k.externs.tags, fun a g' e => ?_, k.externs.tables⟩
  have e : (s.globals.push g)[a]? = some g' := e
  rw [Array.getElem?_push] at e
  split at e
  · cases e; exact h
  · exact k.externs.globals a g' e

theorem named_written {t : ValType} (w : t.Every WrittenHeap) : t.Every Named := w.imp fun _ h => h.1.imp closed_abstract id

/-- With one global more, by its address. -/
def Instance.withGlobal (home : Instance) (a : Nat) : Instance := { home with globals := home.globals.push a }

theorem state_global (s : Store) (home : Instance) (g : GlobalInst) : stateOf { s with globals := s.globals.push g } (home.withGlobal s.globals.size) =
    ⟨{ s.spec with GLOBALS := s.spec.GLOBALS ++ [g] }, { LOCALS := [], MODULE := { home.spec with GLOBALS := home.spec.GLOBALS ++ [s.spec.GLOBALS.length] } }⟩ := by
  simp [stateOf, Store.spec, Instance.spec, Instance.withGlobal]

/-- One value for each global, behind those that are there. -/
theorem globals_more : ∀ (gs : List Global) {s s' : Store} {home home' : Instance} {vs vs' : Array Val}, gs.foldlM (globalValue P) (s, home, vs) = .ok (s', home', vs') → ∃ more : List Val, vs' = vs ++ more.toArray ∧ more.length = gs.length
  | [], s, s', home, home', vs, vs', h => by
    have h : (Except.ok (s, home, vs) : Except LinkError _) = .ok (s', home', vs') := h
    cases h; exact ⟨[], by simp, rfl⟩
  | g :: gs, s, s', home, home', vs, vs', h => by
    rw [List.foldlM_cons] at h
    obtain ⟨_, e₁, e₂⟩ := bind_ok.mp h
    obtain ⟨⟨s₃, v⟩, run, e₁⟩ := bind_ok.mp e₁
    cases e₁
    obtain ⟨more, rfl, l⟩ := globals_more gs e₂
    exact ⟨v :: more, by simp, by simp [l]⟩

/-- spec 016 FR16: **the values of a module's globals**, each with those before it in the store, as `$evalglobals` finds them. -/
theorem globals_spec (u : P.pages = none ∧ P.entries = none) : ∀ (gs : List Global) {s : Store} (_ : StoreKept s) {home : Instance} (_ : TypesOf home) (_ : ∀ g ∈ gs, ConstantCode g.expr ∧ g.globaltype.valtype.Every WrittenHeap) (vs : Array Val) (out : State × List Val),
    Spec.evalglobals H P.choices (stateOf s home) (gs.map (·.globaltype)) (gs.map (·.expr)) out ↔
      ∃ s' home' more, gs.foldlM (globalValue P) (s, home, vs) = .ok (s', home', vs ++ more.toArray) ∧ StoreKept s' ∧ TypesOf home' ∧ out = (stateOf s' home', more)
  | [], s, k, home, t, _, vs, out => by
    constructor
    · intro h
      generalize e : ([] : List Global).map (·.globaltype) = a at h
      generalize e' : ([] : List Global).map (·.expr) = b at h
      cases h with
      | clause_1 => exact ⟨s, home, [], by simp; rfl, k, t, rfl⟩
      | clause_2 => cases e
    · rintro ⟨s', home', more, e, _, _, rfl⟩
      have e : (Except.ok (s, home, vs) : Except LinkError _) = .ok (s', home', vs ++ more.toArray) := e
      obtain ⟨e₁, e₂, e₃⟩ : s = s' ∧ home = home' ∧ vs = vs ++ more.toArray := by simpa only [Except.ok.injEq, Prod.mk.injEq] using e
      subst e₁; subst e₂
      obtain rfl : more = [] := by simpa using congrArg Array.size e₃
      exact .clause_1
  | g :: gs, s, k, home, t, w, vs, out => by
    obtain ⟨wg, ww⟩ := w g (.head _)
    have one := constant_spec (H := H) (P := P) u k t wg
    have t' (a : Nat) : TypesOf (home.withGlobal a) := ⟨t.small, t.closed, t.shapes⟩
    have rest {s₃ : Store} (k₃ : StoreKept s₃) (v : Val) := globals_spec u gs (k₃.pushGlobal ⟨g.globaltype, v⟩ (named_written ww)) (t' s₃.globals.size) (fun g m => w g (.tail _ m)) (vs.push v)
    rw [List.foldlM_cons]
    constructor
    · intro h
      generalize e₁ : (g :: gs).map (·.globaltype) = a at h
      generalize e₂ : (g :: gs).map (·.expr) = b at h
      cases h with
      | clause_1 => cases e₁
      | @clause_2 _ gt gts ex exs z'' v more z' s₁ f s₂ a' out' ev st al r eq =>
        cases e₁; cases e₂
        obtain ⟨s₃, run, zs⟩ := (one z' v).mp ev
        have k₃ := constant_kept u k t wg run
        have st := zs.symm.trans st
        cases st
        cases al
        rw [show (State.mk { s₃.spec with GLOBALS := s₃.spec.GLOBALS ++ [{ TYPE := g.globaltype, VALUE := v }] } _) = _ from (state_global s₃ home ⟨g.globaltype, v⟩).symm] at r
        obtain ⟨s', home', more', e, k', th, rfl⟩ := (rest k₃ v _).mp r
        cases eq
        refine ⟨s', home', v :: more, bind_ok.mpr ⟨_, bind_ok.mpr ⟨_, run, rfl⟩, ?_⟩, k', th, rfl⟩
        exact e.trans (by simp)
    · rintro ⟨s', home', more, e, k', th, rfl⟩
      obtain ⟨_, e₁, e₂⟩ := bind_ok.mp e
      obtain ⟨⟨s₃, v⟩, run, e₁⟩ := bind_ok.mp e₁
      cases e₁
      obtain ⟨more', same, _⟩ := globals_more gs e₂
      obtain rfl : more = v :: more' := by
        have := congrArg Array.toList same
        simpa using this
      have k₃ := constant_kept u k t wg run
      have ev := (one (stateOf s₃ home) v).mpr ⟨s₃, run, rfl⟩
      refine .clause_2 (val's := more') ev rfl rfl ?_ rfl
      have := (rest k₃ v (stateOf s' home', more')).mpr ⟨s', home', more', e₂.trans (by simp), k', th, rfl⟩
      rw [state_global] at this; exact this

/-- What is left of the store and the instance is as good as before. -/
theorem globals_kept (u : P.pages = none ∧ P.entries = none) : ∀ (gs : List Global) {s s' : Store} {home home' : Instance} {vs vs' : Array Val}, StoreKept s → TypesOf home → (∀ g ∈ gs, ConstantCode g.expr ∧ g.globaltype.valtype.Every WrittenHeap) →
    gs.foldlM (globalValue P) (s, home, vs) = .ok (s', home', vs') → StoreKept s' ∧ TypesOf home'
  | [], s, s', home, home', vs, vs', k, t, _, h => by
    have h : (Except.ok (s, home, vs) : Except LinkError _) = .ok (s', home', vs') := h
    cases h; exact ⟨k, t⟩
  | g :: gs, s, s', home, home', vs, vs', k, t, w, h => by
    rw [List.foldlM_cons] at h
    obtain ⟨_, e₁, e₂⟩ := bind_ok.mp h
    obtain ⟨⟨s₃, v⟩, run, e₁⟩ := bind_ok.mp e₁
    cases e₁
    obtain ⟨wg, ww⟩ := w g (.head _)
    have t' : TypesOf (home.withGlobal s₃.globals.size) := ⟨t.small, t.closed, t.shapes⟩
    exact globals_kept u gs ((constant_kept u k t wg run).pushGlobal ⟨g.globaltype, v⟩ (named_written ww)) t' (fun g m => w g (.tail _ m)) e₂

/-- One reference for each expression, behind those that are there, and a store that is as good. -/
theorem refs_more (u : P.pages = none ∧ P.entries = none) {home : Instance} (t : TypesOf home) : ∀ (es : List Expr) {s s' : Store} {rs rs' : Array Ref}, StoreKept s → (∀ e ∈ es, ConstantCode e) → es.foldlM (refValue P home) (s, rs) = .ok (s', rs') →
    ∃ more : List Ref, rs' = rs ++ more.toArray ∧ more.length = es.length ∧ StoreKept s'
  | [], s, s', rs, rs', k, _, h => by
    have h : (Except.ok (s, rs) : Except LinkError _) = .ok (s', rs') := h
    cases h; exact ⟨[], by simp, rfl, k⟩
  | e :: es, s, s', rs, rs', k, w, h => by
    rw [List.foldlM_cons] at h
    obtain ⟨_, e₁, e₂⟩ := bind_ok.mp h
    obtain ⟨⟨s₃, v⟩, run, e₁⟩ := bind_ok.mp e₁
    obtain ⟨r, _, e₁⟩ := bind_ok.mp e₁
    cases e₁
    obtain ⟨more, rfl, l, k'⟩ := refs_more u t es (constant_kept u k t (w e (.head _)) run) (fun e m => w e (.tail _ m)) e₂
    exact ⟨r :: more, by simp, by simp [l], k'⟩

theorem given_ok {α : Type} {what : String} {o : Option α} {a : α} : given what o = .ok a ↔ o = some a := by cases o <;> simp [given]

/-- spec 016 FR16: **the references of tables and segments**, as `$evalexprs` finds them. -/
theorem refs_spec (u : P.pages = none ∧ P.entries = none) {home : Instance} (t : TypesOf home) : ∀ (es : List Expr) {s : Store} (_ : StoreKept s) (_ : ∀ e ∈ es, ConstantCode e) (rs : Array Ref) (out : State × List Ref),
    Spec.evalexprs H P.choices (stateOf s home) es out ↔ ∃ s' more, es.foldlM (refValue P home) (s, rs) = .ok (s', rs ++ more.toArray) ∧ out = (stateOf s' home, more)
  | [], s, k, _, rs, out => by
    constructor
    · intro h
      generalize e : ([] : List Expr) = a at h
      cases h with
      | clause_1 => exact ⟨s, [], by simp; rfl, rfl⟩
      | clause_2 => cases e
    · rintro ⟨s', more, e, rfl⟩
      have e : (Except.ok (s, rs) : Except LinkError _) = .ok (s', rs ++ more.toArray) := e
      obtain ⟨e₁, e₃⟩ : s = s' ∧ rs = rs ++ more.toArray := by simpa only [Except.ok.injEq, Prod.mk.injEq] using e
      subst e₁
      obtain rfl : more = [] := by simpa using congrArg Array.size e₃
      exact .clause_1
  | e :: es, s, k, w, rs, out => by
    have we := w e (.head _)
    have one := constant_spec (H := H) (P := P) u k t we
    have rest {s₃ : Store} (k₃ : StoreKept s₃) (r : Ref) := refs_spec u t es k₃ (fun e m => w e (.tail _ m)) (rs.push r)
    rw [List.foldlM_cons]
    constructor
    · intro h
      generalize e₁ : e :: es = a at h
      cases h with
      | clause_1 => cases e₁
      | @clause_2 _ ex exs z'' r more z' out' ev r' eq =>
        cases e₁
        obtain ⟨s₃, run, rfl⟩ := (one z' r.toVal).mp ev
        obtain ⟨s', more', e, rfl⟩ := (rest (constant_kept u k t we run) r _).mp r'
        cases eq
        refine ⟨s', r :: more, bind_ok.mpr ⟨_, bind_ok.mpr ⟨_, run, bind_ok.mpr ⟨r, given_ok.mpr (ref?_toVal r), rfl⟩⟩, ?_⟩, rfl⟩
        exact e.trans (by simp)
    · rintro ⟨s', more, e₀, rfl⟩
      obtain ⟨_, e₁, e₂⟩ := bind_ok.mp e₀
      obtain ⟨⟨s₃, v⟩, run, e₁⟩ := bind_ok.mp e₁
      obtain ⟨r, e₃, e₁⟩ := bind_ok.mp e₁
      cases e₁
      have k₃ := constant_kept u k t we run
      obtain ⟨more', same, _, _⟩ := refs_more u t es k₃ (fun e m => w e (.tail _ m)) e₂
      obtain rfl : more = r :: more' := by simpa using congrArg Array.toList same
      obtain rfl := ref?_some (given_ok.mp e₃)
      exact .clause_2 (ref's := more') ((one (stateOf s₃ home) r.toVal).mpr ⟨s₃, run, rfl⟩) ((rest k₃ r (stateOf s' home, more')).mpr ⟨s', more', e₂.trans (by simp), rfl⟩) rfl

theorem refValues_ok (u : P.pages = none ∧ P.entries = none) {home : Instance} (t : TypesOf home) {es : List Expr} {s : Store} (k : StoreKept s) (w : ∀ e ∈ es, ConstantCode e) (out : State × List Ref) :
    Spec.evalexprs H P.choices (stateOf s home) es out ↔ ∃ s' rs, refValues P s home es = .ok (s', rs) ∧ out = (stateOf s' home, rs.toList) := by
  rw [refs_spec (H := H) u t es k w (Array.emptyWithCapacity es.length) out]
  constructor
  · rintro ⟨s', more, e, rfl⟩; exact ⟨s', _, e, by simp⟩
  · rintro ⟨s', rs, e, rfl⟩; exact ⟨s', rs.toList, by rw [show es.foldlM (refValue P home) (s, Array.emptyWithCapacity es.length) = _ from e]; simp, rfl⟩

/-- One array for each segment. -/
theorem segments_more (u : P.pages = none ∧ P.entries = none) {home : Instance} (t : TypesOf home) : ∀ (ess : List (List Expr)) {s s' : Store} {rss rss' : Array (Array Ref)}, StoreKept s → (∀ es ∈ ess, ∀ e ∈ es, ConstantCode e) →
    ess.foldlM (segmentValue P home) (s, rss) = .ok (s', rss') → ∃ more : List (Array Ref), rss' = rss ++ more.toArray ∧ more.length = ess.length ∧ StoreKept s'
  | [], s, s', rss, rss', k, _, h => by
    have h : (Except.ok (s, rss) : Except LinkError _) = .ok (s', rss') := h
    cases h; exact ⟨[], by simp, rfl, k⟩
  | es :: ess, s, s', rss, rss', k, w, h => by
    rw [List.foldlM_cons] at h
    obtain ⟨_, e₁, e₂⟩ := bind_ok.mp h
    obtain ⟨⟨s₃, rs⟩, run, e₁⟩ := bind_ok.mp e₁
    cases e₁
    obtain ⟨_, _, _, k₃⟩ := refs_more u t es k (w es (.head _)) run
    obtain ⟨more, rfl, l, k'⟩ := segments_more u t ess k₃ (fun es m => w es (.tail _ m)) e₂
    exact ⟨rs :: more, by simp, by simp [l], k'⟩

/-- spec 016 FR16: the same of all element segments, as `$evalexprss` finds them. -/
theorem segments_spec (u : P.pages = none ∧ P.entries = none) {home : Instance} (t : TypesOf home) : ∀ (ess : List (List Expr)) {s : Store} (_ : StoreKept s) (_ : ∀ es ∈ ess, ∀ e ∈ es, ConstantCode e) (rss : Array (Array Ref)) (out : State × List (List Ref)),
    Spec.evalexprss H P.choices (stateOf s home) ess out ↔ ∃ (s' : Store) (more : List (Array Ref)), ess.foldlM (segmentValue P home) (s, rss) = .ok (s', rss ++ more.toArray) ∧ out = (stateOf s' home, more.map Array.toList)
  | [], s, k, _, rss, out => by
    constructor
    · intro h
      generalize e : ([] : List (List Expr)) = a at h
      cases h with
      | clause_1 => exact ⟨s, [], by simp; rfl, rfl⟩
      | clause_2 => cases e
    · rintro ⟨s', more, e, rfl⟩
      have e : (Except.ok (s, rss) : Except LinkError _) = .ok (s', rss ++ more.toArray) := e
      obtain ⟨e₁, e₃⟩ : s = s' ∧ rss = rss ++ more.toArray := by simpa only [Except.ok.injEq, Prod.mk.injEq] using e
      subst e₁
      obtain rfl : more = [] := by simpa using congrArg Array.size e₃
      exact .clause_1
  | es :: ess, s, k, w, rss, out => by
    have we := w es (.head _)
    have one := refValues_ok (H := H) (P := P) u t k we
    have rest {s₃ : Store} (k₃ : StoreKept s₃) (rs : Array Ref) := segments_spec u t ess k₃ (fun es m => w es (.tail _ m)) (rss.push rs)
    rw [List.foldlM_cons]
    constructor
    · intro h
      generalize e₁ : es :: ess = a at h
      cases h with
      | clause_1 => cases e₁
      | @clause_2 _ ex exs z'' rs more z' out₁ out' ev eq r' eq' =>
        cases e₁
        obtain ⟨s₃, rs', run, rfl⟩ := (one _).mp ev
        cases eq
        obtain ⟨_, _, _, k₃⟩ := refs_more u t es k we run
        obtain ⟨s', more', e, rfl⟩ := (rest k₃ rs' _).mp r'
        cases eq'
        refine ⟨s', rs' :: more', bind_ok.mpr ⟨_, bind_ok.mpr ⟨_, run, rfl⟩, ?_⟩, rfl⟩
        exact e.trans (by simp)
    · rintro ⟨s', more, e₀, rfl⟩
      obtain ⟨_, e₁, e₂⟩ := bind_ok.mp e₀
      obtain ⟨⟨s₃, rs⟩, run, e₁⟩ := bind_ok.mp e₁
      cases e₁
      obtain ⟨_, _, _, k₃⟩ := refs_more u t es k we run
      obtain ⟨more', same, _, _⟩ := segments_more u t ess k₃ (fun es m => w es (.tail _ m)) e₂
      obtain rfl : more = rs :: more' := by simpa using congrArg Array.toList same
      exact .clause_2 (refs := rs.toList) (ref'ss := more'.map Array.toList) ((one _).mpr ⟨s₃, rs, run, rfl⟩) rfl ((rest k₃ rs (stateOf s' home, more'.map Array.toList)).mpr ⟨s', more', e₂.trans (by simp), rfl⟩) rfl

/-! ## The instance -/

/-- The addresses of imports, of each kind in their order. -/
theorem importing_eq : ∀ (xs : List ExternAddr) (home : Instance), importing home xs = { home with
    tags := home.tags ++ (Spec.tagsxa xs).toArray, globals := home.globals ++ (Spec.globalsxa xs).toArray, mems := home.mems ++ (Spec.memsxa xs).toArray,
    tables := home.tables ++ (Spec.tablesxa xs).toArray, funcs := home.funcs ++ (Spec.funcsxa xs).toArray }
  | [], home => by simp [importing, Spec.tagsxa, Spec.globalsxa, Spec.memsxa, Spec.tablesxa, Spec.funcsxa]
  | x :: xs, home => by
    unfold importing
    rw [importing_eq xs]
    cases x <;> simp [Spec.tagsxa, Spec.globalsxa, Spec.memsxa, Spec.tablesxa, Spec.funcsxa]

/-- An export names an address of the instance. -/
theorem allocexport_eq (home : Instance) (e : Export) : Spec.allocexport home.spec e = exportOf home e := by
  obtain ⟨n, x⟩ := e
  cases x with
  | TAG x => simp only [Spec.allocexport, exportOf, Instance.spec, Array.getElem?_toList, Option.bind_eq_bind]; cases home.tags[x.toNat]? <;> rfl
  | GLOBAL x => simp only [Spec.allocexport, exportOf, Instance.spec, Array.getElem?_toList, Option.bind_eq_bind]; cases home.globals[x.toNat]? <;> rfl
  | MEM x => simp only [Spec.allocexport, exportOf, Instance.spec, Array.getElem?_toList, Option.bind_eq_bind]; cases home.mems[x.toNat]? <;> rfl
  | TABLE x => simp only [Spec.allocexport, exportOf, Instance.spec, Array.getElem?_toList, Option.bind_eq_bind]; cases home.tables[x.toNat]? <;> rfl
  | FUNC x => simp only [Spec.allocexport, exportOf, Instance.spec, Array.getElem?_toList, Option.bind_eq_bind]; cases home.funcs[x.toNat]? <;> rfl

theorem closing_tag (cs : List DefType) (small : cs.length ≤ 2 ^ 32) (tu : TagType) : Spec.subst_all_tagtype tu (cs.map DefType.toTypeUse) = some (tu.subst (closing cs)) :=
  subst_all_any (g := fun σ => tu.subst σ) (fun _ _ h => subst_typeuse_eq tu h) small

theorem closing_global (cs : List DefType) (small : cs.length ≤ 2 ^ 32) (gt : GlobalType) : Spec.subst_all_globaltype gt (cs.map DefType.toTypeUse) = some ⟨gt.mut?, gt.valtype.subst (closing cs)⟩ :=
  subst_all_any (g := fun σ => GlobalType.mk gt.mut? (gt.valtype.subst σ)) (fun _ _ h => by obtain ⟨m, t⟩ := gt; simp only [Spec.subst_globaltype, subst_valtype_eq t h, Option.bind_eq_bind, Option.bind_some]) small

theorem closing_mem (cs : List DefType) (small : cs.length ≤ 2 ^ 32) (mt : MemType) : Spec.subst_all_memtype mt (cs.map DefType.toTypeUse) = some mt :=
  subst_all_any (f := fun tvs tus => some (Spec.subst_memtype mt tvs tus)) (g := fun _ => mt) (fun _ _ _ => by obtain ⟨a, l, s⟩ := mt; rfl) small

theorem closing_ref (cs : List DefType) (small : cs.length ≤ 2 ^ 32) (rt : RefType) : Spec.subst_all_reftype rt (cs.map DefType.toTypeUse) = some ⟨rt.null?, rt.heaptype.subst (closing cs)⟩ :=
  subst_all_any (g := fun σ => RefType.REF rt.null? (rt.heaptype.subst σ)) (fun _ _ h => by obtain ⟨n, ht⟩ := rt; simp only [Spec.subst_reftype, subst_heaptype_eq ht h, Option.bind_eq_bind, Option.bind_some]) small

theorem closing_table (cs : List DefType) (small : cs.length ≤ 2 ^ 32) (tt : TableType) :
    Spec.subst_all_tabletype tt (cs.map DefType.toTypeUse) = some ⟨tt.addrtype, tt.limits, ⟨tt.reftype.null?, tt.reftype.heaptype.subst (closing cs)⟩⟩ :=
  subst_all_any (g := fun σ => TableType.mk tt.addrtype tt.limits ⟨tt.reftype.null?, tt.reftype.heaptype.subst σ⟩)
    (fun _ _ h => by obtain ⟨a, l, ⟨n, ht⟩⟩ := tt; simp only [Spec.subst_tabletype, Spec.subst_reftype, subst_heaptype_eq ht h, Option.bind_eq_bind, Option.bind_some]) small

/-! ## What a valid module brings along -/

/-- What the allocation of a module rests on: its types can be closed, and then they are valid on their own, its functions have function types, its constant expressions are constant, no memory is shared and no function has a fence. -/
structure Sane (m : Module) (cs : List DefType) (shapes : Array CompType) : Prop where
  small : cs.length ≤ 2 ^ 32
  own : TypesOf { types := cs.toArray, shapes := shapes }
  tags : ∀ t ∈ m.tags, ∃ d : DefType, closeUse cs.toArray t.tagtype = some d ∧ d.toTypeUse = t.tagtype.subst (closing cs) ∧ ClosedHeap d.toHeapType
  globals : ∀ g ∈ m.globals, closeGlobal cs.toArray g.globaltype = some ⟨g.globaltype.mut?, g.globaltype.valtype.subst (closing cs)⟩ ∧ (g.globaltype.valtype.subst (closing cs)).Every ClosedHeap
  tables : ∀ t ∈ m.tables, Types.closeTable cs.toArray t.tabletype = some ⟨t.tabletype.addrtype, t.tabletype.limits, ⟨t.tabletype.reftype.null?, t.tabletype.reftype.heaptype.subst (closing cs)⟩⟩ ∧
    ClosedHeap (t.tabletype.reftype.heaptype.subst (closing cs))
  elems : ∀ e ∈ m.elems, closeRef cs.toArray e.reftype = some ⟨e.reftype.null?, e.reftype.heaptype.subst (closing cs)⟩
  funcs : ∀ f ∈ m.funcs, ∃ (d : DefType) (ts us : List ValType), cs[f.typeidx.toNat]? = some d ∧ expand d = some (.FUNC ts us) ∧ ClosedHeap d.toHeapType ∧ ∀ t ∈ ts, t.Every ClosedHeap
  bodies : ∀ f ∈ m.funcs, Code f.expr
  mems : ∀ mem ∈ m.mems, mem.memtype.share? = none
  globalCode : ∀ g ∈ m.globals, ConstantCode g.expr ∧ g.globaltype.valtype.Every WrittenHeap
  tableCode : ∀ t ∈ m.tables, ConstantCode t.expr
  elemCode : ∀ e ∈ m.elems, (∀ ex ∈ e.exprs, ConstantCode ex) ∧ ∀ x o, e.elemmode = .ACTIVE x o → ConstantCode o
  dataCode : ∀ d ∈ m.datas, ∀ x o, d.datamode = .ACTIVE x o → ConstantCode o

theorem const_code {C : Wasm.Context} {e : Expr} {t : ValType} (w : AllWritten e) (h : Spec.Expr_ok_const C e t) : ConstantCode e := by
  cases h with | mk _ h => cases h with | mk h => exact ⟨w, fun i m => ⟨C, h i m⟩⟩

theorem globals_const : ∀ {gs : List Global} {C : Wasm.Context} {gts : List GlobalType}, Spec.Globals_ok C gs gts → ∀ g ∈ gs, ∃ C' t, Spec.Expr_ok_const C' g.expr t
  | [], _, _, _ => fun _ m => by cases m
  | g :: gs, C, gts, h => by
    generalize e : g :: gs = all at h
    cases h with
    | empty => cases e
    | @cons _ g' gs' gt gts' one rest =>
      cases e
      intro g₁ m
      rcases List.mem_cons.mp m with rfl | m
      · cases one with | mk _ _ h => exact ⟨_, _, h⟩
      · exact globals_const rest g₁ m

/-- A global's type is valid in the context of the constant expressions, which has the types of the module. -/
theorem globals_valid : ∀ {gs : List Global} {C : Wasm.Context} {gts : List GlobalType}, Spec.Globals_ok C gs gts → ∀ g ∈ gs, ∃ C' : Wasm.Context, C'.TYPES = C.TYPES ∧ C'.RECS = C.RECS ∧ Spec.Valtype_ok C' g.globaltype.valtype
  | [], _, _, _ => fun _ m => by cases m
  | g :: gs, C, gts, h => by
    generalize e : g :: gs = all at h
    cases h with
    | empty => cases e
    | @cons _ g' gs' gt gts' one rest =>
      cases e
      intro g₁ m
      rcases List.mem_cons.mp m with rfl | m
      · cases one with | mk h _ _ => cases h with | mk h => exact ⟨C, rfl, rfl, h⟩
      · obtain ⟨C', a, b, c⟩ := globals_valid rest g₁ m; exact ⟨C', a, b, c⟩

theorem heap_same {C C' : Wasm.Context} (t : C'.TYPES = C.TYPES) (r : C'.RECS = C.RECS) {a : HeapType} (h : Spec.Heaptype_ok C' a) : Spec.Heaptype_ok C a := heaptype_ok_grows h C (SameTypes.grows ⟨t.symm, r.symm⟩)

/-- spec 016 FR16: so is a valid module, as it is read, without threads. -/
theorem sane_of {m : Module} {mt : ModuleType} {dts cs : List DefType} {shapes : Array CompType} (w : AsRead m) (c : Conditions m mt dts cs) (r : Ready (withTypes dts) cs) (own : TypesOf { types := cs.toArray, shapes := shapes })
    (alone : ∀ mem ∈ m.mems, mem.memtype.share? = none) (no : ∀ f ∈ m.funcs, NoFences f.expr) : Sane m cs shapes := by
  have k := r.closed
  have small := k.small
  have index {x : TypeIdx} {d : DefType} (e : dts[x.toNat]? = some d) : cs[x.toNat]? = some (d.subst (closing cs)) := k.index (C := withTypes dts) e
  have good {a : HeapType} (w : WrittenHeap a) (ok : Spec.Heaptype_ok (withTypes dts) a) : Fit (withTypes dts) a := fit_written r.fit w.1 ok
  have heaps {a : HeapType} (w : WrittenHeap a) (ok : Spec.Heaptype_ok (withTypes dts) a) : closeHeap cs.toArray a = some (a.subst (closing cs)) ∧ ClosedHeap (a.subst (closing cs)) :=
    ⟨closeHeap_eq small (good w ok).known k, closed_alone r ok (good w ok)⟩
  have defs {x : TypeIdx} {d : DefType} (e : dts[x.toNat]? = some d) : ClosedHeap (d.subst (closing cs)).toHeapType := by
    have g := good_def r (x := x.toNat) e
    exact def_subst d (closing cs) ▸ closed_alone r g.1 g.2
  have vals {t : ValType} (w : t.Every WrittenHeap) (ok : Spec.Valtype_ok (withTypes dts) t) : closeVal cs.toArray t = some (t.subst (closing cs)) ∧ (t.subst (closing cs)).Every ClosedHeap := by
    cases t with
    | REF n a =>
      obtain ⟨e, c⟩ := heaps w (valtype_every (t := .REF n a) ok)
      exact ⟨by simp only [closeVal, e, Option.map_some, ValType.subst], c⟩
    | _ => exact ⟨rfl, trivial⟩
  refine ⟨small, own, fun t mem => ?_, fun g mem => ?_, fun t mem => ?_, fun e mem => ?_, fun f mem => ?_, fun f mem => code_written (w.funcs f mem).2 (no f mem), alone, fun g mem => ?_, fun t mem => ?_, fun e mem => ?_, fun d mem x o h => ?_⟩
  · obtain ⟨x, e⟩ := w.tags t mem
    have ok := c.tags t mem
    rw [e] at ok ⊢
    obtain ⟨d, t', ex⟩ : ∃ d, dts[x.toNat]? = some d ∧ True := by
      cases ok with | mk a b => obtain ⟨d, t', _⟩ := index_expands.mp ⟨a, b⟩; exact ⟨d, t', trivial⟩
    refine ⟨d.subst (closing cs), by simp only [closeUse, List.getElem?_toArray, index t'], ?_, defs t'⟩
    show _ = closing cs (.IDX x)
    rw [closing_index (C := withTypes dts) k t']
  · obtain ⟨C', t, r', ok⟩ := globals_valid c.globals g mem
    have ok : Spec.Valtype_ok (withTypes dts) g.globaltype.valtype := valtype_of_every ((valtype_every ok).imp fun _ h => heap_same (C := withTypes dts) t r' h)
    obtain ⟨e, cl⟩ := vals (w.globals g mem).1 ok
    exact ⟨by simp only [closeGlobal, e, Option.map_some], cl⟩
  · have ok := c.tables t mem
    obtain ⟨tt, ex⟩ := t
    have ok : Spec.Heaptype_ok (withTypes dts) tt.reftype.heaptype := by
      cases ok with
      | mk h e _ => cases h with | mk _ _ h => cases h with | mk h => exact heap_same (C := withTypes dts) (C' := constantContext m dts cs) rfl rfl h
    obtain ⟨e, cl⟩ := heaps (w.tables _ mem).1 ok
    exact ⟨by simp only [Types.closeTable, closeRef, e, Option.map_some], cl⟩
  · have ok := c.elems e mem
    obtain ⟨rt, es, em⟩ := e
    have ok : Spec.Heaptype_ok (withTypes dts) rt.heaptype := by
      cases ok with | mk h _ _ => cases h with | mk h => exact heap_same (C := withTypes dts) (C' := wholeContext m dts cs) rfl rfl h
    simp only [closeRef, (heaps (w.elems _ mem).1 ok).1, Option.map_some]
  · have ok := c.funcs f mem
    obtain ⟨x, ls, e⟩ := f
    cases ok with
    | mk t ex _ _ _ =>
      obtain ⟨_, _, _, _, s⟩ := types_there w.types c.types
      cases Option.some.inj (s.ready.closed.clos.symm.trans r.closed.clos)
      have t : dts[x.toNat]? = some (typeAt dts x) := t
      have p := parts_of s (x := x) t ex
      have ex := expand_iff.mp (expand_subst (closes r.valid r.closed r.alone) ex)
      refine ⟨_, _, _, index t, ex, defs t, fun t' m => ?_⟩
      rw [valuesSubst_eq] at m
      obtain ⟨t₀, m₀, rfl⟩ := List.mem_map.mp m
      exact ValType.Every.of_subst ((p.params t₀ m₀).imp fun _ g => closed_alone r g.1 g.2)
  · obtain ⟨_, _, h⟩ := globals_const c.globals g mem
    exact ⟨const_code (w.globals g mem).2 h, (w.globals g mem).1⟩
  · have ok := c.tables t mem
    obtain ⟨tt, ex⟩ := t
    cases ok with | mk _ _ h => exact const_code (w.tables _ mem).2 h
  · have ok := c.elems e mem
    obtain ⟨rt, es, em⟩ := e
    obtain ⟨_, w₁, w₂⟩ := w.elems _ mem
    cases ok with
    | mk _ h h' =>
      refine ⟨fun ex m => const_code (w₁ ex m) (h ex m), fun x o eq => ?_⟩
      have eq : em = .ACTIVE x o := eq
      subst eq
      cases h' with | active _ _ h' => exact const_code (w₂ x o rfl) h'
  · have ok := c.datas d mem
    obtain ⟨bs, dm⟩ := d
    have eq : dm = .ACTIVE x o := h
    subst eq
    cases ok with | mk h' => cases h' with | active _ h' => exact const_code (w.datas _ mem x o rfl) h'

/-! ## The allocation -/

/-- The closed definition of a type use that is an index. -/
def useOf (cs : List DefType) (tu : TypeUse) : DefType := (closeUse cs.toArray tu).getD ⟨.REC [], 0⟩

/-- A function of the module, by its type. -/
def functionAt (cs : List DefType) (self : Nat) (f : Func) : Function := match cs[f.typeidx.toNat]? with
  | some d => match expand d with
    | some (.FUNC ts us) => ⟨d, ts.length, us.length, self, f.toFuncCode⟩
    | _ => ⟨d, 0, 0, self, f.toFuncCode⟩
  | none => ⟨⟨.REC [], 0⟩, 0, 0, self, f.toFuncCode⟩

theorem functionOf_eq {m : Module} {cs : List DefType} {shapes : Array CompType} (sane : Sane m cs shapes) (self : Nat) : ∀ f ∈ m.funcs, functionOf cs.toArray shapes self f = some (functionAt cs self f) := by
  intro f mem
  obtain ⟨d, ts, us, e, ex, _⟩ := sane.funcs f mem
  have sh : shapes[f.typeidx.toNat]? = some (.FUNC ts us) := by
    have := sane.own.shapes f.typeidx.toNat
    simp only [List.getElem?_toArray, e, Option.bind_some, ex] at this; exact this
  simp only [functionOf, functionAt, List.getElem?_toArray, e, sh, ex, Option.bind_eq_bind, Option.bind_some]

/-- The machine's parts of the instance, once every type is closed. -/
def homeOf (s : Store) (m : Module) (cs : List DefType) (shapes : Array CompType) (imports : List ExternAddr) : Instance where
  types := cs.toArray
  shapes := shapes
  tags := (Spec.tagsxa imports).toArray ++ from_ s.tags.size m.tags.length
  globals := (Spec.globalsxa imports).toArray ++ from_ s.globals.size m.globals.length
  mems := (Spec.memsxa imports).toArray ++ from_ s.mems.size m.mems.length
  tables := (Spec.tablesxa imports).toArray ++ from_ s.tables.size m.tables.length
  funcs := (Spec.funcsxa imports).toArray ++ from_ s.funcs.size m.funcs.length
  datas := from_ s.datas.size m.datas.length
  elems := from_ s.elems.size m.elems.length

/-- The store with a module's own. -/
def storeOf (s : Store) (m : Module) (cs : List DefType) (vals : List Val) (refs : List Ref) (segments : List (Array Ref)) (home : Instance) : Store := { s with
  tags := s.tags ++ (m.tags.map fun t => useOf cs t.tagtype).toArray
  globals := s.globals ++ ((m.globals.zip vals).map fun (g, v) => (⟨⟨g.globaltype.mut?, g.globaltype.valtype.subst (closing cs)⟩, v⟩ : GlobalInst)).toArray
  mems := s.mems ++ (m.mems.map fun mem => (⟨mem.memtype, zeros (mem.memtype.limits.u64.toNat * 65536)⟩ : Memory)).toArray
  tables := s.tables ++ ((m.tables.zip refs).map fun (t, r) => (⟨⟨t.tabletype.addrtype, t.tabletype.limits, ⟨t.tabletype.reftype.null?, t.tabletype.reftype.heaptype.subst (closing cs)⟩⟩, Array.replicate t.tabletype.limits.u64.toNat r⟩ : Table)).toArray
  funcs := s.funcs ++ (m.funcs.map (functionAt cs s.instances.size)).toArray
  datas := s.datas ++ (m.datas.map fun d => (⟨d.bytes.toArray⟩ : ByteArray)).toArray
  elems := s.elems ++ ((m.elems.zip segments).map fun (e, rs) => (⟨⟨e.reftype.null?, e.reftype.heaptype.subst (closing cs)⟩, rs⟩ : Elem)).toArray
  instances := s.instances.push home }

theorem allocate_eq {s : Store} {m : Module} {cs : List DefType} {shapes : Array CompType} (sane : Sane m cs shapes) (imports : List ExternAddr) {vals : Array Val} {refs : Array Ref} {segments : Array (Array Ref)}
    (lv : vals.size = m.globals.length) (lr : refs.size = m.tables.length) (ls : segments.size = m.elems.length) :
    allocate s m cs.toArray shapes imports vals refs segments = (m.exports.mapM (exportOf (homeOf s m cs shapes imports))).map fun exports =>
      let home := { homeOf s m cs shapes imports with exports := exports }
      (storeOf s m cs vals.toList refs.toList segments.toList home, home) := by
  have tags : (m.tags.mapM fun t => closeUse cs.toArray t.tagtype) = some (m.tags.map fun t => useOf cs t.tagtype) := mapM_some _ _ _ fun t mem => by
    obtain ⟨d, e, _⟩ := sane.tags t mem; simp [useOf, e]
  have globals : ((m.globals.zip vals.toList).mapM fun (g, v) => (closeGlobal cs.toArray g.globaltype).map fun gt => (⟨gt, v⟩ : GlobalInst)) =
      some ((m.globals.zip vals.toList).map fun (g, v) => ⟨⟨g.globaltype.mut?, g.globaltype.valtype.subst (closing cs)⟩, v⟩) := mapM_some _ _ _ fun (g, v) mem => by
    simp only [(sane.globals g (List.of_mem_zip mem).1).1, Option.map_some]
  have tables : ((m.tables.zip refs.toList).mapM fun (t, r) => (Types.closeTable cs.toArray t.tabletype).map fun tt => (⟨tt, Array.replicate tt.limits.u64.toNat r⟩ : Table)) =
      some ((m.tables.zip refs.toList).map fun (t, r) => ⟨⟨t.tabletype.addrtype, t.tabletype.limits, ⟨t.tabletype.reftype.null?, t.tabletype.reftype.heaptype.subst (closing cs)⟩⟩, Array.replicate t.tabletype.limits.u64.toNat r⟩) :=
    mapM_some _ _ _ fun (t, r) mem => by simp only [(sane.tables t (List.of_mem_zip mem).1).1, Option.map_some]
  have elems : ((m.elems.zip segments.toList).mapM fun (e, rs) => (closeRef cs.toArray e.reftype).map fun rt => (⟨rt, rs⟩ : Elem)) =
      some ((m.elems.zip segments.toList).map fun (e, rs) => ⟨⟨e.reftype.null?, e.reftype.heaptype.subst (closing cs)⟩, rs⟩) := mapM_some _ _ _ fun (e, rs) mem => by
    simp only [sane.elems e (List.of_mem_zip mem).1, Option.map_some]
  have funcs : m.funcs.mapM (functionOf cs.toArray shapes s.instances.size) = some (m.funcs.map (functionAt cs s.instances.size)) := mapM_some _ _ _ (functionOf_eq sane _)
  unfold allocate
  simp only [Option.bind_eq_bind, tags, globals, tables, elems, funcs, Option.bind_some, List.length_map, List.length_zip, Array.length_toList, lv, lr, ls, Nat.min_self, importing_eq, Array.empty_append]
  change (m.exports.mapM (exportOf (homeOf s m cs shapes imports))).bind _ = _
  cases m.exports.mapM (exportOf (homeOf s m cs shapes imports)) <;> rfl

theorem length_range (k n : Nat) : (List.range n).map (k + ·) = List.range' k n := by
  rw [List.range_eq_range']
  apply List.ext_getElem <;> simp

/-- An export only looks at the addresses, not at the types and at what segments there are. -/
theorem exports_eq {mi : ModuleInst} {home : Instance} (h : mi.TAGS = home.spec.TAGS ∧ mi.GLOBALS = home.spec.GLOBALS ∧ mi.MEMS = home.spec.MEMS ∧ mi.TABLES = home.spec.TABLES ∧ mi.FUNCS = home.spec.FUNCS) (xs : List Export) :
    Spec.allocexports mi xs = xs.mapM (exportOf home) := by
  obtain ⟨a, b, c, d, e⟩ := h
  have : (fun x => Spec.allocexport mi x) = exportOf home := funext fun x => by
    rw [← allocexport_eq]
    obtain ⟨n, x⟩ := x
    cases x <;> simp only [Spec.allocexport, a, b, c, d, e]
  unfold Spec.allocexports
  rw [this]

theorem zip_map_left {α β γ δ : Type} (f : α → β) (g : β × γ → δ) : ∀ (xs : List α) (ys : List γ), ((xs.map f).zip ys).map g = (xs.zip ys).map fun x => g (f x.1, x.2)
  | [], _ => by simp
  | _ :: _, [] => by simp
  | x :: xs, y :: ys => by simp only [List.map_cons, List.zip_cons_cons, zip_map_left f g xs ys]

theorem zip_map_both {α β γ ε δ : Type} (f : α → β) (h : γ → ε) (g : β × ε → δ) : ∀ (xs : List α) (ys : List γ), ((xs.map f).zip (ys.map h)).map g = (xs.zip ys).map fun x => g (f x.1, h x.2)
  | [], _ => by simp
  | _ :: _, [] => by simp
  | x :: xs, y :: ys => by simp only [List.map_cons, List.zip_cons_cons, zip_map_both f h g xs ys]

/-- spec 016 FR16: **what a module gets in the store** is what `$allocmodule` gives it: every instance at its place, and the addresses of all in the module's instance. -/
theorem allocate_spec {s : Store} {m : Module} {cs : List DefType} {shapes : Array CompType} (sane : Sane m cs shapes) (types : Spec.alloctypes m.types = some cs) (imports : List ExternAddr) {vals : Array Val} {refs : Array Ref}
    {segments : Array (Array Ref)} (lv : vals.size = m.globals.length) (lr : refs.size = m.tables.length) (ls : segments.size = m.elems.length) (homes : FunctionsIn s) :
    Spec.allocmodule s.spec m imports vals.toList refs.toList (segments.toList.map Array.toList) = (allocate s m cs.toArray shapes imports vals refs segments).map fun (s, home) => (s.spec, home.spec) := by
  have small := sane.small
  have l₁ : s.spec.TAGS.length = s.tags.size := by simp [Store.spec]
  have l₂ : s.spec.GLOBALS.length = s.globals.size := by simp [Store.spec]
  have l₃ : s.spec.MEMS.length = s.mems.size := by simp [Store.spec]
  have l₄ : s.spec.TABLES.length = s.tables.size := by simp [Store.spec]
  have l₅ : s.spec.FUNCS.length = s.funcs.size := by simp [Store.spec]
  have l₆ : s.spec.DATAS.length = s.datas.size := by simp [Store.spec]
  have l₇ : s.spec.ELEMS.length = s.elems.size := by simp [Store.spec]
  have tags : ((m.tags.map (·.tagtype)).mapM fun tu => Spec.subst_all_tagtype tu (cs.map DefType.toTypeUse)) = some ((m.tags.map (·.tagtype)).map (·.subst (closing cs))) := mapM_some _ _ _ fun tu _ => closing_tag cs small tu
  have globals : ((m.globals.map (·.globaltype)).mapM fun gt => Spec.subst_all_globaltype gt (cs.map DefType.toTypeUse)) = some ((m.globals.map (·.globaltype)).map fun gt => ⟨gt.mut?, gt.valtype.subst (closing cs)⟩) :=
    mapM_some _ _ _ fun gt _ => closing_global cs small gt
  have mems : ((m.mems.map (·.memtype)).mapM fun mt => Spec.subst_all_memtype mt (cs.map DefType.toTypeUse)) = some ((m.mems.map (·.memtype)).map id) := mapM_some _ _ _ fun mt _ => closing_mem cs small mt
  have tables : ((m.tables.map (·.tabletype)).mapM fun tt => Spec.subst_all_tabletype tt (cs.map DefType.toTypeUse)) = some ((m.tables.map (·.tabletype)).map fun tt => ⟨tt.addrtype, tt.limits, ⟨tt.reftype.null?, tt.reftype.heaptype.subst (closing cs)⟩⟩) :=
    mapM_some _ _ _ fun tt _ => closing_table cs small tt
  have elems : ((m.elems.map (·.reftype)).mapM fun rt => Spec.subst_all_reftype rt (cs.map DefType.toTypeUse)) = some ((m.elems.map (·.reftype)).map fun rt => ⟨rt.null?, rt.heaptype.subst (closing cs)⟩) := mapM_some _ _ _ fun rt _ => closing_ref cs small rt
  have funcs : ((m.funcs.map (·.typeidx)).mapM fun x => cs[x.toNat]?) = some ((m.funcs.map (·.typeidx)).map fun x => cs[x.toNat]?.getD ⟨.REC [], 0⟩) := mapM_some _ _ _ fun x mem => by
    obtain ⟨f, mem', rfl⟩ := List.mem_map.mp mem
    obtain ⟨d, _, _, e, _⟩ := sane.funcs f mem'
    rw [e]; rfl
  have alone : ∀ mt ∈ (m.mems.map (·.memtype)).map id, mt.share? = none := fun mt mem => by
    rw [List.map_id] at mem
    obtain ⟨x, mem', rfl⟩ := List.mem_map.mp mem
    exact sane.mems x mem'
  have datas (s : Wasm.Store) : Spec.allocdatas s (List.replicate m.datas.length .OK) (m.datas.map fun d => d.bytes) = some ({ s with DATAS := s.DATAS ++ (m.datas.map fun d => d.bytes).map (⟨·⟩) }, List.range' s.DATAS.length m.datas.length) := by
    have := allocdatas_eq (m.datas.map fun d => d.bytes) s
    simpa only [List.length_map] using this
  rw [allocate_eq sane imports lv lr ls]
  unfold Spec.allocmodule
  simp only [Option.bind_eq_bind, types, tags, globals, mems, tables, elems, funcs, Option.bind_some, alloctags_eq, allocglobals_eq, allocmems_eq _ _ alone, alloctables_eq, allocelems_eq, datas, List.length_map, Array.length_toList, lv, lr, ls, ite_true,
    l₁, l₂, l₃, l₄, l₅, l₆, l₇]
  rw [exports_eq (home := homeOf s m cs shapes imports) ⟨by simp [homeOf, Instance.spec, from_], by simp [homeOf, Instance.spec, from_], by simp [homeOf, Instance.spec, from_], by simp [homeOf, Instance.spec, from_],
    by simp [homeOf, Instance.spec, from_, length_range]⟩]
  cases m.exports.mapM (exportOf (homeOf s m cs shapes imports)) with
  | none => rfl
  | some exports =>
    simp only [Option.bind_some, and_self, ite_true, Option.map_some, length_range]
    have home : ({ homeOf s m cs shapes imports with exports := exports } : Instance).spec = ⟨cs, Spec.tagsxa imports ++ List.range' s.tags.size m.tags.length, Spec.globalsxa imports ++ List.range' s.globals.size m.globals.length,
        Spec.memsxa imports ++ List.range' s.mems.size m.mems.length, Spec.tablesxa imports ++ List.range' s.tables.size m.tables.length, (Spec.funcsxa imports).append (List.range' s.funcs.size m.funcs.length),
        List.range' s.datas.size m.datas.length, List.range' s.elems.size m.elems.length, exports⟩ := by simp [homeOf, Instance.spec, from_]
    rw [← home]
    generalize hh : ({ homeOf s m cs shapes imports with exports := exports } : Instance) = home'
    -- a function that was there keeps its instance, and the new ones have the new one
    have old : s.funcs.toList.map (Function.spec (s.instances.push home')) = s.funcs.toList.map (Function.spec s.instances) := List.map_congr_left fun f mem => by
      obtain ⟨a, e⟩ := List.getElem?_of_mem mem
      rw [Array.getElem?_toList] at e
      unfold Function.spec Function.module
      cases code : f.code with
      | HOSTFUNC h => rfl
      | FUNC x ls body =>
        obtain ⟨i, e'⟩ := homes.home a f x ls body e code
        have : f.home < s.instances.size := (Array.getElem?_eq_some_iff.mp e').1
        simp only [Array.getElem?_push, Nat.ne_of_lt this, ite_false]
    have codes : ((m.funcs.map fun f => f.expr).zip ((m.funcs.map fun f => f.locals).zip (m.funcs.map fun f => f.typeidx))).map (fun x => FuncCode.FUNC x.2.snd x.2.fst x.fst) = m.funcs.map fun f => f.toFuncCode := by
      generalize m.funcs = fs
      induction fs with
      | nil => rfl
      | cons f fs ih => simp only [List.map_cons, List.zip_cons_cons, ih]; cases f; rfl
    have new : ((m.funcs.map fun f => f.typeidx).map fun x => cs[x.toNat]?.getD ⟨.REC [], 0⟩).zip (m.funcs.map fun f => f.toFuncCode) = m.funcs.map fun f => (cs[f.typeidx.toNat]?.getD ⟨.REC [], 0⟩, f.toFuncCode) := by
      generalize m.funcs = fs
      induction fs with
      | nil => rfl
      | cons f fs ih => simp only [List.map_cons, List.zip_cons_cons, ih]
    have made : (m.funcs.map (functionAt cs s.instances.size)).map (Function.spec (s.instances.push home')) = m.funcs.map fun f => (⟨cs[f.typeidx.toNat]?.getD ⟨.REC [], 0⟩, home'.spec, f.toFuncCode⟩ : FuncInst) := by
      rw [List.map_map]
      refine List.map_congr_left fun f mem => ?_
      obtain ⟨d, ts, us, e, ex, _⟩ := sane.funcs f mem
      have at_ : functionAt cs s.instances.size f = ⟨d, ts.length, us.length, s.instances.size, f.toFuncCode⟩ := by simp only [functionAt, e, ex]
      show Function.spec _ (functionAt _ _ _) = _
      rw [at_, e]
      cases f
      simp [Function.spec, Function.module, Func.toFuncCode]
    have len : (m.funcs.map fun f => f.toFuncCode).length = m.funcs.length := List.length_map ..
    rw [codes, show List.replicate m.funcs.length home'.spec = List.replicate (m.funcs.map fun f => f.toFuncCode).length home'.spec by rw [len], allocfuncs_eq _ _ _ _ (by simp)]
    simp only [Option.bind_some, List.length_map, l₅, ite_true, Option.some.injEq, Prod.mk.injEq, and_true]
    rw [new, List.map_map]
    have tagsE : ((m.tags.map fun t => useOf cs t.tagtype).map fun d => (⟨d.toTypeUse⟩ : TagInst)) = ((m.tags.map fun t => t.tagtype).map (·.subst (closing cs))).map (⟨·⟩) := by
      simp only [List.map_map]
      refine List.map_congr_left fun t mem => ?_
      obtain ⟨d, e, e', _⟩ := sane.tags t mem
      simp [useOf, e, e']
    unfold storeOf
    simp only [Store.spec, Array.toList_append, List.map_append, Wasm.Store.mk.injEq, and_true, List.append_cancel_left_eq, List.map_map]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := tagsE.symm
      simp only [List.map_map] at this
      exact this
    · exact zip_map_left _ _ _ _
    · refine List.map_congr_left fun mem _ => ?_
      show newMem _ = Memory.spec _
      unfold newMem Memory.spec
      rw [show (⟨mem.memtype, zeros (mem.memtype.limits.u64.toNat * 65536)⟩ : Memory).bytes.data.toList = _ from bytes_zeros _]; rfl
    · rw [zip_map_left]; exact List.map_congr_left fun _ _ => by simp [Table.spec]
    · rw [old]
      have := made.symm
      simp only [List.map_map] at this
      exact congrArg (s.funcs.toList.map (Function.spec s.instances) ++ ·) this
    · exact List.map_congr_left fun _ _ => by simp
    · rw [zip_map_both]; exact List.map_congr_left fun _ _ => by simp [Elem.spec]

end Wasm.Machine
