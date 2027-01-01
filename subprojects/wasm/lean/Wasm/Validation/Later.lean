import Wasm.Limits.Later
import Wasm.Validation.Correct

/-!
# What runs when functions are validated later

`validateLater` gives the module that the appendix describes: one that is valid, in which each function that is not valid in its place is one that traps, and every other one is as it was (spec 016 FR13).
-/

namespace Wasm.Validation

/-- The type of a function that a module defines, with what it takes and gives. -/
def typeOf (K : Context) (x : TypeIdx) : V (DefType × List ValType × List ValType) := do let (ts, us) ← functype K x; pure (← look "type" K.types x, ts, us)

/-- The surroundings of functions only ask for their types. -/
theorem surroundings_same {m : Module} {gs : List Func} (same : gs.map Func.typeidx = m.funcs.map Func.typeidx) : surroundings { m with funcs := gs } = surroundings m := by
  have each (K : Context) (fs : List Func) : funcTypes K fs = (fs.map Func.typeidx).mapM (typeOf K) := by rw [List.mapM_map]; rfl
  have types (K : Context) : funcTypes K gs = funcTypes K m.funcs := by rw [each, each, same]
  unfold surroundings
  simp only [types]
  rfl

/-- What validation asks for beside the code of functions. -/
def Rest (m : Module) (C : Context) (imports : Array ExternType) (tags : Array DefType) (mt : ModuleType) : Prop :=
  (m.datas.forM (dataSegment C) >>= fun _ => m.elems.forM (elemSegment C) >>= fun _ => (match m.start? with | some s => startFunction C s | none => pure ()) >>= fun _ =>
    m.exports.mapM (fun e => exportType C tags e.externidx) >>= fun exports => match repeated {} m.exports with
      | some name => throw (.exported name)
      | none => pure (.mk imports.toList exports)) = .ok mt

theorem validate_parts {m : Module} {mt : ModuleType} : validate m = .ok mt ↔ ∃ C imports tags, surroundings m = .ok (C, imports, tags) ∧ (∀ f ∈ m.funcs, function C f = .ok ()) ∧ Rest m C imports tags mt := by
  unfold validate bodies Rest
  simp only [bind_assoc]
  rw [do_ok]
  constructor
  · rintro ⟨⟨C, imports, tags⟩, e, h⟩
    obtain ⟨_, all, rest⟩ := do_ok.mp h
    exact ⟨C, imports, tags, e, forM_ok.mp all, rest⟩
  · rintro ⟨C, imports, tags, e, all, rest⟩
    exact ⟨(C, imports, tags), e, do_ok.mpr ⟨(), forM_ok.mpr all, rest⟩⟩

/-- A module whose functions are those of one that was read, or trap, is one that is read so, too. -/
theorem AsRead.withFuncs {m : Module} (w : AsRead m) {gs : List Func} (h : ∀ f ∈ gs, f ∈ m.funcs ∨ ∃ g ∈ m.funcs, f = Limit.trapping g) : AsRead { m with funcs := gs } := by
  refine { w with funcs := fun f mem => ?_ }
  rcases h f mem with mem | ⟨g, _, rfl⟩
  · exact w.funcs f mem
  · exact ⟨fun l m => (by cases m), trivial, trivial⟩

/-- The function that runs in the place of this one. -/
def later (C : Context) (f : Func) : Func := match function C f with | .ok _ => f | .error _ => Limit.trapping f

theorem later_index (C : Context) (f : Func) : (later C f).typeidx = f.typeidx := by unfold later; split <;> rfl

theorem later_types (C : Context) (fs : List Func) : (fs.map (later C)).map Func.typeidx = fs.map Func.typeidx := by
  rw [List.map_map]; exact List.map_congr_left fun f _ => later_index C f

theorem set_types {gs fs : List Func} (same : gs.map Func.typeidx = fs.map Func.typeidx) {i : Nat} {f : Func} (e : fs[i]? = some f) : (gs.set i f).map Func.typeidx = fs.map Func.typeidx := by
  rw [List.map_set, same]
  refine List.ext_getElem? fun j => ?_
  rw [List.getElem?_set]
  split
  · next h =>
    subst h
    split
    · rw [List.getElem?_map, e]; rfl
    · next h => rw [List.getElem?_eq_none (Nat.le_of_not_lt h)]
  · rfl

/-- spec 016 FR13: **with validation that is put off, the module runs that the appendix describes**: `validateLater` gives a module, with its type, exactly if it is valid, has all but its functions of the one that was read, and has in the
place of each function that one, or one that traps where that one is not valid. -/
theorem later_iff {m m' : Module} {mt : ModuleType} (w : AsRead m) : validateLater m = .ok (m', mt) ↔ Limit.Deferred m m' ∧ Spec.Module_ok m' mt := by
  constructor
  · intro h
    obtain ⟨⟨C, imports, tags⟩, e, h⟩ := do_ok.mp h
    obtain ⟨mt', valid, h⟩ := do_ok.mp h
    cases pure_ok.mp h
    have valid : validate { m with funcs := m.funcs.map (later C) } = .ok mt := valid
    have stands : ∀ f ∈ m.funcs.map (later C), f ∈ m.funcs ∨ ∃ g ∈ m.funcs, f = Limit.trapping g := fun f mem => by
      obtain ⟨g, there, rfl⟩ := List.mem_map.mp mem
      unfold later
      split
      · exact .inl there
      · exact .inr ⟨g, there, rfl⟩
    have ok := (validate_iff (w.withFuncs stands)).mp valid
    refine ⟨⟨⟨mt, ok⟩, rfl, List.length_map _, fun i f f' e₁ e₂ => ?_⟩, ok⟩
    have e₂ : (m.funcs.map (later C))[i]? = some f' := e₂
    rw [List.getElem?_map, e₁] at e₂
    cases e₂
    show later C f = f ∨ later C f = Limit.trapping f ∧ ¬∃ mt, Spec.Module_ok { m with funcs := (m.funcs.map (later C)).set i f } mt
    cases r : function C f with
    | ok => exact .inl (by unfold later; rw [r])
    | error why =>
      refine .inr ⟨by unfold later; rw [r], ?_⟩
      rintro ⟨mt', ok'⟩
      have read := w.withFuncs (gs := (m.funcs.map (later C)).set i f) fun g mem => by
        rcases List.mem_or_eq_of_mem_set mem with mem | rfl
        · exact stands g mem
        · exact .inl (List.mem_of_getElem? e₁)
      obtain ⟨C', _, _, e', all, _⟩ := validate_parts.mp ((validate_iff read).mpr ok')
      rw [surroundings_same (set_types (later_types C m.funcs) e₁), e] at e'
      cases e'
      have less : i < (m.funcs.map (later C)).length := by rw [List.length_map]; exact (List.getElem?_eq_some_iff.mp e₁).1
      have := all f (List.mem_set less f)
      rw [r] at this; cases this
  · rintro ⟨⟨_, rest, length, each⟩, ok⟩
    obtain ⟨fs, rfl⟩ : ∃ fs, m' = { m with funcs := fs } := ⟨_, rest⟩
    have length : fs.length = m.funcs.length := length
    have each : ∀ (i : Nat) (f f' : Func), m.funcs[i]? = some f → fs[i]? = some f' → f' = f ∨ (f' = Limit.trapping f ∧ ¬∃ mt, Spec.Module_ok { m with funcs := fs.set i f } mt) := each
    -- Each of the functions is one of those that were read, or stands for one of them.
    have stands : ∀ f ∈ fs, f ∈ m.funcs ∨ ∃ g ∈ m.funcs, f = Limit.trapping g := fun f mem => by
      obtain ⟨i, e⟩ := List.getElem?_of_mem mem
      have less : i < m.funcs.length := length ▸ (List.getElem?_eq_some_iff.mp e).1
      have there : m.funcs[i]? = some m.funcs[i] := List.getElem?_eq_getElem less
      rcases each i _ _ there e with rfl | ⟨rfl, _⟩
      · exact .inl (List.getElem_mem less)
      · exact .inr ⟨_, List.getElem_mem less, rfl⟩
    have types : fs.map Func.typeidx = m.funcs.map Func.typeidx := List.ext_getElem? fun i => by
      rw [List.getElem?_map, List.getElem?_map]
      by_cases less : i < m.funcs.length
      · have there : m.funcs[i]? = some m.funcs[i] := List.getElem?_eq_getElem less
        have there' : fs[i]? = some (fs[i]'(length ▸ less)) := List.getElem?_eq_getElem _
        rw [there, there']
        rcases each i _ _ there there' with e | ⟨e, _⟩ <;> rw [e] <;> rfl
      · rw [List.getElem?_eq_none (Nat.le_of_not_lt less), List.getElem?_eq_none (length ▸ Nat.le_of_not_lt less)]
    obtain ⟨C, imports, tags, e, all, rest⟩ := validate_parts.mp ((validate_iff (w.withFuncs stands)).mpr ok)
    rw [surroundings_same types] at e
    have same : m.funcs.map (later C) = fs := List.ext_getElem? fun i => by
      rw [List.getElem?_map]
      by_cases less : i < m.funcs.length
      · have there : m.funcs[i]? = some m.funcs[i] := List.getElem?_eq_getElem less
        have there' : fs[i]? = some (fs[i]'(length ▸ less)) := List.getElem?_eq_getElem _
        rw [there, there', Option.map_some]
        rcases each i _ _ there there' with e' | ⟨e', no⟩
        · have := all _ (List.getElem_mem (length ▸ less))
          rw [e'] at this ⊢
          unfold later; rw [this]
        · rw [e']
          unfold later
          cases r : function C m.funcs[i] with
          | error => rfl
          | ok =>
            refine (no ⟨mt, (validate_iff (w.withFuncs fun g mem => ?_)).mp (validate_parts.mpr ⟨C, imports, tags, ?_, fun g mem => ?_, rest⟩)⟩).elim
            · rcases List.mem_or_eq_of_mem_set mem with mem | rfl
              · exact stands g mem
              · exact .inl (List.getElem_mem less)
            · rw [surroundings_same (set_types types there)]; exact e
            · rcases List.mem_or_eq_of_mem_set mem with mem | rfl
              · exact all g mem
              · exact r
      · rw [List.getElem?_eq_none (Nat.le_of_not_lt less), List.getElem?_eq_none (length ▸ Nat.le_of_not_lt less)]; rfl
    refine do_ok.mpr ⟨(C, imports, tags), e, do_ok.mpr ⟨mt, ?_, ?_⟩⟩
    · show validate { m with funcs := m.funcs.map (later C) } = .ok mt
      rw [same]; exact (validate_iff (w.withFuncs stands)).mpr ok
    · show (pure ({ m with funcs := m.funcs.map (later C) }, mt) : V (Module × ModuleType)) = _
      rw [same]; rfl

/-- spec 016 FR13: a valid module runs as it is, whenever it is validated. -/
theorem later_valid {m : Module} {mt : ModuleType} (w : AsRead m) (ok : Spec.Module_ok m mt) : validateLater m = .ok (m, mt) :=
  (later_iff w).mpr ⟨⟨⟨mt, ok⟩, rfl, rfl, fun _ _ _ e₁ e₂ => .inl (Option.some.inj (e₂.symm.trans e₁))⟩, ok⟩

end Wasm.Validation
