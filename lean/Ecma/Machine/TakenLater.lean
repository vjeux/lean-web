import Ecma.Machine.NotLive

/-!
# From looking for garbage to taking it

`#collectGarbage` looks for garbage, has the host choose, makes a List for the registries, and takes. `taken_is_the_same` (spec 013 FR5) says that nothing of this changes what is taken: no cell changes, and the
new ones are nobody's.
-/

namespace Ecma.Machine.Liveness

open Ecma.Notation Ecma.Machine.Addresses Ecma.Machine.Garbage Ecma.Machine.Addresses.Reach

variable {M : Model} {σ τ : M.Store} {home : Name} {roots : List Ref} {chosen : List (Value M)}

theorem _root_.Ecma.Machine.Addresses.Leaks.trans {υ : M.Store} (h₁ : Leaks σ τ) (h₂ : Leaks τ υ) : Leaks σ υ where
  old r hr := ⟨(h₂.old r (h₁.old r hr).1).1, (h₂.old r (h₁.old r hr).1).2.trans (h₁.old r hr).2⟩
  new r hr := by
    by_cases ht : Has τ r
    · rw [fields_of_cell (h₂.old r ht).2]; exact h₁.new r hr
    · exact h₂.new r ht

section
variable {agent : Ref} (hM : CellLaws M) (hs : Startable σ agent roots) (hl : Leaks σ τ)
include hM hl

/-- A cell that was there is the same. -/
theorem same_parts {r : Ref} (hr : Has σ r) : M.fields τ r = M.fields σ r ∧ M.elems τ r = M.elems σ r ∧ M.props τ r = M.props σ r ∧ M.bindings τ r = M.bindings σ r ∧ M.suspended τ r = M.suspended σ r := by
  have hc := (hl.old r hr).2
  refine ⟨fields_of_cell hc, elems_of_cell hc, ?_, ?_, by rw [suspended_at, suspended_at, hc]⟩
  · have at_ : ∀ υ : M.Store, M.props υ r = ((cellAt υ r).map (·.props)).getD [] := fun υ => by
      unfold cellAt
      cases hk : M.kind υ r with
      | none =>
        have := hM.keys υ r
        rw [show M.propKeys υ r = [] from congrArg Contents.propKeys (M.laws.contents_none υ r hk)] at this
        exact List.map_eq_nil_iff.1 this.symm
      | some k => rfl
    rw [at_, at_, hc]
  · have at_ : ∀ υ : M.Store, M.bindings υ r = ((cellAt υ r).map (·.bindings)).getD [] := fun υ => by
      unfold cellAt
      cases hk : M.kind υ r with
      | none => exact hM.bindings_none υ r hk
      | some k => rfl
    rw [at_, at_, hc]

include hs

theorem same_entries {r : Ref} (hr : Has σ r) : entriesOf τ r = entriesOf σ r := by
  unfold entriesOf
  rw [field_of_cell (hl.old r hr).2]
  split
  · next l h => rw [(same_parts hM hl (given_field hs (r := r) (f := n%"WeakMapData") (by rw [h]; exact .head _))).2.1]
  · rfl

theorem same_held {r : Ref} (hr : Has σ r) : held τ r = held σ r := by
  have elems : elemsOf τ (M.field σ r n%"WeakSetData") = elemsOf σ (M.field σ r n%"WeakSetData") := by
    unfold elemsOf
    split
    · next l h => exact (same_parts hM hl (given_field hs (r := r) (f := n%"WeakSetData") (by rw [h]; exact .head _))).2.1
    · rfl
  unfold held
  rw [field_of_cell (hl.old r hr).2, field_of_cell (hl.old r hr).2, same_entries hM hs hl hr, elems]
  congr 2
  exact List.map_congr_left fun p hp => field_of_cell (hl.old p (given_entry hs hp)).2

omit hs in
theorem same_refers {r s : Ref} (hr : Has σ r) : Refers τ r s ↔ Refers σ r s := by
  obtain ⟨hf, he, hp, hb, hw⟩ := same_parts hM hl hr
  constructor <;> intro h <;> cases h with
  | field h hf' hs => first | exact .field (hf ▸ h) hf' hs | exact .field (hf.symm ▸ h) hf' hs
  | elem h hs => first | exact .elem (he ▸ h) hs | exact .elem (he.symm ▸ h) hs
  | prop h hs => first | exact .prop (hp ▸ h) hs | exact .prop (hp.symm ▸ h) hs
  | binding h hs => first | exact .binding (hb ▸ h) hs | exact .binding (hb.symm ▸ h) hs
  | frame h hs => first | exact .frame (hw ▸ h) hs | exact .frame (hw.symm ▸ h) hs

omit hs hM in
theorem same_foreign {r : Ref} (hr : Has σ r) : isForeign home τ r = isForeign home σ r := by unfold isForeign; rw [field_of_cell (hl.old r hr).2]

/-- What stays is the same. -/
theorem same_staying {stays : Value M → Prop} {r : Ref} : Staying home τ roots stays r ↔ Staying home σ roots stays r := by
  constructor
  · intro h
    induction h with
    | root h => exact .root h
    | keeps _ hk ih => have hr := given_staying hs ih; exact .keeps ih ⟨(same_foreign hl hr) ▸ hk.1, (same_refers hM hl hr).1 hk.2⟩
    | value _ hp hk _ hv ih ih' =>
      rw [same_entries hM hs hl (given_staying hs ih)] at hp
      have h := (hl.old _ (given_entry hs hp)).2
      rw [field_of_cell h] at hk hv
      exact .value ih hp hk ih' hv
    | weak _ hv hy ho ih => exact .weak ih (same_held hM hs hl (given_staying hs ih) ▸ hv) hy ho
  · intro h
    induction h with
    | root h => exact .root h
    | keeps h hk ih => have hr := given_staying hs h; exact .keeps ih ⟨(same_foreign hl hr).trans hk.1, (same_refers hM hl hr).2 hk.2⟩
    | value h hp hk _ hv ih ih' =>
      have e := (hl.old _ (given_entry hs hp)).2
      refine .value ih ((same_entries hM hs hl (given_staying hs h)).symm ▸ hp) ?_ ih' ?_ <;> rw [field_of_cell e] <;> assumption
    | weak h hv hy ho ih => exact .weak ih ((same_held hM hs hl (given_staying hs h)).symm ▸ hv) hy ho

/-- spec 013 FR5: and so is what is taken. -/
theorem same_taken {v : Value M} : Taken home τ roots chosen v ↔ Taken home σ roots chosen v := by
  unfold Taken
  refine and_congr ⟨fun ⟨r, hr, hv⟩ => ?_, fun ⟨r, hr, hv⟩ => ?_⟩ (and_congr_right' (forall₂_congr fun o _ => not_congr (same_staying hM hs hl)))
  · have hr := (same_staying hM hs hl).1 hr
    exact ⟨r, hr, same_held hM hs hl (given_staying hs hr) ▸ hv⟩
  · exact ⟨r, (same_staying hM hs hl).2 hr, (same_held hM hs hl (given_staying hs hr)).symm ▸ hv⟩

end

/-! ## The three steps -/

theorem thrower_short {P : Program} : ∀ {fs gs : List (Frame M.toSorts)} {d : Nat}, thrower P fs = some (gs, d) → gs.length ≤ (fs.drop 1).length
  | [], _, _, h => by cases h
  | .resumed .. :: _, _, _, h => by cases h
  | .alg a pc L d' :: fs, gs, d, h => by
    unfold thrower at h
    split at h
    · split at h
      · cases h; exact Nat.le_refl _
      · refine Nat.le_trans (thrower_short h) ?_
        simp only [List.drop_succ_cons, List.drop_zero, List.length_drop]; exact Nat.sub_le _ _
      · cases h
    · cases h

theorem deliver_short {v : Value M} : ∀ {fs gs : List (Frame M.toSorts)} {d : Nat}, deliver fs d v = some gs → gs.length ≤ fs.length
  | [], _, _, h => by cases h
  | .alg .. :: fs, _, _, h => by unfold deliver at h; cases h; exact Nat.le_refl _
  | .resumed .. :: fs, _, _, h => by unfold deliver at h; exact Nat.le_succ_of_le (deliver_short h)

section
variable {H : HostOps M} {P : Program} {c c' : Config M H} {L L' : Locals M} {dst : Nat} {fs : List (Frame M.toSorts)} {p : StepPath} {i : Instr} {pc : Nat} {x : Option H.Choice}

/-- After an instruction that could not run an activation less is left. -/
theorem stops_short {c₁ c₂ : Config M H} {why : Stop} {k : Nat} (h : seenByProgram P k (.stop why c₁) = .next c₂) : c₂.frames.length ≤ (c₁.frames.drop 1).length := by
  cases why with
  | limit which =>
    unfold seenByProgram at h
    split at h
    · next hl =>
      have short : ∀ {e τ gs d}, limitError P which c₁ = some (e, τ, gs, d) → gs.length ≤ (c₁.frames.drop 1).length := fun h => by
        unfold limitError at h
        split at h
        · split at h
          · next ht =>
            split at h
            · cases h; exact thrower_short ht
            · cases h
          · cases h
        · cases h
      unfold returnValue at h
      split at h
      · next hd => cases h; exact Nat.le_trans (deliver_short hd) (short hl)
      · cases h
    · cases h
  | _ => cases h

/-- What an instruction does that goes on in the same activation: it puts a value into one of these locals, and makes new cells. -/
def Prepares (c c' : Config M H) (L L' : Locals M) : Prop := Leaks c.store c'.store ∧ c'.context = c.context ∧ c'.agent = c.agent ∧ ∃ j v, L' = setLocal L j v ∧ 2 ≤ j

variable [Holds H.State]

/-- spec 013 FR5: what the algorithm that collects does before it takes something. -/
theorem prepares (hM : CellLaws M) (hP : Weakly P) (hC : ChoosesBlindly H) (r : Runs1 P c collector pc L dst fs p i) (hi : isCollectorLine pc i = true) (h₃ : 3 ≤ pc) (h₅ : pc ≤ 5) (h : Step P H c x c')
    (hf : c'.frames = .alg collector (pc + 1) L' dst :: fs) : Prepares c c' L L' := by
  have hs := step_of_runs1 (H := H) r
  -- it did not stop
  have goes {why : Stop} {c₁ : Config M H} (h₁ : c₁.frames.drop 1 = fs) (e : step P H c = seenByProgram P (c.steps + 1) (.stop why c₁)) : False := by
    rcases step_spec.1 h with ⟨e', _⟩ | ⟨k, y, e', _, _⟩
    · have := stops_short (e.symm.trans e')
      rw [hf, h₁] at this
      exact Nat.not_succ_le_self _ this
    · exact stops_known (e.symm.trans e')
  have next {c₁ : Config M H} (e : step P H c = .next c₁) : c' = c₁ := by
    rcases step_spec.1 h with ⟨e', _⟩ | ⟨k, y, e', _, _⟩ <;> rw [e] at e' <;> cases e'
    rfl
  unfold isCollectorLine at hi
  split at hi <;> first
    | contradiction
    | (exact absurd h₃ (by decide))
    | (exact absurd h₅ (by decide))
    | skip
  · -- it looks for garbage
    have he : eval (env P c fs) L (.prim .garbage [.var 1]) c.store = Prim.garbage (env P c fs) [local? L 1] c.store := by rw [eval, evalArgs, evalArgs]; rfl
    simp only [exec, he] at hs
    rcases garbage_result (E := env P c fs) (args := [local? L 1]) (σ := c.store) with ⟨why, e⟩ | ⟨vs, e⟩ <;> rw [e] at hs
    · exact (goes rfl hs).elim
    · obtain rfl := next hs
      cases hf
      exact ⟨(leaks_list hM c.store n%"List" vs).1, rfl, rfl, _, _, rfl, by decide⟩
  · rw [exec_list] at hs
    obtain rfl := next hs
    cases hf
    exact ⟨(leaks_list hM c.store n%"List" []).1, rfl, rfl, _, _, rfl, by decide⟩
  · rw [Nat.eq_of_beq_eq_true hi] at hs
    rw [exec_choice hP] at hs
    cases ho : H.op n%"#garbageToTake" [local? L 2] (c.steps + 1) c.store c.host with
    | value v τ s =>
      rw [ho] at hs
      obtain rfl := next hs
      cases hf
      exact ⟨(hC.value ho).1, rfl, rfl, _, _, rfl, by decide⟩
    | call a vs τ s => exact absurd ho hC.call
    | choose answer =>
      rw [ho] at hs
      rcases step_spec.1 h with ⟨e, _⟩ | ⟨k, y, e, _, hy⟩ <;> rw [hs] at e
      · cases e
      obtain ⟨_, rfl⟩ := StepResult.needs.inj e
      simp only at hy
      split at hy
      · next v τ s ha => cases hy; cases hf; exact ⟨(hC.choose ho ha).1, rfl, rfl, _, _, rfl, by decide⟩
      · cases hy
    | stop why => rw [ho] at hs; exact (goes rfl hs).elim

/-- spec 013 FR5 (§9.9.3): three steps lead from the moment at which `#collectGarbage` looks for garbage (`c`) to the one at which it takes some (`d`). What is taken in `d` is what `Taken` says of `c`, for
the values that the host chose in between: only new Lists were made, which nobody else has. -/
theorem taken_is_the_same (hM : CellLaws M) (hP : Weakly P) (hC : ChoosesBlindly H) {held_ : Ref} (at_ : AboutToLook c L dst fs home held_) (hs : Startable c.store c.agent (usedBy c fs held_))
    {c₁ c₂ d : Config M H} {L₁ L₂ L₃ : Locals M} {x₁ x₂ x₃ : Option H.Choice} (h₁ : Step P H c x₁ c₁) (h₂ : Step P H c₁ x₂ c₂) (h₃ : Step P H c₂ x₃ d)
    (f₁ : c₁.frames = .alg collector 4 L₁ dst :: fs) (f₂ : c₂.frames = .alg collector 5 L₂ dst :: fs) (f₃ : d.frames = .alg collector 6 L₃ dst :: fs)
    (lines : ∀ {pc l}, fetch P collector pc = some l → isCollectorLine pc l.instr = true) :
    Taken home d.store (usedBy d fs held_) chosen = Taken home c.store (usedBy c fs held_) chosen := by
  have one {c c' : Config M H} {L L' : Locals M} {pc : Nat} {x : Option H.Choice} (h : Step P H c x c') (hf : c.frames = .alg collector pc L dst :: fs) (hf' : c'.frames = .alg collector (pc + 1) L' dst :: fs)
      (hp : 3 ≤ pc ∧ pc ≤ 5) : Leaks c.store c'.store ∧ c'.context = c.context ∧ c'.agent = c.agent := by
    obtain ⟨a, pc', L₀, dst', fs', p, i, r⟩ := runs_of h
    have e := r.frames.symm.trans hf
    cases e
    have := prepares hM hP hC r (lines r.fetch) hp.1 hp.2 h hf'
    exact ⟨this.1, this.2.1, this.2.2.1⟩
  obtain ⟨l₁, cx₁, ag₁⟩ := one h₁ at_.frames f₁ (by decide)
  obtain ⟨l₂, cx₂, ag₂⟩ := one h₂ f₁ f₂ (by decide)
  obtain ⟨l₃, cx₃, ag₃⟩ := one h₃ f₂ f₃ (by decide)
  have leaks := (l₁.trans l₂).trans l₃
  have same : usedBy d fs held_ = usedBy c fs held_ := by
    unfold usedBy
    rw [cx₃, cx₂, cx₁, ag₃, ag₂, ag₁, elems_of_cell (leaks.old _ at_.there).2]
  rw [same]
  exact funext fun v => propext (same_taken hM hs leaks)

end

end Ecma.Machine.Liveness
