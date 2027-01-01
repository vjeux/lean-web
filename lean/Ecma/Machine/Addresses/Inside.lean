import Ecma.Machine.Addresses.Steps
import Ecma.Machine.Run

/-!
# No step gets further than what is there

`reaches_fine` (spec 013 FR5): when nothing leads out of some cells, and the activations, the contexts and the host have only these, then a run changes no other cell, and only these and new ones can
be got to in it. `Reach.from` is the notion of what can be got to for that.
-/

namespace Ecma.Machine.Addresses

open Ecma Ecma.Machine Reach

section
variable {M : Model}

/-- What the implementation answers to an operation leaves each cell as it was. It can make new ones, which have only what the operation was given, or what is new too, and no [[Intrinsics]]. -/
structure AnswersAdd (M : Model) : Prop where
  old : ∀ {σ τ : M.Store} {what : Name} {args : List (Value M)} {v : Value M}, M.implementation what args σ = some (.ok (v, τ)) → ∀ r, Has σ r → Has τ r ∧ cellAt τ r = cellAt σ r
  new : ∀ {σ τ : M.Store} {what : Name} {args : List (Value M)} {v : Value M}, M.implementation what args σ = some (.ok (v, τ)) → ∀ r x, ¬Has σ r → cellAt τ r = some x →
    (∀ t ∈ x.leads hidden, t ∈ Holds.refs args ∨ ¬Has σ t ∧ Has τ t) ∧ ∀ p ∈ x.fields, p.1 ≠ n%"Intrinsics"
  value : ∀ {σ τ : M.Store} {what : Name} {args : List (Value M)} {v : Value M}, M.implementation what args σ = some (.ok (v, τ)) → ∀ t ∈ v.refs, t ∈ Holds.refs args ∨ ¬Has σ t ∧ Has τ t

variable {T : Ref → Prop} {σ τ υ : M.Store}

theorem fields_of_cell {r : Ref} (h : cellAt τ r = cellAt σ r) : M.fields τ r = M.fields σ r := by
  have at_ : ∀ υ : M.Store, M.fields υ r = ((cellAt υ r).map (·.fields)).getD [] := fun υ => by
    unfold cellAt
    cases hk : M.kind υ r with
    | none => exact congrArg Contents.fields (M.laws.contents_none υ r hk)
    | some k => rfl
  rw [at_, at_, h]

/-- A field is there only where there is a cell. -/
theorem cell_of_fields {r : Ref} {p : Name × Value M} (h : p ∈ M.fields σ r) : ∃ x, cellAt σ r = some x ∧ x.fields = M.fields σ r := by
  cases hk : M.kind σ r with
  | none => rw [show M.fields σ r = [] from congrArg Contents.fields (M.laws.contents_none σ r hk)] at h; cases h
  | some k => exact ⟨_, by unfold cellAt; rw [hk]; rfl, rfl⟩

/-- All fields of the Records in [[Intrinsics]] are followed. -/
def IntrinsicsIn (Gets : M.Store → Ref → Prop) (σ : M.Store) : Prop := ∀ r is, Gets σ r → (n%"Intrinsics", .record is) ∈ M.fields σ r → WholeIn Gets σ is

/-- What could be got to still can be when no cell goes away. -/
theorem AndNew.later (h : ∀ r, Has τ r → Has υ r) {t : Ref} (ht : AndNew T σ τ t) : AndNew T σ υ t := ht.imp id fun hn => ⟨hn.1, h t hn.2⟩

/-- A cell whose fields stay the same is followed as before. -/
theorem whole_later {σ₀ : M.Store} (h : ∀ r, Has σ r → Has τ r) {t : Ref} (hf : M.fields τ t = M.fields σ t) (hw : WholeIn (AndNew T σ₀) σ t) : WholeIn (AndNew T σ₀) τ t :=
  ⟨h t hw.1, fun s hs => .later h (hw.2 s (hf ▸ hs))⟩

/-- What somebody can get to who has only these cells at first. -/
def Reach.from (hM : CellLaws M) (hA : AnswersAdd M) (T : Ref → Prop) (σ₀ : M.Store) : Reach M where
  laws := hM
  Good σ := Touches hidden T σ₀ σ ∧ IntrinsicsIn (AndNew T σ₀) σ
  Has := AndNew T σ₀
  cell hσ hr hx := hσ.1.cells hr hx
  intrinsics hσ hr h := hσ.2 _ _ hr h
  alloc {σ k fs} hσ hf hi := by
    have h := Touches.alloc hM (k := k) hσ.1.shut hf
    have hn := has_alloc hM σ k fs
    have same {t : Ref} (ht : Addresses.Has σ t) : M.fields (M.alloc σ k fs).2 t = M.fields σ t := fields_of_cell (by rw [hM.alloc, ite_eq_right (Nat.ne_of_lt ht)])
    have keep {t : Ref} (hw : WholeIn (AndNew T σ₀) σ t) := whole_later h.has (same hw.1) hw
    refine ⟨⟨hσ.1.trans h, fun r is hr hm => ?_⟩, .inr ⟨fun hr => hn.1 (hσ.1.has _ hr), hn.2⟩, fun t ht => ⟨.later h.has ht, keep⟩⟩
    obtain ⟨x, hx, he⟩ := cell_of_fields hm
    rw [hM.alloc] at hx
    split at hx
    · cases hx; rw [← he] at hm; exact keep (hi is hm)
    · next hne =>
      have hs : M.fields (M.alloc σ k fs).2 r = M.fields σ r := fields_of_cell (by rw [hM.alloc, ite_eq_right hne])
      rw [hs] at hm
      have hr' : AndNew T σ₀ σ r := hr.imp id fun hh => ⟨hh.1, by
        have := hM.below (σ := σ) (r := r) (by rw [hx]; exact Option.some_ne_none _); exact this⟩
      exact keep (hσ.2 r is hr' hm)
  change {σ τ r f} hσ hr hf hw hi hτ := by
    have h := Touches.change hσ.1.shut hr hf hτ
    have keep {t : Ref} (ht : WholeIn (AndNew T σ₀) σ t) : WholeIn (AndNew T σ₀) τ t := by
      refine ⟨h.has t ht.1, fun s hs => .later h.has ?_⟩
      obtain ⟨p, hp, _⟩ := List.mem_flatMap.1 hs
      obtain ⟨x, hx, he⟩ := cell_of_fields hp
      rw [hτ.cells] at hx
      split at hx
      · obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 hx
        rw [← he] at hs
        refine hw c (fun u hu => ht.2 u ?_) s hs
        have : c.fields = M.fields σ t := by
          unfold cellAt at hc; obtain ⟨k, _, rfl⟩ := Option.map_eq_some_iff.1 hc; rfl
        rw [← this]; exact hu
      · next hne => exact ht.2 s (fields_of_cell (σ := σ) (τ := τ) (by rw [hτ.cells, ite_eq_right hne]) ▸ hs)
    refine ⟨⟨hσ.1.trans h, fun r' is hr' hm => ?_⟩, fun t ht => ⟨.later h.has ht, keep⟩⟩
    obtain ⟨x, hx, he⟩ := cell_of_fields hm
    have old : AndNew T σ₀ σ r' := hr'.imp id fun hh => ⟨hh.1, by have := hh.2; unfold Addresses.Has at this ⊢; rw [hτ.next] at this; exact this⟩
    rw [hτ.cells] at hx
    split at hx
    · obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 hx
      rw [← he] at hm
      rcases hi c is hm with hm | hm
      · refine keep (hσ.2 r' is old ?_)
        have : c.fields = M.fields σ r' := by
          unfold cellAt at hc; obtain ⟨k, _, rfl⟩ := Option.map_eq_some_iff.1 hc; rfl
        rw [← this]; exact hm
      · exact keep hm
    · next hne =>
      rw [fields_of_cell (σ := σ) (τ := τ) (by rw [hτ.cells, ite_eq_right hne])] at hm
      exact keep (hσ.2 r' is old hm)
  answers {σ τ what args v} hσ ha h := by
    have has : ∀ r, Addresses.Has σ r → Addresses.Has τ r := fun r hr => (hA.old h r hr).1
    have keep {t : Ref} (hw : WholeIn (AndNew T σ₀) σ t) : WholeIn (AndNew T σ₀) τ t := whole_later has (fields_of_cell (hA.old h t hw.1).2) hw
    have given {t : Ref} (ht : t ∈ Holds.refs args ∨ ¬Addresses.Has σ t ∧ Addresses.Has τ t) : AndNew T σ₀ τ t := ht.elim (fun ht => .later has (ha t ht)) fun hn => .inr ⟨fun h₀ => hn.1 (hσ.1.has t h₀), hn.2⟩
    refine ⟨⟨⟨fun r hr => has r (hσ.1.has r hr), fun r hr hT => (hA.old h r (hσ.1.has r hr)).2.trans (hσ.1.others r hr hT), fun {r x} hr hx t ht => ?_⟩, fun r is hr hm => ?_⟩,
      fun t ht => ⟨.later has ht, keep⟩, fun t ht => given (hA.value h t ht)⟩
    · by_cases hs : Addresses.Has σ r
      · rw [(hA.old h r hs).2] at hx
        exact .later has (hσ.1.cells (hr.imp id fun hh => ⟨hh.1, hs⟩) hx t ht)
      · exact given ((hA.new h r x hs hx).1 t ht)
    · by_cases hs : Addresses.Has σ r
      · rw [fields_of_cell (hA.old h r hs).2] at hm
        exact keep (hσ.2 r is (hr.imp id fun hh => ⟨hh.1, hs⟩) hm)
      · obtain ⟨x, hx, he⟩ := cell_of_fields hm
        exact absurd rfl ((hA.new h r x hs hx).2 _ (he ▸ hm))

variable {H : HostOps M} [Holds H.State] {P : Program}

/-- Whether a configuration is calm: while a collection asks for its jobs, nothing looks for garbage, and no context is suspended. -/
def IsCalm (P : Program) (c : Config M H) : Prop := looksBelow P c = true → ∀ f ∈ c.frames.drop 1, isAsking f = false

/-- spec 013 FR5: whoever has only some cells at first gets only to these and to new ones in a whole run, as long as it is calm. -/
theorem reaches_fine {G : Reach M} (hP : Keeps P) (hH : Reach.HostKeeps H) {c d : Config M H} {cs : List H.Choice} (run : Reaches P H c cs d) (hc : G.Fine c)
    (calm : ∀ cs e, Reaches P H c cs e → IsCalm P e) : G.Fine d ∧ G.Later c.store d.store := by
  induction run with
  | refl => exact ⟨hc, .refl _⟩
  | @step c c' d x cs h _ ih =>
    have one : G.Fine c' ∧ G.Later c.store c'.store := by
      have he := Reach.step_ends hP hH hc (calm [] c .refl)
      rcases step_spec.1 h with ⟨e, _⟩ | ⟨k, y, e, _, hy⟩
      · rw [e] at he; exact he
      · rw [e] at he; exact he y c' hy
    have rest := ih one.1 fun cs e hr => calm _ e (.step h hr)
    exact ⟨rest.1, one.2.trans rest.2⟩

end

end Ecma.Machine.Addresses
