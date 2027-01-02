import Ecma.Machine.Addresses.Calm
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

/-- What the implementation answers to an operation leaves each cell as it was. It can make new ones, which have only what the operation was given, or what is new too, no [[Intrinsics]], and nothing
that waits. -/
structure AnswersAdd (M : Model) : Prop where
  old : ∀ {σ τ : M.Store} {what : Name} {args : List (Value M)} {v : Value M}, M.implementation what args σ = some (.ok (v, τ)) → ∀ r, Has σ r → Has τ r ∧ cellAt τ r = cellAt σ r
  new : ∀ {σ τ : M.Store} {what : Name} {args : List (Value M)} {v : Value M}, M.implementation what args σ = some (.ok (v, τ)) → ∀ r x, ¬Has σ r → cellAt τ r = some x →
    (∀ t ∈ x.refs, t ∈ Holds.refs args ∨ ¬Has σ t ∧ Has τ t) ∧ (∀ p ∈ x.fields, p.1 ≠ n%"Intrinsics") ∧ x.suspended = []
  value : ∀ {σ τ : M.Store} {what : Name} {args : List (Value M)} {v : Value M}, M.implementation what args σ = some (.ok (v, τ)) → ∀ t ∈ v.refs, t ∈ Holds.refs args ∨ ¬Has σ t ∧ Has τ t

variable {T : Ref → Prop} {σ τ υ : M.Store}

theorem fields_of_cell {r : Ref} (h : cellAt τ r = cellAt σ r) : M.fields τ r = M.fields σ r := by
  have at_ : ∀ υ : M.Store, M.fields υ r = ((cellAt υ r).map (·.fields)).getD [] := fun υ => by
    unfold cellAt
    cases hk : M.kind υ r with
    | none => exact congrArg Contents.fields (M.laws.contents_none υ r hk)
    | some k => rfl
  rw [at_, at_, h]

/-- What waits in a cell, and nothing where there is none. -/
theorem suspended_at (σ : M.Store) (r : Ref) : M.suspended σ r = ((cellAt σ r).map (·.suspended)).getD [] := by
  unfold cellAt
  cases hk : M.kind σ r with
  | none => exact congrArg Contents.suspended (M.laws.contents_none σ r hk)
  | some k => rfl

/-- A field is there only where there is a cell. -/
theorem cell_of_fields {r : Ref} {p : Name × Value M} (h : p ∈ M.fields σ r) : ∃ x, cellAt σ r = some x ∧ x.fields = M.fields σ r := by
  cases hk : M.kind σ r with
  | none => rw [show M.fields σ r = [] from congrArg Contents.fields (M.laws.contents_none σ r hk)] at h; cases h
  | some k => exact ⟨_, by unfold cellAt; rw [hk]; rfl, rfl⟩

/-- All fields of the Records in [[Intrinsics]] are followed. -/
def IntrinsicsIn (Gets : M.Store → Ref → Prop) (σ : M.Store) : Prop := ∀ r is, Gets σ r → (n%"Intrinsics", .record is) ∈ M.fields σ r → WholeIn Gets σ is

/-- No activation that is busy waits in a context that can be got to. -/
def WaitsIn (V : View) (Gets : M.Store → Ref → Prop) (σ : M.Store) : Prop := ∀ r, Gets σ r → V.NoneBusy (M.suspended σ r)

/-- What is in a field that is not followed can be got to, or is one of these. -/
def AsideIn (V : View) (Left : Name × Value M → Prop) (Gets : M.Store → Ref → Prop) (σ : M.Store) : Prop :=
  ∀ r p, Gets σ r → p ∈ M.fields σ r → V.hides p.1 = true → (∀ t ∈ Holds.refs p, Gets σ t) ∨ Left p

/-- What could be got to still can be when no cell goes away. -/
theorem AndNew.later (h : ∀ r, Has τ r → Has υ r) {t : Ref} (ht : AndNew T σ τ t) : AndNew T σ υ t := ht.imp id fun hn => ⟨hn.1, h t hn.2⟩

/-- A cell whose fields stay the same is followed as before. -/
theorem whole_later {σ₀ : M.Store} (h : ∀ r, Has σ r → Has τ r) {t : Ref} (hf : M.fields τ t = M.fields σ t) (hw : WholeIn (AndNew T σ₀) σ t) : WholeIn (AndNew T σ₀) τ t :=
  ⟨h t hw.1, fun s hs => .later h (hw.2 s (hf ▸ hs))⟩

/-- What somebody can get to who has only these cells at first, in a view. `Left` is what the fields that are not followed have at first. -/
def Reach.fromIn (hM : CellLaws M) (hA : AnswersAdd M) (V : View) (Left : Name × Value M → Prop) (T : Ref → Prop) (σ₀ : M.Store) : Reach M where
  laws := hM
  V := V
  Left := Left
  Good σ := Touches V T σ₀ σ ∧ IntrinsicsIn (AndNew T σ₀) σ ∧ WaitsIn V (AndNew T σ₀) σ ∧ AsideIn V Left (AndNew T σ₀) σ
  Has := AndNew T σ₀
  cell hσ hr hx := hσ.1.cells hr hx
  intrinsics hσ hr h := hσ.2.1 _ _ hr h
  waits hσ hr := hσ.2.2.1 _ hr
  aside hσ hr hp hh := hσ.2.2.2 _ _ hr hp hh
  alloc {σ k fs} hσ hf ha hi := by
    have h := Touches.alloc hM (k := k) hσ.1.shut hf
    have hn := has_alloc hM σ k fs
    have same {t : Ref} (ht : Addresses.Has σ t) : M.fields (M.alloc σ k fs).2 t = M.fields σ t := fields_of_cell (by rw [hM.alloc, ite_eq_right (Nat.ne_of_lt ht)])
    have keep {t : Ref} (hw : WholeIn (AndNew T σ₀) σ t) := whole_later h.has (same hw.1) hw
    refine ⟨⟨hσ.1.trans h, fun r is hr hm => ?_, fun r hr => ?_, fun r p hr hm hh => ?_⟩, .inr ⟨fun hr => hn.1 (hσ.1.has _ hr), hn.2⟩, fun t ht => ⟨.later h.has ht, keep⟩⟩
    · obtain ⟨x, hx, he⟩ := cell_of_fields hm
      rw [hM.alloc] at hx
      split at hx
      · cases hx; rw [← he] at hm; exact keep (hi is hm)
      · next hne =>
        have hs : M.fields (M.alloc σ k fs).2 r = M.fields σ r := fields_of_cell (by rw [hM.alloc, ite_eq_right hne])
        rw [hs] at hm
        have hr' : AndNew T σ₀ σ r := hr.imp id fun hh => ⟨hh.1, by
          have := hM.below (σ := σ) (r := r) (by rw [hx]; exact Option.some_ne_none _); exact this⟩
        exact keep (hσ.2.1 r is hr' hm)
    · rw [suspended_at, hM.alloc]
      split
      · exact nofun
      · rw [← suspended_at]
        cases hx : cellAt σ r with
        | none => rw [suspended_at, hx]; exact nofun
        | some x => exact hσ.2.2.1 r (hr.imp id fun hh => ⟨hh.1, hM.below (by rw [hx]; exact Option.some_ne_none _)⟩)
    · obtain ⟨x, hx, he⟩ := cell_of_fields hm
      rw [hM.alloc] at hx
      split at hx
      · cases hx; rw [← he] at hm; exact (ha p hm hh).imp (fun hp t ht => .later h.has (hp t ht)) id
      · next hne =>
        have hs : M.fields (M.alloc σ k fs).2 r = M.fields σ r := fields_of_cell (by rw [hM.alloc, ite_eq_right hne])
        rw [hs] at hm
        exact (hσ.2.2.2 r p (hr.imp id fun hh => ⟨hh.1, hM.below (by rw [hx]; exact Option.some_ne_none _)⟩) hm hh).imp (fun hp t ht => .later h.has (hp t ht)) id
  change {σ τ r f} hσ hr hf hp hw hi hq hτ := by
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
    have before {r' : Ref} (hr' : AndNew T σ₀ τ r') : AndNew T σ₀ σ r' := hr'.imp id fun hh => ⟨hh.1, by have := hh.2; unfold Addresses.Has at this ⊢; rw [hτ.next] at this; exact this⟩
    refine ⟨⟨hσ.1.trans h, fun r' is hr' hm => ?_, fun r' hr' => ?_, fun r' p hr' hm hh => ?_⟩, fun t ht => ⟨.later h.has ht, keep⟩⟩
    · obtain ⟨x, hx, he⟩ := cell_of_fields hm
      have old := before hr'
      rw [hτ.cells] at hx
      split at hx
      · obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 hx
        rw [← he] at hm
        rcases hi c is hm with hm | hm
        · refine keep (hσ.2.1 r' is old ?_)
          have : c.fields = M.fields σ r' := by
            unfold cellAt at hc; obtain ⟨k, _, rfl⟩ := Option.map_eq_some_iff.1 hc; rfl
          rw [← this]; exact hm
        · exact keep hm
      · next hne =>
        rw [fields_of_cell (σ := σ) (τ := τ) (by rw [hτ.cells, ite_eq_right hne])] at hm
        exact keep (hσ.2.1 r' is old hm)
    · have old := hσ.2.2.1 r' (before hr')
      rw [suspended_at] at old
      rw [suspended_at, hτ.cells]
      split
      · revert old
        cases cellAt σ r' with
        | none => exact id
        | some c =>
          intro old
          show V.NoneBusy (f c).suspended
          rcases hq c with h | h
          · rw [h]; exact old
          · exact h
      · exact old
    · obtain ⟨x, hx, he⟩ := cell_of_fields hm
      have old := hσ.2.2.2 r' p (before hr')
      rw [hτ.cells] at hx
      split at hx
      · obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 hx
        rw [← he] at hm
        rcases hp c p hm with hm | hm
        · have : c.fields = M.fields σ r' := by
            unfold cellAt at hc; obtain ⟨k, _, rfl⟩ := Option.map_eq_some_iff.1 hc; rfl
          exact (old (this ▸ hm) hh).imp (fun hp t ht => .later h.has (hp t ht)) id
        · exact .inl fun t ht => .later h.has (hm t ht)
      · next hne =>
        rw [fields_of_cell (σ := σ) (τ := τ) (by rw [hτ.cells, ite_eq_right hne])] at hm
        exact (old hm hh).imp (fun hp t ht => .later h.has (hp t ht)) id
  answers {σ τ what args v} hσ ha h := by
    have has : ∀ r, Addresses.Has σ r → Addresses.Has τ r := fun r hr => (hA.old h r hr).1
    have keep {t : Ref} (hw : WholeIn (AndNew T σ₀) σ t) : WholeIn (AndNew T σ₀) τ t := whole_later has (fields_of_cell (hA.old h t hw.1).2) hw
    have given {t : Ref} (ht : t ∈ Holds.refs args ∨ ¬Addresses.Has σ t ∧ Addresses.Has τ t) : AndNew T σ₀ τ t := ht.elim (fun ht => .later has (ha t ht)) fun hn => .inr ⟨fun h₀ => hn.1 (hσ.1.has t h₀), hn.2⟩
    refine ⟨⟨⟨fun r hr => has r (hσ.1.has r hr), fun r hr hT => (hA.old h r (hσ.1.has r hr)).2.trans (hσ.1.others r hr hT), fun {r x} hr hx t ht => ?_⟩, fun r is hr hm => ?_, fun r hr => ?_, fun r p hr hm hh => ?_⟩,
      fun t ht => ⟨.later has ht, keep⟩, fun t ht => given (hA.value h t ht)⟩
    · by_cases hs : Addresses.Has σ r
      · rw [(hA.old h r hs).2] at hx
        exact .later has (hσ.1.cells (hr.imp id fun hh => ⟨hh.1, hs⟩) hx t ht)
      · exact given ((hA.new h r x hs hx).1 t (Cell.leads_sub ht))
    · by_cases hs : Addresses.Has σ r
      · rw [fields_of_cell (hA.old h r hs).2] at hm
        exact keep (hσ.2.1 r is (hr.imp id fun hh => ⟨hh.1, hs⟩) hm)
      · obtain ⟨x, hx, he⟩ := cell_of_fields hm
        exact absurd rfl ((hA.new h r x hs hx).2.1 _ (he ▸ hm))
    · by_cases hs : Addresses.Has σ r
      · rw [suspended_at, (hA.old h r hs).2, ← suspended_at]; exact hσ.2.2.1 r (hr.imp id fun hh => ⟨hh.1, hs⟩)
      · rw [suspended_at]
        cases hx : cellAt τ r with
        | none => exact nofun
        | some x => show V.NoneBusy x.suspended; rw [(hA.new h r x hs hx).2.2]; exact nofun
    · by_cases hs : Addresses.Has σ r
      · rw [fields_of_cell (hA.old h r hs).2] at hm
        exact (hσ.2.2.2 r p (hr.imp id fun hh => ⟨hh.1, hs⟩) hm hh).imp (fun hp t ht => .later has (hp t ht)) id
      · obtain ⟨x, hx, he⟩ := cell_of_fields hm
        exact .inl fun t ht => given ((hA.new h r x hs hx).1 t (List.mem_append_left _ (List.mem_flatMap.2 ⟨p, he ▸ hm, ht⟩)))

/-- The same after a collection, when only what stands in [[UnregisterToken]] is not followed. -/
abbrev Reach.from (hM : CellLaws M) (hA : AnswersAdd M) (T : Ref → Prop) (σ₀ : M.Store) : Reach M := .fromIn hM hA afterwards (fun _ => True) T σ₀

variable {H : HostOps M} {P : Program} {S : AlgId → Bool}

/-- Two runs, one after the other, are one. -/
theorem reaches_append {c d e : Config M H} {cs ds : List H.Choice} (h : Reaches P H c cs d) (h' : Reaches P H d ds e) : Reaches P H c (cs ++ ds) e := by
  induction h with
  | refl => exact h'
  | step h _ ih => rw [List.append_assoc]; exact .step h (ih h')

/-- spec 013 FR5: whoever has only some cells at first gets only to these and to new ones in a whole run, when nothing else goes on in it while a collection asks for its jobs. -/
theorem reaches_fine [Holds H.State] {G : Reach M} (hV : G.V = afterwards) (hP : Keeps P) (hH : Reach.HostKeeps H) {c d : Config M H} {cs : List H.Choice} (run : Reaches P H c cs d) (hc : G.Fine c)
    (calm : ∀ cs e, Reaches P H c cs e → IsCalm P e) : G.Fine d ∧ G.Later c.store d.store := by
  induction run with
  | refl => exact ⟨hc, .refl _⟩
  | @step c c' d x cs h _ ih =>
    have one : G.Fine c' ∧ G.Later c.store c'.store := by
      have he := Reach.step_ends hV hP hH hc (calm [] c .refl)
      rcases step_spec.1 h with ⟨e, _⟩ | ⟨k, y, e, _, hy⟩
      · rw [e] at he; exact he
      · rw [e] at he; exact he y c' hy
    have rest := ih one.1 fun cs e hr => calm _ e (.step h hr)
    exact ⟨rest.1, one.2.trans rest.2⟩

/-- No collection is at its last steps in a configuration, neither in an activation nor in a context that waits. That is so where a run starts (`start_atRest`), and where each job after it does
(`done_atRest`, `next_atRest`). -/
structure AtRest (c : Config M H) : Prop where
  frames : NoneAsks c.frames
  waits : ∀ r, NoneAsks (M.suspended c.store r)
  /-- The Agent Record and the Records in [[Intrinsics]] are there. -/
  agent : Has c.store c.agent
  intrinsics : ∀ r is, (n%"Intrinsics", .record is) ∈ M.fields c.store r → Has c.store is

/-- §9.9.3: an implementation "may perform the following steps atomically", and to ask the host for a job is one of them. This is what the proofs need of that, for a program and its host: in no run does
another collection begin while one asks for its jobs, and no context is suspended then (`IsCalm`). Only these could see what the first one has taken. -/
def CollectsAtomically (P : Program) (H : HostOps M) : Prop := ∀ {c e : Config M H} {cs : List H.Choice}, AtRest c → Reaches P H c cs e → IsCalm P e

/-- What can be got to in a configuration at rest, if everything counts. -/
theorem AtRest.fine [Holds H.State] (hM : CellLaws M) (hA : AnswersAdd M) {c : Config M H} (hc : AtRest c) : (Reach.from hM hA (fun _ => True) c.store).Fine c :=
  have all {υ : M.Store} {r : Ref} : AndNew (fun _ => True) c.store υ r := .inl trivial
  ⟨⟨.refl fun _ _ _ _ => trivial, fun r is _ hm => ⟨hc.intrinsics r is hm, fun _ _ => all⟩, fun r _ => hc.waits r, fun _ _ _ _ _ => .inr trivial⟩, fun _ _ => all, fun _ _ => all, all, ⟨hc.agent, fun _ _ => all⟩, fun _ _ => all⟩

/-- spec 013 FR5: a program and its host collect atomically when only algorithms run for the request of a job that neither collect, nor suspend a context, nor let one go on (`Quiet`, which is computed,
and `HostStays`). -/
theorem atomic_of [Holds H.State] (hM : CellLaws M) (hA : AnswersAdd M) (hP : Keeps P) (hS : Quiet P S) (hH : Reach.HostKeeps H) (hJ : HostStays P H S) : CollectsAtomically P H := by
  have go {G : Reach M} (hV : G.V = afterwards) {c d : Config M H} {cs : List H.Choice} (run : Reaches P H c cs d) : G.Fine c → Undisturbed S c.frames → Undisturbed S d.frames := by
    induction run with
    | refl => exact fun _ hu => hu
    | @step c c' d x cs h _ ih =>
      intro hc hu
      have he := Reach.step_ends hV hP hH hc (calm_of_undisturbed hS hu)
      refine ih ?_ (undisturbed_step hV hP hS hJ hc hu h)
      rcases step_spec.1 h with ⟨e, _⟩ | ⟨k, y, e, _, hy⟩
      · rw [e] at he; exact he.1
      · rw [e] at he; exact (he y c' hy).1
  intro c e cs hc run
  exact calm_of_undisturbed hS (go rfl run (hc.fine hM hA) (undisturbed_of hc.frames))

end

end Ecma.Machine.Addresses
