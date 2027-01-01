import Ecma.Machine.Run

/-!
# Executions that are oblivious to WeakRefs (§9.9.2)

"For some set of objects and/or symbols _S_ a _hypothetical WeakRef-oblivious_ execution with respect to _S_ is an execution whereby the abstract operation WeakRefDeref of a WeakRef whose
referent is an element of _S_ always returns *undefined*." No program runs like that: whether a set is live is a question about all executions that could follow.
-/

namespace Ecma.Machine.Liveness

variable {M : Model} {H : HostOps M}

/-- The next step calls WeakRefDeref of a WeakRef whose referent is an element of `S`. -/
def Derefs (P : Program) (S : Value M → Prop) (c : Config M H) : Prop :=
  ∃ r, nextCall P c = some (n%"WeakRefDeref", [.obj r]) ∧ S (M.field c.store r n%"WeakRefTarget")

/-- What runs is WeakRefDeref of a WeakRef whose referent is an element of `S`, called before. A collection that a program can see runs in that call, before it reads the referent (`Lower.garbageCall?`), and
when the collection is done and has not taken the referent, this is so. -/
def HasBegun (S : Value M → Prop) (c : Config M H) : Prop :=
  ∃ pc L dst fs, c.frames = .alg n%"WeakRefDeref" pc L dst :: fs ∧ ∃ r ∈ (local? L 0).refs, S (M.field c.store r n%"WeakRefTarget")

/-- A step of such an execution: WeakRefDeref of such a WeakRef returns *undefined* at once, whenever the WeakRef was made, and also when the call has begun before. Every other step is one of the machine. -/
inductive ObliviousStep (P : Program) (H : HostOps M) (S : Value M → Prop) : Config M H → Option H.Choice → Config M H → Prop where
  | deref {c alg pc L dst fs p d args vs σ} (i : Runs1 P c alg pc L dst fs p (.call d (.alg n%"WeakRefDeref") args)) (h : evalArgs (env P c fs) L args c.store = .ok vs σ)
      (hd : Derefs P S c) (hb : ¬HasBegun S c) : ObliviousStep P H S c none { tick c with frames := .alg alg (pc + 1) (setLocal L d .undefined) dst :: fs, store := σ }
  | begun {c pc L dst fs r fs'} (hf : c.frames = .alg n%"WeakRefDeref" pc L dst :: fs) (hr : r ∈ (local? L 0).refs) (hs : S (M.field c.store r n%"WeakRefTarget"))
      (hv : deliver fs dst .undefined = some fs') : ObliviousStep P H S c none { tick c with frames := fs' }
  | other {c x c'} (h : Step P H c x c') (hd : ¬Derefs P S c) (hb : ¬HasBegun S c) : ObliviousStep P H S c x c'

/-- Such an execution, from one configuration to another. -/
inductive ObliviousReaches (P : Program) (H : HostOps M) (S : Value M → Prop) : Config M H → List H.Choice → Config M H → Prop where
  | refl {c} : ObliviousReaches P H S c [] c
  | step {c c' c'' x cs} (h : ObliviousStep P H S c x c') (hr : ObliviousReaches P H S c' cs c'') : ObliviousReaches P H S c (x.toList ++ cs) c''

/-- §9.9.2: "always returns *undefined*": after a step that calls WeakRefDeref of such a WeakRef, the caller goes on with *undefined*. -/
theorem deref_is_undefined {P : Program} {S : Value M → Prop} {c c' : Config M H} {x : Option H.Choice} (h : ObliviousStep P H S c x c') (hd : Derefs P S c) (hb : ¬HasBegun S c) :
    x = none ∧ ∃ alg pc L dst fs d, c'.frames = .alg alg (pc + 1) (setLocal L d .undefined) dst :: fs ∧ c.frames = .alg alg pc L dst :: fs := by
  cases h with
  | deref i _ _ _ => exact ⟨rfl, _, _, _, _, _, _, rfl, i.frames⟩
  | begun hf hr hs _ => exact absurd ⟨_, _, _, _, hf, _, hr, hs⟩ hb
  | other _ hn _ => exact absurd hd hn

/-- §9.9.2: and so does one whose call has begun before. -/
theorem begun_is_undefined {P : Program} {S : Value M → Prop} {c c' : Config M H} {x : Option H.Choice} (h : ObliviousStep P H S c x c') (hb : HasBegun S c) :
    x = none ∧ ∃ pc L dst fs, c.frames = .alg n%"WeakRefDeref" pc L dst :: fs ∧ deliver fs dst .undefined = some c'.frames := by
  cases h with
  | deref _ _ _ hn => exact absurd hb hn
  | begun hf _ _ hv => exact ⟨rfl, _, _, _, _, hf, hv⟩
  | other _ _ hn => exact absurd hb hn

/-- An execution that is oblivious to nothing is one of the machine. -/
theorem oblivious_to_nothing {P : Program} {c c' : Config M H} {cs : List H.Choice} : ObliviousReaches P H (fun _ => False) c cs c' ↔ Reaches P H c cs c' := by
  have hn (c : Config M H) : ¬Derefs P (fun _ => False) c := fun ⟨_, _, h⟩ => h
  have hb (c : Config M H) : ¬HasBegun (fun _ => False) c := fun ⟨_, _, _, _, _, _, _, h⟩ => h
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | step h _ ih => cases h with
      | deref _ _ hd _ => exact absurd hd (hn _)
      | begun _ _ hs _ => exact hs.elim
      | other h _ _ => exact .step h ih
  · intro h
    induction h with
    | refl => exact .refl
    | step h _ ih => exact .step (.other h (hn _) (hb _)) ih

/-! ## One step, computed -/

variable {P : Program} {isIn : Value M → Bool}

def derefs (P : Program) (isIn : Value M → Bool) (c : Config M H) : Bool := match nextCall P c with
  | some (a, [.obj r]) => Nat.beq a n%"WeakRefDeref" && isIn (M.field c.store r n%"WeakRefTarget")
  | _ => false

def hasBegun (isIn : Value M → Bool) (c : Config M H) : Bool := match c.frames with
  | .alg a _ L _ :: _ => Nat.beq a n%"WeakRefDeref" && (local? L 0).refs.any fun r => isIn (M.field c.store r n%"WeakRefTarget")
  | _ => false

/-- What comes after a configuration with this choice, or without one, in an execution that is oblivious to what `isIn` says yes to. -/
def after (P : Program) (H : HostOps M) (isIn : Value M → Bool) (c : Config M H) (x : Option H.Choice) : Option (Config M H) :=
  match hasBegun isIn c, derefs P isIn c, x, c.frames with
  | true, _, none, .alg _ _ _ dst :: fs => (deliver fs dst .undefined).map fun fs => { tick c with frames := fs }
  | true, _, _, _ => none
  | false, true, none, .alg a pc L dst :: fs => match fetch P a pc with
    | some ⟨_, .call d _ args⟩ => match evalArgs (env P c fs) L args c.store with
      | .ok _ σ => some { tick c with frames := .alg a (pc + 1) (setLocal L d .undefined) dst :: fs, store := σ }
      | .fail _ _ => none
    | _ => none
  | false, true, _, _ => none
  | false, false, x, _ => match step P H c, x with
    | .next c', none => some c'
    | .needs _ k, some x => k x
    | _, _ => none

theorem derefs_iff {c : Config M H} : derefs P isIn c = true ↔ Derefs P (isIn · = true) c := by
  unfold derefs Derefs
  constructor
  · intro h
    split at h
    · next a r he =>
      rw [Bool.and_eq_true] at h
      exact ⟨r, by rw [he, Nat.eq_of_beq_eq_true h.1], h.2⟩
    · cases h
  · rintro ⟨r, he, h⟩
    rw [he]; simp only [Nat.beq_refl, Bool.true_and]; exact h

theorem hasBegun_iff {c : Config M H} : hasBegun isIn c = true ↔ HasBegun (isIn · = true) c := by
  unfold hasBegun HasBegun
  constructor
  · intro h
    split at h
    · next a pc L dst fs he =>
      rw [Bool.and_eq_true, List.any_eq_true] at h
      exact ⟨pc, L, dst, fs, by rw [he, Nat.eq_of_beq_eq_true h.1], h.2⟩
    · cases h
  · rintro ⟨pc, L, dst, fs, he, h⟩
    rw [he]; simp only [Nat.beq_refl, Bool.true_and]; exact List.any_eq_true.2 h

/-- §9.9.2: `after` is a step of such an execution. -/
theorem after_spec {c c' : Config M H} {x : Option H.Choice} : after P H isIn c x = some c' ↔ ObliviousStep P H (isIn · = true) c x c' := by
  have begun_of (h : hasBegun isIn c = false) : ¬HasBegun (isIn · = true) c := fun hb => by rw [hasBegun_iff.2 hb] at h; cases h
  have derefs_of (h : derefs P isIn c = false) : ¬Derefs P (isIn · = true) c := fun hb => by rw [derefs_iff.2 hb] at h; cases h
  constructor
  · intro h
    unfold after at h
    split at h
    · next hb hf =>
      obtain ⟨fs', hv, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨_, _, _, _, hf', r, hr, hs⟩ := hasBegun_iff.1 hb
      rw [hf] at hf'; cases hf'
      exact .begun hf hr hs hv
    · cases h
    · next hb hd hf =>
      split at h
      · next hl =>
        split at h
        · next he =>
          cases h
          have hn := derefs_iff.1 hd
          have hn₀ := hn
          obtain ⟨_, hn', _⟩ := hn₀
          unfold nextCall at hn'
          rw [hf] at hn'
          simp only [hl] at hn'
          split at hn'
          · next hi =>
            cases hi
            split at hn' <;> cases hn'
            exact .deref ⟨hf, hl⟩ he hn (begun_of hb)
          · cases hn'
        · cases h
      · cases h
    · cases h
    · next hb hd =>
      refine .other ?_ (derefs_of hd) (begun_of hb)
      split at h
      · next hs => cases h; exact step_spec.2 (.inl ⟨hs, rfl⟩)
      · next hs => obtain rfl := needs_config hs; exact step_spec.2 (.inr ⟨_, _, hs, rfl, h⟩)
      · cases h
  · intro h
    unfold after
    cases h with
    | deref i he hd hb =>
      have hb' : hasBegun isIn c = false := by rw [← Bool.not_eq_true]; exact fun h => hb (hasBegun_iff.1 h)
      rw [hb', derefs_iff.2 hd, i.frames]
      simp only [i.fetch, he]
    | begun hf hr hs hv =>
      rw [hasBegun_iff.2 ⟨_, _, _, _, hf, _, hr, hs⟩, hf]
      simp only [hv]; rfl
    | other h hd hb =>
      have hb' : hasBegun isIn c = false := by rw [← Bool.not_eq_true]; exact fun h => hb (hasBegun_iff.1 h)
      have hd' : derefs P isIn c = false := by rw [← Bool.not_eq_true]; exact fun h => hd (derefs_iff.1 h)
      rw [hb', hd']
      rcases step_spec.1 h with ⟨hs, rfl⟩ | ⟨k, y, hs, rfl, hk⟩ <;> simp only [hs]
      exact hk

/-- Whether a condition holds of each configuration that such an execution comes to, when each choice is one of `choices` and each execution ends within `n` steps. -/
def always (P : Program) (H : HostOps M) (isIn : Value M → Bool) (choices : List H.Choice) (holds : Config M H → Bool) : Nat → Config M H → Bool
  | 0, _ => false
  | n + 1, c => holds c && (none :: choices.map some).all fun x => match after P H isIn c x with
    | some c' => always P H isIn choices holds n c'
    | none => true

theorem always_spec {choices : List H.Choice} (hx : ∀ x, x ∈ choices) {holds : Config M H → Bool} : ∀ {n : Nat} {c d : Config M H} {cs : List H.Choice}, always P H isIn choices holds n c = true →
    ObliviousReaches P H (isIn · = true) c cs d → holds d = true
  | 0, _, _, _, h, _ => by cases h
  | n + 1, c, d, _, h, run => by
    unfold always at h
    rw [Bool.and_eq_true, List.all_eq_true] at h
    cases run with
    | refl => exact h.1
    | @step _ c' _ x _ hs run =>
      have := h.2 x (by cases x with
        | none => exact .head _
        | some x => exact .tail _ (List.mem_map.2 ⟨x, hx x, rfl⟩))
      rw [after_spec.2 hs] at this
      exact always_spec hx this run

end Ecma.Machine.Liveness
