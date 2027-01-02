import Ecma.Machine.Addresses.Frames

/-!
# A step goes no further than what the configuration has

`step_ends` (spec 013 FR5): what is in the activations, the contexts and the host after a step was there before, or can be got to from there, or is new. That needs a program that keeps to `Keeps`, and
the same of the host (`HostKeeps`).

A search for garbage and `suspend` look at all locals of the activations below them, also at those that are not read any more. So such a step asks that none of these is a collection that has taken
what it takes (`isAsking`).
-/

namespace Ecma.Machine.Addresses.Reach

open Ecma Ecma.Machine Ecma.Notation

variable {M : Model} {H : HostOps M} [Holds H.State] {G : Reach M} {σ τ υ : M.Store}

/-! ## Configurations -/

/-- All that a configuration has can be got to. -/
structure Fine (G : Reach M) (c : Config M H) : Prop where
  good : G.Good c.store
  frames : G.Kept c.store c.frames
  context : G.All c.store c.context
  agent : G.Has c.store c.agent
  whole : G.Whole c.store c.agent
  host : G.In c.store c.host

/-- What a step comes to from the store `σ`. A program can go on after a stop at a limit. -/
def Ends (G : Reach M) (σ : M.Store) : StepResult M H → Prop
  | .next c | .stop _ c => G.Fine c ∧ G.Later σ c.store
  | .needs _ k => ∀ x c, k x = some c → G.Fine c ∧ G.Later σ c.store
  | .done v c => G.Fine c ∧ G.Later σ c.store ∧ G.In c.store v

theorem Ends.before {r : StepResult M H} (h : G.Ends τ r) (hl : G.Later σ τ) : G.Ends σ r := by
  cases r with
  | next | stop => exact ⟨h.1, hl.trans h.2⟩
  | needs => exact fun x c hc => ⟨(h x c hc).1, hl.trans (h x c hc).2⟩
  | done => exact ⟨h.1, hl.trans h.2.1, h.2.2⟩

/-- What a host answers from the store `σ` goes no further. -/
def HostAnswers (G : Reach M) (σ : M.Store) : HostAnswer M H.State H.Choice → Prop
  | .value v τ h => G.Goes σ τ ∧ G.In τ v ∧ G.In τ h
  | .call _ args τ h => G.Goes σ τ ∧ G.In τ args ∧ G.In τ h
  | .choose answer => ∀ x v τ h, answer x = some (v, τ, h) → G.Goes σ τ ∧ G.In τ v ∧ G.In τ h
  | .stop _ => True

variable (H) in
/-- The host keeps no object that it can't get to, and gives none away. -/
def HostKeeps : Prop := ∀ (G : Reach M) (a : AlgId) (args : List (Value M)) (k : Nat) (σ : M.Store) (h : H.State), G.Good σ → G.In σ args → G.In σ h → G.HostAnswers σ (H.op a args k σ h)

/-! ## What a step has -/

section
variable {alg : AlgId} {pc : Nat} {L : Locals M} {dst : Nat} {fs : List (Frame M.toSorts)} {cx : List Ref} {ag : Ref} {h : H.State} {k : Nat} {p : StepPath} {P : Machine.Program}

/-- The locals that count, here and at the next instruction, and all that is around them, can be got to. -/
structure Ready (G : Reach M) (alg : AlgId) (pc : Nat) (L : Locals M) (fs : List (Frame M.toSorts)) (cx : List Ref) (ag : Ref) (h : H.State) (σ : M.Store) : Prop where
  good : G.Good σ
  top : G.TopIn σ alg pc L
  next : G.TopIn σ alg (pc + 1) L
  frames : G.Kept σ fs
  context : G.All σ cx
  agent : G.Has σ ag
  whole : G.Whole σ ag
  host : G.In σ h

theorem Ready.later (r : G.Ready alg pc L fs cx ag h σ) (hg : G.Goes σ τ) : G.Ready alg pc L fs cx ag h τ :=
  ⟨hg.1, hg.2.top r.top, hg.2.top r.next, hg.2.kept r.frames, hg.2.all r.context, hg.2.has r.agent, hg.2.whole r.agent r.whole, hg.2.in r.host⟩

theorem Ready.around (hP : Suits P G.V) (r : G.Ready alg pc L fs cx ag h σ) : G.Around σ ⟨P, fs, cx, ag⟩ :=
  ⟨fun _ hv => nodeOfFrames_in hP.nodes r.frames hv, r.context, r.agent, r.whole⟩

theorem activation_in {a : AlgId} {pc dst : Nat} (hL : G.TopIn σ a pc L) (hf : G.Kept σ fs) : G.Kept σ (Frame.alg a pc L dst :: fs) := kept_alg.2 ⟨hL, hf⟩

theorem Ready.fine (r : G.Ready alg pc L fs cx ag h σ) {pc' : Nat} (hp : G.TopIn σ alg pc' L) : G.Fine (H := H) ⟨.alg alg pc' L dst :: fs, cx, ag, σ, h, k⟩ :=
  ⟨r.good, activation_in hp r.frames, r.context, r.agent, r.whole, r.host⟩

/-- The same with another value in a local. -/
theorem Ready.set (r : G.Ready alg pc L fs cx ag h σ) {d : Nat} {v : Value M} (hv : G.In σ v) : G.Ready alg pc (setLocal L d v) fs cx ag h σ :=
  ⟨r.good, r.top.set hv, r.next.set hv, r.frames, r.context, r.agent, r.whole, r.host⟩

/-- The same with other locals, all of which can be got to. -/
theorem Ready.locals (r : G.Ready alg pc L fs cx ag h σ) {L' : Locals M} (hL : G.Here σ L') : G.Ready alg pc L' fs cx ag h σ :=
  ⟨r.good, topIn_of hL, topIn_of hL, r.frames, r.context, r.agent, r.whole, r.host⟩

theorem Ready.stops (r : G.Ready alg pc L fs cx ag h σ) {why : Fault} : G.Ends σ (stopHere (H := H) alg pc L dst fs cx ag h k p why σ) := ⟨r.fine r.top, .refl σ⟩

theorem Ready.fails (r : G.Ready alg pc L fs cx ag h σ) : G.Ends σ (assertionFailed (H := H) alg pc L dst fs cx ag h k p σ) := ⟨r.fine r.top, .refl σ⟩

theorem Ready.goes (r : G.Ready alg pc L fs cx ag h σ) : G.Ends σ (goOn (H := H) alg pc L dst fs ag h k cx σ) := ⟨r.fine r.next, .refl σ⟩

theorem Ready.with (r : G.Ready alg pc L fs cx ag h σ) {d : Nat} {v : Value M} (hv : G.In σ v) : G.Ends σ (goOnWith (H := H) alg pc L dst fs cx ag h k d v σ) :=
  ⟨(r.set hv).fine (r.set hv).next, .refl σ⟩

theorem deliver_in {v : Value M} (hv : G.In σ v) : ∀ {fs gs : List (Frame M.toSorts)} {d : Nat}, G.Kept σ fs → deliver fs d v = some gs → G.Kept σ gs
  | [], _, _, _, h => by cases h
  | .alg a pc L d' :: fs, gs, d, hf, h => by
    unfold deliver at h; cases h
    rw [kept_alg] at hf
    exact activation_in (TopIn.set hf.1 hv) hf.2
  | .resumed c d' :: fs, gs, d, hf, h => by
    unfold deliver at h
    exact deliver_in hv (kept_resumed.1 hf).2 h

theorem returnValue_ends {v : Value M} (hσ : G.Good σ) (hf : G.Kept σ fs) (hc : G.All σ cx) (ha : G.Has σ ag) (hw : G.Whole σ ag) (hh : G.In σ h) (hv : G.In σ v) :
    G.Ends σ (returnValue (H := H) dst fs cx ag h k v σ) := by
  unfold returnValue
  split
  · next hd => exact ⟨⟨hσ, deliver_in hv hf hd, hc, ha, hw, hh⟩, .refl σ⟩
  · exact ⟨⟨hσ, kept_nil, hc, ha, hw, hh⟩, .refl σ, hv⟩

theorem Ready.returns (r : G.Ready alg pc L fs cx ag h σ) {v : Value M} (hv : G.In σ v) : G.Ends σ (returnValue (H := H) dst fs cx ag h k v σ) :=
  returnValue_ends r.good r.frames r.context r.agent r.whole r.host hv

/-! ## Instructions -/

section
variable (r : G.Ready alg pc L fs cx ag h σ)
include r

theorem putIn_ends {d : Nat} {x : Res M (Value M)} (hx : G.Gives σ x) : G.Ends σ (putIn (H := H) alg pc L dst fs cx ag h k p d x) := by
  cases x with
  | ok v τ => exact ((r.later ⟨hx.1, hx.2.1⟩).with hx.2.2).before hx.2.1
  | fail => exact (r.later hx).stops.before hx.2

theorem putInField_ends {f : Name} {x : Res M (List (Value M))} (hx : G.Gives σ x)
    (hi : f = n%"Intrinsics" → ∀ a is τ, x = .ok [a, .record is] τ → G.Whole τ is) : G.Ends σ (putInField (H := H) alg pc L dst fs cx ag h k p f x) := by
  cases x with
  | ok vs τ =>
    obtain ⟨hτ, hl, hv⟩ := hx
    have r := r.later ⟨hτ, hl⟩
    refine Ends.before ?_ hl
    have set {a : Value M} {t : Ref} {v : Value M} (he : vs = [a, v]) (ht : G.Has τ t) (hv : G.In τ v) : G.Ends τ (goOn (H := H) alg pc L dst fs ag h k cx (M.setField τ t f v)) :=
      have h := setField_fits (f := f) hτ ht hv fun hf is hv => hi hf a is τ (by rw [he, hv])
      (r.later h).goes.before h.2
    unfold putInField
    split
    · next heq => cases heq; rw [in_cons, in_record, in_cons] at hv; exact set rfl hv.1 hv.2.1
    · next heq =>
      cases heq; rw [in_cons, in_obj, in_cons] at hv
      split
      · exact set rfl hv.1 hv.2.1
      · exact r.stops
    · next heq => cases heq; exact r.stops
    · next heq => cases heq
  | fail => exact (r.later hx).stops.before hx.2

omit r in
theorem elements_in {l : Value M} {t : Ref} (hl : G.In σ l) (h : elements? l = some t) : G.Has σ t := by
  cases l <;> first | (cases h; done) | (cases h; first | (rw [in_listRef] at hl; exact hl) | (rw [in_record] at hl; exact hl))

theorem putInList_ends {x : Res M (List (Value M))} (hx : G.Gives σ x) : G.Ends σ (putInList (H := H) alg pc L dst fs cx ag h k p x) := by
  cases x with
  | ok vs τ =>
    obtain ⟨hτ, hl, hv⟩ := hx
    have r := r.later ⟨hτ, hl⟩
    refine Ends.before ?_ hl
    unfold putInList
    split
    · next n _ _ heq =>
      cases heq; rw [in_cons, in_cons, in_cons] at hv
      split
      · next ht =>
        split
        · have h := setElem_goes (G := G) (i := n) hτ (elements_in hv.1 ht) hv.2.2.1
          exact (r.later h).goes.before h.2
        · exact r.stops
      · exact r.stops
    · next heq => cases heq; exact r.stops
    · next heq => cases heq
  | fail => exact (r.later hx).stops.before hx.2

theorem actOn_ends {a : Action} {x : Res M (List (Value M))} (hx : G.Gives σ x)
    (ha : ∀ vs τ, x = .ok vs τ → G.Good τ → G.Later σ τ → G.In τ vs → G.Acts τ (Act.run a ⟨P, fs, cx, ag⟩ vs τ cx)) : G.Ends σ (actOn (H := H) alg pc L dst fs cx ag h k p a ⟨P, fs, cx, ag⟩ x) := by
  cases x with
  | ok vs τ =>
    obtain ⟨hτ, hl, hv⟩ := hx
    have r := r.later ⟨hτ, hl⟩
    refine Ends.before ?_ hl
    have h := ha vs τ rfl hτ hl hv
    show G.Ends τ (acted (H := H) alg pc L dst fs cx ag _ k p (Act.run a ⟨P, fs, cx, ag⟩ vs τ cx))
    revert h
    cases Act.run a ⟨P, fs, cx, ag⟩ vs τ cx with
    | ok υ cx' =>
      intro h
      have r := r.later ⟨h.1, h.2.1⟩
      exact (Ready.goes ⟨r.good, r.top, r.next, r.frames, h.2.2, r.agent, r.whole, r.host⟩).before h.2.1
    | fail => intro h; exact (r.later h).stops.before h.2
  | fail => exact (r.later hx).stops.before hx.2

theorem started_ends {q : Proc} {d : Nat} {x : Res M (List (Value M))} (hx : G.Gives σ x) : G.Ends σ (started (H := H) alg pc L dst fs cx ag h k p q d x) := by
  cases x with
  | ok vs τ =>
    have r := r.later ⟨hx.1, hx.2.1⟩
    exact ⟨⟨r.good, activation_in (topIn_of (initialLocals_in hx.2.2)) (activation_in r.next r.frames), r.context, r.agent, r.whole, r.host⟩, hx.2.1⟩
  | fail => exact (r.later hx).stops.before hx.2

theorem asked_ends {q : Proc} {d : Nat} {x : Res M (List (Value M))} (hx : G.Gives σ x) : G.Ends σ (asked (H := H) alg pc L dst fs cx ag h k p P q d x) := by
  cases x with
  | ok vs τ =>
    have r := r.later ⟨hx.1, hx.2.1⟩
    refine Ends.before ?_ hx.2.1
    have h : G.Answers τ (q.known P cx ag vs τ) := by
      unfold Proc.known
      split
      · exact .none hx.1
      · exact answer_goes hx.1 r.context r.agent hx.2.2
    unfold asked
    simp only
    split
    · next υ hk =>
      rw [hk] at h
      obtain ⟨hυ, hl, _⟩ : G.Good υ ∧ G.Later τ υ ∧ _ := h
      exact (started_ends (r.later ⟨hυ, hl⟩) (x := .ok vs υ) ⟨hυ, .refl υ, hl.in hx.2.2⟩).before hl
    · next hk =>
      rw [hk] at h
      have r := r.later ⟨h.1, h.2.1⟩
      exact (r.with (h.2.2 _ rfl)).before h.2.1
  | fail => exact (r.later hx).stops.before hx.2

theorem answered_ends {d : Nat} {σ₀ : M.Store} {h₀ : H.State} (r₀ : G.Ready alg pc L fs cx ag h₀ σ₀) {x : HostAnswer M H.State H.Choice} (hl₀ : G.Later σ₀ σ) (hx : G.HostAnswers σ x) :
    G.Ends σ₀ (answered (H := H) alg pc L dst fs cx ag k p P d σ₀ h₀ x) := by
  cases x with
  | value v τ h' =>
    have r := r.later hx.1
    exact (Ready.with ⟨r.good, r.top, r.next, r.frames, r.context, r.agent, r.whole, hx.2.2⟩ hx.2.1).before (hl₀.trans hx.1.2)
  | call a args τ h' =>
    have r := r.later hx.1
    have r : G.Ready alg pc L fs cx ag h' τ := ⟨r.good, r.top, r.next, r.frames, r.context, r.agent, r.whole, hx.2.2⟩
    refine Ends.before ?_ (hl₀.trans hx.1.2)
    unfold answered
    simp only
    split
    · exact started_ends r (bindArgs_gives hx.1.1 hx.2.1)
    · exact r.stops
    · exact r.stops
  | choose answer =>
    intro x c hc
    simp only at hc
    split at hc
    · next v τ h' ha =>
      cases hc
      have hx := hx x v τ h' ha
      have r := r.later hx.1
      exact ⟨Ready.fine ⟨r.good, r.top.set hx.2.1, r.next.set hx.2.1, r.frames, r.context, r.agent, r.whole, hx.2.2⟩ (r.next.set hx.2.1), hl₀.trans hx.1.2⟩
    · cases hc
  | stop why => exact ⟨r₀.fine r₀.top, .refl σ₀⟩

omit r in
theorem evaluationOf_seen (V : View) (n : ParseNode) : V.hides (evaluationOf n) = false := by
  have : n%"Evaluation" * 2 ^ 64 ≤ evaluationOf n := Nat.le_trans (Nat.le_add_right _ n.id) (Nat.le_mul_of_pos_right _ (by decide))
  apply View.follows_of <;> (intro h; rw [h] at this; exact absurd this (by decide))

/-- What a call runs, and with which arguments. -/
theorem resolve_in {f : Callee} {args : List (Value M)} {t : Target M} (hf : callsWell G.V.hides f = true) (ha : G.In σ args) (h : resolve ⟨P, fs, cx, ag⟩ σ f args = .ok t) : G.In σ t.args := by
  have hσ := r.good
  unfold resolve at h
  split at h
  · cases h; exact ha
  · split at h
    · split at h
      · obtain rfl := (notOfItsObject_ok h).1; exact ha
      · cases h
    · cases h
  · next m _ _ =>
    rw [in_cons, in_obj] at ha
    have hm := internalMethodOf_in (E := ⟨P, fs, cx, ag⟩) (m := m) hσ ha.1 (by simpa [callsWell] using hf)
    split at h
    · obtain rfl := (ofItsObject_ok h).1; rw [in_cons, in_obj]; exact ha
    · next hc => obtain rfl := (notOfItsObject_ok h).1; rw [hc, in_closure] at hm; rw [in_append, in_cons, in_obj]; exact ⟨hm, ha⟩
    · cases h
  · split at h
    · cases h
    · obtain rfl := (notOfItsObject_ok h).1; rw [in_cons, in_closure] at ha; rw [in_append]; exact ha
  · obtain rfl := (notOfItsObject_ok h).1; rw [in_cons] at ha; exact ha.2
  · next op t n args =>
    rw [in_cons, in_node] at ha
    split at h
    · split at h
      · next r n' _ =>
        cases h
        have hf := seen_in (f := evaluationOf n') hσ ha.1 (evaluationOf_seen G.V n')
        have target : G.In σ (.node t n' :: kidArgs t n'.kids r.kids ++ args) := by rw [List.cons_append, in_cons, in_node, in_append]; exact ⟨ha.1, kidArgs_in ha.1, ha.2⟩
        unfold ruleTarget
        simp only
        split
        · split
          · next hc => rw [hc, in_closure] at hf; split <;> first | exact target | exact hf
          · exact target
        · exact target
      · cases h
    · cases h
  · rw [in_cons, in_obj, in_cons, in_cons, in_listRef, in_cons] at ha
    have hb := field_in (f := n%"Behaviour") hσ ha.1 (by decide)
    have hl := elems_in hσ ha.2.2.1
    split at h
    · obtain rfl := (notOfItsObject_ok h).1; rw [in_cons, in_cons]; exact ⟨ha.2.1, ha.2.2.2.1, hl⟩
    · next hc =>
      obtain rfl := (notOfItsObject_ok h).1
      rw [hc, in_closure] at hb
      rw [in_append]
      refine ⟨hb, ?_⟩
      unfold behaviourArgs
      split
      · rw [in_cons, in_cons]; exact ⟨ha.2.1, ha.2.2.2.1, hl⟩
      · exact hl
    · cases h
  · cases h

theorem callWith_ends (hP : Suits P G.V) (hH : HostKeeps H) {d : Nat} {f : Callee} (hf : callsWell G.V.hides f = true) {x : Res M (List (Value M))} (hx : G.Gives σ x) :
    G.Ends σ (callWith alg pc L dst fs cx ag k p ⟨P, fs, cx, ag⟩ H h d f σ x) := by
  cases x with
  | ok vs τ =>
    have r' := r.later ⟨hx.1, hx.2.1⟩
    unfold callWith
    simp only
    split
    · next which _ =>
      refine Ends.before ?_ hx.2.1
      have he : G.Gives τ (callError ⟨P, fs, cx, ag⟩ which alg τ) := by
        unfold callError
        split
        · exact errorWith_gives hx.1 (r'.around hP) (by rw [in_enum]; trivial)
        · exact ⟨hx.1, .refl τ⟩
      revert he
      cases callError ⟨P, fs, cx, ag⟩ which alg τ with
      | ok e υ => intro he; exact ((r'.later ⟨he.1, he.2.1⟩).with (by unfold thrownAt; rw [in_completion, in_enum]; exact ⟨he.2.2, trivial⟩)).before he.2.1
      | fail => intro he; exact (r'.later he).stops.before he.2
    · unfold enter
      split
      · next t ht =>
        have ha := resolve_in r' hf hx.2.2 ht
        split
        · exact (asked_ends r' (bindArgs_gives hx.1 ha)).before hx.2.1
        · exact answered_ends r' r hx.2.1 (hH G _ _ _ _ _ hx.1 ha r'.host)
        · exact r'.stops.before hx.2.1
      · exact r'.stops.before hx.2.1
  | fail => exact (r.later hx).stops.before hx.2

theorem returned_ends {x : Res M (Value M)} (hx : G.Gives σ x) : G.Ends σ (returned (H := H) alg pc L dst fs cx ag h k p x) := by
  cases x with
  | ok v τ => exact ((r.later ⟨hx.1, hx.2.1⟩).returns hx.2.2).before hx.2.1
  | fail => exact (r.later hx).stops.before hx.2

theorem unwrapped_ends {d : Nat} {x : Res M (Value M)} (hx : G.Gives σ x) : G.Ends σ (unwrapped (H := H) alg pc L dst fs cx ag h k p d x) := by
  cases x with
  | ok v τ =>
    obtain ⟨hτ, hl, hv⟩ := hx
    have r := r.later ⟨hτ, hl⟩
    refine Ends.before ?_ hl
    unfold unwrapped
    split
    · next heq =>
      cases heq
      split
      · rw [in_completion] at hv; exact r.with hv.1
      · exact r.returns hv
    · next heq => cases heq; exact r.stops
    · next heq => cases heq
  | fail => exact (r.later hx).stops.before hx.2

theorem normalOnly_ends {d : Nat} {x : Res M (Value M)} (hx : G.Gives σ x) : G.Ends σ (normalOnly (H := H) alg pc L dst fs cx ag h k p d x) := by
  cases x with
  | ok v τ =>
    obtain ⟨hτ, hl, hv⟩ := hx
    have r := r.later ⟨hτ, hl⟩
    refine Ends.before ?_ hl
    unfold normalOnly
    split
    · next heq =>
      cases heq
      split
      · rw [in_completion] at hv; exact r.with hv.1
      · exact r.stops
      · exact r.fails
    · next heq => cases heq; exact r.stops
    · next heq => cases heq
  | fail => exact (r.later hx).stops.before hx.2

/-! ## Generators -/

theorem runContext_ends {c : Ref} {d : Nat} {above : Option (List (Frame M.toSorts))} (hc : G.Has σ c) (ha : ∀ gs, above = some gs → G.Kept σ gs) :
    G.Ends σ (runContext (H := H) alg pc L dst fs cx ag h k p c d σ above) := by
  cases above with
  | none => exact r.stops
  | some gs =>
    have hs := setSuspended_goes (G := G) (fs := []) r.good hc kept_nil nofun
    have r := r.later hs
    refine ⟨⟨hs.1, ?_, r.context, r.agent, r.whole, r.host⟩, hs.2⟩
    rw [kept_append, kept_resumed]
    exact ⟨hs.2.kept (ha gs rfl), hs.2.has hc, activation_in r.next r.frames⟩

theorem resumeWith_ends {d : Nat} {x : Res M (List (Value M))} (hx : G.Gives σ x) : G.Ends σ (resumeWith (H := H) alg pc L dst fs cx ag h k p d x) := by
  cases x with
  | ok vs τ =>
    obtain ⟨hτ, hl, hv⟩ := hx
    have r := r.later ⟨hτ, hl⟩
    refine Ends.before ?_ hl
    unfold resumeWith
    split
    · next c v _ heq =>
      cases heq
      rw [in_cons, in_record, in_cons] at hv
      have hs := suspended_in hτ hv.1
      split
      · next he => rw [he] at hs; exact runContext_ends r hv.1 fun gs hg => deliver_in hv.2.1 (kept_cons.1 hs).2 hg
      · next he => rw [he] at hs; exact runContext_ends r hv.1 fun gs hg => by cases hg; exact hs
      · exact runContext_ends r hv.1 nofun
    · next heq => cases heq; exact r.stops
    · next heq => cases heq
  | fail => exact (r.later hx).stops.before hx.2

omit r in
theorem split_in : ∀ {fs above : List (Frame M.toSorts)} {q : List (Frame M.toSorts) × Ref × Nat × List (Frame M.toSorts)}, G.Kept σ fs → G.Kept σ above → split fs above = some q →
    G.Kept σ q.1 ∧ G.Has σ q.2.1 ∧ G.Kept σ q.2.2.2
  | [], _, _, _, _, h => by cases h
  | .resumed c d :: fs, above, q, hf, ha, h => by
    unfold Machine.split at h; cases h
    have hf := kept_resumed.1 hf
    refine ⟨fun r hr => ?_, hf⟩
    obtain ⟨f, hf, hr⟩ := List.mem_flatMap.1 hr
    exact ha r (List.mem_flatMap.2 ⟨f, List.mem_reverse.1 hf, hr⟩)
  | .alg a pc L d :: fs, above, q, hf, ha, h => by
    unfold Machine.split at h
    have hf := kept_alg.1 hf
    exact split_in hf.2 (kept_alg.2 ⟨hf.1, ha⟩) h

omit r in
/-- What `split` cuts off has no activation that was not in the stack. -/
theorem split_sub : ∀ {fs above : List (Frame M.toSorts)} {q : List (Frame M.toSorts) × Ref × Nat × List (Frame M.toSorts)}, split fs above = some q →
    (∀ f ∈ q.1, f ∈ fs ∨ f ∈ above) ∧ ∀ f ∈ q.2.2.2, f ∈ fs
  | [], _, _, h => by cases h
  | .resumed c d :: fs, above, q, h => by
    unfold Machine.split at h; cases h
    exact ⟨fun f hf => .inr (List.mem_reverse.1 hf), fun f hf => .tail _ hf⟩
  | .alg a pc L d :: fs, above, q, h => by
    unfold Machine.split at h
    have hs := split_sub h
    refine ⟨fun f hf => ?_, fun f hf => .tail _ (hs.2 f hf)⟩
    rcases hs.1 f hf with h | h
    · exact .inl (.tail _ h)
    · rcases List.mem_cons.1 h with rfl | h
      · exact .inl (.head _)
      · exact .inr h

theorem suspendWith_ends {d : Nat} {x : Res M (List (Value M))} (hn : G.V.NoneBusy fs) (ha : G.V.busy alg (pc + 1) = false) (hx : G.Gives σ x) : G.Ends σ (suspendWith (H := H) alg pc L dst fs cx ag h k p d x) := by
  cases x with
  | ok vs τ =>
    obtain ⟨hτ, hl, hv⟩ := hx
    have r := r.later ⟨hτ, hl⟩
    refine Ends.before ?_ hl
    unfold suspendWith
    split
    · next caller v c _ heq =>
      cases heq
      rw [in_cons, in_cons, in_cons, in_record, in_record] at hv
      split
      · next above c' d' below _ hs =>
        have quiet : G.V.NoneBusy (.resumed c d :: .alg alg (pc + 1) L dst :: above) := fun f hm => by
          rcases List.mem_cons.1 hm with rfl | hm
          · rfl
          · rcases List.mem_cons.1 hm with rfl | hm
            · exact ha
            · exact ((split_sub hs).1 f hm).elim (hn f) nofun
        have hs := split_in r.frames kept_nil hs
        split
        · have h := setSuspended_goes (G := G) (fs := .resumed c d :: .alg alg (pc + 1) L dst :: above) hτ hv.2.2.1
            (kept_resumed.2 ⟨hv.2.2.1, kept_alg.2 ⟨r.next, hs.1⟩⟩) quiet
          have r := r.later h
          exact (returnValue_ends h.1 (h.2.kept hs.2.2) r.context r.agent r.whole r.host (h.2.in hv.2.1)).before h.2
        · exact r.stops
      · exact r.stops
    · next heq => cases heq; exact r.stops
    · next heq => cases heq
  | fail => exact (r.later hx).stops.before hx.2

/-! ## Conditions and loops -/

theorem branchOn_ends {skip : Nat} {x : Res M Bool} (hs : G.TopIn σ alg (pc + 1 + skip) L) (hx : G.Keeps σ x) : G.Ends σ (branchOn (H := H) alg pc L dst fs cx ag h k p skip x) := by
  rcases x with ⟨_ | _, τ⟩ | _
  · exact ⟨(r.later hx).fine (hx.2.top hs), hx.2⟩
  · exact ⟨(r.later hx).fine (r.later hx).next, hx.2⟩
  · exact (r.later hx).stops.before hx.2

theorem assertThat_ends {x : Res M Bool} (hx : G.Keeps σ x) : G.Ends σ (assertThat (H := H) alg pc L dst fs cx ag h k p x) := by
  rcases x with ⟨_ | _, τ⟩ | _
  · exact (r.later hx).fails.before hx.2
  · exact (r.later hx).goes.before hx.2
  · exact (r.later hx).stops.before hx.2

theorem nextOf_ends {x y skip : Nat} {rest : Value M} (hs : G.TopIn σ alg (pc + 1 + skip) L) (hr : G.In σ rest) : G.Ends σ (nextOf (H := H) alg pc L dst fs cx ag h k p x y skip σ rest) := by
  unfold nextOf
  split
  · next hv => have hv := visit_in hr hv; exact (r.set hv.2).with hv.1
  · exact ⟨r.fine hs, .refl σ⟩
  · exact r.stops

theorem nextFound_ends {skip : Nat} {x : Res M (Sought × Locals M)} (hx : G.Comes σ x) : G.Ends σ (nextFound (H := H) alg pc L dst fs cx ag h k p skip x) := by
  cases x with
  | ok y τ =>
    obtain ⟨s, L'⟩ := y
    have r := r.later hx.1
    have r := r.locals hx.2
    cases s <;> exact ⟨r.fine (topIn_of hx.2), hx.1.2⟩
  | fail => exact (r.later hx).stops.before hx.2

theorem firstFound_ends {skip : Nat} {x : Res M (Bool × Locals M)} (hx : G.Comes σ x) : G.Ends σ (firstFound (H := H) alg pc L dst fs cx ag h k p skip x) := by
  cases x with
  | ok y τ =>
    obtain ⟨s, L'⟩ := y
    have r := r.later hx.1
    have r := r.locals hx.2
    cases s <;> exact ⟨r.fine (topIn_of hx.2), hx.1.2⟩
  | fail => exact (r.later hx).stops.before hx.2

theorem searched_ends {what : Search} {d y : Nat} {x : Res M (Option (Value M))} (hL : G.Here σ L) (hx : G.Finds σ x) : G.Ends σ (searched (H := H) alg pc L dst fs cx ag h k p what d y x) := by
  cases x with
  | ok found τ =>
    have r := r.later hx.1
    refine Ends.before ?_ hx.1.2
    have hf : G.Here τ (setFound L y found) := by
      cases found with
      | none => exact hx.1.2.in hL
      | some v => exact setLocal_in (hx.1.2.in hL) (hx.2 v rfl)
    unfold searched
    simp only
    split
    · next v hv =>
      refine (r.locals hf).with ?_
      cases what <;> first | (cases hv; rw [in_bool]; trivial) | exact hx.2 v hv
    · exact r.fails
  | fail => exact (r.later hx).stops.before hx.2

end

/-! ## One instruction -/

theorem evalAll_two {a b : Exp} {vs : List (Value M)} {σ τ : M.Store} {E : Env M} (h : evalAll E L [a, b] σ = .ok vs τ) : ∃ v w υ, vs = [v, w] ∧ eval E L a σ = .ok v υ ∧ eval E L b υ = .ok w τ := by
  rw [evalAll] at h
  unfold andThen at h
  split at h
  · next v υ hv =>
    rw [evalAll] at h
    unfold prependTo at h
    split at h
    · next ws υ' hw =>
      cases h
      unfold andThen at hw
      split at hw
      · next w υ'' hw' =>
        rw [evalAll] at hw
        unfold prependTo at hw
        cases hw
        exact ⟨v, w, υ, rfl, hv, hw'⟩
      · cases hw
    · cases h
  · cases h

/-- What an expression for a new Record gives has no field yet. -/
theorem new_whole {e : Exp} (he : isNew e = true) {E : Env M} {v : Value M} {σ τ : M.Store} (h : eval E L e σ = .ok v τ) {is : Ref} (hv : v = .record is) : G.Whole τ is := by
  unfold isNew at he
  split at he
  · next schema =>
    have hx : evalArgs E L [.lit (.enum schema)] σ = .ok [.enum schema] σ := by simp [evalArgs, eval, readLiteral, Machine.Prim.literal, andThen, prependTo]
    rw [eval, hx] at h
    simp only [runPrim, Machine.Prim.run, Machine.Prim.newRecord] at h
    cases h; cases hv
    have hf : M.fields (M.alloc σ schema []).2 (M.alloc σ schema []).1 = [] := by
      have := congrArg Contents.fields (M.laws.alloc_contents σ schema [] (M.alloc σ schema []).1)
      rw [ite_eq_left rfl] at this; exact this
    refine ⟨?_, fun t ht => ?_⟩
    · rw [G.laws.alloc_next]
      show next σ < next (M.alloc σ schema []).2
      rw [G.laws.next_alloc]; exact Nat.lt_succ_self _
    · rw [hf] at ht; cases ht
  · cases he

/-- A plain instruction. Of those below it, it sees only the Parse Node that is evaluated, unless it is `suspend`, which takes some of them into a context. -/
theorem plain_ends (hP : Suits P G.V) (hH : HostKeeps H) (r : G.Ready alg pc L fs cx ag h σ) (hL : G.Here σ L) (i : Instr) (hi : i.isPlain G.V.hides = true)
    (hs : ∀ d a b c, i = .suspend d a b c → G.V.NoneBusy fs ∧ G.V.busy alg (pc + 1) = false) : G.Ends σ (exec alg pc L dst fs cx ag k p H h ⟨P, fs, cx, ag⟩ σ i) := by
  have hE := r.around hP
  have hσ := r.good
  unfold Instr.isPlain at hi
  cases i with
  | eval d e => exact putIn_ends r (eval_gives e hi hE hL hσ)
  | setField a f b =>
    have hp := both hi
    refine putInField_ends r (evalAll_gives [a, b] (by unfold allPlain allPlain allPlain; rw [(both hp.1).1, (both hp.1).2]; rfl) hE hL hσ) fun hf v is τ hx => ?_
    obtain ⟨v', w, υ, hvs, ha, hb⟩ := evalAll_two hx
    cases hvs
    have hn : isNew b = true := by
      have := hp.2; rw [hf, Nat.beq_refl] at this; exact this
    have g := eval_gives a (both hp.1).1 hE hL hσ
    rw [ha] at g
    exact new_whole hn hb rfl
  | setElem a b c =>
    have hp := both hi
    exact putInList_ends r (evalAll_gives [a, b, c] (by unfold allPlain allPlain allPlain allPlain; rw [(both hp.1).1, (both hp.1).2, hp.2]; rfl) hE hL hσ)
  | act a es =>
    have hp := both hi
    exact actOn_ends r (evalArgs_gives es hp.2 hE hL hσ) fun vs τ hx hτ hl hv => act_acts hτ (hl.around hE) hv (hl.all r.context) a (actsNamed_of hp.1 hx) hP.intrinsics
  | call d f es => have hp := both hi; exact callWith_ends r hP hH hp.1 (evalArgs_gives es hp.2 hE hL hσ)
  | ret e => exact returned_ends r (eval_gives e hi hE hL hσ)
  | returnIfAbrupt d e => exact unwrapped_ends r (eval_gives e hi hE hL hσ)
  | mustBeNormal d e => exact normalOnly_ends r (eval_gives e hi hE hL hσ)
  | jump skip => exact ⟨r.fine (topIn_of hL), .refl σ⟩
  | loop back => exact ⟨⟨r.good, activation_in (topIn_of hL) r.frames, r.context, r.agent, r.whole, r.host⟩, .refl σ⟩
  | branch t skip => exact branchOn_ends r (topIn_of hL) (test_keeps t hi hE hL hσ)
  | next x y skip => exact nextOf_ends r (topIn_of hL) (local_in hL)
  | nextSuch x y c skip => exact nextFound_ends r (seekNext_comes hi hE hL hσ)
  | first x y xs c skip => exact firstFound_ends r (lookForFirst_comes (both hi).2 (both hi).1 hE hL hσ)
  | search what d x xs c => exact searched_ends r hL (lookFor_finds (both hi).2 (both hi).1 hE hL hσ)
  | assert t => exact assertThat_ends r (test_keeps t hi hE hL hσ)
  | resume d c v => have hp := both hi; exact resumeWith_ends r (evalAll_gives [c, v] (by unfold allPlain allPlain allPlain; rw [hp.1, hp.2]; rfl) hE hL hσ)
  | suspend d a b c =>
    have hp := both hi
    have hs := hs d a b c rfl
    exact suspendWith_ends r hs.1 hs.2 (evalAll_gives [a, b, c] (by unfold allPlain allPlain allPlain allPlain; rw [(both hp.1).1, (both hp.1).2, hp.2]; rfl) hE hL hσ)
  | unsupported what => exact r.stops

/-- The two instructions that look for garbage: they begin at all that the activations below have. -/
theorem garbage_ends (hV : G.V = afterwards) (hP : Suits P G.V) (r : G.Ready alg pc L fs cx ag h σ) (hL : G.Here σ L) (hf : G.Full σ fs) (i : Instr) (hi : looksForGarbage i = true) :
    G.Ends σ (exec alg pc L dst fs cx ag k p H h ⟨P, fs, cx, ag⟩ σ i) := by
  have hE := r.around hP
  unfold looksForGarbage at hi
  split at hi
  · next d es =>
    refine putIn_ends r ?_
    unfold eval
    have hx := evalArgs_gives es (by rw [hV]; exact hi) hE hL r.good
    revert hx
    cases evalArgs ⟨P, fs, cx, ag⟩ L es σ with
    | ok vs τ => exact fun hx => (garbage_gives hV hx.1 (hx.2.1.around hE) hx.2.2 fun t ht => hx.2.1.has (hf t ht)).before hx.2.1
    | fail => exact fun hx => hx
  · next es =>
    exact actOn_ends r (evalArgs_gives es (by rw [hV]; exact hi) hE hL r.good) fun vs τ _ hτ hl hv => takeGarbage_acts hτ (hl.around hE) hv (hl.all r.context) hV fun t ht => hl.has (hf t ht)
  · cases hi

/-- What a collection does when it has taken what it takes. None of these five instructions reads a local that has the garbage. -/
theorem asking_ends (hV : G.V = afterwards) (hP : Suits P G.V) (hH : HostKeeps H) (r : G.Ready alg pc L fs cx ag h σ) (ha : alg = collector ∧ 7 ≤ pc) (i : Instr) (hi : isCollectorLine pc i = true) :
    G.Ends σ (exec alg pc L dst fs cx ag k p H h ⟨P, fs, cx, ag⟩ σ i) := by
  have top := r.top
  have free {pc' i : Nat} {r : Ref} (hi : 4 ≤ i) : G.V.drops alg pc' i r = false := by
    rw [hV]
    show (Nat.beq alg collector && Nat.ble 7 pc' && Nat.blt i 4) = false
    rw [show Nat.blt i 4 = false from by rw [← Bool.not_eq_true]; exact fun h => absurd (Nat.le_of_ble_eq_true h) (Nat.not_le.2 (Nat.lt_succ_of_le hi)), Bool.and_false]
  have at_ {i : Nat} (hi : 4 ≤ i) : G.In σ (local? L i) := top.at fun _ => free hi
  have read {i : Nat} (hi : 4 ≤ i) : G.Gives σ (eval ⟨P, fs, cx, ag⟩ L (.var i) σ) := by unfold eval; exact readLocal_gives r.good (at_ hi)
  unfold isCollectorLine at hi
  split at hi
  · exact absurd ha.2 (by decide)
  · exact absurd ha.2 (by decide)
  · exact absurd ha.2 (by decide)
  · exact absurd ha.2 (by decide)
  · exact absurd ha.2 (by decide)
  · exact absurd ha.2 (by decide)
  · exact absurd ha.2 (by decide)
  · exact putIn_ends r (by unfold eval; exact elementsOf_gives (read (by decide)))
  · exact nextOf_ends r (TopIn.on hV top (by decide)) (at_ (by decide))
  · refine ⟨⟨r.good, activation_in ?_ r.frames, r.context, r.agent, r.whole, r.host⟩, .refl σ⟩
    refine fun i r hr hd => top i r hr ?_
    rw [hV] at hd ⊢
    rw [ha.1] at hd ⊢; exact hd
  · next e =>
    have hx : G.Gives σ (eval ⟨P, fs, cx, ag⟩ L (.lit (.enum e)) σ) := by
      rw [eval]; exact ⟨r.good, .refl σ, by rw [in_enum]; trivial⟩
    exact returned_ends (p := p) r hx
  · next a =>
    have hx : G.Gives σ (evalArgs ⟨P, fs, cx, ag⟩ L [.var 5] σ) := by
      rw [evalArgs, evalArgs]; exact prependTo_gives (nothing_gives r.good) (at_ (by decide))
    exact callWith_ends r hP hH (f := .alg a) rfl hx
  · cases hi

/-! ## A step -/

theorem thrower_in : ∀ {fs gs : List (Frame M.toSorts)} {d : Nat}, G.Kept σ fs → thrower P fs = some (gs, d) → G.Kept σ gs
  | [], _, _, _, h => by cases h
  | .resumed .. :: _, _, _, _, h => by cases h
  | .alg a pc L d' :: fs, gs, d, hf, h => by
    rw [kept_alg] at hf
    unfold thrower at h
    split at h
    · split at h
      · cases h; exact hf.2
      · exact thrower_in hf.2 h
      · cases h
    · cases h

theorem limitError_in (hP : Suits P G.V) {which : Name} {c : Config M H} {e : Value M} {gs : List (Frame M.toSorts)} {d : Nat} (hc : G.Fine c) (h : limitError P which c = some (e, τ, gs, d)) :
    G.Goes c.store τ ∧ G.In τ e ∧ G.Kept τ gs := by
  unfold limitError at h
  split at h
  · split at h
    · next error _ _ _ ht =>
      have hf := thrower_in hc.frames ht
      split at h
      · next he =>
        cases h
        have hg := errorWith_gives (G := G) (E := ⟨P, _, c.context, c.agent⟩) (ctor := error) (data := .enum which) hc.good ⟨fun _ hv => nodeOfFrames_in hP.nodes hf hv, hc.context, hc.agent, hc.whole⟩
          (by rw [in_enum]; trivial)
        rw [he] at hg
        exact ⟨⟨hg.1, hg.2.1⟩, by unfold thrownAt; rw [in_completion, in_enum]; exact ⟨hg.2.2, trivial⟩, hg.2.1.kept hf⟩
      · cases h
    · cases h
  · cases h

theorem seenByProgram_ends (hP : Suits P G.V) {x : StepResult M H} (hx : G.Ends σ x) : G.Ends σ (seenByProgram P k x) := by
  unfold seenByProgram
  split
  · next which c =>
    split
    · next hl =>
      have hl := limitError_in hP hx.1 hl
      exact (returnValue_ends hl.1.1 hl.2.2 (hl.1.2.all hx.1.context) (hl.1.2.has hx.1.agent) (hl.1.2.whole hx.1.agent hx.1.whole) (hl.1.2.in hx.1.host) hl.2.1).before (hx.2.trans hl.1.2)
    · exact hx
  · exact hx

/-- Whether the next step looks at all that the activations below have, also at locals that are not read any more: a search for garbage, or `suspend`. -/
def looksBelow (P : Program) (c : Config M H) : Bool := match c.frames with
  | .alg a pc _ _ :: _ => match fetch P a pc with
    | some l => !isQuiet l.instr
    | none => false
  | _ => false

/-- Whether a configuration is calm: while a collection asks for its jobs, nothing looks for garbage, and no context is suspended. Such a step would see what that collection has taken. -/
def IsCalm (P : Program) (c : Config M H) : Prop := looksBelow P c = true → NoneAsks (c.frames.drop 1)

/-- spec 013 FR5: after a step only what could be got to before, and what is new, can be. -/
theorem step_ends (hV : G.V = afterwards) (hP : Addresses.Keeps P) (hH : HostKeeps H) {c : Config M H} (hc : G.Fine c) (hb : IsCalm P c) :
    G.Ends c.store (Machine.step P H c) := by
  obtain ⟨fs, cx, ag, σ, h, k⟩ := c
  rcases fs with _ | ⟨f, fs⟩
  · exact ⟨hc, .refl σ⟩
  cases f with
  | resumed => exact ⟨hc, .refl σ⟩
  | alg alg pc L dst =>
    have hf := hc.frames
    rw [kept_alg] at hf
    have hS : Suits P G.V := by rw [hV]; exact hP.suits
    have r : G.Ready alg pc L fs cx ag h σ := ⟨hc.good, hf.1, hf.1.on hV (Nat.le_succ _), hf.2, hc.context, hc.agent, hc.whole, hc.host⟩
    show G.Ends σ (runLine P H alg pc L dst fs cx ag σ h k (fetch P alg pc))
    cases hl : fetch P alg pc with
    | none => exact ⟨r.fine r.top, .refl σ⟩
    | some l =>
      obtain ⟨p, i⟩ := l
      refine seenByProgram_ends hS ?_
      by_cases ha : alg = collector ∧ 7 ≤ pc
      · exact asking_ends hV hS hH r ha i (hP.asks (ha.1 ▸ hl))
      · have hL := r.top.all fun i t => by
          rw [hV]
          show (Nat.beq alg collector && Nat.ble 7 pc && Nat.blt i 4) = false
          rw [show (Nat.beq alg collector && Nat.ble 7 pc) = false from by
            rw [← Bool.not_eq_true, Bool.and_eq_true]; exact fun h => ha ⟨Nat.eq_of_beq_eq_true h.1, Nat.le_of_ble_eq_true h.2⟩]; rfl
        have full (hb' : looksBelow P (⟨.alg alg pc L dst :: fs, cx, ag, σ, h, k⟩ : Config M H) = true) : G.Full σ fs := kept_full hV hf.2 (hb hb')
        have fine := hP.lines hl
        unfold Instr.isFine at fine
        rw [Bool.or_eq_true] at fine
        rcases fine with hi | hi
        · refine plain_ends hS hH r hL i (by rw [hV]; exact hi) fun d a b c hs => ?_
          have hb' : looksBelow P (⟨.alg alg pc L dst :: fs, cx, ag, σ, h, k⟩ : Config M H) = true := by unfold looksBelow; simp only [hl, hs]; rfl
          rw [hV]
          refine ⟨hb hb', ?_⟩
          show (Nat.beq alg collector && Nat.ble 6 (pc + 1)) = false
          rw [← Bool.not_eq_true, Bool.and_eq_true]
          intro h
          replace h : alg = collector ∧ 6 ≤ pc + 1 := ⟨Nat.eq_of_beq_eq_true h.1, Nat.le_of_ble_eq_true h.2⟩
          have := hP.asks (h.1 ▸ hl)
          rw [show (⟨p, i⟩ : Line).instr = .suspend d a b c from hs] at this
          unfold isCollectorLine at this
          split at this <;> first | (rename_i he; cases he) | cases this
        · refine garbage_ends hV hS r hL (full ?_) i hi
          unfold looksBelow
          simp only [hl]
          unfold isQuiet
          split
          · rfl
          · rw [Bool.not_not]; exact hi

end

end Ecma.Machine.Addresses.Reach
