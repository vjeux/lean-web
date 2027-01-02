import EcmaEngine.Canon
import EcmaEngine.Claims
import EcmaEngine.Straight

/-!
# What holds on every path through an algorithm, whatever runs in between (§6.1.7.3)

A trap of a Proxy can do anything, and may never return. So a claim about all runs can't say what a call ends with (`Ends`). Here it says what holds wherever an activation is: `Next` takes it
from one of its instructions to the next one, and a whole call is one step of it, which gives any value and any later store, but for what is known of the algorithm that was called.
`Stack` says it of every activation that waits, those of suspended execution contexts as well.
-/

namespace EcmaEngine.Invariants

open Ecma Ecma.Machine EcmaEngine.ShortcutCorrect EcmaEngine.Additions

variable {M : Model} {H : HostOps M} {P : Machine.Program}

/-- What is known of algorithms, by the locals and the store that they begin with: what their callers see to, and what holds of the value and the store when they return. -/
structure Specs (M : Model) where
  pre : AlgId → Locals M → M.Store → Prop
  post : AlgId → Locals M → M.Store → Value M → M.Store → Prop
  /-- What every activation sees to, from where it gets control to where it gives it away. -/
  later : M.Store → M.Store → Prop
  refl : ∀ σ, later σ σ
  trans : ∀ {σ σ₁ σ₂}, later σ σ₁ → later σ₁ σ₂ → later σ σ₂
  /-- What an evaluation makes changes nothing in it, and nor does what waits in an execution context. -/
  grows : ∀ {σ σ'}, Grows σ σ' → later σ σ'
  suspends : ∀ (σ : M.Store) (r : Ref) (fs : List (Frame M.toSorts)), later σ (M.setSuspended σ r fs)
  /-- An algorithm that is a part of the one that calls it: it calls nothing, and what it leaves need not be complete. -/
  quick : AlgId → Prop

/-- What is known of a value that an algorithm returns by its steps alone: it is what they lead to, when they are known to the end, and what they have come to, when they only read and calculate. -/
def BySteps (P : Machine.Program) (a : AlgId) (L₀ : Locals M) (σ₀ : M.Store) (v : Value M) (σ : M.Store) : Prop := Swift P a L₀ σ₀ v σ ∧ (Steady P a → Ran P σ₀ a 0 L₀ v σ)

/-- What a value that an algorithm returns is known to be. -/
def Gives (P : Machine.Program) (S : Specs M) (a : AlgId) (L₀ : Locals M) (σ₀ : M.Store) (v : Value M) (σ : M.Store) : Prop := IsLimit v ∧ Throws P a ∨ S.post a L₀ σ₀ v σ ∧ BySteps P a L₀ σ₀ v σ

/-- What an activation relies on: what it has alone is what it was. -/
def Mine (a : AlgId) (pc : Nat) (L : Locals M) (σ σ' : M.Store) : Prop := ∀ r, claimOf a pc L = some r → Holds r σ σ'

theorem Mine.refl {a : AlgId} {pc : Nat} {L : Locals M} (σ : M.Store) : Mine a pc L σ σ := fun r _ => .refl r σ

theorem Mine.trans {a : AlgId} {pc : Nat} {L : Locals M} {σ σ₁ σ₂ : M.Store} (h : Mine a pc L σ σ₁) (h' : Mine a pc L σ₁ σ₂) : Mine a pc L σ σ₂ := fun r hr => (h r hr).trans (h' r hr)

/-- From an instruction of the algorithm `a` to the next one that its activation runs, with the locals and the store there. -/
inductive Next (P : Machine.Program) (H : HostOps M) (S : Specs M) (a : AlgId) : M.Store → Nat → Locals M → M.Store → M.Store → Nat → Locals M → M.Store → Prop where
  /-- A step that stays in the activation. -/
  | own {b : M.Store} {c c' : Config M H} {x pc L dst fs pc' L'} (h : Step P H c x c') (hf : c.frames = .alg a pc L dst :: fs) (hf' : c'.frames = .alg a pc' L' dst :: fs) :
      Next P H S a b pc L c.store b pc' L' c'.store
  /-- A call, with all that it runs. -/
  | call {b₀ : M.Store} {c c' : Config M H} {x pc L dst fs b L₀ d v σ'} (h : Step P H c x c') (hf : c.frames = .alg a pc L dst :: fs)
      (hf' : c'.frames = .alg b 0 L₀ d :: .alg a (pc + 1) L dst :: fs) (hn : ¬S.quick b) (hs : S.later c'.store σ') (hm : Mine a (pc + 1) (setLocal L d .absent) c'.store σ') (hv : Gives P S b L₀ c'.store v σ') :
      Next P H S a b₀ pc L c.store σ' (pc + 1) (setLocal L d v) σ'
  /-- A call of an algorithm that is a part of this one. -/
  | part {b₀ : M.Store} {c c' : Config M H} {x pc L dst fs b L₀ d v σ'} (h : Step P H c x c') (hf : c.frames = .alg a pc L dst :: fs)
      (hf' : c'.frames = .alg b 0 L₀ d :: .alg a (pc + 1) L dst :: fs) (hq : S.quick b) (hv : Gives P S b L₀ c'.store v σ') : Next P H S a b₀ pc L c.store c'.store (pc + 1) (setLocal L d v) σ'
  /-- The wait for another execution context, or of this one. -/
  | wait {b σ σ' : M.Store} {pc L p i d v} (h : Machine.fetch P a pc = some ⟨p, i⟩) (hi : (∃ e e', i = .resume d e e') ∨ ∃ e e' e'', i = .suspend d e e' e'') (hs : S.later b σ') :
      Next P H S a b pc L σ σ' (pc + 1) (setLocal L d v) σ'

/-- The activation that began with the locals `L₀` and the store `σ₀` can be at the instruction `pc` with the locals `L` and this store. -/
inductive From (P : Machine.Program) (H : HostOps M) (S : Specs M) (a : AlgId) (L₀ : Locals M) (σ₀ : M.Store) : M.Store → Nat → Locals M → M.Store → Prop where
  | start (h : S.pre a L₀ σ₀) (hs : Seats σ₀ a 0 L₀) : From P H S a L₀ σ₀ σ₀ 0 L₀ σ₀
  | next {pc L pc' L'} {b b' σ σ' : M.Store} (h : From P H S a L₀ σ₀ b pc L σ) (hn : Next P H S a b pc L σ b' pc' L' σ') (hs : Seats σ' a pc' L') : From P H S a L₀ σ₀ b' pc' L' σ'

/-- The object that it has alone there has no buffer. -/
theorem From.seats {S : Specs M} {a : AlgId} {L₀ L : Locals M} {σ₀ b σ : M.Store} {pc : Nat} (h : From P H S a L₀ σ₀ b pc L σ) : Seats σ a pc L := by cases h <;> assumption

/-- An instruction that stays in its activation, or returns. -/
def isOwn : Instr → Bool
  | .call .. | .resume .. | .suspend .. | .returnIfAbrupt .. | .act .setResumption _ => false
  | _ => true

/-- What each step of an algorithm sees to, wherever its activation is: when control passes on, the store is a later one; an algorithm that is called gets what it asks for; and a value that is
returned is what it says. What a new execution context starts with begins some time later. -/
structure IsVerified (P : Machine.Program) (H : HostOps M) (S : Specs M) (a : AlgId) : Prop where
  later : ∀ {c c' : Config M H} {x L₀ σ₀ b pc L dst fs}, From P H S a L₀ σ₀ b pc L c.store → c.frames = .alg a pc L dst :: fs → Step P H c x c' →
    c'.frames.length ≠ c.frames.length → S.later b c'.store
  quick : S.quick a → ¬Throws P a ∧ ∀ pc p i, Machine.fetch P a pc = some ⟨p, i⟩ → isOwn i = true
  calls : ∀ {c c' : Config M H} {x L₀ σ₀ b₀ pc L dst fs b L₁ d}, From P H S a L₀ σ₀ b₀ pc L c.store → c.frames = .alg a pc L dst :: fs → Step P H c x c' →
    c'.frames = .alg b 0 L₁ d :: .alg a (pc + 1) L dst :: fs → S.pre b L₁ c'.store
  returns : ∀ {c : Config M H} {L₀ σ₀ b pc L dst fs p e v σ'}, From P H S a L₀ σ₀ b pc L c.store → c.frames = .alg a pc L dst :: fs → Machine.fetch P a pc = some ⟨p, .ret e⟩ →
    Machine.eval (env P c fs) L e c.store = .ok v σ' → S.post a L₀ σ₀ v σ' ∧ BySteps P a L₀ σ₀ v σ'
  starts : ∀ {c : Config M H} {L₀ σ₀ b₀ pc L dst fs p args r b vs q ws σ₁ σ₂}, From P H S a L₀ σ₀ b₀ pc L c.store → c.frames = .alg a pc L dst :: fs →
    Machine.fetch P a pc = some ⟨p, .act .setResumption args⟩ → Machine.evalArgs (env P c fs) L args c.store = .ok [.record r, .closure b vs] σ₁ → P.def? b = some (.proc q) → (isOnlyNamed b || isOfItsObject b) = false →
    bindArgs false q.params vs σ₁ = .ok ws σ₂ → ¬S.quick q.id ∧ ∀ σ', S.later b₀ σ' → S.pre q.id (initialLocals ws q.size) σ'
  propagates : ∀ {c : Config M H} {L₀ σ₀ b pc L dst fs p d e t v w σ'}, From P H S a L₀ σ₀ b pc L c.store → c.frames = .alg a pc L dst :: fs → Machine.fetch P a pc = some ⟨p, .returnIfAbrupt d e⟩ →
    Machine.eval (env P c fs) L e c.store = .ok (.completion t v w) σ' → t ≠ n%"normal" → Gives P S a L₀ σ₀ (.completion t v w) σ'

/-! ## Activations that wait -/

/-- Activations whose innermost one waits for a value in this local, of which this is known. -/
abbrev Followed (M : Model) : Type := (Value M → M.Store → Prop) → Nat → List (Frame M.toSorts) → Prop

/-- No activations are followed: there is nothing at the bottom. -/
def nobody : Followed M := fun _ _ fs => fs = []

/-- What is known of the activations `fs` when a value comes to the local `d` of the innermost of them, of which `Q` is known. A mark passes the value to the activation behind it, and nothing is
known of it there: it is what the resumed computation returns. `B` has what is at the bottom: the activations that wait for a call that is followed, or nothing (`nobody`). -/
inductive Stack (P : Machine.Program) (H : HostOps M) (S : Specs M) (B : Followed M) (σ : M.Store) : (Value M → M.Store → Prop) → Nat → List (Frame M.toSorts) → Prop where
  | known {Q d fs} (h : B Q d fs) : Stack P H S B σ Q d fs
  | alg {Q d a pc L dst fs L₀ σ₀} (hn : ¬S.quick a) (h : ∀ v σ', S.later σ σ' → Mine a pc (setLocal L d .absent) σ σ' → Q v σ' → Seats σ' a pc (setLocal L d v) → From P H S a L₀ σ₀ σ' pc (setLocal L d v) σ')
      (below : Stack P H S B σ (Gives P S a L₀ σ₀) dst fs) : Stack P H S B σ Q d (.alg a pc L dst :: fs)
  | resumed {Q d c d' fs} (below : Stack P H S B σ (fun _ _ => True) d' fs) : Stack P H S B σ Q d (.resumed c d' :: fs)

variable {b b' σ σ₁ σ₂ σ' : M.Store} {S : Specs M} {B : Followed M} {Q Q' : Value M → M.Store → Prop} {d : Nat} {fs : List (Frame M.toSorts)}

/-- So it is for some activations. -/
def AllMine (fs : List (Frame M.toSorts)) (σ σ' : M.Store) : Prop := ∀ r, 0 < many r fs → Holds r σ σ'

/-- And for some that wait, the innermost for a value of the local `d`. -/
def AllRest (d : Nat) (fs : List (Frame M.toSorts)) (σ σ' : M.Store) : Prop := ∀ r, 0 < rest r d fs → Holds r σ σ'

theorem AllRest.head {a : AlgId} {pc dst d : Nat} {L : Locals M} {fs : List (Frame M.toSorts)} (h : AllRest d (.alg a pc L dst :: fs) σ σ') : Mine a pc (setLocal L d .absent) σ σ' := fun r hr => h r (by
  simp only [rest]; rw [one_of hr]; omega)

theorem AllRest.tail {a : AlgId} {pc dst d : Nat} {L : Locals M} {fs : List (Frame M.toSorts)} (h : AllRest d (.alg a pc L dst :: fs) σ σ') : AllRest dst fs σ σ' := fun r hr => h r (by simp only [rest]; omega)

theorem AllMine.refl {fs : List (Frame M.toSorts)} (σ : M.Store) : AllMine fs σ σ := fun r _ => .refl r σ
theorem AllRest.refl {d : Nat} {fs : List (Frame M.toSorts)} (σ : M.Store) : AllRest d fs σ σ := fun r _ => .refl r σ

theorem AllMine.trans {fs : List (Frame M.toSorts)} (h : AllMine fs σ σ₁) (h' : AllMine fs σ₁ σ₂) : AllMine fs σ σ₂ := fun r hr => (h r hr).trans (h' r hr)
theorem AllRest.trans {d : Nat} {fs : List (Frame M.toSorts)} (h : AllRest d fs σ σ₁) (h' : AllRest d fs σ₁ σ₂) : AllRest d fs σ σ₂ := fun r hr => (h r hr).trans (h' r hr)

theorem AllRest.some {d d' : Nat} {fs fs' : List (Frame M.toSorts)} (h : AllRest d fs σ σ') (hs : ∀ r, rest r d' fs' ≤ rest r d fs) : AllRest d' fs' σ σ' := fun r hr => h r (Nat.lt_of_lt_of_le hr (hs r))

/-- What the activations below the innermost one have alone. -/
def Below (fs : List (Frame M.toSorts)) (σ σ' : M.Store) : Prop := match fs with
  | [] => True
  | .alg _ _ _ dst :: fs => AllRest dst fs σ σ'
  | .resumed _ d :: fs => AllRest d fs σ σ'

theorem Below.refl : ∀ {fs : List (Frame M.toSorts)} (σ : M.Store), Below fs σ σ
  | [], _ => trivial
  | .alg .. :: _, σ => AllRest.refl σ
  | .resumed .. :: _, σ => AllRest.refl σ

theorem Below.trans : ∀ {fs : List (Frame M.toSorts)}, Below fs σ σ₁ → Below fs σ₁ σ₂ → Below fs σ σ₂
  | [], _, _ => trivial
  | .alg .. :: _, h, h' => AllRest.trans h h'
  | .resumed .. :: _, h, h' => AllRest.trans h h'

/-- What a step leaves of what the activations that wait have alone: all of it. -/
theorem LeavesAlone.others {fs fs' : List (Frame M.toSorts)} (h : Alone P σ fs) (hl : LeavesAlone P σ σ' fs fs') : Below fs σ σ' ∧ ∀ s, AllMine (M.suspended σ s) σ σ' := by
  refine ⟨?_, fun s r hr => hl.holds r (h.asleep s r hr) fun f below e => ?_⟩
  · cases fs with
    | nil => trivial
    | cons f tl => cases f with
      | alg a pc L dst => exact fun r hr => hl.holds r (h.others.1 dst (fun _ => rfl) hr).1 fun g below e => by injection e with e _; subst e; exact (h.others.1 dst (fun _ => rfl) hr).2
      | resumed c d => exact fun r hr => hl.holds r (h.here r hr) fun g below e => by injection e with e _; subst e; rfl
  · subst e; exact (h.others.2 s hr).2

/-- A later store changes nothing in that, if nobody else writes to what the activations have alone. -/
theorem Stack.later (h : Stack P H S B σ Q d fs) (hs : S.later σ σ') (hm : AllRest d fs σ σ') : Stack P H S B σ' Q d fs := by
  induction h with
  | known h => exact .known h
  | alg hn h _ ih => exact .alg hn (fun v σ'' hs' hm' => h v σ'' (S.trans hs hs') (hm.head.trans hm')) (ih hm.tail)
  | resumed _ ih => exact .resumed (ih hm)

/-- The activations of a resumed context, on top of its mark. -/
theorem Stack.append {c : Ref} {d' : Nat} {fs' : List (Frame M.toSorts)} (h : Stack P H S nobody σ Q d fs) (h' : Stack P H S B σ (fun _ _ => True) d' fs') :
    Stack P H S B σ Q d (fs ++ .resumed c d' :: fs') := by
  induction h with
  | known h => obtain rfl := h; exact .resumed h'
  | alg hn h _ ih => exact .alg hn h ih
  | resumed _ ih => exact .resumed ih

/-- The innermost activation runs since the store `b`, and the others wait for it. One that is a part of its caller runs with it. -/
inductive Runs (P : Machine.Program) (H : HostOps M) (S : Specs M) (B : Followed M) (b σ : M.Store) : List (Frame M.toSorts) → Prop where
  | alg {a pc L dst fs L₀ σ₀} (hn : ¬S.quick a) (h : From P H S a L₀ σ₀ b pc L σ) (below : Stack P H S B b (Gives P S a L₀ σ₀) dst fs) : Runs P H S B b σ (.alg a pc L dst :: fs)
  | part {q pc L d a pc' L' dst fs L₀ σ₀ L₁} (hq : S.quick q) (h : From P H S q L₁ b b pc L σ) (hn : ¬S.quick a)
      (next : ∀ v σ', Gives P S q L₁ b v σ' → Seats σ' a pc' (setLocal L' d v) → From P H S a L₀ σ₀ b pc' (setLocal L' d v) σ') (below : Stack P H S B b (Gives P S a L₀ σ₀) dst fs) :
      Runs P H S B b σ (.alg q pc L d :: .alg a pc' L' dst :: fs)

/-- A value has come back to activations that wait for a call that is followed. -/
def Back (B : Followed M) (v : Value M) (σ : M.Store) (fs' : List (Frame M.toSorts)) : Prop := ∃ Q d fs, B Q d fs ∧ Q v σ ∧ Machine.deliver fs d v = some fs'

/-- Some of these activations are gone. -/
def Lost (B : Followed M) (fs' : List (Frame M.toSorts)) : Prop := ∃ Q d fs, B Q d fs ∧ fs'.length < fs.length

/-- A value comes to the innermost activation. -/
theorem Stack.deliver : ∀ {fs fs' : List (Frame M.toSorts)} {d : Nat} {Q : Value M → M.Store → Prop} {v : Value M}, Stack P H S B σ Q d fs → Q v σ → Machine.deliver fs d v = some fs' → sitWell σ fs' →
    Runs P H S B σ σ fs' ∨ Back B v σ fs'
  | _, _, _, _, _, .known hb, hv, h, _ => .inr ⟨_, _, _, hb, hv, h⟩
  | .alg _ _ _ _ :: _, _, _, _, _, .alg hn hf below, hv, h, hs => by cases h; exact .inl (.alg hn (hf _ _ (S.refl σ) (.refl σ) hv hs.1) below)
  | .resumed _ _ :: _, _, _, _, _, .resumed below, _, h, hs => below.deliver trivial h hs

/-- The activations above a mark, and those below it. -/
theorem Stack.split {r : Ref} {d' : Nat} {below : List (Frame M.toSorts)} : ∀ {fs acc above : List (Frame M.toSorts)} {d : Nat} {Q : Value M → M.Store → Prop}, Stack P H S B σ Q d fs →
    Machine.split fs acc = some (above, r, d', below) →
    (∃ own, above = acc.reverse ++ own ∧ Stack P H S nobody σ Q d own ∧ Stack P H S B σ (fun _ _ => True) d' below) ∨ Lost B below
  | _, _, _, _, _, .known hb, h => .inr ⟨_, _, _, hb, split_length h⟩
  | .alg _ _ _ _ :: _, _, _, _, _, .alg hn hf hs, h => by
    rcases hs.split h with ⟨own, he, ho, hb⟩ | hl
    · exact .inl ⟨_ :: own, by rw [he]; simp, .alg hn hf ho, hb⟩
    · exact .inr hl
  | .resumed _ _ :: _, _, _, _, _, .resumed hb, h => by cases h; exact .inl ⟨[], by simp, .known rfl, hb⟩

/-! ## Every step keeps it -/

/-- What waits in an execution context: nothing, activations of which the innermost waits for a value, or one that has not begun. -/
inductive Waits (P : Machine.Program) (H : HostOps M) (S : Specs M) (σ : M.Store) : List (Frame M.toSorts) → Prop where
  | none : Waits P H S σ []
  | value {c d fs} (h : Stack P H S nobody σ (fun _ _ => True) d fs) : Waits P H S σ (.resumed c d :: fs)
  | new {a L₀ dst} (hn : ¬S.quick a) (h : ∀ σ', S.later σ σ' → S.pre a L₀ σ') : Waits P H S σ [.alg a 0 L₀ dst]

theorem Waits.later {fs : List (Frame M.toSorts)} (h : Waits P H S σ fs) (hs : S.later σ σ') (hm : AllMine fs σ σ') : Waits P H S σ' fs := by
  cases h with
  | none => exact .none
  | value h => exact .value (h.later hs hm)
  | new hn h => exact .new hn fun σ'' h' => h σ'' (S.trans hs h')

/-- What is so of a configuration in every run: the activations have got where they are by their own steps, and so have those of every execution context that waits. Control has come to the
innermost one in the store `b`. -/
structure Sound (P : Machine.Program) (H : HostOps M) (S : Specs M) (B : Followed M) (b : M.Store) (c : Config M H) : Prop where
  runs : Runs P H S B b c.store c.frames
  waits : ∀ r, Waits P H S b (M.suspended c.store r)
  /-- What an activation has alone is in no other one (`Claims`). -/
  alone : Alone P c.store c.frames
  /-- And those of the activations that wait are what they were in the store `b`. -/
  mine : Below c.frames b c.store
  asleep : ∀ s, AllMine (M.suspended c.store s) b c.store

/-- The activations of a resumed context on top of a mark. -/
theorem Runs.append {c : Ref} {d' : Nat} {fs fs' : List (Frame M.toSorts)} (h : Runs P H S nobody b σ fs) (h' : Stack P H S B b (fun _ _ => True) d' fs') :
    Runs P H S B b σ (fs ++ .resumed c d' :: fs') := by
  cases h with
  | alg hn h below => exact .alg hn h (below.append h')
  | part hq h hn next below => exact .part hq h hn next (below.append h')

/-! ### Limits -/

/-- An error at a limit goes to the activation that an algorithm returns to, and none of those between is left. -/
theorem Stack.thrower {d : Nat} {fs' : List (Frame M.toSorts)} : ∀ {fs : List (Frame M.toSorts)} {Q : Value M → M.Store → Prop} {dst : Nat}, Stack P H S B σ Q dst fs → Machine.thrower P fs = some (fs', d) →
    (∃ Q : Value M → M.Store → Prop, (∀ v σ', IsLimit v → Q v σ') ∧ Stack P H S B σ Q d fs') ∨ Lost B fs'
  | _, _, _, .known hb, h => .inr ⟨_, _, _, hb, thrower_length h⟩
  | .resumed _ _ :: _, _, _, .resumed _, h => by cases h
  | .alg _ _ _ _ :: _, _, _, .alg _ _ below, h => by
    unfold Machine.thrower at h
    split at h
    · next q hq =>
      split at h
      · next ht => cases h; exact .inl ⟨_, fun _ _ hl => .inl ⟨hl, q, hq, ht⟩, below⟩
      · exact below.thrower h
      · cases h
    · cases h

/-- And those that are left were there, below the innermost one. -/
theorem thrower_many {r : Ref} {d : Nat} : ∀ {fs fs' : List (Frame M.toSorts)}, Machine.thrower P fs = some (fs', d) → match fs with | .alg _ _ _ dst :: tl => rest r d fs' ≤ rest r dst tl | _ => True
  | [], _, _ => trivial
  | .resumed _ _ :: _, _, _ => trivial
  | .alg _ _ _ _ :: fs, _, h => by
    unfold Machine.thrower at h
    split at h
    · split at h
      · cases h; exact Nat.le_refl _
      · have := thrower_many (r := r) h
        cases fs with
        | nil => cases h
        | cons f tl => cases f with
          | alg => exact Nat.le_trans this (Nat.le_add_left _ _)
          | resumed => cases h
      · cases h
    · cases h

theorem Runs.thrower {d : Nat} {fs fs' : List (Frame M.toSorts)} (hv : ∀ a, S.quick a → ¬Throws P a) (hr : Runs P H S B b σ fs) (h : Machine.thrower P fs = some (fs', d)) :
    (∃ Q : Value M → M.Store → Prop, (∀ v σ', IsLimit v → Q v σ') ∧ Stack P H S B b Q d fs') ∨ Lost B fs' := by
  cases hr with
  | alg _ _ below =>
    unfold Machine.thrower at h
    split at h
    · next q hq =>
      split at h
      · next ht => cases h; exact .inl ⟨_, fun _ _ hl => .inl ⟨hl, q, hq, ht⟩, below⟩
      · exact below.thrower h
      · cases h
    · cases h
  | @part q pc L d₁ a pc' L' dst fs L₀ σ₀ L₁ hquick _ hn _ below =>
    unfold Machine.thrower at h
    split at h
    · next q hq =>
      split at h
      · next ht => exact absurd ⟨q, hq, ht⟩ (hv _ hquick)
      · unfold Machine.thrower at h
        split at h
        · next q hq =>
          split at h
          · next ht => cases h; exact .inl ⟨_, fun _ _ hl => .inl ⟨hl, q, hq, ht⟩, below⟩
          · exact below.thrower h
          · cases h
        · cases h
      · cases h
    · cases h

/-! ### The theorem -/

section
variable {c c' : Config M H} {x : Option H.Choice}

/-- What a step leads to: what was so stays so, where control has come to the innermost activation in the store `b'`; or the call that is followed has returned, or is lost. -/
def Leads (P : Machine.Program) (H : HostOps M) (S : Specs M) (B : Followed M) (b : M.Store) (c c' : Config M H) : Prop :=
  (∃ b', Sound P H S B b' c' ∧ S.later b b' ∧ (c'.frames.length = c.frames.length ∧ b' = b ∨ b' = c'.store ∨
      c'.frames.length + 1 = c.frames.length ∧ b' = b ∧ ∃ a pc L dst fs, S.quick a ∧ c.frames = .alg a pc L dst :: fs)) ∨
    (∃ v, Back B v c'.store c'.frames ∧ S.later b c'.store ∧ ∀ r, Waits P H S c'.store (M.suspended c'.store r)) ∨ Lost B c'.frames

/-- Each algorithm of the program sees to what is known of it. So that is so in every run, whatever the program does. -/
theorem Sound.step (ha : Answers M) (hp : HasNoShortcuts P) (hh : HostSpares H) (hm : Minds P) (hv : ∀ a, IsVerified P H S a) (h : Sound P H S B b c) (s : Step P H c x c') : Leads P H S B b c c' := by
  have hr := h.runs
  -- what the other activations have alone
  have left_ := h.alone.step ha hp hh hm s
  have mine : Below c.frames b c'.store := h.mine.trans (left_.others h.alone).1
  have asleep : ∀ s, AllMine (M.suspended c.store s) b c'.store := fun s => (h.asleep s).trans ((left_.others h.alone).2 s)
  have mine_ {a pc L dst} {fs : List (Frame M.toSorts)} (hf : c.frames = .alg a pc L dst :: fs) : AllRest dst fs b c'.store := by rw [hf] at mine; exact mine
  -- where the innermost activation is
  have top {a pc L dst fs} (hf : c.frames = .alg a pc L dst :: fs) : ∃ L₀ σ₀, From P H S a L₀ σ₀ b pc L c.store := by
    rw [hf] at hr
    cases hr with
    | alg _ hfrom _ => exact ⟨_, _, hfrom⟩
    | part _ hfrom _ _ _ => exact ⟨_, _, hfrom⟩
  -- an instruction that stays in its activation
  have goes {a pc L dst fs pc' L'} (hf : c.frames = .alg a pc L dst :: fs) (hf' : c'.frames = .alg a pc' L' dst :: fs) : Runs P H S B b c'.store c'.frames := by
    have hsit := left_.alone.sits
    rw [hf'] at hsit
    rw [hf] at hr
    rw [hf']
    cases hr with
    | alg hn hfrom below => exact .alg hn (.next hfrom (.own s hf hf') hsit.1) below
    | part hq hfrom hn next below => exact .part hq (.next hfrom (.own s hf hf') hsit.1) hn next below
  have own {a pc L dst fs pc' L'} (hf : c.frames = .alg a pc L dst :: fs) (hf' : c'.frames = .alg a pc' L' dst :: fs) (hc : Calm c.store c'.store) : Leads P H S B b c c' :=
    .inl ⟨b, ⟨goes hf hf', fun r => by rw [hc.waits r]; exact h.waits r, left_.alone, by rw [hf']; exact mine_ hf, fun r => by rw [hc.waits r]; exact asleep r⟩, S.refl b, .inl ⟨by rw [hf, hf']; rfl, rfl⟩⟩
  have waits (hs : S.later b c'.store) (hc : Calm c.store c'.store) : ∀ r, Waits P H S c'.store (M.suspended c'.store r) := fun r => by rw [hc.waits r]; exact (h.waits r).later hs (asleep r)
  -- where control has just come to another activation
  have sound (hr : Runs P H S B c'.store c'.store c'.frames) (hw : ∀ r, Waits P H S c'.store (M.suspended c'.store r)) : Sound P H S B c'.store c' := ⟨hr, hw, left_.alone, .refl _, fun _ => .refl _⟩
  -- where a part of an algorithm does nothing but its own steps
  have whole {a pc L dst fs p i} (hf : c.frames = .alg a pc L dst :: fs) (hi : Machine.fetch P a pc = some ⟨p, i⟩) (ho : isOwn i = false) :
      ∃ L₀ σ₀, ¬S.quick a ∧ From P H S a L₀ σ₀ b pc L c.store ∧ Stack P H S B b (Gives P S a L₀ σ₀) dst fs := by
    rw [hf] at hr
    cases hr with
    | alg hn hfrom below => exact ⟨_, _, hn, hfrom, below⟩
    | part hq _ _ _ _ => rw [((hv _).quick hq).2 _ _ _ hi] at ho; cases ho
  -- a call
  have enters {a pc L dst fs b₁ L₁ d p f args} (hf : c.frames = .alg a pc L dst :: fs) (hi : Machine.fetch P a pc = some ⟨p, .call d f args⟩)
      (hf' : c'.frames = .alg b₁ 0 L₁ d :: .alg a (pc + 1) L dst :: fs) (hc : Calm c.store c'.store) : Leads P H S B b c c' := by
    obtain ⟨L₀, σ₀, hn, hfrom, below⟩ := whole hf hi rfl
    have hs := (hv a).later hfrom hf s (by rw [hf, hf']; simp)
    have hsit := left_.alone.sits
    rw [hf'] at hsit
    refine .inl ⟨c'.store, sound ?_ (waits hs hc), hs, .inr (.inl rfl)⟩
    rw [hf']
    by_cases hq : S.quick b₁
    · exact .part hq (.start ((hv a).calls hfrom hf s hf') hsit.1) hn (fun v σ' hg => .next hfrom (.part s hf hf' hq hg)) (below.later hs (mine_ hf))
    · exact .alg hq (.start ((hv a).calls hfrom hf s hf') hsit.1) (.alg hn (fun v σ' hs' hm' hg => .next hfrom (.call s hf hf' hq hs' hm' hg)) (below.later hs (mine_ hf)))
  -- a value comes to an activation below
  have comes {Q d v} {fs : List (Frame M.toSorts)} (hs : S.later b c'.store) (hc : Calm c.store c'.store) (hq : Stack P H S B b Q d fs) (hk : AllRest d fs b c'.store) (hg : Q v c'.store)
      (hd : Machine.deliver fs d v = some c'.frames) : Leads P H S B b c c' := by
    rcases (hq.later hs hk).deliver hg hd left_.alone.sits with hr | hb
    · exact .inl ⟨_, sound hr (waits hs hc), hs, .inr (.inl rfl)⟩
    · exact .inr (.inl ⟨v, hb, hs, waits hs hc⟩)
  cases s with
  | eval i he => exact own i.frames rfl (calm_ok (eval_adds ha _ _ _ _) he)
  | setFieldRecord i he => exact own i.frames rfl ((calm_ok (evalAll_adds ha _ _ _ _) he).trans (setField_calm _ _ _ _))
  | setFieldObject i he _ => exact own i.frames rfl ((calm_ok (evalAll_adds ha _ _ _ _) he).trans (setField_calm _ _ _ _))
  | setElem i he _ _ => exact own i.frames rfl ((calm_ok (evalAll_adds ha _ _ _ _) he).trans (setElem_calm _ _ _ _))
  | @act alg pc L dst fs p a args vs σ₁ σ₂ cx i he hact =>
    by_cases e : a = .setResumption
    · subst e
      have hc := calm_ok (evalArgs_adds ha _ _ _ _) he
      have hact : Act.setResumption (env P c fs) vs σ₁ c.context = .ok σ₂ cx := hact
      unfold Act.setResumption at hact
      split at hact
      · next r closed captured _ =>
        split at hact
        · next q hnamed hd =>
          have hba := bindArgs_adds (lenient := false) q.params captured σ₁
          cases hb : bindArgs false q.params captured σ₁ with
          | fail _ _ => rw [hb] at hact; cases hact
          | ok ws σ₃ =>
            rw [hb] at hact hba
            cases hact
            have hc := hc.trans (.of_grows hba)
            obtain ⟨L₀, σ₀, _, hfrom, _⟩ := whole i.frames i.fetch rfl
            have hnew := (hv _).starts hfrom i.frames i.fetch he hd hnamed hb
            have hfree : isOnlyNamed q.id = false := by rw [hm.ids _ _ hd]; exact (Bool.or_eq_false_iff.1 hnamed).1
            have at_ (s : Ref) := suspended_set (σ := σ₃) (r := r) (fs := [.alg q.id 0 (initialLocals ws q.size) 0]) s
            refine .inl ⟨b, ⟨goes i.frames rfl, fun s => ?_, left_.alone, mine_ i.frames, fun s => ?_⟩, S.refl b, .inl ⟨by rw [i.frames]; rfl, rfl⟩⟩
            · show Waits P H S _ (M.suspended (M.setSuspended σ₃ r [.alg q.id 0 (initialLocals ws q.size) 0]) s)
              rcases at_ s with hk | ⟨_, hk⟩
              · rw [hk, hc.waits s]; exact h.waits s
              · rw [hk]; exact .new hnew.1 hnew.2
            · show AllMine (M.suspended (M.setSuspended σ₃ r [.alg q.id 0 (initialLocals ws q.size) 0]) s) b _
              rcases at_ s with hk | ⟨_, hk⟩
              · rw [hk, hc.waits s]; exact asleep s
              · rw [hk]; intro q hq; simp only [many, rest, begins_free hfree] at hq; omega
        · cases hact
      · cases hact
    · have hl := act_calm (cx := c.context) ha (E := env P c fs) (vs := vs) (σ := σ₁) e
      rw [hact] at hl
      exact own i.frames rfl ((calm_ok (evalArgs_adds ha _ _ _ _) he).trans hl)
  | call i he _ _ _ hb hk =>
    have hk : (none, _) = _ := (known_plain (hp _ _ (by assumption)) ..).symm.trans hk
    cases hk
    exact enters i.frames i.fetch rfl ((calm_ok (evalArgs_adds ha _ _ _ _) he).trans (calm_ok (bindArgs_adds _ _ _) hb))
  | known i he _ _ _ hb hk => exact absurd ((known_plain (hp _ _ (by assumption)) ..).symm.trans hk) nofun
  | @callTooMuch alg pc L dst fs p d f args vs σ₁ which e σ₂ i he hm hce =>
    refine own i.frames rfl ((calm_ok (evalArgs_adds ha _ _ _ _) he).trans ?_)
    unfold callError at hce
    split at hce
    · exact (.of_grows (errorWith_grows hce))
    · cases hce
  | host i he _ _ _ ho => exact own i.frames rfl ((calm_ok (evalArgs_adds ha _ _ _ _) he).trans (hh.value ho).1)
  | hostCall i he _ _ _ ho _ hb => exact enters i.frames i.fetch rfl (((calm_ok (evalArgs_adds ha _ _ _ _) he).trans (hh.call ho).1.1).trans (calm_ok (bindArgs_adds _ _ _) hb))
  | hostChoice i he _ _ _ ho hx => exact own i.frames rfl ((calm_ok (evalArgs_adds ha _ _ _ _) he).trans (hh.choice ho hx).1)
  | unwrap i he => exact own i.frames rfl (calm_ok (eval_adds ha _ _ _ _) he)
  | mustBeNormal i he => exact own i.frames rfl (calm_ok (eval_adds ha _ _ _ _) he)
  | jump i => exact own i.frames rfl (.refl _)
  | loop i => exact own i.frames rfl (.refl _)
  | branchYes i ht => exact own i.frames rfl (calm_ok (test_adds ha _ _ _ _) ht)
  | branchNo i ht => exact own i.frames rfl (calm_ok (test_adds ha _ _ _ _) ht)
  | nextElement i _ => exact own i.frames rfl (.refl _)
  | noElement i _ => exact own i.frames rfl (.refl _)
  | nextSuch i hs => exact own i.frames rfl (calm_ok (seekNext_adds ha _ _ _ _ _ _ _) hs)
  | noneSuch i hs => exact own i.frames rfl (calm_ok (seekNext_adds ha _ _ _ _ _ _ _) hs)
  | noneYet i hs => exact own i.frames rfl (calm_ok (seekNext_adds ha _ _ _ _ _ _ _) hs)
  | first i hs => exact own i.frames rfl (calm_ok (lookForFirst_adds ha _ _ _ _ _ _ _) hs)
  | notFirst i hs => exact own i.frames rfl (calm_ok (lookForFirst_adds ha _ _ _ _ _ _ _) hs)
  | search i hs _ => exact own i.frames rfl (calm_ok (lookFor_adds ha _ _ _ _ _ _ _) hs)
  | assert i ht => exact own i.frames rfl (calm_ok (test_adds ha _ _ _ _) ht)
  | @ret alg pc L dst fs p e v σ₁ fs' i he hd =>
    have hc := calm_ok (eval_adds ha _ _ _ _) he
    have hr₀ := hr
    rw [i.frames] at hr
    cases hr with
    | alg hn hfrom below =>
      have hs := (hv _).later hfrom i.frames (.ret i he hd) (by rw [i.frames]; exact Nat.ne_of_lt (Nat.lt_succ_of_le (deliver_length hd)))
      exact comes hs hc below (mine_ i.frames) (.inr ((hv _).returns hfrom i.frames i.fetch he)) hd
    | part hq hfrom hn next below =>
      cases hd
      refine .inl ⟨b, ⟨.alg hn (next _ _ (.inr ((hv _).returns hfrom i.frames i.fetch he)) left_.alone.sits.1) below, fun r => ?_, left_.alone, (mine_ i.frames).tail, fun r => ?_⟩, S.refl b,
        .inr (.inr ⟨by rw [i.frames]; rfl, rfl, _, _, _, _, _, hq, i.frames⟩)⟩
      · show Waits P H S b (M.suspended σ₁ r)
        rw [hc.waits r]; exact h.waits r
      · show AllMine (M.suspended σ₁ r) b _
        rw [hc.waits r]; exact asleep r
  | propagate i he ht hd =>
    obtain ⟨L₀, σ₀, hn, hfrom, below⟩ := whole i.frames i.fetch rfl
    have hs := (hv _).later hfrom i.frames (.propagate i he ht hd) (by rw [i.frames]; exact Nat.ne_of_lt (Nat.lt_succ_of_le (deliver_length hd)))
    exact comes hs (calm_ok (eval_adds ha _ _ _ _) he) below (mine_ i.frames) ((hv _).propagates hfrom i.frames i.fetch he ht) hd
  | @limit alg pc L dst fs p instr which c₁ e σ₁ fs₁ d fs' i hx hl hd =>
    obtain ⟨hl₀, hf⟩ := exec_limit ha hx
    have hc := hl₀.calm ha
    obtain ⟨L₀, σ₀, hfrom⟩ := top i.frames
    have hl' := hl
    unfold limitError at hl
    rw [hf] at hl
    simp only at hl
    split at hl
    · next error fs₂ d₂ _ hth =>
      split at hl
      · next e' σ₃ hn =>
        cases hl
        have hlen : fs'.length < (Frame.alg alg pc L dst :: fs).length := Nat.lt_of_le_of_lt (deliver_length hd) (thrower_length hth)
        have hs := (hv _).later hfrom i.frames (.limit i hx hl' hd) (by rw [i.frames]; exact Nat.ne_of_lt hlen)
        rcases Runs.thrower (fun a hq => ((hv a).quick hq).1) (i.frames ▸ hr) hth with ⟨Q, hlim, hq⟩ | ⟨Q, d, fs, hb, hlt⟩
        · exact comes hs (hc.trans (.of_grows (errorWith_grows hn))) hq ((mine_ i.frames).some fun r => thrower_many (r := r) hth) (hlim _ _ ⟨which, e', rfl⟩) hd
        · exact .inr (.inr ⟨Q, d, fs, hb, Nat.lt_of_le_of_lt (deliver_length hd) hlt⟩)
      · cases hl
    · cases hl
  | @resume alg pc L dst fs p d e₁ e₂ r v σ₁ m d' above above' i he hsu hd =>
    obtain ⟨L₀, σ₀, hn, hfrom, below⟩ := whole i.frames i.fetch rfl
    have hs := (hv _).later hfrom i.frames (.resume i he hsu hd) (by rw [i.frames]; simp only [List.length_append, List.length_cons]; omega)
    have hg := grows_ok (evalAll_adds ha _ _ _ _) he
    have hw := h.waits r
    have hk := asleep r
    rw [← hg.calm r, hsu] at hw hk
    cases hw with
    | value hw =>
      refine .inl ⟨_, sound ?_ fun s => ?_, hs, .inr (.inl rfl)⟩
      · rcases (hw.later hs hk).deliver trivial hd (sitWell_front left_.alone.sits) with hr | ⟨_, _, _, hb, _, hd'⟩
        · exact hr.append (.alg hn (fun v σ' hs' _ _ => .next hfrom (.wait i.fetch (.inl ⟨_, _, rfl⟩) (S.trans hs hs'))) (below.later hs (mine_ i.frames)))
        · obtain rfl := hb; cases hd'
      · show Waits P H S (M.setSuspended σ₁ r []) (M.suspended (M.setSuspended σ₁ r []) s)
        rcases emptied hg (r := r) s with ⟨hk, _⟩ | hk <;> rw [hk]
        · exact (h.waits s).later hs (asleep s)
        · exact .none
  | @resumeStart alg pc L dst fs p d e₁ e₂ r v σ₁ a pc' L' d' above i he hsu =>
    obtain ⟨L₀, σ₀, hn, hfrom, below⟩ := whole i.frames i.fetch rfl
    have hs := (hv _).later hfrom i.frames (.resumeStart i he hsu) (by rw [i.frames]; simp only [List.length_append, List.length_cons]; omega)
    have hg := grows_ok (evalAll_adds ha _ _ _ _) he
    have hw := h.waits r
    rw [← hg.calm r, hsu] at hw
    cases hw with
    | new hq hw =>
      refine .inl ⟨_, sound ?_ fun s => ?_, hs, .inr (.inl rfl)⟩
      · exact (Runs.alg hq (.start (hw _ hs) left_.alone.sits.1) (.known rfl)).append (.alg hn (fun v σ' hs' _ _ => .next hfrom (.wait i.fetch (.inl ⟨_, _, rfl⟩) (S.trans hs hs'))) (below.later hs (mine_ i.frames)))
      · show Waits P H S (M.setSuspended σ₁ r []) (M.suspended (M.setSuspended σ₁ r []) s)
        rcases emptied hg (r := r) s with ⟨hk, _⟩ | hk <;> rw [hk]
        · exact (h.waits s).later hs (asleep s)
        · exact .none
  | @suspend alg pc L dst fs p d e₁ e₂ e₃ caller r v σ₁ above d' below fs' i he hco hsp hd =>
    obtain ⟨L₀, σ₀, hn, hfrom, hb⟩ := whole i.frames i.fetch rfl
    have hlen := Nat.lt_of_le_of_lt (deliver_length hd) (split_length hsp)
    have hs := (hv _).later hfrom i.frames (.suspend i he hco hsp hd) (by rw [i.frames]; exact Nat.ne_of_lt (Nat.lt_succ_of_lt hlen))
    have hc := calm_ok (evalAll_adds ha _ _ _ _) he
    rcases hb.split hsp with ⟨own, ho, hown, hbelow⟩ | ⟨Q, d₀, fs₀, hk, hlt⟩
    · obtain rfl : above = own := ho
      have hmine := mine_ i.frames
      obtain ⟨own, e, hfs⟩ := split_parts hsp
      obtain rfl : above = own := by simpa using e
      subst hfs
      have parts (q : Ref) : rest q dst (above ++ .resumed r d' :: below) = rest q dst above + rest q d' below := rest_append
      have hw : ∀ s, Waits P H S (M.setSuspended σ₁ r (.resumed r d :: .alg alg (pc + 1) L dst :: above)) (M.suspended (M.setSuspended σ₁ r (.resumed r d :: .alg alg (pc + 1) L dst :: above)) s) := by
        intro s
        rcases suspended_set (σ := σ₁) (r := r) (fs := .resumed r d :: .alg alg (pc + 1) L dst :: above) s with hk | ⟨_, hk⟩
        · rw [hk, hc.waits s]; exact (h.waits s).later hs (asleep s)
        · rw [hk]
          exact .value (.alg hn (fun v σ' hs' _ _ => .next hfrom (.wait i.fetch (.inr ⟨_, _, _, rfl⟩) (S.trans hs hs'))) (hown.later hs (hmine.some fun q => by rw [parts]; omega)))
      rcases (hbelow.later hs (hmine.some fun q => by rw [parts]; omega)).deliver trivial hd left_.alone.sits with hr | hb
      · exact .inl ⟨_, sound hr hw, hs, .inr (.inl rfl)⟩
      · exact .inr (.inl ⟨v, hb, hs, hw⟩)
    · exact .inr (.inr ⟨Q, d₀, fs₀, hk, Nat.lt_of_le_of_lt (deliver_length hd) hlt⟩)

end

end EcmaEngine.Invariants
