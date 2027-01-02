import EcmaEngine.Calm
import EcmaEngine.Canon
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

/-- From an instruction of the algorithm `a` to the next one that its activation runs, with the locals and the store there. -/
inductive Next (P : Machine.Program) (H : HostOps M) (S : Specs M) (a : AlgId) : M.Store → Nat → Locals M → M.Store → M.Store → Nat → Locals M → M.Store → Prop where
  /-- A step that stays in the activation. -/
  | own {b : M.Store} {c c' : Config M H} {x pc L dst fs pc' L'} (h : Step P H c x c') (hf : c.frames = .alg a pc L dst :: fs) (hf' : c'.frames = .alg a pc' L' dst :: fs) :
      Next P H S a b pc L c.store b pc' L' c'.store
  /-- A call, with all that it runs. -/
  | call {b₀ : M.Store} {c c' : Config M H} {x pc L dst fs b L₀ d v σ'} (h : Step P H c x c') (hf : c.frames = .alg a pc L dst :: fs)
      (hf' : c'.frames = .alg b 0 L₀ d :: .alg a (pc + 1) L dst :: fs) (hn : ¬S.quick b) (hs : S.later c'.store σ') (hv : Gives P S b L₀ c'.store v σ') : Next P H S a b₀ pc L c.store σ' (pc + 1) (setLocal L d v) σ'
  /-- A call of an algorithm that is a part of this one. -/
  | part {b₀ : M.Store} {c c' : Config M H} {x pc L dst fs b L₀ d v σ'} (h : Step P H c x c') (hf : c.frames = .alg a pc L dst :: fs)
      (hf' : c'.frames = .alg b 0 L₀ d :: .alg a (pc + 1) L dst :: fs) (hq : S.quick b) (hv : Gives P S b L₀ c'.store v σ') : Next P H S a b₀ pc L c.store c'.store (pc + 1) (setLocal L d v) σ'
  /-- The wait for another execution context, or of this one. -/
  | wait {b σ σ' : M.Store} {pc L p i d v} (h : Machine.fetch P a pc = some ⟨p, i⟩) (hi : (∃ e e', i = .resume d e e') ∨ ∃ e e' e'', i = .suspend d e e' e'') (hs : S.later b σ') :
      Next P H S a b pc L σ σ' (pc + 1) (setLocal L d v) σ'

/-- The activation that began with the locals `L₀` and the store `σ₀` can be at the instruction `pc` with the locals `L` and this store. -/
inductive From (P : Machine.Program) (H : HostOps M) (S : Specs M) (a : AlgId) (L₀ : Locals M) (σ₀ : M.Store) : M.Store → Nat → Locals M → M.Store → Prop where
  | start (h : S.pre a L₀ σ₀) : From P H S a L₀ σ₀ σ₀ 0 L₀ σ₀
  | next {pc L pc' L'} {b b' σ σ' : M.Store} (h : From P H S a L₀ σ₀ b pc L σ) (hn : Next P H S a b pc L σ b' pc' L' σ') : From P H S a L₀ σ₀ b' pc' L' σ'

/-- An instruction that stays in its activation, or returns. -/
def isOwn : Instr → Bool
  | .call .. | .resume .. | .suspend .. | .returnIfAbrupt .. | .act .setResumption _ => false
  | _ => true

/-- What each step of an algorithm sees to, wherever its activation is: when control passes on, the store is a later one; an algorithm that is called gets what it asks for; and a value that is
returned is what it says. What a new execution context starts with begins some time later. -/
structure IsVerified (P : Machine.Program) (H : HostOps M) (S : Specs M) (a : AlgId) : Prop where
  later : ∀ {c c' : Config M H} {x L₀ σ₀ b pc L dst fs}, From P H S a L₀ σ₀ b pc L c.store → c.frames = .alg a pc L dst :: fs → Step P H c x c' →
    S.quick a ∨ c'.frames.length ≠ c.frames.length → S.later b c'.store
  quick : S.quick a → ¬Throws P a ∧ ∀ pc p i, Machine.fetch P a pc = some ⟨p, i⟩ → isOwn i = true
  calls : ∀ {c c' : Config M H} {x L₀ σ₀ b₀ pc L dst fs b L₁ d}, From P H S a L₀ σ₀ b₀ pc L c.store → c.frames = .alg a pc L dst :: fs → Step P H c x c' →
    c'.frames = .alg b 0 L₁ d :: .alg a (pc + 1) L dst :: fs → S.pre b L₁ c'.store
  returns : ∀ {c : Config M H} {L₀ σ₀ b pc L dst fs p e v σ'}, From P H S a L₀ σ₀ b pc L c.store → c.frames = .alg a pc L dst :: fs → Machine.fetch P a pc = some ⟨p, .ret e⟩ →
    Machine.eval (env P c fs) L e c.store = .ok v σ' → S.post a L₀ σ₀ v σ' ∧ BySteps P a L₀ σ₀ v σ'
  starts : ∀ {c : Config M H} {L₀ σ₀ b₀ pc L dst fs p args r b vs q ws σ₁ σ₂}, From P H S a L₀ σ₀ b₀ pc L c.store → c.frames = .alg a pc L dst :: fs →
    Machine.fetch P a pc = some ⟨p, .act .setResumption args⟩ → Machine.evalArgs (env P c fs) L args c.store = .ok [.record r, .closure b vs] σ₁ → P.def? b = some (.proc q) → isOnlyNamed b = false →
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
  | alg {Q d a pc L dst fs L₀ σ₀} (hn : ¬S.quick a) (h : ∀ v σ', S.later σ σ' → Q v σ' → From P H S a L₀ σ₀ σ' pc (setLocal L d v) σ')
      (below : Stack P H S B σ (Gives P S a L₀ σ₀) dst fs) : Stack P H S B σ Q d (.alg a pc L dst :: fs)
  | resumed {Q d c d' fs} (below : Stack P H S B σ (fun _ _ => True) d' fs) : Stack P H S B σ Q d (.resumed c d' :: fs)

variable {b b' σ σ₁ σ₂ σ' : M.Store} {S : Specs M} {B : Followed M} {Q Q' : Value M → M.Store → Prop} {d : Nat} {fs : List (Frame M.toSorts)}

/-- A later store changes nothing in that. -/
theorem Stack.later (h : Stack P H S B σ Q d fs) (hs : S.later σ σ') : Stack P H S B σ' Q d fs := by
  induction h with
  | known h => exact .known h
  | alg hn h _ ih => exact .alg hn (fun v σ'' hs' => h v σ'' (S.trans hs hs')) ih
  | resumed _ ih => exact .resumed ih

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
      (next : ∀ v σ', Gives P S q L₁ b v σ' → From P H S a L₀ σ₀ b pc' (setLocal L' d v) σ') (below : Stack P H S B b (Gives P S a L₀ σ₀) dst fs) :
      Runs P H S B b σ (.alg q pc L d :: .alg a pc' L' dst :: fs)

/-- A value has come back to activations that wait for a call that is followed. -/
def Back (B : Followed M) (v : Value M) (σ : M.Store) (fs' : List (Frame M.toSorts)) : Prop := ∃ Q d fs, B Q d fs ∧ Q v σ ∧ Machine.deliver fs d v = some fs'

/-- Some of these activations are gone. -/
def Lost (B : Followed M) (fs' : List (Frame M.toSorts)) : Prop := ∃ Q d fs, B Q d fs ∧ fs'.length < fs.length

/-- A value comes to the innermost activation. -/
theorem Stack.deliver : ∀ {fs fs' : List (Frame M.toSorts)} {d : Nat} {Q : Value M → M.Store → Prop} {v : Value M}, Stack P H S B σ Q d fs → Q v σ → Machine.deliver fs d v = some fs' →
    Runs P H S B σ σ fs' ∨ Back B v σ fs'
  | _, _, _, _, _, .known hb, hv, h => .inr ⟨_, _, _, hb, hv, h⟩
  | .alg _ _ _ _ :: _, _, _, _, _, .alg hn hf below, hv, h => by cases h; exact .inl (.alg hn (hf _ _ (S.refl σ) hv) below)
  | .resumed _ _ :: _, _, _, _, _, .resumed below, _, h => below.deliver trivial h

theorem deliver_length {d : Nat} {v : Value M} : ∀ {fs fs' : List (Frame M.toSorts)}, Machine.deliver fs d v = some fs' → fs'.length ≤ fs.length
  | [], _, h => by cases h
  | .alg _ _ _ _ :: fs, _, h => by cases h; exact Nat.le_refl _
  | .resumed _ _ :: fs, _, h => Nat.le_succ_of_le (deliver_length (fs := fs) h)

theorem deliver_ne {d : Nat} {v : Value M} : ∀ {fs fs' : List (Frame M.toSorts)}, Machine.deliver fs d v = some fs' → fs' ≠ []
  | [], _, h => by cases h
  | .alg _ _ _ _ :: _, _, h => by cases h; exact nofun
  | .resumed _ _ :: fs, _, h => deliver_ne (fs := fs) h

theorem split_length {r : Ref} {d' : Nat} {below : List (Frame M.toSorts)} : ∀ {fs acc above : List (Frame M.toSorts)}, Machine.split fs acc = some (above, r, d', below) → below.length < fs.length
  | [], _, _, h => by cases h
  | .alg _ _ _ _ :: fs, _, _, h => Nat.lt_succ_of_lt (split_length (fs := fs) h)
  | .resumed _ _ :: _, _, _, h => by cases h; exact Nat.lt_succ_self _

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

/-- A host leaves the activations that wait as they are. -/
structure HostIsCalm (H : HostOps M) : Prop where
  value : ∀ {a args k σ h v σ' h'}, H.op a args k σ h = .value v σ' h' → Calm σ σ'
  call : ∀ {a args k σ h b bs σ' h'}, H.op a args k σ h = .call b bs σ' h' → Calm σ σ'
  choice : ∀ {a args k σ h answer x v σ' h'}, H.op a args k σ h = .choose answer → answer x = some (v, σ', h') → Calm σ σ'

/-- What waits in an execution context: nothing, activations of which the innermost waits for a value, or one that has not begun. -/
inductive Waits (P : Machine.Program) (H : HostOps M) (S : Specs M) (σ : M.Store) : List (Frame M.toSorts) → Prop where
  | none : Waits P H S σ []
  | value {c d fs} (h : Stack P H S nobody σ (fun _ _ => True) d fs) : Waits P H S σ (.resumed c d :: fs)
  | new {a L₀ dst} (hn : ¬S.quick a) (h : ∀ σ', S.later σ σ' → S.pre a L₀ σ') : Waits P H S σ [.alg a 0 L₀ dst]

theorem Waits.later {fs : List (Frame M.toSorts)} (h : Waits P H S σ fs) (hs : S.later σ σ') : Waits P H S σ' fs := by
  cases h with
  | none => exact .none
  | value h => exact .value (h.later hs)
  | new hn h => exact .new hn fun σ'' h' => h σ'' (S.trans hs h')

/-- What is so of a configuration in every run: the activations have got where they are by their own steps, and so have those of every execution context that waits. Control has come to the
innermost one in the store `b`. -/
structure Sound (P : Machine.Program) (H : HostOps M) (S : Specs M) (B : Followed M) (b : M.Store) (c : Config M H) : Prop where
  runs : Runs P H S B b c.store c.frames
  waits : ∀ r, Waits P H S b (M.suspended c.store r)

/-- The activations of a resumed context on top of a mark. -/
theorem Runs.append {c : Ref} {d' : Nat} {fs fs' : List (Frame M.toSorts)} (h : Runs P H S nobody b σ fs) (h' : Stack P H S B b (fun _ _ => True) d' fs') :
    Runs P H S B b σ (fs ++ .resumed c d' :: fs') := by
  cases h with
  | alg hn h below => exact .alg hn h (below.append h')
  | part hq h hn next below => exact .part hq h hn next (below.append h')

theorem suspended_set {r : Ref} {fs : List (Frame M.toSorts)} (s : Ref) : M.suspended (M.setSuspended σ r fs) s = M.suspended σ s ∨ s = r ∧ M.suspended (M.setSuspended σ r fs) s = fs := by
  by_cases hk : M.kind σ r = none
  · exact .inl (congrArg Contents.suspended ((M.laws.written_nowhere σ r hk).2.2.2.2.2.2.2.2.2.2 fs s))
  · have h := M.laws.setSuspended_eq σ r fs hk s
    by_cases e : s = r
    · subst e; rw [ite_eq_left rfl] at h; exact .inr ⟨rfl, congrArg Contents.suspended h⟩
    · rw [ite_eq_right e] at h; exact .inl (congrArg Contents.suspended h)

/-! ### Limits -/

theorem errorWith_adds {E : Env M} {ctor : Name} {data : Value M} : Adds σ (Prim.errorWith E ctor data σ) := by
  unfold Prim.errorWith
  split
  · split
    next o σ₁ hc => exact (createObject_keeps hc).keeps
  · exact .refl _

theorem errorWith_grows {E : Env M} {ctor : Name} {data v : Value M} (h : Prim.errorWith E ctor data σ = .ok v σ') : Grows σ σ' := by
  have := errorWith_adds (σ := σ) (E := E) (ctor := ctor) (data := data)
  rw [h] at this
  exact this

theorem thrower_length {d : Nat} : ∀ {fs fs' : List (Frame M.toSorts)}, Machine.thrower P fs = some (fs', d) → fs'.length < fs.length
  | [], _, h => by cases h
  | .resumed _ _ :: _, _, h => by cases h
  | .alg _ _ _ _ :: fs, _, h => by
    unfold Machine.thrower at h
    split at h
    · split at h
      · cases h; exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (thrower_length h)
      · cases h
    · cases h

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

/-- A step primitive that reaches a limit has changed nothing. -/
def LeavesAll (σ : M.Store) : Acted M → Prop
  | .fail (.limit _) σ' => σ' = σ
  | _ => True

/-- So it is for every one but the one that makes the intrinsic objects. -/
theorem act_limit {x : Notation.Action} {E : Env M} {vs : List (Value M)} {cx : List Ref} (h : x ≠ .createIntrinsics) : LeavesAll σ (Act.run x E vs σ cx) := by
  cases x
  case createIntrinsics => exact absurd rfl h
  case setResumption =>
    show LeavesAll σ (Act.setResumption E vs σ cx)
    unfold Act.setResumption
    split
    · split
      · next q _ _ =>
        rename_i captured _ _ _
        cases hb : bindArgs false q.params _ σ with
        | ok _ _ => trivial
        | fail why _ => obtain ⟨_, rfl⟩ := bindArgs_fail hb; trivial
      · trivial
    · trivial
  case addEvent =>
    show LeavesAll σ (Act.addEvent E vs σ cx)
    unfold Act.addEvent
    split
    · split
      · trivial
      · next why _ => cases why <;> first | rfl | trivial
    · trivial
  all_goals repeat' first | exact trivial | exact rfl | split | unfold_eval

/-- What is left at a limit of the store that an instruction began with. -/
def AtLimit (σ : M.Store) (E : Env M) (L : Locals M) (cx : List Ref) (i : Instr) (σ' : M.Store) : Prop :=
  Grows σ σ' ∨ ∃ args vs σ₁ w, i = .act .createIntrinsics args ∧ Machine.evalArgs E L args σ = .ok vs σ₁ ∧ Act.run .createIntrinsics E vs σ₁ cx = .fail (.limit w) σ'

/-- What an instruction leaves when it reaches a limit: the same activations, and every execution context waits as it did. -/
theorem exec_limit {alg : AlgId} {pc : Nat} {L : Locals M} {dst : Nat} {fs : List (Frame M.toSorts)} {cx : List Ref} {ag : Ref} {k : Nat} {p : Notation.StepPath} {h : H.State}
    {E : Env M} {i : Instr} {which : Name} {c₁ : Config M H} (ha : Answers M) (hs : exec alg pc L dst fs cx ag k p H h E σ i = .stop (.limit which) c₁) :
    AtLimit σ E L cx i c₁.store ∧ c₁.frames = .alg alg pc L dst :: fs := by
  have here : ∀ {why : Fault} {σ₁ : M.Store}, Grows σ σ₁ → stopHere (H := H) alg pc L dst fs cx ag h k p why σ₁ = .stop (.limit which) c₁ → AtLimit σ E L cx i c₁.store ∧ c₁.frames = .alg alg pc L dst :: fs := by
    intro why σ₁ hc he
    unfold stopHere at he
    injection he with _ he
    subst he; exact ⟨.inl hc, rfl⟩
  have value : ∀ {fs' : List (Frame M.toSorts)} {d : Nat} {v σ}, returnValue d fs' cx ag h k v σ ≠ .stop (.limit which) c₁ := by
    intro fs' d v σ hr
    unfold returnValue at hr
    split at hr <;> cases hr
  cases i with
  | unsupported what => exact here (.refl σ) hs
  | jump _ | loop _ => cases hs
  | next x r skip =>
    simp only [exec, nextOf] at hs
    split at hs <;> first | (cases hs; done) | exact here (.refl σ) hs
  | eval d e =>
    have hq := (eval_adds ha E L e σ)
    simp only [exec] at hs; revert hs hq
    cases Machine.eval E L e σ with
    | ok _ _ => intro hs; cases hs
    | fail _ _ => intro hs hq; exact here hq hs
  | ret e =>
    have hq := (eval_adds ha E L e σ)
    simp only [exec] at hs; revert hs hq
    cases Machine.eval E L e σ with
    | ok _ _ => intro hs; exact absurd hs value
    | fail _ _ => intro hs hq; exact here hq hs
  | returnIfAbrupt d e =>
    have hq := (eval_adds ha E L e σ)
    simp only [exec] at hs; revert hs hq
    cases Machine.eval E L e σ with
    | fail _ _ => intro hs hq; exact here hq hs
    | ok _ _ =>
      intro hs hq
      simp only [unwrapped] at hs
      split at hs
      · next he => cases he; split at hs <;> first | (cases hs; done) | exact absurd hs value
      · next he => cases he; exact here hq hs
      · next he => cases he
  | mustBeNormal d e =>
    have hq := (eval_adds ha E L e σ)
    simp only [exec] at hs; revert hs hq
    cases Machine.eval E L e σ with
    | fail _ _ => intro hs hq; exact here hq hs
    | ok _ _ =>
      intro hs hq
      simp only [normalOnly] at hs
      split at hs
      · next he => cases he; split at hs <;> first | (cases hs; done) | exact here hq hs
      · next he => cases he; exact here hq hs
      · next he => cases he
  | setField r f e =>
    have hq := (evalAll_adds ha E L [r, e] σ)
    simp only [exec] at hs; revert hs hq
    cases Machine.evalAll E L [r, e] σ with
    | fail _ _ => intro hs hq; exact here hq hs
    | ok _ _ =>
      intro hs hq
      simp only [putInField] at hs
      split at hs
      · cases hs
      · next he => cases he; split at hs <;> first | (cases hs; done) | exact here hq hs
      · next he => cases he; exact here hq hs
      · next he => cases he
  | setElem l j e =>
    have hq := (evalAll_adds ha E L [l, j, e] σ)
    simp only [exec] at hs; revert hs hq
    cases Machine.evalAll E L [l, j, e] σ with
    | fail _ _ => intro hs hq; exact here hq hs
    | ok _ _ =>
      intro hs hq
      simp only [putInList] at hs
      split at hs
      · next he => cases he; split at hs <;> first | exact here hq hs | (split at hs <;> first | (cases hs; done) | exact here hq hs)
      · next he => cases he; exact here hq hs
      · next he => cases he
  | act a args =>
    have hq := (evalArgs_adds ha E L args σ)
    simp only [exec] at hs; revert hs hq
    cases hv : Machine.evalArgs E L args σ with
    | fail _ _ => intro hs hq; exact here hq hs
    | ok vs σ₁ =>
      intro hs hq
      simp only [actOn] at hs
      by_cases e : a = .setResumption
      · subst e
        revert hs
        show acted alg pc L dst fs cx ag h k p (Act.setResumption E vs σ₁ cx) = _ → _
        unfold Act.setResumption
        split
        · split
          · next captured _ _ q _ _ =>
            have hb := (bindArgs_adds (lenient := false) q.params captured σ₁)
            revert hb
            cases bindArgs false q.params captured σ₁ with
            | ok _ _ => intro _ hs; cases hs
            | fail _ _ => intro hb hs; exact here (hq.trans hb) hs
          · exact here hq
        · exact here hq
      · by_cases e' : a = .createIntrinsics
        · subst e'
          cases hr : Act.run .createIntrinsics E vs σ₁ cx with
          | ok _ _ => rw [hr] at hs; cases hs
          | fail why _ =>
            rw [hr] at hs
            simp only [acted, stopHere] at hs
            injection hs with h₁ h₂
            subst h₂
            cases why with
            | limit w => exact ⟨.inr ⟨args, vs, σ₁, w, rfl, hv, hr⟩, rfl⟩
            | stuck _ | unsupported _ => cases h₁
        · have hl := act_limit (σ := σ₁) (E := E) (vs := vs) (cx := cx) e'
          revert hs hl
          cases Act.run a E vs σ₁ cx with
          | ok _ _ => intro hs; cases hs
          | fail why _ =>
            intro hs hl
            cases why with
            | limit _ => cases hl; exact here hq hs
            | stuck _ | unsupported _ => cases hs
  | call d f args =>
    have hq := (evalArgs_adds ha E L args σ)
    simp only [exec] at hs; revert hs hq
    cases Machine.evalArgs E L args σ with
    | fail _ _ => intro hs hq; exact here hq hs
    | ok vs σ₁ =>
      intro hs hq
      have hq : Grows σ σ₁ := hq
      have bound : ∀ {lenient : Bool} {ps : List Notation.ParamMode} {args : List (Value M)} {σ₁ σ₂ : M.Store} {why : Fault}, bindArgs lenient ps args σ₁ = .fail why σ₂ → ∃ x, why = .stuck x := bindArgs_fail
      simp only [callWith] at hs
      split at hs
      · next w _ =>
        unfold callError at hs
        split at hs
        · next error _ =>
          have hr : Adds σ₁ (Prim.errorWith E error (.enum w) σ₁) := errorWith_adds
          revert hs hr
          cases Prim.errorWith E error (.enum w) σ₁ with
          | ok _ _ => intro hs; cases hs
          | fail _ _ => intro hs hr; exact here (hq.trans hr) hs
        · exact here hq hs
      · unfold enter at hs
        split at hs
        · split at hs
          · unfold Machine.asked at hs
            split at hs
            · split at hs <;> cases hs
            · next hb => obtain ⟨_, rfl⟩ := bound hb; cases hs
          · unfold answered at hs
            split at hs
            · cases hs
            · split at hs
              · unfold started at hs
                split at hs
                · cases hs
                · next hb => obtain ⟨_, rfl⟩ := bound hb; cases hs
              · cases hs
              · cases hs
            · cases hs
            · cases hs; exact ⟨.inl (.refl σ), rfl⟩
          · exact here hq hs
        · exact here hq hs
  | branch t skip =>
    have hq := (test_adds ha E L t σ)
    simp only [exec] at hs; revert hs hq
    cases Machine.test E L t σ with
    | ok b _ => cases b <;> (intro hs; cases hs)
    | fail _ _ => intro hs hq; exact here hq hs
  | assert t =>
    have hq := (test_adds ha E L t σ)
    simp only [exec] at hs; revert hs hq
    cases Machine.test E L t σ with
    | ok b _ => cases b <;> (intro hs; cases hs)
    | fail _ _ => intro hs hq; exact here hq hs
  | nextSuch x r t skip =>
    have hq := (seekNext_adds ha E t x r mostInAStep L σ)
    simp only [exec] at hs; revert hs hq
    cases seekNext E t x r mostInAStep L σ with
    | ok b _ => obtain ⟨b, _⟩ := b; cases b <;> (intro hs; cases hs)
    | fail _ _ => intro hs hq; exact here hq hs
  | first x r xs t skip =>
    have hq := (lookForFirst_adds ha E (c := t) (x := x) (r := r) L xs σ)
    simp only [exec] at hs; revert hs hq
    cases lookForFirst E L x r xs t σ with
    | ok b _ => obtain ⟨b, _⟩ := b; cases b <;> (intro hs; cases hs)
    | fail _ _ => intro hs hq; exact here hq hs
  | search what d x xs t =>
    have hq := (lookFor_adds ha E (c := t) (x := x) L what xs σ)
    simp only [exec] at hs; revert hs hq
    cases lookFor E L what x xs t σ with
    | ok b _ => intro hs; simp only [searched] at hs; split at hs <;> cases hs
    | fail _ _ => intro hs hq; exact here hq hs
  | resume d e₁ e₂ =>
    have hq := (evalAll_adds ha E L [e₁, e₂] σ)
    simp only [exec] at hs; revert hs hq
    cases Machine.evalAll E L [e₁, e₂] σ with
    | fail _ _ => intro hs hq; exact here hq hs
    | ok _ _ =>
      intro hs hq
      simp only [resumeWith, runContext] at hs
      split at hs
      · next he =>
        cases he
        split at hs
        · split at hs <;> first | (cases hs; done) | exact here hq hs
        · cases hs
        · exact here hq hs
      · next he => cases he; exact here hq hs
      · next he => cases he
  | suspend d e₁ e₂ e₃ =>
    have hq := (evalAll_adds ha E L [e₁, e₂, e₃] σ)
    simp only [exec] at hs; revert hs hq
    cases Machine.evalAll E L [e₁, e₂, e₃] σ with
    | fail _ _ => intro hs hq; exact here hq hs
    | ok _ _ =>
      intro hs hq
      simp only [suspendWith] at hs
      split at hs
      · next he =>
        cases he
        split at hs
        · split at hs <;> first | exact absurd hs value | exact here hq hs
        · exact here hq hs
      · next he => cases he; exact here hq hs
      · next he => cases he

/-- Every execution context waits at a limit as it did. -/
theorem AtLimit.calm (ha : Answers M) {E : Env M} {L : Locals M} {cx : List Ref} {i : Instr} (h : AtLimit σ E L cx i σ') : Calm σ σ' := by
  rcases h with h | ⟨args, vs, σ₁, w, _, he, hr⟩
  · exact .of_grows h
  · have hl := act_calm (cx := cx) ha (E := E) (vs := vs) (σ := σ₁) (a := .createIntrinsics) nofun
    have hq := evalArgs_adds ha E L args σ
    rw [hr] at hl; rw [he] at hq
    exact (Calm.of_grows hq).trans hl

/-! ### The theorem -/

/-- No algorithm of the program has an answer in the place of its steps. -/
def HasNoShortcuts (P : Machine.Program) : Prop := ∀ a q, P.def? a = some (.proc q) → q.shortcut = none

theorem calm_ok {α : Type} {r : Res M α} {v : α} (h : Adds σ r) (e : r = .ok v σ') : Calm σ σ' := by subst e; exact .of_grows h

section
variable {c c' : Config M H} {x : Option H.Choice}

/-- What a step leads to: what was so stays so, where control has come to the innermost activation in the store `b'`; or the call that is followed has returned, or is lost. -/
def Leads (P : Machine.Program) (H : HostOps M) (S : Specs M) (B : Followed M) (b : M.Store) (c c' : Config M H) : Prop :=
  (∃ b', Sound P H S B b' c' ∧ S.later b b' ∧ (c'.frames.length = c.frames.length ∧ b' = b ∨ b' = c'.store ∨
      c'.frames.length + 1 = c.frames.length ∧ b' = b ∧ ∃ a pc L dst fs, S.quick a ∧ c.frames = .alg a pc L dst :: fs)) ∨
    (∃ v, Back B v c'.store c'.frames ∧ S.later b c'.store ∧ ∀ r, Waits P H S c'.store (M.suspended c'.store r)) ∨ Lost B c'.frames

/-- Each algorithm of the program sees to what is known of it. So that is so in every run, whatever the program does. -/
theorem Sound.step (ha : Answers M) (hp : HasNoShortcuts P) (hh : HostIsCalm H) (hv : ∀ a, IsVerified P H S a) (h : Sound P H S B b c) (s : Step P H c x c') : Leads P H S B b c c' := by
  have hr := h.runs
  -- where the innermost activation is
  have top {a pc L dst fs} (hf : c.frames = .alg a pc L dst :: fs) : ∃ L₀ σ₀, From P H S a L₀ σ₀ b pc L c.store := by
    rw [hf] at hr
    cases hr with
    | alg _ hfrom _ => exact ⟨_, _, hfrom⟩
    | part _ hfrom _ _ _ => exact ⟨_, _, hfrom⟩
  -- an instruction that stays in its activation
  have goes {a pc L dst fs pc' L'} (hf : c.frames = .alg a pc L dst :: fs) (hf' : c'.frames = .alg a pc' L' dst :: fs) : Runs P H S B b c'.store c'.frames := by
    rw [hf] at hr
    rw [hf']
    cases hr with
    | alg hn hfrom below => exact .alg hn (.next hfrom (.own s hf hf')) below
    | part hq hfrom hn next below => exact .part hq (.next hfrom (.own s hf hf')) hn next below
  have own {a pc L dst fs pc' L'} (hf : c.frames = .alg a pc L dst :: fs) (hf' : c'.frames = .alg a pc' L' dst :: fs) (hc : Calm c.store c'.store) : Leads P H S B b c c' :=
    .inl ⟨b, ⟨goes hf hf', fun r => by rw [hc.waits r]; exact h.waits r⟩, S.refl b, .inl ⟨by rw [hf, hf']; rfl, rfl⟩⟩
  have waits (hs : S.later b c'.store) (hc : Calm c.store c'.store) : ∀ r, Waits P H S c'.store (M.suspended c'.store r) := fun r => by rw [hc.waits r]; exact (h.waits r).later hs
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
    have hs := (hv a).later hfrom hf s (.inr (by rw [hf, hf']; simp))
    refine .inl ⟨c'.store, ⟨?_, waits hs hc⟩, hs, .inr (.inl rfl)⟩
    rw [hf']
    by_cases hq : S.quick b₁
    · exact .part hq (.start ((hv a).calls hfrom hf s hf')) hn (fun v σ' hg => .next hfrom (.part s hf hf' hq hg)) (below.later hs)
    · exact .alg hq (.start ((hv a).calls hfrom hf s hf')) (.alg hn (fun v σ' hs' hg => .next hfrom (.call s hf hf' hq hs' hg)) (below.later hs))
  -- a value comes to an activation below
  have comes {Q d v} {fs : List (Frame M.toSorts)} (hs : S.later b c'.store) (hc : Calm c.store c'.store) (hq : Stack P H S B b Q d fs) (hg : Q v c'.store) (hd : Machine.deliver fs d v = some c'.frames) :
      Leads P H S B b c c' := by
    rcases (hq.later hs).deliver hg hd with hr | hb
    · exact .inl ⟨_, ⟨hr, waits hs hc⟩, hs, .inr (.inl rfl)⟩
    · exact .inr (.inl ⟨v, hb, hs, waits hs hc⟩)
  cases s with
  | eval i he => exact own i.frames rfl (calm_ok (eval_adds ha _ _ _ _) he)
  | setFieldRecord i he => exact own i.frames rfl ((calm_ok (evalAll_adds ha _ _ _ _) he).trans (setField_calm _ _ _ _))
  | setFieldObject i he _ => exact own i.frames rfl ((calm_ok (evalAll_adds ha _ _ _ _) he).trans (setField_calm _ _ _ _))
  | setElem i he _ _ => exact own i.frames rfl ((calm_ok (evalAll_adds ha _ _ _ _) he).trans (setElem_calm _ _ _ _))
  | @act alg pc L dst fs p a args vs σ₁ σ₂ cx i he hact =>
    by_cases e : a = .setResumption
    · subst e
      refine .inl ⟨b, ⟨goes i.frames rfl, fun s => ?_⟩, S.refl b, .inl ⟨by rw [i.frames]; rfl, rfl⟩⟩
      have hc := calm_ok (evalArgs_adds ha _ _ _ _) he
      have hact : Act.setResumption (env P c fs) vs σ₁ c.context = .ok σ₂ cx := hact
      unfold Act.setResumption at hact
      split at hact
      · next r b captured _ =>
        split at hact
        · next q hnamed hd =>
          have hba := bindArgs_adds (lenient := false) q.params captured σ₁
          cases hb : bindArgs false q.params captured σ₁ with
          | fail _ _ => rw [hb] at hact; cases hact
          | ok ws σ₃ =>
            rw [hb] at hact hba
            cases hact
            have hc := hc.trans (.of_grows hba)
            show Waits P H S _ (M.suspended (M.setSuspended σ₃ r [.alg q.id 0 (initialLocals ws q.size) 0]) s)
            rcases suspended_set (σ := σ₃) (r := r) (fs := [.alg q.id 0 (initialLocals ws q.size) 0]) s with hk | ⟨_, hk⟩
            · rw [hk, hc.waits s]; exact h.waits s
            · rw [hk]
              obtain ⟨L₀, σ₀, _, hfrom, _⟩ := whole i.frames i.fetch rfl
              have := (hv _).starts hfrom i.frames i.fetch he hd hnamed hb
              exact .new this.1 this.2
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
  | host i he _ _ _ ho => exact own i.frames rfl ((calm_ok (evalArgs_adds ha _ _ _ _) he).trans (hh.value ho))
  | hostCall i he _ _ _ ho _ hb => exact enters i.frames i.fetch rfl (((calm_ok (evalArgs_adds ha _ _ _ _) he).trans (hh.call ho)).trans (calm_ok (bindArgs_adds _ _ _) hb))
  | hostChoice i he _ _ _ ho hx => exact own i.frames rfl ((calm_ok (evalArgs_adds ha _ _ _ _) he).trans (hh.choice ho hx))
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
      have hs := (hv _).later hfrom i.frames (.ret i he hd) (.inr (by rw [i.frames]; exact Nat.ne_of_lt (Nat.lt_succ_of_le (deliver_length hd))))
      exact comes hs hc below (.inr ((hv _).returns hfrom i.frames i.fetch he)) hd
    | part hq hfrom hn next below =>
      cases hd
      refine .inl ⟨b, ⟨.alg hn (next _ _ (.inr ((hv _).returns hfrom i.frames i.fetch he))) below, fun r => ?_⟩, S.refl b, .inr (.inr ⟨by rw [i.frames]; rfl, rfl, _, _, _, _, _, hq, i.frames⟩)⟩
      show Waits P H S b (M.suspended σ₁ r)
      rw [hc.waits r]; exact h.waits r
  | propagate i he ht hd =>
    obtain ⟨L₀, σ₀, hn, hfrom, below⟩ := whole i.frames i.fetch rfl
    have hs := (hv _).later hfrom i.frames (.propagate i he ht hd) (.inr (by rw [i.frames]; exact Nat.ne_of_lt (Nat.lt_succ_of_le (deliver_length hd))))
    exact comes hs (calm_ok (eval_adds ha _ _ _ _) he) below ((hv _).propagates hfrom i.frames i.fetch he ht) hd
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
        have hs := (hv _).later hfrom i.frames (.limit i hx hl' hd) (.inr (by rw [i.frames]; exact Nat.ne_of_lt hlen))
        rcases Runs.thrower (fun a hq => ((hv a).quick hq).1) (i.frames ▸ hr) hth with ⟨Q, hlim, hq⟩ | ⟨Q, d, fs, hb, hlt⟩
        · exact comes hs (hc.trans (.of_grows (errorWith_grows hn))) hq (hlim _ _ ⟨which, e', rfl⟩) hd
        · exact .inr (.inr ⟨Q, d, fs, hb, Nat.lt_of_le_of_lt (deliver_length hd) hlt⟩)
      · cases hl
    · cases hl
  | @resume alg pc L dst fs p d e₁ e₂ r v σ₁ m d' above above' i he hsu hd =>
    obtain ⟨L₀, σ₀, hn, hfrom, below⟩ := whole i.frames i.fetch rfl
    have hs := (hv _).later hfrom i.frames (.resume i he hsu hd) (.inr (by rw [i.frames]; simp only [List.length_append, List.length_cons]; omega))
    have hc := calm_ok (evalAll_adds ha _ _ _ _) he
    have hw := h.waits r
    rw [← hc.waits r, hsu] at hw
    cases hw with
    | value hw =>
      refine .inl ⟨_, ⟨?_, fun s => ?_⟩, hs, .inr (.inl rfl)⟩
      · rcases (hw.later hs).deliver trivial hd with hr | ⟨_, _, _, hb, _, hd'⟩
        · exact hr.append (.alg hn (fun v σ' hs' _ => .next hfrom (.wait i.fetch (.inl ⟨_, _, rfl⟩) (S.trans hs hs'))) (below.later hs))
        · obtain rfl := hb; cases hd'
      · show Waits P H S (M.setSuspended σ₁ r []) (M.suspended (M.setSuspended σ₁ r []) s)
        rcases suspended_set (σ := σ₁) (r := r) (fs := []) s with hk | ⟨_, hk⟩
        · rw [hk, hc.waits s]; exact (h.waits s).later hs
        · rw [hk]; exact .none
  | @resumeStart alg pc L dst fs p d e₁ e₂ r v σ₁ a pc' L' d' above i he hsu =>
    obtain ⟨L₀, σ₀, hn, hfrom, below⟩ := whole i.frames i.fetch rfl
    have hs := (hv _).later hfrom i.frames (.resumeStart i he hsu) (.inr (by rw [i.frames]; simp only [List.length_append, List.length_cons]; omega))
    have hc := calm_ok (evalAll_adds ha _ _ _ _) he
    have hw := h.waits r
    rw [← hc.waits r, hsu] at hw
    cases hw with
    | new hq hw =>
      refine .inl ⟨_, ⟨?_, fun s => ?_⟩, hs, .inr (.inl rfl)⟩
      · exact (Runs.alg hq (.start (hw _ hs)) (.known rfl)).append (.alg hn (fun v σ' hs' _ => .next hfrom (.wait i.fetch (.inl ⟨_, _, rfl⟩) (S.trans hs hs'))) (below.later hs))
      · show Waits P H S (M.setSuspended σ₁ r []) (M.suspended (M.setSuspended σ₁ r []) s)
        rcases suspended_set (σ := σ₁) (r := r) (fs := []) s with hk | ⟨_, hk⟩
        · rw [hk, hc.waits s]; exact (h.waits s).later hs
        · rw [hk]; exact .none
  | @suspend alg pc L dst fs p d e₁ e₂ e₃ caller r v σ₁ above d' below fs' i he hco hsp hd =>
    obtain ⟨L₀, σ₀, hn, hfrom, hb⟩ := whole i.frames i.fetch rfl
    have hlen := Nat.lt_of_le_of_lt (deliver_length hd) (split_length hsp)
    have hs := (hv _).later hfrom i.frames (.suspend i he hco hsp hd) (.inr (by rw [i.frames]; exact Nat.ne_of_lt (Nat.lt_succ_of_lt hlen)))
    have hc := calm_ok (evalAll_adds ha _ _ _ _) he
    rcases hb.split hsp with ⟨own, ho, hown, hbelow⟩ | ⟨Q, d₀, fs₀, hk, hlt⟩
    · obtain rfl : above = own := ho
      have hw : ∀ s, Waits P H S (M.setSuspended σ₁ r (.resumed r d :: .alg alg (pc + 1) L dst :: above)) (M.suspended (M.setSuspended σ₁ r (.resumed r d :: .alg alg (pc + 1) L dst :: above)) s) := by
        intro s
        rcases suspended_set (σ := σ₁) (r := r) (fs := .resumed r d :: .alg alg (pc + 1) L dst :: above) s with hk | ⟨_, hk⟩
        · rw [hk, hc.waits s]; exact (h.waits s).later hs
        · rw [hk]
          exact .value (.alg hn (fun v σ' hs' _ => .next hfrom (.wait i.fetch (.inr ⟨_, _, _, rfl⟩) (S.trans hs hs'))) (hown.later hs))
      rcases (hbelow.later hs).deliver trivial hd with hr | hb
      · exact .inl ⟨_, ⟨hr, hw⟩, hs, .inr (.inl rfl)⟩
      · exact .inr (.inl ⟨v, hb, hs, hw⟩)
    · exact .inr (.inr ⟨Q, d₀, fs₀, hk, Nat.lt_of_le_of_lt (deliver_length hd) hlt⟩)

end

end EcmaEngine.Invariants
