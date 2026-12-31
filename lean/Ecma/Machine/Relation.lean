import Ecma.Machine.Step

/-!
# The step relation

What a step does, instruction by instruction, for proofs by cases (spec 011 FR6). `step_spec` says it is
the same transition as the function `Machine.step`.
-/

namespace Ecma.Machine

open Notation

variable {M : Model}

/-- `c` is about to run the instruction `i`, which comes from the step `p` of the algorithm `alg`: its
activation has the position `pc`, the locals `L` and the destination `dst`, above the frames `fs`. -/
structure Runs1 (P : Program) {H : HostOps M} (c : Config M H) (alg : AlgId) (pc : Nat) (L : Locals M)
    (dst : Nat) (fs : List (Frame M.toSorts)) (p : StepPath) (i : Instr) : Prop where
  frames : c.frames = .alg alg pc L dst :: fs
  fetch : fetch P alg pc = some ⟨p, i⟩

/-- What the expressions of the innermost activation can read. -/
def env (P : Program) {H : HostOps M} (c : Config M H) (fs : List (Frame M.toSorts)) : Env M :=
  ⟨P, fs, c.context, c.agent⟩

theorem env_prog (P : Program) {H : HostOps M} (c : Config M H) (fs : List (Frame M.toSorts)) :
    (env P c fs).prog = P := rfl

/-- `c` with one more step counted. -/
def tick {H : HostOps M} (c : Config M H) : Config M H := { c with steps := c.steps + 1 }

/-- One step from `c` to `c'`, which takes the choice `x` if there is one (spec 011 FR6). -/
inductive Step (P : Program) (H : HostOps M) : Config M H → Option H.Choice → Config M H → Prop where
  | eval {c alg pc L dst fs p d e v σ}
      (i : Runs1 P c alg pc L dst fs p (.eval d e))
      (h : eval (env P c fs) L e c.store = .ok v σ) :
      Step P H c none { tick c with
        frames := .alg alg (pc + 1) (setLocal L d v) dst :: fs, store := σ }
  | setFieldRecord {c alg pc L dst fs p r f e a v σ}
      (i : Runs1 P c alg pc L dst fs p (.setField r f e))
      (h : evalAll (env P c fs) L [r, e] c.store = .ok [.record a, v] σ) :
      Step P H c none { tick c with
        frames := .alg alg (pc + 1) L dst :: fs, store := M.setField σ a f v }
  | setFieldObject {c alg pc L dst fs p r f e a v σ}
      (i : Runs1 P c alg pc L dst fs p (.setField r f e))
      (h : evalAll (env P c fs) L [r, e] c.store = .ok [.obj a, v] σ)
      (hs : isThere (M.field σ a f) = true) :
      Step P H c none { tick c with
        frames := .alg alg (pc + 1) L dst :: fs, store := M.setField σ a f v }
  | setElem {c alg pc L dst fs p l j e w a n v σ}
      (i : Runs1 P c alg pc L dst fs p (.setElem l j e))
      (h : evalAll (env P c fs) L [l, j, e] c.store = .ok [w, .math (.int (.ofNat n)), v] σ)
      (hw : elements? w = some a)
      (hn : Nat.blt n (M.length σ a) = true) :
      Step P H c none { tick c with
        frames := .alg alg (pc + 1) L dst :: fs, store := M.setElem σ a n v }
  | act {c alg pc L dst fs p a args vs σ σ' cx}
      (i : Runs1 P c alg pc L dst fs p (.act a args))
      (h : evalArgs (env P c fs) L args c.store = .ok vs σ)
      (ha : Act.run a (env P c fs) vs σ c.context = .ok σ' cx) :
      Step P H c none { tick c with
        frames := .alg alg (pc + 1) L dst :: fs, store := σ', context := cx }
  /-- A call of an algorithm with steps puts its activation on top. -/
  | call {c alg pc L dst fs p d f args vs σ t q vs' σ' σ''}
      (i : Runs1 P c alg pc L dst fs p (.call d f args))
      (h : evalArgs (env P c fs) L args c.store = .ok vs σ)
      (hd : tooMuch σ c.context f vs = none)
      (ht : resolve (env P c fs) σ f vs = .ok t)
      (hp : P.def? t.alg = some (.proc q))
      (hb : bindArgs t.lenient q.params t.args σ = .ok vs' σ')
      (hk : q.known P c.context c.agent vs' σ' = (none, σ'')) :
      Step P H c none { tick c with
        frames := .alg q.id 0 (initialLocals vs' q.size) d :: .alg alg (pc + 1) L dst :: fs, store := σ'' }
  /-- A call of one whose result is known without its steps (`Shortcut.answer`). -/
  | known {c alg pc L dst fs p d f args vs σ t q vs' σ' v σ''}
      (i : Runs1 P c alg pc L dst fs p (.call d f args))
      (h : evalArgs (env P c fs) L args c.store = .ok vs σ)
      (hd : tooMuch σ c.context f vs = none)
      (ht : resolve (env P c fs) σ f vs = .ok t)
      (hp : P.def? t.alg = some (.proc q))
      (hb : bindArgs t.lenient q.params t.args σ = .ok vs' σ')
      (hk : q.known P c.context c.agent vs' σ' = (some v, σ'')) :
      Step P H c none { tick c with frames := .alg alg (pc + 1) (setLocal L d v) dst :: fs, store := σ'' }
  /-- A function call that goes over a limit throws an error (spec 011 FR8). -/
  | callTooMuch {c alg pc L dst fs p d f args vs σ which e σ'}
      (i : Runs1 P c alg pc L dst fs p (.call d f args))
      (h : evalArgs (env P c fs) L args c.store = .ok vs σ)
      (hd : tooMuch σ c.context f vs = some which)
      (he : callError (env P c fs) which alg σ = .ok e σ') :
      Step P H c none { tick c with
        frames := .alg alg (pc + 1) (setLocal L d (thrownAt which e)) dst :: fs, store := σ' }
  /-- A host-defined operation returns a value. -/
  | host {c alg pc L dst fs p d f args vs σ t v σ' s}
      (i : Runs1 P c alg pc L dst fs p (.call d f args))
      (h : evalArgs (env P c fs) L args c.store = .ok vs σ)
      (hd : tooMuch σ c.context f vs = none)
      (ht : resolve (env P c fs) σ f vs = .ok t)
      (hp : P.def? t.alg = some .host)
      (ho : H.op t.alg t.args (c.steps + 1) σ c.host = .value v σ' s) :
      Step P H c none { tick c with
        frames := .alg alg (pc + 1) (setLocal L d v) dst :: fs, store := σ', host := s }
  /-- A host-defined operation goes on as an algorithm of the program. -/
  | hostCall {c alg pc L dst fs p d f args vs σ t a as σ' s q vs' σ''}
      (i : Runs1 P c alg pc L dst fs p (.call d f args))
      (h : evalArgs (env P c fs) L args c.store = .ok vs σ)
      (hd : tooMuch σ c.context f vs = none)
      (ht : resolve (env P c fs) σ f vs = .ok t)
      (hp : P.def? t.alg = some .host)
      (ho : H.op t.alg t.args (c.steps + 1) σ c.host = .call a as σ' s)
      (ha : P.def? a = some (.proc q))
      (hb : bindArgs false q.params as σ' = .ok vs' σ'') :
      Step P H c none { tick c with
        frames := .alg q.id 0 (initialLocals vs' q.size) d :: .alg alg (pc + 1) L dst :: fs, store := σ'',
        host := s }
  /-- A host-defined operation takes the choice `x`. -/
  | hostChoice {c alg pc L dst fs p d f args vs σ t answer x v σ' s}
      (i : Runs1 P c alg pc L dst fs p (.call d f args))
      (h : evalArgs (env P c fs) L args c.store = .ok vs σ)
      (hd : tooMuch σ c.context f vs = none)
      (ht : resolve (env P c fs) σ f vs = .ok t)
      (hp : P.def? t.alg = some .host)
      (ho : H.op t.alg t.args (c.steps + 1) σ c.host = .choose answer)
      (hx : answer x = some (v, σ', s)) :
      Step P H c (some x) { tick c with
        frames := .alg alg (pc + 1) (setLocal L d v) dst :: fs, store := σ', host := s }
  /-- A return puts the value in the caller's local. -/
  | ret {c alg pc L dst fs p e v σ fs'}
      (i : Runs1 P c alg pc L dst fs p (.ret e))
      (h : eval (env P c fs) L e c.store = .ok v σ)
      (hr : deliver fs dst v = some fs') :
      Step P H c none { tick c with frames := fs', store := σ }
  /-- `?` of a normal completion is its value. -/
  | unwrap {c alg pc L dst fs p d e v w σ}
      (i : Runs1 P c alg pc L dst fs p (.returnIfAbrupt d e))
      (h : eval (env P c fs) L e c.store = .ok (.completion n%"normal" v w) σ) :
      Step P H c none { tick c with
        frames := .alg alg (pc + 1) (setLocal L d v) dst :: fs, store := σ }
  /-- `?` of an abrupt completion returns it. -/
  | propagate {c alg pc L dst fs p d e t v w σ fs'}
      (i : Runs1 P c alg pc L dst fs p (.returnIfAbrupt d e))
      (h : eval (env P c fs) L e c.store = .ok (.completion t v w) σ)
      (ht : t ≠ n%"normal")
      (hr : deliver fs dst (.completion t v w) = some fs') :
      Step P H c none { tick c with frames := fs', store := σ }
  /-- `!` of a normal completion is its value. -/
  | mustBeNormal {c alg pc L dst fs p d e v w σ}
      (i : Runs1 P c alg pc L dst fs p (.mustBeNormal d e))
      (h : eval (env P c fs) L e c.store = .ok (.completion n%"normal" v w) σ) :
      Step P H c none { tick c with
        frames := .alg alg (pc + 1) (setLocal L d v) dst :: fs, store := σ }
  | jump {c alg pc L dst fs p skip}
      (i : Runs1 P c alg pc L dst fs p (.jump skip)) :
      Step P H c none { tick c with frames := .alg alg (pc + 1 + skip) L dst :: fs }
  | loop {c alg pc L dst fs p back}
      (i : Runs1 P c alg pc L dst fs p (.loop back)) :
      Step P H c none { tick c with frames := .alg alg (pc - back) L dst :: fs }
  | branchYes {c alg pc L dst fs p t skip σ}
      (i : Runs1 P c alg pc L dst fs p (.branch t skip))
      (h : test (env P c fs) L t c.store = .ok true σ) :
      Step P H c none { tick c with frames := .alg alg (pc + 1) L dst :: fs, store := σ }
  | branchNo {c alg pc L dst fs p t skip σ}
      (i : Runs1 P c alg pc L dst fs p (.branch t skip))
      (h : test (env P c fs) L t c.store = .ok false σ) :
      Step P H c none { tick c with frames := .alg alg (pc + 1 + skip) L dst :: fs, store := σ }
  | nextElement {c alg pc L dst fs p x r skip v rest}
      (i : Runs1 P c alg pc L dst fs p (.next x r skip))
      (h : (local? L r).visit = some (some (v, rest))) :
      Step P H c none { tick c with
        frames := .alg alg (pc + 1) (setLocal (setLocal L r rest) x v) dst :: fs }
  | noElement {c alg pc L dst fs p x r skip}
      (i : Runs1 P c alg pc L dst fs p (.next x r skip))
      (h : (local? L r).visit = some none) :
      Step P H c none { tick c with frames := .alg alg (pc + 1 + skip) L dst :: fs }
  /-- "For each" goes on to the next element for which a condition holds. -/
  | nextSuch {c alg pc L dst fs p x r t skip L' σ}
      (i : Runs1 P c alg pc L dst fs p (.nextSuch x r t skip))
      (h : seekNext (env P c fs) t x r mostInAStep L c.store = .ok (.found, L') σ) :
      Step P H c none { tick c with frames := .alg alg (pc + 1) L' dst :: fs, store := σ }
  /-- It holds for none of those that are left. -/
  | noneSuch {c alg pc L dst fs p x r t skip L' σ}
      (i : Runs1 P c alg pc L dst fs p (.nextSuch x r t skip))
      (h : seekNext (env P c fs) t x r mostInAStep L c.store = .ok (.nothing, L') σ) :
      Step P H c none { tick c with frames := .alg alg (pc + 1 + skip) L' dst :: fs, store := σ }
  /-- It holds for none of those that one step looks at. -/
  | noneYet {c alg pc L dst fs p x r t skip L' σ}
      (i : Runs1 P c alg pc L dst fs p (.nextSuch x r t skip))
      (h : seekNext (env P c fs) t x r mostInAStep L c.store = .ok (.more, L') σ) :
      Step P H c none { tick c with frames := .alg alg pc L' dst :: fs, store := σ }
  /-- "For each" comes to the first element for which a condition holds, and what is done with it returns. -/
  | first {c alg pc L dst fs p x r xs t skip L' σ}
      (i : Runs1 P c alg pc L dst fs p (.first x r xs t skip))
      (h : lookForFirst (env P c fs) L x r xs t c.store = .ok (true, L') σ) :
      Step P H c none { tick c with frames := .alg alg (pc + 1) L' dst :: fs, store := σ }
  /-- It holds for none. -/
  | notFirst {c alg pc L dst fs p x r xs t skip L' σ}
      (i : Runs1 P c alg pc L dst fs p (.first x r xs t skip))
      (h : lookForFirst (env P c fs) L x r xs t c.store = .ok (false, L') σ) :
      Step P H c none { tick c with frames := .alg alg (pc + 1 + skip) L' dst :: fs, store := σ }
  | search {c alg pc L dst fs p what d x xs t found v σ}
      (i : Runs1 P c alg pc L dst fs p (.search what d x xs t))
      (h : lookFor (env P c fs) L what x xs t c.store = .ok found σ)
      (hv : what.answer found = some v) :
      Step P H c none { tick c with
        frames := .alg alg (pc + 1) (setLocal (setFound L x found) d v) dst :: fs, store := σ }
  | assert {c alg pc L dst fs p t σ}
      (i : Runs1 P c alg pc L dst fs p (.assert t))
      (h : test (env P c fs) L t c.store = .ok true σ) :
      Step P H c none { tick c with frames := .alg alg (pc + 1) L dst :: fs, store := σ }
  /-- A suspended context goes on where it was suspended, with a value (§27.5.3.3). -/
  | resume {c alg pc L dst fs p d e₁ e₂ r v σ m d' above above'}
      (i : Runs1 P c alg pc L dst fs p (.resume d e₁ e₂))
      (h : evalAll (env P c fs) L [e₁, e₂] c.store = .ok [.record r, v] σ)
      (hs : M.suspended σ r = .resumed m d' :: above)
      (hv : deliver above d' v = some above') :
      Step P H c none { tick c with
        frames := above' ++ .resumed r d :: .alg alg (pc + 1) L dst :: fs, store := M.setSuspended σ r [] }
  /-- A context that has not started yet starts with its closure. -/
  | resumeStart {c alg pc L dst fs p d e₁ e₂ r v σ a pc' L' d' above}
      (i : Runs1 P c alg pc L dst fs p (.resume d e₁ e₂))
      (h : evalAll (env P c fs) L [e₁, e₂] c.store = .ok [.record r, v] σ)
      (hs : M.suspended σ r = .alg a pc' L' d' :: above) :
      Step P H c none { tick c with
        frames := (.alg a pc' L' d' :: above) ++ .resumed r d :: .alg alg (pc + 1) L dst :: fs,
        store := M.setSuspended σ r [] }
  /-- An instruction that reaches a limit of the implementation throws the error that the implementation has for it (spec 011 FR8). -/
  | limit {c alg pc L dst fs p instr which c₁ e σ fs₁ d fs'}
      (i : Runs1 P c alg pc L dst fs p instr)
      (h : exec alg pc L dst fs c.context c.agent (c.steps + 1) p H c.host (env P c fs) c.store instr = .stop (.limit which) c₁)
      (he : limitError P which c₁ = some (e, σ, fs₁, d))
      (hr : deliver fs₁ d e = some fs') :
      Step P H c none ⟨fs', c₁.context, c₁.agent, σ, c₁.host, c.steps + 1⟩
  /-- The running context is suspended, and the one that resumed it goes on (§27.5.3.7). -/
  | suspend {c alg pc L dst fs p d e₁ e₂ e₃ caller r v σ above d' below fs'}
      (i : Runs1 P c alg pc L dst fs p (.suspend d e₁ e₂ e₃))
      (h : evalAll (env P c fs) L [e₁, e₂, e₃] c.store = .ok [.record caller, v, .record r] σ)
      (hc : isRunningContext c.context caller = true)
      (hs : split fs [] = some (above, r, d', below))
      (hr : deliver below d' v = some fs') :
      Step P H c none { tick c with
        frames := fs',
        store := M.setSuspended σ r (.resumed r d :: .alg alg (pc + 1) L dst :: above) }

variable {P : Program} {H : HostOps M}

/-- The step function on a configuration whose next instruction is known. -/
theorem step_of_runs1 {c : Config M H} {alg pc L dst fs p i} (h : Runs1 P c alg pc L dst fs p i) :
    step P H c = seenByProgram P (c.steps + 1)
      (exec alg pc L dst fs c.context c.agent (c.steps + 1) p H c.host (env P c fs) c.store i) := by
  obtain ⟨frames, context, agent, store, host, steps⟩ := c
  obtain ⟨hf, hp⟩ := h
  cases hf
  simp only [step, runLine, hp]
  rfl

theorem beq_false {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  rw [← Bool.not_eq_true, Nat.beq_eq]; exact h

theorem eq_of_beq {a b : Nat} (h : Nat.beq a b = true) : a = b := by
  rwa [Nat.beq_eq] at h

theorem ne_of_beq_false {a b : Nat} (h : Nat.beq a b = false) : a ≠ b := by
  rwa [← Bool.not_eq_true, Nat.beq_eq] at h

theorem before_eq {c : Config M H} {alg pc L dst fs} (h : c.frames = .alg alg pc L dst :: fs) :
    before alg pc L dst fs c.context c.agent (c.steps + 1) c.store c.host = c := by
  obtain ⟨frames, context, agent, store, host, steps⟩ := c
  cases h
  rfl

/-- Binding arguments reaches no limit. -/
theorem bindArgs_fail {lenient : Bool} : ∀ {ps : List ParamMode} {args : List (Value M)} {σ σ' : M.Store} {why : Fault},
    bindArgs lenient ps args σ = .fail why σ' → ∃ x, why = .stuck x := by
  have next : ∀ {v : Value M} {r : Res M (List (Value M))} {why : Fault} {σ' : M.Store}, prependTo v r = .fail why σ' → r = .fail why σ' :=
    fun {v r _ _} h => by cases r <;> cases h; rfl
  intro ps
  induction ps with
  | nil =>
    intro args σ σ' why h
    cases args with
    | nil => cases h
    | cons => cases lenient <;> cases h; exact ⟨_, rfl⟩
  | cons p ps ih =>
    intro args σ σ' why h
    cases p <;> cases args <;> cases lenient <;> first
      | exact ih (next h)
      | (cases h; exact ⟨_, rfl⟩)

/-- An instruction that reaches a limit has not changed the host's state. -/
theorem exec_limit_host {alg pc L dst} {fs : List (Frame M.toSorts)} {cx ag k p} {h : H.State} {E : Env M} {σ : M.Store} {i : Instr}
    {which : Name} {c₁ : Config M H} (hs : exec alg pc L dst fs cx ag k p H h E σ i = .stop (.limit which) c₁) : c₁.host = h := by
  have value : ∀ {fs' : List (Frame M.toSorts)} {d : Nat} {v σ}, returnValue d fs' cx ag h k v σ ≠ .stop (.limit which) c₁ := by
    intro fs' d v σ hr
    unfold returnValue at hr
    split at hr <;> cases hr
  have start : ∀ {q d} {s : H.State} {ps lenient args σ}, started alg pc L dst fs cx ag s k p q d (bindArgs lenient ps args σ) ≠
      .stop (.limit which) c₁ := by
    intro q d s ps lenient args σ hr
    unfold started at hr
    split at hr
    · cases hr
    · next hb => obtain ⟨x, rfl⟩ := bindArgs_fail hb; cases hr
  have ask : ∀ {P : Program} {q d} {s : H.State} {ps lenient args σ}, asked alg pc L dst fs cx ag s k p P q d (bindArgs lenient ps args σ) ≠
      .stop (.limit which) c₁ := by
    intro P q d s ps lenient args σ hr
    unfold asked at hr
    split at hr
    · split at hr <;> cases hr
    · next hb => obtain ⟨x, rfl⟩ := bindArgs_fail hb; cases hr
  cases i with
  | call d f args =>
    simp only [exec, callWith] at hs
    split at hs
    · split at hs
      · unfold refused at hs
        split at hs
        · cases hs
        · next why _ _ => cases why <;> cases hs; rfl
      · unfold enter at hs
        split at hs
        · split at hs
          · exact absurd hs ask
          · unfold answered at hs
            split at hs
            · cases hs
            · split at hs
              · exact absurd hs start
              · cases hs
              · cases hs
            · cases hs
            · cases hs; rfl
          · cases hs
        · next why _ => cases why <;> cases hs; rfl
    · next why _ _ => cases why <;> cases hs; rfl
  | _ =>
    simp only [exec, putIn, putInField, putInList, actOn, acted, returned, unwrapped, normalOnly, branchOn,
      nextOf, nextFound, firstFound, searched, assertThat, resumeWith, runContext, suspendWith] at hs
    repeat' (first | exact absurd hs value | (cases hs; done) | (cases hs; rfl) | split at hs)
    all_goals (next why _ _ => cases why <;> cases hs; rfl)

/-- The step relation gives what the step function gives. -/
theorem step_of_Step {c c' : Config M H} {x} (h : Step P H c x c') :
    (step P H c = .next c' ∧ x = none) ∨
      ∃ k y, step P H c = .needs c k ∧ x = some y ∧ k y = some c' := by
  cases h with
  | hostChoice i h hd ht hp ho hx =>
    have hs := step_of_runs1 (H := H) i
    simp only [exec, h, callWith, hd, ht, enter, env_prog, hp, ho, answered] at hs
    rw [before_eq i.frames] at hs
    exact .inr ⟨_, _, hs, rfl, by simp only [hx]; rfl⟩
  | setElem i h hw hn =>
    refine .inl ⟨?_, rfl⟩
    rw [step_of_runs1 i]
    simp only [exec, h, putInList, hw, hn]
    rfl
  | unwrap i h | mustBeNormal i h =>
    refine .inl ⟨?_, rfl⟩
    rw [step_of_runs1 i]
    simp only [exec, h]
    rfl
  | propagate i h ht hr =>
    refine .inl ⟨?_, rfl⟩
    rw [step_of_runs1 i]
    simp only [exec, h, unwrapped, beq_false ht, returnValue, hr]
    rfl
  | ret i h hr =>
    refine .inl ⟨?_, rfl⟩
    rw [step_of_runs1 i]
    simp only [exec, h, returned, returnValue, hr]
    rfl
  | act i h ha =>
    refine .inl ⟨?_, rfl⟩
    rw [step_of_runs1 i]
    simp only [exec, h, actOn, ha]
    rfl
  | call i h hd ht hp hb hk | known i h hd ht hp hb hk =>
    refine .inl ⟨?_, rfl⟩
    rw [step_of_runs1 i]
    simp only [exec, h, callWith, hd, ht, enter, env_prog, hp, hb, asked, hk]
    rfl
  | callTooMuch i h hd he =>
    refine .inl ⟨?_, rfl⟩
    rw [step_of_runs1 i]
    simp only [exec, h, callWith, hd, he]
    rfl
  | limit i h he hr =>
    refine .inl ⟨?_, rfl⟩
    rw [step_of_runs1 i, h]
    simp only [seenByProgram, he, returnValue, hr]
  | host i h hd ht hp ho =>
    refine .inl ⟨?_, rfl⟩
    rw [step_of_runs1 i]
    simp only [exec, h, callWith, hd, ht, enter, env_prog, hp, ho]
    rfl
  | hostCall i h hd ht hp ho ha hb =>
    refine .inl ⟨?_, rfl⟩
    rw [step_of_runs1 i]
    simp only [exec, h, callWith, hd, ht, enter, env_prog, hp, ho, answered, ha, hb]
    rfl
  | resume i h hs hv =>
    refine .inl ⟨?_, rfl⟩
    rw [step_of_runs1 i]
    simp only [exec, h, resumeWith, hs, hv]
    rfl
  | resumeStart i h hs =>
    refine .inl ⟨?_, rfl⟩
    rw [step_of_runs1 i]
    simp only [exec, h, resumeWith, hs]
    rfl
  | suspend i h hc hs hr =>
    refine .inl ⟨?_, rfl⟩
    rw [step_of_runs1 i]
    simp only [exec, h, suspendWith, hc, hs, Nat.beq_refl, returnValue, hr]
    rfl
  | jump i | loop i =>
    refine .inl ⟨?_, rfl⟩
    rw [step_of_runs1 i]
    rfl
  | eval i h | setFieldRecord i h | branchYes i h | branchNo i h | assert i h =>
    refine .inl ⟨?_, rfl⟩
    rw [step_of_runs1 i]
    simp only [exec, h]
    rfl
  | setFieldObject i h hs =>
    refine .inl ⟨?_, rfl⟩
    rw [step_of_runs1 i]
    simp only [exec, h, putInField, hs]
    rfl
  | nextElement i h | noElement i h =>
    refine .inl ⟨?_, rfl⟩
    rw [step_of_runs1 i]
    simp only [exec, nextOf, h]
    rfl
  | nextSuch i h | noneSuch i h | noneYet i h =>
    refine .inl ⟨?_, rfl⟩
    rw [step_of_runs1 i]
    simp only [exec, nextFound, h]
    rfl
  | first i h | notFirst i h =>
    refine .inl ⟨?_, rfl⟩
    rw [step_of_runs1 i]
    simp only [exec, firstFound, h]
    rfl
  | search i h hv =>
    refine .inl ⟨?_, rfl⟩
    rw [step_of_runs1 i]
    simp only [exec, searched, h, hv]
    rfl

section
variable {alg : AlgId} {pc : Nat} {L : Locals M} {dst : Nat} {fs : List (Frame M.toSorts)}
  {cx : List Ref} {ag : Ref} {h : H.State} {k : Nat}

/-- What `returnValue` gives when it gives a configuration. -/
theorem returnValue_next {v σ} {c' : Config M H} (hr : returnValue dst fs cx ag h k v σ = .next c') :
    ∃ fs', deliver fs dst v = some fs' ∧ c' = ⟨fs', cx, ag, σ, h, k⟩ := by
  unfold returnValue at hr
  split at hr
  · next fs' hd => cases hr; exact ⟨fs', hd, rfl⟩
  · cases hr

theorem returnValue_not_needs {v σ} {c' : Config M H} {f} :
    returnValue dst fs cx ag h k v σ ≠ .needs c' f := by
  unfold returnValue; split <;> simp

end

/-- What a step gives after a throw at a limit is what the instruction gives, or that throw. -/
theorem seenByProgram_next {k : Nat} {r : StepResult M H} {c' : Config M H} (h : seenByProgram P k r = .next c') :
    r = .next c' ∨ ∃ which c₁ e σ fs d fs', r = .stop (.limit which) c₁ ∧ limitError P which c₁ = some (e, σ, fs, d) ∧
      deliver fs d e = some fs' ∧ c' = ⟨fs', c₁.context, c₁.agent, σ, c₁.host, k⟩ := by
  unfold seenByProgram at h
  split at h
  · next which c₁ =>
    split at h
    · next he =>
      obtain ⟨fs', hr, rfl⟩ := returnValue_next h
      exact .inr ⟨_, _, _, _, _, _, fs', rfl, he, hr, rfl⟩
    · cases h
  · exact .inl h

theorem seenByProgram_needs {k : Nat} {r : StepResult M H} {c' : Config M H} {f} (h : seenByProgram P k r = .needs c' f) :
    r = .needs c' f := by
  unfold seenByProgram at h
  split at h
  · split at h
    · exact absurd h returnValue_not_needs
    · cases h
  · exact h

/-- When the step function gives a configuration, the step relation holds without a choice. -/
theorem Step_of_next {c c' : Config M H} (h : step P H c = .next c') : Step P H c none c' := by
  obtain ⟨frames, cx, ag, σ₀, hs, k⟩ := c
  unfold step at h
  split at h
  case h_2 => cases h
  next id pc L dst fs cx ag σ₀ hs k hc =>
  cases hc
  generalize hl : fetch P id pc = l at h
  cases l with
  | none => cases h
  | some l =>
  obtain ⟨p, i⟩ := l
  have r : Runs1 (H := H) P ⟨.alg id pc L dst :: fs, cx, ag, σ₀, hs, k⟩ id pc L dst fs p i := ⟨rfl, hl⟩
  simp only [runLine] at h
  rcases seenByProgram_next h with h | ⟨which, c₁, e, σ, fs₁, d, fs', hs', he, hr, rfl⟩
  case inr => exact .limit r hs' he hr
  cases i with
  | eval d e =>
    simp only [exec, putIn] at h
    split at h
    · next hv => cases h; exact .eval r hv
    · cases h
  | setField a f e =>
    simp only [exec, putInField] at h
    split at h
    · next hv => cases h; exact .setFieldRecord r hv
    · next hv =>
      split at h
      · next hs => cases h; exact .setFieldObject r hv hs
      · cases h
    · cases h
    · cases h
  | setElem l j e =>
    simp only [exec, putInList] at h
    split at h
    · next hv =>
      split at h
      · next hw =>
        split at h
        · next hn => cases h; exact .setElem r hv hw hn
        · cases h
      · cases h
    · cases h
    · cases h
  | act a args =>
    simp only [exec, actOn] at h
    split at h
    · next hv =>
      unfold acted at h
      split at h
      · next ha => cases h; exact .act r hv ha
      · cases h
    · cases h
  | call d f args =>
    simp only [exec, callWith] at h
    split at h
    case h_2 => cases h
    next vs σ hv =>
    split at h
    · next hd =>
      unfold refused at h
      split at h
      · next he => cases h; exact .callTooMuch r hv hd he
      · cases h
    · next hd =>
      unfold enter at h
      split at h
      case h_2 => cases h
      next t ht =>
      split at h
      · next q hp =>
        unfold asked at h
        split at h
        · next hb =>
          split at h
          · next hk => cases h; exact .call r hv hd ht hp hb hk
          · next hk => cases h; exact .known r hv hd ht hp hb hk
        · cases h
      · next hp =>
        unfold answered at h
        split at h
        · next ho => cases h; exact .host r hv hd ht hp ho
        · next ho =>
          split at h
          · next ha =>
            unfold started at h
            split at h
            · next hb => cases h; exact .hostCall r hv hd ht hp ho ha hb
            · cases h
          · cases h
          · cases h
        · cases h
        · cases h
      · cases h
  | ret e =>
    simp only [exec, returned] at h
    split at h
    · next hv =>
      obtain ⟨fs', hf', rfl⟩ := returnValue_next h
      exact .ret r hv hf'
    · cases h
  | returnIfAbrupt d e =>
    simp only [exec, unwrapped] at h
    split at h
    · next hv =>
      split at h
      · next ht =>
        obtain rfl := eq_of_beq ht
        cases h; exact .unwrap r hv
      · next ht =>
        obtain ⟨fs', hf', rfl⟩ := returnValue_next h
        exact .propagate r hv (ne_of_beq_false ht) hf'
    · cases h
    · cases h
  | mustBeNormal d e =>
    simp only [exec, normalOnly] at h
    split at h
    · next hv =>
      split at h
      · next ht =>
        obtain rfl := eq_of_beq ht
        cases h; exact .mustBeNormal r hv
      · cases h
      · cases h
    · cases h
    · cases h
  | jump skip =>
    simp only [exec] at h
    cases h; exact .jump r
  | loop back =>
    simp only [exec] at h
    cases h; exact .loop r
  | branch t skip =>
    simp only [exec, branchOn] at h
    split at h
    · next hv => cases h; exact .branchYes r hv
    · next hv => cases h; exact .branchNo r hv
    · cases h
  | next x l skip =>
    simp only [exec, nextOf] at h
    split at h
    · next hv => cases h; exact .nextElement r hv
    · next hv => cases h; exact .noElement r hv
    · cases h
  | nextSuch x l t skip =>
    simp only [exec, nextFound] at h
    split at h
    · next hs => cases h; exact .nextSuch r hs
    · next hs => cases h; exact .noneSuch r hs
    · next hs => cases h; exact .noneYet r hs
    · cases h
  | first x l xs t skip =>
    simp only [exec, firstFound] at h
    split at h
    · next hs => cases h; exact .first r hs
    · next hs => cases h; exact .notFirst r hs
    · cases h
  | search what d x xs t =>
    simp only [exec, searched] at h
    split at h
    · next hs =>
      split at h
      · next hv => cases h; exact .search r hs hv
      · cases h
    · cases h
  | assert t =>
    simp only [exec, assertThat] at h
    split at h
    · next hv => cases h; exact .assert r hv
    · cases h
    · cases h
  | resume d e₁ e₂ =>
    simp only [exec, resumeWith] at h
    split at h
    · next hv =>
      split at h
      · next hs =>
        unfold runContext at h
        split at h
        · next hd => cases h; exact .resume r hv hs hd
        · cases h
      · next hs => cases h; exact .resumeStart r hv hs
      · cases h
    · cases h
    · cases h
  | suspend d e₁ e₂ e₃ =>
    simp only [exec, suspendWith] at h
    split at h
    · next hv =>
      split at h
      · next ht hs =>
        split at h
        · next hc =>
          obtain rfl := eq_of_beq hc
          obtain ⟨fs', hf', rfl⟩ := returnValue_next h
          exact .suspend r hv ht hs hf'
        · cases h
      · cases h
    · cases h
    · cases h
  | unsupported what => cases h

/-- A step that asks for a choice gives back the configuration it was made from. When it does, the step
relation holds with each choice that is allowed. -/
theorem of_needs {c c₀ : Config M H} {f} (h : step P H c = .needs c₀ f) :
    c₀ = c ∧ ∀ x c', f x = some c' → Step P H c (some x) c' := by
  obtain ⟨frames, cx, ag, σ₀, hs, k⟩ := c
  unfold step at h
  split at h
  case h_2 => cases h
  next id pc L dst fs cx ag σ₀ hs k hc =>
  cases hc
  generalize hl : fetch P id pc = l at h
  cases l with
  | none => cases h
  | some l =>
  obtain ⟨p, i⟩ := l
  have r : Runs1 (H := H) P ⟨.alg id pc L dst :: fs, cx, ag, σ₀, hs, k⟩ id pc L dst fs p i := ⟨rfl, hl⟩
  simp only [runLine] at h
  have h := seenByProgram_needs h
  cases i with
  | call d g args =>
    simp only [exec, callWith] at h
    split at h
    case h_2 => cases h
    next vs σ hv =>
    split at h
    · unfold refused at h; split at h <;> cases h
    next hd =>
    unfold enter at h
    split at h
    case h_2 => cases h
    next t ht =>
    split at h
    · rcases asked_cases (H := H) id pc L dst fs cx ag hs (k + 1) p _ _ d (bindArgs _ _ t.args σ) with ⟨_, he⟩ | ⟨_, _, _, he⟩ <;> (rw [he] at h; cases h)
    · next hp =>
      unfold answered at h
      split at h
      · cases h
      · split at h
        · unfold started at h; split at h <;> cases h
        · cases h
        · cases h
      · next answer ho =>
        cases h
        refine ⟨rfl, fun x c' hx => ?_⟩
        simp only at hx
        split at hx
        · next v σ' s ha =>
          cases hx
          exact .hostChoice r hv hd ht hp ho ha
        · cases hx
      · cases h
    · cases h
  | _ =>
    exfalso
    simp only [exec, putIn, putInField, putInList, actOn, acted, returned, unwrapped, normalOnly, branchOn,
      nextOf, nextFound, firstFound, searched, assertThat, resumeWith, runContext, suspendWith] at h
    repeat' (first | (cases h; done) | exact returnValue_not_needs h | split at h)

/-- A step that asks for a choice gives back the configuration it was made from. -/
theorem needs_config {c c₀ : Config M H} {f} (h : step P H c = .needs c₀ f) : c₀ = c := (of_needs h).1

/-- When the step function asks for a choice, the step relation holds with each choice that is
allowed. -/
theorem Step_of_needs {c c₀ c' : Config M H} {f x} (h : step P H c = .needs c₀ f) (hx : f x = some c') :
    Step P H c (some x) c' := (of_needs h).2 x c' hx

/-- spec 011 FR6: the executable step function and the step relation proofs use are the same
transition. -/
theorem step_spec {c c' : Config M H} {x : Option H.Choice} :
    Step P H c x c' ↔ (step P H c = .next c' ∧ x = none) ∨
      ∃ k y, step P H c = .needs c k ∧ x = some y ∧ k y = some c' := by
  constructor
  · exact step_of_Step
  · rintro (⟨h, rfl⟩ | ⟨k, y, h, rfl, hy⟩)
    · exact Step_of_next h
    · exact Step_of_needs h hy

/-- spec 011 FR7: a step is determined by the configuration and the choice it takes. -/
theorem Step.deterministic {c c₁ c₂ : Config M H} {x} (h₁ : Step P H c x c₁) (h₂ : Step P H c x c₂) :
    c₁ = c₂ := by
  rcases step_spec.1 h₁ with ⟨s₁, rfl⟩ | ⟨k₁, y₁, s₁, rfl, e₁⟩ <;>
    rcases step_spec.1 h₂ with ⟨s₂, hx⟩ | ⟨k₂, y₂, s₂, hx, e₂⟩
  · rw [s₁] at s₂; cases s₂; rfl
  · cases hx
  · cases hx
  · rw [s₁] at s₂; cases s₂; cases hx; rw [e₁] at e₂; cases e₂; rfl

end Ecma.Machine
