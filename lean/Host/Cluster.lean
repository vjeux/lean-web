import Host.Machine

/-!
# Several agents

An agent cluster (§9.7). Each agent has its own activations, execution context stack and Agent Record; the store, the host's
state and the count of steps belong to the cluster. One step of a cluster is one step of the machine, of the agent that an
`interleave` choice names (spec 013 FR6, spec 014 FR3), so what is proved about `Machine.step` holds for every agent.

An agent that has to wait, for another agent or for a time, is one whose operation asks for a choice and allows none yet.
-/

namespace Host

open Ecma Ecma.Machine

variable {M : Model} {H : HostOps M}

/-- What belongs to one agent (§9.6). -/
structure Agent (M : Model) where
  /-- The activations of algorithms, the innermost first. An agent that has none is over. -/
  frames : List (Frame M.toSorts)
  /-- The execution context stack. -/
  context : List Ref
  /-- The Agent Record. -/
  record : Ref

/-- What a host with several agents tells about them. -/
structure Agents (H : HostOps M) where
  /-- The agent that an `interleave` choice names; `none` for any other choice. -/
  named? : H.Choice → Option Nat
  /-- The number of the agent that the state is ready for. A run starts with the agent 0. -/
  running : H.State → Nat
  /-- The state, made ready for steps of the agent `k`. -/
  enter : (k : Nat) → H.State → H.State
  /-- The agents that the host has started, in the order of their numbers from 1 on: the algorithm that each one runs, and
  its arguments. -/
  started : H.State → List (AlgId × List (Value M))
  running_enter : ∀ k s, running (enter k s) = k
  enter_running : ∀ s, enter (running s) s = s
  /-- No operation changes which agent runs. -/
  running_op : ∀ {alg args step σ s s'}, Leads s' (H.op alg args step σ s) → running s' = running s

/-- An agent cluster. -/
structure Cluster (H : HostOps M) where
  /-- The agents, by their numbers. -/
  agents : List (Agent M)
  store : M.Store
  host : H.State
  /-- How many steps all of them have taken together. -/
  steps : Nat

namespace Cluster

/-- A configuration of the machine is a cluster of one agent. -/
def ofConfig (c : Config M H) : Cluster H := ⟨[⟨c.frames, c.context, c.agent⟩], c.store, c.host, c.steps⟩

/-- The cluster after a step of the agent `k`, which was one of `agents`, led to `c`. -/
def put (agents : List (Agent M)) (k : Nat) (c : Config M H) : Cluster H :=
  ⟨agents.set k ⟨c.frames, c.context, c.agent⟩, c.store, c.host, c.steps⟩

/-- What a step of a cluster gives. -/
inductive Outcome (H : HostOps M) where
  /-- The cluster goes on. -/
  | next (C : Cluster H)
  /-- How it goes on depends on another choice; `none` where that is not allowed. -/
  | needs (f : H.Choice → Option (Cluster H))
  /-- The main algorithm of the first agent returned `v`, which ends the run. -/
  | done (v : Value M) (C : Cluster H)
  /-- The run cannot go on. -/
  | stop (why : Stop) (C : Cluster H)

/-- What a step of the agent `k` gives. When an agent other than the first one is over, the others go on. -/
def outcome (agents : List (Agent M)) (k : Nat) : StepResult M H → Outcome H
  | .next c => .next (put agents k c)
  | .needs _ f => .needs fun x => (f x).map (put agents k)
  | .done v c => match k with
    | 0 => .done v (put agents k c)
    | _ + 1 => .next (put agents k c)
  | .stop why c => .stop why (put agents k c)

/-- Whether the agent `k` may take the next step. An event of shared memory is one thing for the other agents (§29.1), but it
can take several steps of the machine, from a read to the write that depends on it. So an agent that has begun with one
finishes it before another agent goes on. -/
def mayStep (A : Agents H) (C : Cluster H) (k : Nat) : Bool :=
  match Nat.beq k (A.running C.host), nth? C.agents (A.running C.host) with
  | false, some a => match M.field C.store a.record n%"IsInEvent" with
    | .bool true => false
    | _ => true
  | _, _ => true

/-- The configuration of the machine that the agent `k` takes its next step from; `none` when there is no such agent, or it is
over, or another one has to go on first. -/
def config (A : Agents H) (C : Cluster H) (k : Nat) : Option (Config M H) :=
  match mayStep A C k, nth? C.agents k with
  | true, some ⟨f :: fs, cx, ag⟩ => some ⟨f :: fs, cx, ag, C.store, A.enter k C.host, C.steps⟩
  | _, _ => none

/-- The first step of the next agent that the host has started: the cluster gets it, with an Agent Record of its own. Its
signifier is its number, and it takes part in the candidate execution of the first agent (§9.7). -/
def begin (P : Program) (A : Agents H) (C : Cluster H) (k : Nat) : Option (Outcome H) :=
  match mayStep A C k && Nat.beq k C.agents.length, k with
  | true, i + 1 => match nth? (A.started C.host) i with
    | some (alg, args) => match createAgent P M k ((nth? C.agents 0).map (·.record)) C.store with
      | (record, σ) => match activate P alg args σ with
        | .ok (frame, σ) => some (.next ⟨C.agents ++ [⟨[frame], [], record⟩], σ, C.host, C.steps + 1⟩)
        | .error why => some (.stop why C)
    | none => none
  | _, _ => none

/-- One step of a cluster, by the agent `k`; `none` when that is not allowed. -/
def step (P : Program) (A : Agents H) (C : Cluster H) (k : Nat) : Option (Outcome H) :=
  match config A C k with
  | some c => some (outcome C.agents k (Machine.step P H c))
  | none => begin P A C k

/-- One step from `C` to `C'`: the agent `k` takes it, with the choice `x` if its operation asks for one. -/
inductive Step (P : Program) (A : Agents H) : Cluster H → (k : Nat) → Option H.Choice → Cluster H → Prop where
  | next {C k C'} (h : step P A C k = some (.next C')) : Step P A C k none C'
  | choice {C k f x C'} (h : step P A C k = some (.needs f)) (hx : f x = some C') : Step P A C k (some x) C'

/-- `C'` comes after `C` with the choices `cs`: for every step the one that names its agent, and after it the one that its
operation asks for, if it does. -/
inductive Reaches (P : Program) (A : Agents H) : Cluster H → List H.Choice → Cluster H → Prop where
  | refl {C} : Reaches P A C [] C
  | step {C C' C'' k i x cs} (hi : A.named? i = some k) (h : Step P A C k x C') (hr : Reaches P A C' cs C'') :
      Reaches P A C (i :: (x.toList ++ cs)) C''

/-- spec 021 FR26: a run that has come to a state goes on as one that begins with it: what is chosen on the way there and what is chosen from there on, one behind the other, lead to the same. So a state can be kept, and several
runs can go on from it. -/
theorem Reaches.trans {P : Program} {A : Agents H} {C C' C'' : Cluster H} {cs cs' : List H.Choice} (h : Reaches P A C cs C') (h' : Reaches P A C' cs' C'') : Reaches P A C (cs ++ cs') C'' := by
  induction h with
  | refl => exact h'
  | step hi hs _ ih => simpa only [List.cons_append, List.append_assoc] using Reaches.step hi hs (ih h')

/-! ## Runs -/

/-- What a run of a cluster gives, with the choices it did not take. -/
inductive RunResult (H : HostOps M) where
  /-- The main algorithm of the first agent returned `v`. -/
  | done (v : Value M) (C : Cluster H) (rest : List H.Choice)
  /-- The run cannot go on. -/
  | stop (why : Stop) (C : Cluster H) (rest : List H.Choice)
  /-- The next step needs a choice, and there is none left. -/
  | needsChoice (C : Cluster H)
  /-- The budget ran out (spec 011 FR5). -/
  | outOfSteps (C : Cluster H) (rest : List H.Choice)

/-- Run at most `budget` steps from `C`, with choices from `cs`. -/
def run (budget : Nat) (P : Program) (A : Agents H) (C : Cluster H) (cs : List H.Choice) : RunResult H :=
  match budget with
  | 0 => .outOfSteps C cs
  | n + 1 => match cs with
    | [] => .needsChoice C
    | i :: cs => match A.named? i with
      | none => .stop .invalidChoice C cs
      | some k => match step P A C k with
        | none => .stop .invalidChoice C cs
        | some (.next C') => run n P A C' cs
        | some (.needs f) => match cs with
          | [] => .needsChoice C
          | x :: cs => match f x with
            | some C' => run n P A C' cs
            | none => .stop .invalidChoice C cs
        | some (.done v C') => .done v C' cs
        | some (.stop why C') => .stop why C' cs

/-- What `Reaches` says about the relation, `run` computes: with enough steps, a run goes through `C'`, and then goes on with
the choices that are left. -/
theorem run_of_reaches {P : Program} {A : Agents H} {C C' : Cluster H} {cs : List H.Choice} (h : Reaches P A C cs C') :
    ∃ n, ∀ m rest, run (n + m) P A C (cs ++ rest) = run m P A C' rest := by
  induction h with
  | refl => exact ⟨0, fun m rest => by simp⟩
  | step hi h _ ih =>
    obtain ⟨n, ih⟩ := ih
    refine ⟨n + 1, fun m rest => ?_⟩
    rw [show n + 1 + m = (n + m) + 1 by omega]
    cases h with
    | next h => simp only [Option.toList, List.nil_append, List.cons_append, run, hi, h, ih]
    | choice h hx => simp only [Option.toList, List.cons_append, List.nil_append, run, hi, h, hx, ih]

/-! ## Turns

The runner lets an agent take many steps before another one goes on. What the agent does in such a turn is a run in which
every step was chosen (spec 002 FR3). -/

/-- One step of the machine that goes on. -/
theorem step_of_config {P : Program} {A : Agents H} {C : Cluster H} {k : Nat} {c c' : Config M H} {x : Option H.Choice}
    (hc : config A C k = some c) (h : Machine.Step P H c x c') : Step P A C k x (put C.agents k c') := by
  rcases step_spec.1 h with ⟨hs, rfl⟩ | ⟨f, y, hs, rfl, hy⟩
  · exact .next (by simp only [step, hc, hs, outcome])
  · exact .choice (f := fun x => (f x).map (put C.agents k)) (by simp only [step, hc, hs, outcome])
      (by simp only [hy]; rfl)

theorem frames_of_step {P : Program} {c c' : Config M H} {x : Option H.Choice} (h : Machine.Step P H c x c') :
    ∃ f fs, c.frames = f :: fs := by
  cases hf : c.frames with
  | cons f fs => exact ⟨f, fs, rfl⟩
  | nil =>
    obtain ⟨_, cx, ag, σ, s, n⟩ := c
    cases hf
    rcases step_spec.1 h with ⟨h, _⟩ | ⟨_, _, h, _⟩ <;> cases h

theorem running_step {P : Program} (A : Agents H) {c c' : Config M H} {x : Option H.Choice} (h : Machine.Step P H c x c') :
    A.running c'.host = A.running c.host := by
  rcases host_only_through_op h with h | ⟨alg, args, σ, h⟩
  · rw [h]
  · exact A.running_op h

theorem nth?_set {α : Type} {l : List α} {i : Nat} {a b : α} (h : nth? l i = some a) : nth? (l.set i b) i = some b := by
  rw [nth?_eq] at h ⊢
  have hi : i < l.length := by
    rcases Nat.lt_or_ge i l.length with hi | hi
    · exact hi
    · rw [List.getElem?_eq_none hi] at h; cases h
  simp [hi]

theorem config_spec {A : Agents H} {C : Cluster H} {k : Nat} {c : Config M H} (h : config A C k = some c) :
    A.running c.host = k ∧ nth? C.agents k = some ⟨c.frames, c.context, c.agent⟩ := by
  unfold config at h
  split at h
  · next hk => cases h; exact ⟨A.running_enter _ _, hk⟩
  · cases h

/-- An agent that has taken a step can take the next one from where it is. -/
theorem config_put {A : Agents H} {agents : List (Agent M)} {k : Nat} {a : Agent M} {c : Config M H} {f fs}
    (ha : nth? agents k = some a) (hr : A.running c.host = k) (hf : c.frames = f :: fs) :
    config A (put agents k c) k = some c := by
  obtain ⟨frames, cx, ag, σ, s, n⟩ := c
  subst hf
  simp only at hr
  subst hr
  have hm : mayStep A (put agents (A.running s) ⟨f :: fs, cx, ag, σ, s, n⟩) (A.running s) = true := by
    simp [mayStep, put]
  unfold config
  rw [hm]
  simp only [put, nth?_set ha, A.enter_running]

theorem put_put (agents : List (Agent M)) (k : Nat) (c c' : Config M H) :
    put (put agents k c).agents k c' = put agents k c' := by
  simp [put]

/-- `cs` are the choices that operations asked for, and `ds` has one that is an `I` in front of every step as well. -/
inductive Woven {Ch : Type} (I : Ch → Prop) : (cs ds : List Ch) → Prop where
  | nil : Woven I [] []
  | step {i} {x : Option Ch} {cs ds} (hi : I i) (h : Woven I cs ds) : Woven I (x.toList ++ cs) (i :: (x.toList ++ ds))

/-- spec 013 FR6: the steps that an agent takes in a row on the machine are steps of the cluster, and each was chosen. -/
theorem turn_reaches {P : Program} {A : Agents H} {i : H.Choice} {k : Nat} (hi : A.named? i = some k) {c c₁ c' : Config M H}
    {x : Option H.Choice} {cs : List H.Choice} (h : Machine.Step P H c x c₁) (hr : Machine.Reaches P H c₁ cs c')
    {C : Cluster H} (hc : config A C k = some c) :
    ∃ ds, Woven (A.named? · = some k) (x.toList ++ cs) ds ∧ Reaches P A C ds (put C.agents k c') := by
  induction hr generalizing C c x with
  | refl => exact ⟨_, .step hi .nil, .step hi (step_of_config hc h) .refl⟩
  | step h' _ ih =>
    obtain ⟨hk, ha⟩ := config_spec hc
    obtain ⟨f, fs, hf⟩ := frames_of_step h'
    obtain ⟨ds, hw, hd⟩ := ih h' (config_put ha ((running_step A h).trans hk) hf)
    rw [put_put] at hd
    exact ⟨_, .step hi hw, .step hi (step_of_config hc h) hd⟩

theorem config_ofConfig {A : Agents H} {c c' : Config M H} (h0 : A.running c.host = 0) {k : Nat}
    (h : config A (ofConfig c) k = some c') : k = 0 ∧ c' = c := by
  obtain ⟨frames, cx, ag, σ, s, n⟩ := c
  unfold config at h
  split at h
  · next hk =>
    cases h
    cases k with
    | zero =>
      simp only [ofConfig, nth?, Option.some.injEq, Agent.mk.injEq] at hk
      obtain ⟨rfl, rfl, rfl⟩ := hk
      have := A.enter_running s
      rw [show A.running s = 0 from h0] at this
      exact ⟨rfl, by simp only [ofConfig, this]⟩
    | succ k => cases hk
  · cases h

/-- A step of a cluster of one agent, whose host starts no other, is a step of the machine. -/
theorem step_ofConfig {P : Program} {A : Agents H} (hs : ∀ s, A.started s = []) {c : Config M H}
    (h0 : A.running c.host = 0) {k : Nat} {x : Option H.Choice} {C' : Cluster H} (h : Step P A (ofConfig c) k x C') :
    k = 0 ∧ ∃ c', C' = ofConfig c' ∧ Machine.Step P H c x c' := by
  have of_step : ∀ {o}, step P A (ofConfig c) k = some o → k = 0 ∧ o = outcome (ofConfig c).agents 0 (Machine.step P H c) := by
    intro o h
    unfold step at h
    split at h
    · next hc =>
      obtain ⟨rfl, rfl⟩ := config_ofConfig h0 hc
      cases h; exact ⟨rfl, rfl⟩
    · unfold begin at h
      split at h
      · next hk => rw [hs] at h; simp [nth?] at h
      · cases h
  cases h with
  | next h =>
    obtain ⟨rfl, ho⟩ := of_step h
    refine ⟨rfl, ?_⟩
    cases hm : Machine.step P H c with
    | next c' => rw [hm] at ho; cases ho; exact ⟨c', rfl, Step_of_next hm⟩
    | _ => rw [hm] at ho; cases ho
  | choice h hx =>
    obtain ⟨rfl, ho⟩ := of_step h
    refine ⟨rfl, ?_⟩
    cases hm : Machine.step P H c with
    | needs c₀ f =>
      rw [hm] at ho; cases ho
      obtain ⟨c', hf, rfl⟩ := Option.map_eq_some_iff.mp hx
      exact ⟨c', rfl, Step_of_needs hm hf⟩
    | _ => rw [hm] at ho; cases ho

/-- spec 013 FR6: a cluster whose host starts no agent runs as the machine does: it has the same runs, with the choice of the only agent in
front of every step. -/
theorem one_agent {P : Program} {A : Agents H} (hs : ∀ s, A.started s = []) {c : Config M H} (h0 : A.running c.host = 0)
    {ds : List H.Choice} {C' : Cluster H} (h : Reaches P A (ofConfig c) ds C') :
    ∃ c' cs, C' = ofConfig c' ∧ Machine.Reaches P H c cs c' ∧ Woven (A.named? · = some 0) cs ds := by
  generalize hC : ofConfig c = C at h
  induction h generalizing c with
  | refl => subst hC; exact ⟨c, [], rfl, .refl, .nil⟩
  | step hi h _ ih =>
    subst hC
    obtain ⟨rfl, c₁, rfl, hm⟩ := step_ofConfig hs h0 h
    obtain ⟨c', cs, hc, hr, hw⟩ := ih ((running_step A hm).trans h0) rfl
    exact ⟨c', _, hc, .step hm hr, .step hi hw⟩

/-! ## What holds of the host -/

/-- What every operation of the host keeps, and every change of the agent that runs, every step of a cluster keeps. -/
theorem Step.host_induction {P : Program} {A : Agents H} {motive : H.State → H.State → Prop} (refl : ∀ s, motive s s)
    (trans : ∀ {s₁ s₂ s₃}, motive s₁ s₂ → motive s₂ s₃ → motive s₁ s₃) (enter : ∀ k s, motive s (A.enter k s))
    (op : ∀ alg args step σ s s', Leads s' (H.op alg args step σ s) → motive s s')
    {C C' : Cluster H} {k : Nat} {x : Option H.Choice} (h : Step P A C k x C') : motive C.host C'.host := by
  have of_machine : ∀ {c c' : Config M H} {x}, config A C k = some c → Machine.Step P H c x c' → motive C.host c'.host := by
    intro c c' x hc h
    refine trans ?_ (Machine.Step.host_induction refl op h)
    unfold config at hc
    split at hc
    · cases hc; exact enter _ _
    · cases hc
  cases h with
  | next h =>
    unfold step at h
    split at h
    · next c hc =>
      cases hm : Machine.step P H c with
      | next c' => rw [hm] at h; cases h; exact of_machine hc (Step_of_next hm)
      | needs c' f => rw [hm] at h; cases h
      | stop why c' => rw [hm] at h; cases h
      | done v c' =>
        rw [hm] at h
        cases k with
        | zero => cases h
        | succ k =>
          cases h
          have := done_host hm
          simp only [put]
          rw [this]
          unfold config at hc
          split at hc
          · cases hc; exact enter _ _
          · cases hc
    · unfold begin at h
      repeat' split at h
      all_goals cases h
      exact refl _
  | choice h hx =>
    unfold step at h
    split at h
    · next c hc =>
      cases hm : Machine.step P H c with
      | needs c' f =>
        rw [hm] at h; cases h
        obtain ⟨c', hf, rfl⟩ := Option.map_eq_some_iff.mp hx
        exact of_machine hc (Step_of_needs hm hf)
      | next c' => rw [hm] at h; cases h
      | stop why c' => rw [hm] at h; cases h
      | done v c' => rw [hm] at h; cases k <;> cases h
    · unfold begin at h
      repeat' split at h
      all_goals cases h

end Cluster
end Host
