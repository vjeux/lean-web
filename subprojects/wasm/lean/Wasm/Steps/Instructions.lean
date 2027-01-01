import Wasm.Steps.Follows

/-!
# One instruction

What the machine does with an instruction that it has taken from the code, beside what the rules for it say (spec 016 FR16).
-/

namespace Wasm.Machine

open Steps

variable {H : Host} {P : Choices}

/-- An instruction that no value, no branch, no return, no trap, no exception and no block is: its rules are about it and the values in front of it, and nothing else can happen where it stands. -/
def Plain (i : Instr) : Prop := Solid i ∧ (∀ x, i ≠ .RETHROW x) ∧ ∀ b m, i ≠ Around.wrap b m

theorem Plain.quiet {i : Instr} (p : Plain i) {us : List Val} {is : List Instr} : Quiet (valueCode us ++ i :: is) := quiet_at p.1.none_ p.2.1 p.2.2

theorem Plain.no_trap {i : Instr} (p : Plain i) : i ≠ .TRAP := by rintro rfl; exact p.1
theorem Plain.no_throw {i : Instr} (p : Plain i) : ¬(i = .THROW_REF ∨ ∃ k, i = .DELEGATING k) := by rintro (rfl | ⟨k, rfl⟩) <;> exact p.1

/-- The machine's configuration before it takes the instruction `i` from the code. -/
def Config.taking (c : Config) (i : Instr) : Wasm.Config := c.at_ (valueCode c.frame.vals.reverse ++ i :: c.frame.code)

/-- The state that the rules for an instruction see. -/
def Config.state (c : Config) : State := ⟨c.store.spec, c.frame.spec⟩

/-- The steps where a plain instruction stands. -/
theorem plain_step {z z' : State} {us : List Val} {i : Instr} {is out : List Instr} (p : Plain i) :
    Spec.Step H P ⟨z, valueCode us ++ i :: is⟩ ⟨z', out⟩ ↔ ∃ ws vs o, us = ws ++ vs ∧ Redex H P z vs i z' o ∧ out = valueCode ws ++ (o ++ is) := by
  rw [step_at p.1.none_]
  constructor
  · intro h
    cases h with
    | rule e r => exact ⟨_, _, _, e, r, rfl⟩
    | trap e => exact (p.no_trap e).elim
    | exception e => exact (p.no_throw e).elim
  · rintro ⟨ws, vs, o, e, r, rfl⟩
    exact .rule e r

/-- Where the rules leave the values `ws` on the stack, go to the state `z'` and give `o`, the machine goes to this configuration. -/
structure After (c : Config) (ws : List Val) (z' : State) (o : List Instr) (c' : Config) : Prop where
  state : c'.state = z'
  vals : ∃ rs is, o = valueCode rs ++ is ∧ c'.frame.vals = rs.reverse ++ ws ∧ c'.frame.code = is ++ c.frame.code
  arity : c'.frame.arity = c.frame.arity
  blocks : c'.frame.blocks = c.frame.blocks
  callers : c'.callers = c.callers

theorem After.spec {c c' : Config} {ws : List Val} {z' : State} {o : List Instr} (h : After c ws z' o c') :
    c'.spec = inCallers z'.store c.frame.arity z'.frame c.callers (inBlocks c.frame.blocks (valueCode ws.reverse ++ (o ++ c.frame.code))) := by
  obtain ⟨rfl, ⟨rs, is, rfl, e, code⟩, arity, blocks, callers⟩ := h
  simp [Config.spec, Config.at_, Config.state, Frame.here, e, code, arity, blocks, callers]

/-- What the machine answers, beside what a rule gives. -/
def Gives (c : Config) (ws : List Val) (z' : State) (o : List Instr) : Next → Prop
  | .step c' => After c ws z' o c'
  | .ask cs => ∃ c', cs.Has c' ∧ After c ws z' o c'
  | .done s (.trap _) => s = c.store ∧ z' = c.state ∧ o = [.TRAP]
  | _ => False

/-- The machine answers for an instruction what its rules say: each rule that applies gives the answer, and where there is an answer, a rule applies. The values that the rules take are on the stack, the last one on top. -/
structure Right (H : Host) (P : Choices) (c : Config) (i : Instr) (answer : Option Next) : Prop where
  sound : ∀ ws vs z' o, c.frame.vals = vs.reverse ++ ws → Redex H P c.state vs i z' o → ∃ n, answer = some n ∧ Gives c ws z' o n
  some_ : ∀ n, answer = some n → (∀ cs, n ≠ .ask cs) → ∃ ws vs z' o, c.frame.vals = vs.reverse ++ ws ∧ Redex H P c.state vs i z' o
  each : ∀ cs, answer = some (.ask cs) → ∀ c', cs.Has c' → ∃ ws vs z' o, c.frame.vals = vs.reverse ++ ws ∧ Redex H P c.state vs i z' o ∧ After c ws z' o c'

/-- The steps of a configuration where a plain instruction comes next. -/
theorem taking_step {c : Config} {i : Instr} (p : Plain i) (some_ : ∃ ws vs z' o, c.frame.vals = vs.reverse ++ ws ∧ Redex H P c.state vs i z' o) (D : Wasm.Config) :
    Spec.Step H P (c.taking i) D ↔ ∃ ws vs z' o, c.frame.vals = vs.reverse ++ ws ∧ Redex H P c.state vs i z' o ∧
      D = inCallers z'.store c.frame.arity z'.frame c.callers (inBlocks c.frame.blocks (valueCode ws.reverse ++ (o ++ c.frame.code))) := by
  have turn {ws vs : List Val} (e : c.frame.vals = vs.reverse ++ ws) : c.frame.vals.reverse = ws.reverse ++ vs := by rw [e]; simp
  have moves : Moves H P ⟨c.state, valueCode c.frame.vals.reverse ++ i :: c.frame.code⟩ := by
    obtain ⟨ws, vs, z', o, e, r⟩ := some_
    exact ⟨p.quiet, _, (plain_step p).mpr ⟨_, vs, o, turn e, r, rfl⟩⟩
  refine (moves_at c moves D).trans ⟨?_, ?_⟩
  · rintro ⟨s', f', l', s, rfl⟩
    obtain ⟨ws, vs, o, e, r, rfl⟩ := (plain_step p).mp s
    refine ⟨ws.reverse, vs, ⟨s', f'⟩, o, ?_, r, by simp⟩
    rw [← List.reverse_reverse c.frame.vals, e]; simp
  · rintro ⟨ws, vs, ⟨s', f'⟩, o, e, r, rfl⟩
    exact ⟨s', f', _, (plain_step p).mpr ⟨_, vs, o, turn e, r, rfl⟩, rfl⟩

theorem no_rule_stays {c : Config} {i : Instr} (p : Plain i) (no : ∀ ws vs z' o, c.frame.vals = vs.reverse ++ ws → ¬ Redex H P c.state vs i z' o) : Stuck H P (c.taking i) := by
  refine (stays_solid p.1 ?_ p.quiet).at_ c
  rintro ⟨z', out⟩ s
  obtain ⟨ws, vs, o, e, r, -⟩ := (plain_step p).mp s
  exact no ws.reverse vs z' o (by rw [← List.reverse_reverse c.frame.vals, e]; simp) r

/-- Nothing goes on where a run has come to its end. -/
theorem result_halts {C : Wasm.Config} (h : IsResult C.instrs) : ∀ D, ¬ Spec.Step H P C D := by
  obtain ⟨z, l⟩ := C
  rcases h with ⟨vs, rfl⟩ | rfl | ⟨a, rfl⟩
  · exact halts_values vs z
  · exact halts_trap z
  · exact halts_throw (.inl rfl) z

/-- **What the machine answers is what the relation does**, where it is right about the rules. -/
theorem Right.does {c : Config} {i : Instr} {answer : Option Next} (p : Plain i) (h : Right H P c i answer) : Does H P (c.taking i) answer := by
  cases answer with
  | none => exact ⟨_, .here, no_rule_stays p fun ws vs z' o e r => by obtain ⟨n, e, _⟩ := h.sound ws vs z' o e r; cases e⟩
  | some n =>
    cases n with
    | ask cs =>
      refine ⟨fun D => ?_, fun result => ?_⟩
      rotate_left
      · by_cases some_ : ∃ ws vs z' o, c.frame.vals = vs.reverse ++ ws ∧ Redex H P c.state vs i z' o
        · obtain ⟨ws, vs, z', o, e, r⟩ := some_
          exact result_halts result _ ((taking_step p ⟨ws, vs, z', o, e, r⟩ _).mpr ⟨ws, vs, z', o, e, r, rfl⟩)
        · exact (no_rule_stays p fun ws vs z' o e r => some_ ⟨ws, vs, z', o, e, r⟩).2 result
      by_cases some_ : ∃ ws vs z' o, c.frame.vals = vs.reverse ++ ws ∧ Redex H P c.state vs i z' o
      · rw [taking_step p some_]
        constructor
        · rintro ⟨ws, vs, z', o, e, r, rfl⟩
          obtain ⟨n, e', same⟩ := h.sound ws vs z' o e r
          cases e'
          obtain ⟨c', has, same⟩ := same
          exact ⟨c', has, same.spec.symm⟩
        · rintro ⟨c', has, rfl⟩
          obtain ⟨ws, vs, z', o, e, r, same⟩ := h.each cs rfl c' has
          exact ⟨ws, vs, z', o, e, r, same.spec⟩
      · constructor
        · intro s
          exact ((no_rule_stays p fun ws vs z' o e r => some_ ⟨ws, vs, z', o, e, r⟩).1 D s).elim
        · rintro ⟨c', has, -⟩
          obtain ⟨ws, vs, z', o, e, r, _⟩ := h.each cs rfl c' has
          exact (some_ ⟨ws, vs, z', o, e, r⟩).elim
    | step c' =>
      have some_ := h.some_ _ rfl (by simp)
      have next : ∃ D, Spec.Step H P (c.taking i) D := by obtain ⟨ws, vs, z', o, e, r⟩ := some_; exact ⟨_, (taking_step p ⟨ws, vs, z', o, e, r⟩ _).mpr ⟨ws, vs, z', o, e, r, rfl⟩⟩
      refine ⟨next, fun D s => ?_⟩
      obtain ⟨ws, vs, z', o, e, r, rfl⟩ := (taking_step p some_ _).mp s
      obtain ⟨n, e', same⟩ := h.sound ws vs z' o e r
      cases e'
      rw [← same.spec]; exact .here
    | done s out =>
      have some_ := h.some_ _ rfl (by simp)
      cases out with
      | trap why =>
        obtain ⟨f, g⟩ := config_traps (H := H) (P := P) c
        have is_c : s = c.store := by
          obtain ⟨ws, vs, z', o, e, r⟩ := some_
          obtain ⟨n, e', same⟩ := h.sound ws vs z' o e r
          cases e'; exact same.1
        have next : ∃ D, Spec.Step H P (c.taking i) D := by obtain ⟨ws, vs, z', o, e, r⟩ := some_; exact ⟨_, (taking_step p ⟨ws, vs, z', o, e, r⟩ _).mpr ⟨ws, vs, z', o, e, r, rfl⟩⟩
        refine ⟨f, .on next fun D s' => ?_⟩
        obtain ⟨ws, vs, z', o, e, r, rfl⟩ := (taking_step p some_ _).mp s'
        obtain ⟨n, e', same⟩ := h.sound ws vs z' o e r
        cases e'
        obtain ⟨-, rfl, rfl⟩ := same
        rw [is_c]
        exact (Goes.trans (goes_inCallers (goes_inBlocks (leaves_rest (.inl rfl) _ _))) g).must
      | _ => obtain ⟨ws, vs, z', o, e, r⟩ := some_; obtain ⟨n, e', same⟩ := h.sound ws vs z' o e r; cases e'; exact same.elim
    | _ => obtain ⟨ws, vs, z', o, e, r⟩ := h.some_ _ rfl (by simp); obtain ⟨n, e', same⟩ := h.sound ws vs z' o e r; cases e'; exact same.elim

end Wasm.Machine
