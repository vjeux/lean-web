import Wasm.Steps.Instructions

/-!
# The small instructions

(spec 016 FR16)
-/

namespace Wasm.Machine

open Steps

variable {H : Host} {P : Profile} {c : Config} {ws vs : List Val} {z' : State} {o : List Instr}

/-- With other values on the stack. -/
theorem same_put {vals rs : List Val} (h : o = valueCode rs) (e : vals = rs.reverse ++ ws) : After c ws c.state o (c.put vals) := ⟨rfl, ⟨rs, [], by rw [h, List.append_nil], e, rfl⟩, rfl, rfl, rfl⟩

/-- With other values on the stack, and with instructions in front of the others. -/
theorem same_go {vals rs : List Val} {is : List Instr} (h : o = valueCode rs ++ is) (e : vals = rs.reverse ++ ws) : After c ws c.state o (c.go vals is) := ⟨rfl, ⟨rs, is, h, e, rfl⟩, rfl, rfl, rfl⟩

/-- A step of the machine that puts values on the stack, for the only thing that the rules give. -/
theorem right_one {i : Instr} {answer : Option Next} {ws vs rs : List Val} {vals : List Val} (e : c.frame.vals = vs.reverse ++ ws) (r : Redex H P.choices c.state vs i c.state (valueCode rs))
    (only : ∀ ws' vs' z' o, c.frame.vals = vs'.reverse ++ ws' → Redex H P.choices c.state vs' i z' o → ws' = ws ∧ z' = c.state ∧ o = valueCode rs) (a : answer = some (.step (c.put vals))) (f : vals = rs.reverse ++ ws) :
    Right H P.choices c i answer := by
  subst a
  refine ⟨fun ws' vs' z' o e' r' => ?_, fun _ _ _ => ⟨ws, vs, _, _, e, r⟩, fun cs h => by cases h⟩
  obtain ⟨rfl, rfl, rfl⟩ := only _ _ _ _ e' r'
  exact ⟨_, rfl, same_put rfl f⟩

/-- No rule for what is on the stack, and no answer. -/
theorem right_none {i : Instr} (no : ∀ ws vs z' o, c.frame.vals = vs.reverse ++ ws → ¬ Redex H P.choices c.state vs i z' o) : Right H P.choices c i none :=
  ⟨fun ws vs z' o e r => (no ws vs z' o e r).elim, fun n e => (by cases e), fun cs e => (by cases e)⟩

/-- A trap, and nothing else. -/
theorem right_trap {i : Instr} {answer : Option Next} {why : Trap} {ws vs : List Val} (e : c.frame.vals = vs.reverse ++ ws) (r : Redex H P.choices c.state vs i c.state [.TRAP])
    (only : ∀ ws' vs' z' o, c.frame.vals = vs'.reverse ++ ws' → Redex H P.choices c.state vs' i z' o → z' = c.state ∧ o = [.TRAP]) (a : answer = some (.done c.store (.trap why))) : Right H P.choices c i answer := by
  subst a
  refine ⟨fun ws' vs' z' o e' r' => ?_, fun _ _ _ => ⟨ws, vs, _, _, e, r⟩, fun cs h => by cases h⟩
  obtain ⟨rfl, rfl⟩ := only _ _ _ _ e' r'
  exact ⟨_, rfl, rfl, rfl, rfl⟩

/-- In a case of the values on the stack for which the machine has no answer: no rule is for them. -/
macro "no_rule" : tactic => `(tactic| (refine right_none fun ws vs z' o e r => ?_; cases r <;> simp at e))

/-- One rule is for these values, and gives other values. -/
macro "one_rule " vs:term " => " rs:term " by " r:term : tactic => `(tactic| exact right_one (vs := $vs) (rs := $rs) rfl $r
  (fun ws' vs' z' o e r => by cases r <;> cases e <;> first | exact ⟨rfl, rfl, rfl⟩ | (exfalso; simp_all; done)) rfl (by simp_all))

theorem right_nop : Right H P.choices c .NOP (exec P .NOP c) :=
  right_one (vs := []) (rs := []) rfl (.nop _) (fun ws' vs' z' o e r => by cases r; exact ⟨e.symm, rfl, rfl⟩) (vals := c.frame.vals) rfl rfl

theorem right_unreachable : Right H P.choices c .UNREACHABLE (exec P .UNREACHABLE c) :=
  right_trap (vs := []) rfl (.unreachable _) (fun ws' vs' z' o e r => by cases r; exact ⟨rfl, rfl⟩) (why := .unreachable) rfl

/-- The values on a stack of which an `i32` is the first one. -/
inductive Top32 : List Val → Prop where
  | nat (n : Num_ .I32) (vs : List Val) : Top32 (.CONST .I32 n :: vs)
  | none_ {vs : List Val} : (∀ n ws, vs ≠ .CONST .I32 n :: ws) → Top32 vs

theorem top32 (vs : List Val) : Top32 vs := by
  rcases vs with _ | ⟨v, vs⟩
  · exact .none_ (by simp)
  · cases v with
    | CONST nt n => cases nt with
      | I32 => exact .nat n vs
      | _ => exact .none_ (by simp)
    | _ => exact .none_ (by simp)

theorem right_drop : Right H P.choices c .DROP (exec P .DROP c) := by
  obtain ⟨s, ⟨ar, lo, ho, bl, va, co⟩, ca, de⟩ := c
  rcases va with _ | ⟨v, va⟩
  · no_rule
  · one_rule [v] => [] by .drop _

theorem right_select {ts : Option (List ValType)} : Right H P.choices c (.SELECT ts) (exec P (.SELECT ts) c) := by
  obtain ⟨s, ⟨ar, lo, ho, bl, va, co⟩, ca, de⟩ := c
  cases top32 va with
  | none_ no =>
    have : exec P (.SELECT ts) ⟨s, ⟨ar, lo, ho, bl, va, co⟩, ca, de⟩ = none := by
      rcases va with _ | ⟨v, va⟩
      · rfl
      · cases v with
        | CONST nt n => cases nt <;> first | rfl | exact (no n va rfl).elim
        | _ => rfl
    rw [this]
    exact right_none fun ws vs z' o e r => by cases r <;> exact no _ _ e
  | nat n vs =>
    rcases vs with _ | ⟨v₂, _ | ⟨v₁, vs⟩⟩
    · no_rule
    · no_rule
    · by_cases h : n.toNat = 0
      · refine right_one (vs := [v₁, v₂, .CONST .I32 n]) (rs := [v₂]) (vals := (if n.toNat ≠ 0 then v₁ else v₂) :: vs) rfl (.select_false _ h) ?_ rfl (by simp [h])
        intro ws' vs' z' o e r
        cases r <;> cases e <;> first | exact ⟨rfl, rfl, rfl⟩ | exact absurd h (by assumption)
      · refine right_one (vs := [v₁, v₂, .CONST .I32 n]) (rs := [v₁]) (vals := (if n.toNat ≠ 0 then v₁ else v₂) :: vs) rfl (.select_true _ h) ?_ rfl (by simp [h])
        intro ws' vs' z' o e r
        cases r <;> cases e <;> first | exact ⟨rfl, rfl, rfl⟩ | exact absurd (by assumption) h

/-! ## References without the store -/

theorem right_ref_null {ht : HeapType} : Right H P.choices c (.REF_NULL ht) (exec P (.REF_NULL ht) c) :=
  right_one (vs := []) (rs := [.REF_NULL_ADDR]) rfl .ref_null (fun ws' vs' z' o e r => by cases r; exact ⟨e.symm, rfl, rfl⟩) (vals := .REF_NULL_ADDR :: c.frame.vals) rfl rfl

end Wasm.Machine
