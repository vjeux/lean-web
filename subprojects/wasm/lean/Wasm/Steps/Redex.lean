import Wasm.Tactic.Redexes

/-!
# A step, by its instruction

Each step of a list of instructions is one of its first instruction that is no value, with some of the values in front of it; or that instruction is a trap or an exception on its way, and what is around it goes
(spec 016 FR16).
-/

namespace Wasm.Steps

redexes Redex of Wasm.Spec.Step_pure Wasm.Spec.Step_read Wasm.Spec.Step but pure read ctxt_instrs trap_instrs delegating_instrs throw_ref_instrs

variable {H : Host} {P : Choices} {z z' : State} {vs : List Val} {i : Instr} {is out : List Instr}

/-- Values, as instructions. -/
abbrev valueCode (vs : List Val) : List Instr := vs.map Val.toInstr

/-- Values, and instructions behind them. -/
def behind (vs : List Val) (is : List Instr) : List Instr := valueCode vs ++ is

theorem behind_nil : behind [] is = is := rfl
theorem behind_cons (v : Val) : behind (v :: vs) is = v.toInstr :: behind vs is := rfl
theorem behind_append (ws : List Val) : behind (ws ++ vs) is = behind ws (behind vs is) := by simp [behind]
theorem behind_refs (rs : List Ref) : behind (rs.map Ref.toVal) is = rs.map Ref.toInstr ++ is := by simp [behind, Ref.toInstr_toVal]

set_option maxRecDepth 4000 in
/-- A rule for an instruction is a step of it with its values. -/
theorem Redex.step (h : Redex H P z vs i z' out) : Spec.Step H P ⟨z, behind vs [i]⟩ ⟨z', out⟩ := by
  cases h
  all_goals try simp only [behind_nil, behind_cons, behind_append, Ref.toInstr_toVal]
  all_goals each_rule

/-- A rule for the last instruction of a list, with all that is in front of it. -/
inductive Single (H : Host) (P : Choices) (z : State) (l : List Instr) (z' : State) (out : List Instr) : Prop where
  | mk {vs : List Val} {i : Instr} (same : l = behind vs [i]) (rule : Redex H P z vs i z' out)

/-- What leaves a list of instructions behind: a trap, and an exception on its way. -/
def Leaves (l : List Instr) : Prop := l = [.TRAP] ∨ (∃ a, l = [.REF_EXN_ADDR a, .THROW_REF]) ∨ ∃ a k, l = [.REF_EXN_ADDR a, .DELEGATING k]

/-- A step in a list of instructions: a rule for an instruction with some of the values in front of it, or something that leaves others behind. -/
inductive InList (H : Host) (P : Choices) (z : State) : List Instr → State → List Instr → Prop where
  | rule {ws vs : List Val} {i : Instr} {is out : List Instr} {z' : State} : Redex H P z vs i z' out → InList H P z (valueCode ws ++ (valueCode vs ++ i :: is)) z' (valueCode ws ++ (out ++ is))
  | leaves {ws vs : List Val} {l is js : List Instr} : Leaves l → vs ≠ [] ∨ is ≠ [] → InList H P z (valueCode ws ++ (valueCode vs ++ (l ++ is) ++ js)) z (valueCode ws ++ (l ++ js))

theorem Single.inList {l : List Instr} (h : Single H P z l z' out) : InList H P z l z' out := by
  obtain ⟨rfl, h⟩ := h
  have := InList.rule (ws := []) (is := []) h
  simpa [behind] using this

theorem InList.more {l : List Instr} (h : InList H P z l z' out) (us : List Val) (js : List Instr) : InList H P z (valueCode us ++ (l ++ js)) z' (valueCode us ++ (out ++ js)) := by
  cases h with
  | @rule ws vs i is out _ h =>
    have := InList.rule (ws := us ++ ws) (is := is ++ js) h
    simpa [valueCode] using this
  | @leaves ws vs l is js' h some_ =>
    have := InList.leaves (H := H) (P := P) (z := z) (ws := us ++ ws) (js := js' ++ js) h some_
    simpa [valueCode] using this

set_option maxRecDepth 4000 in
theorem pure_inList {l : List Instr} (h : Spec.Step_pure P l out) : InList H P z l z out := by
  cases h
  case trap_instrs vs is h => simpa using InList.leaves (H := H) (P := P) (z := z) (ws := []) (js := []) (.inl rfl) h
  case delegating_instrs vs a k is h => simpa using InList.leaves (H := H) (P := P) (z := z) (ws := []) (js := []) (.inr (.inr ⟨a, k, rfl⟩)) h
  all_goals refine Single.inList ?_
  all_goals each_redex Redex [behind_nil, behind_cons, behind_append, Ref.toInstr_toVal]

theorem read_inList {c : Config} (h : Spec.Step_read c out) : InList H P c.state c.instrs c.state out := by
  cases h
  case throw_ref_instrs vs a is h => simpa using InList.leaves (H := H) (P := P) (ws := []) (js := []) (.inr (.inl ⟨a, rfl⟩)) h
  all_goals refine Single.inList ?_
  all_goals each_redex Redex [behind_nil, behind_cons, behind_append, behind_refs, Ref.toInstr_toVal]

/-- spec 016 FR16: **each step of a list of instructions** is a rule for one of them with values in front of it, or leaves others behind. -/
theorem step_inList {c d : Config} (h : Spec.Step H P c d) : InList H P c.state c.instrs d.state d.instrs := by
  induction h
  case pure h => exact pure_inList h
  case read h => exact read_inList h
  case ctxt_instrs vs is js _ _ _ _ h => exact h.more vs js
  all_goals refine Single.inList ?_
  all_goals each_redex Redex [behind_nil, behind_cons, behind_append, behind_refs, Ref.toInstr_toVal]

theorem step_around {l : List Instr} (h : Spec.Step H P ⟨z, l⟩ ⟨z', out⟩) (ws : List Val) (js : List Instr) : Spec.Step H P ⟨z, valueCode ws ++ (l ++ js)⟩ ⟨z', valueCode ws ++ (out ++ js)⟩ := by
  by_cases some_ : ws ≠ [] ∨ js ≠ []
  · exact .ctxt_instrs h some_
  · obtain ⟨rfl, rfl⟩ : ws = [] ∧ js = [] := by simpa [not_or] using some_
    simpa using h

theorem InList.step {l : List Instr} (h : InList H P z l z' out) : Spec.Step H P ⟨z, l⟩ ⟨z', out⟩ := by
  cases h with
  | @rule ws vs i is out _ h => simpa [behind] using step_around h.step ws is
  | @leaves ws vs l is js h some_ =>
    refine step_around ?_ ws js
    rcases h with rfl | ⟨a, rfl⟩ | ⟨a, k, rfl⟩
    · exact .pure (.trap_instrs some_)
    · exact .read (.throw_ref_instrs some_)
    · exact .pure (.delegating_instrs some_)

/-- spec 016 FR16: the steps of the source are those of its instructions in a list. -/
theorem step_iff {l : List Instr} : Spec.Step H P ⟨z, l⟩ ⟨z', out⟩ ↔ InList H P z l z' out := ⟨step_inList, InList.step⟩

end Wasm.Steps
