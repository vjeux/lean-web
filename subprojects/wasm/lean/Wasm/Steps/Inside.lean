import Wasm.Steps.Redex

/-!
# Where a step is

A list of instructions begins with values, and the first instruction behind them that is no value is the only one that a rule can be about (spec 016 FR16).
-/

namespace Wasm.Steps

variable {H : Host} {P : Choices} {z z' : State} {us vs : List Val} {i : Instr} {is out : List Instr}

/-- The value that an instruction is. -/
def value? : Instr → Option Val
  | .CONST nt c => some (.CONST nt c)
  | .VCONST vt c => some (.VCONST vt c)
  | .REF_I31_NUM n => some (.REF_I31_NUM n)
  | .REF_NULL_ADDR => some .REF_NULL_ADDR
  | .REF_STRUCT_ADDR a => some (.REF_STRUCT_ADDR a)
  | .REF_ARRAY_ADDR a => some (.REF_ARRAY_ADDR a)
  | .REF_FUNC_ADDR a => some (.REF_FUNC_ADDR a)
  | .REF_EXN_ADDR a => some (.REF_EXN_ADDR a)
  | .REF_HOST_ADDR a => some (.REF_HOST_ADDR a)
  | .REF_EXTERN r => some (.REF_EXTERN r)
  | _ => none

@[simp] theorem value?_toInstr (v : Val) : value? v.toInstr = some v := by cases v <;> rfl

theorem toInstr_inj {v w : Val} (h : v.toInstr = w.toInstr) : v = w := Option.some.inj (by rw [← value?_toInstr v, h, value?_toInstr])

/-- No rule is for a value. -/
theorem Redex.no_value (h : Redex H P z vs i z' out) : value? i = none := by
  cases h <;> rfl

/-- The values at the beginning of a list, and the first instruction that is none, are only one. -/
theorem first_unique : ∀ {us vs : List Val} {i j : Instr} {is js : List Instr}, value? i = none → value? j = none → valueCode us ++ i :: is = valueCode vs ++ j :: js → us = vs ∧ i = j ∧ is = js
  | [], [], _, _, _, _, _, _, h => by simpa using h
  | [], v :: _, _, _, _, _, hi, _, h => by
    simp only [valueCode, List.map_nil, List.nil_append, List.map_cons, List.cons_append, List.cons.injEq] at h
    rw [h.1, value?_toInstr] at hi; cases hi
  | u :: _, [], _, _, _, _, _, hj, h => by
    simp only [valueCode, List.map_nil, List.nil_append, List.map_cons, List.cons_append, List.cons.injEq] at h
    rw [← h.1, value?_toInstr] at hj; cases hj
  | u :: us, v :: vs, _, _, _, _, hi, hj, h => by
    simp only [valueCode, List.map_cons, List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, e⟩ := first_unique hi hj h.2
    exact ⟨by rw [toInstr_inj h.1], e⟩

theorem values_ne : ∀ {us vs : List Val} {j : Instr} {js : List Instr}, value? j = none → valueCode us ≠ valueCode vs ++ j :: js
  | [], _, _, _, _ => by simp
  | u :: _, [], _, _, hj => fun h => by
    simp only [valueCode, List.map_nil, List.nil_append, List.map_cons, List.cons.injEq] at h
    rw [← h.1, value?_toInstr] at hj; cases hj
  | u :: us, v :: vs, _, _, hj => fun h => by
    simp only [valueCode, List.map_cons, List.cons_append, List.cons.injEq] at h
    exact values_ne hj h.2

/-- What can come of values with an instruction behind them that is none. -/
inductive At (H : Host) (P : Choices) (z : State) (us : List Val) (i : Instr) (is : List Instr) : State → List Instr → Prop where
  | rule {ws vs : List Val} {z' : State} {out : List Instr} : us = ws ++ vs → Redex H P z vs i z' out → At H P z us i is z' (valueCode ws ++ (out ++ is))
  /-- A trap leaves some of what is around it. -/
  | trap {ws vs : List Val} {ks js : List Instr} : i = .TRAP → us = ws ++ vs → is = ks ++ js → vs ≠ [] ∨ ks ≠ [] → At H P z us i is z (valueCode ws ++ (.TRAP :: js))
  /-- And so does an exception. -/
  | exception {ws vs : List Val} {a : ExnAddr} {ks js : List Instr} : i = .THROW_REF ∨ (∃ k, i = .DELEGATING k) → us = ws ++ vs ++ [.REF_EXN_ADDR a] → is = ks ++ js → vs ≠ [] ∨ ks ≠ [] →
      At H P z us i is z (valueCode ws ++ (.REF_EXN_ADDR a :: i :: js))

theorem inList_at (none_ : value? i = none) (h : InList H P z (valueCode us ++ i :: is) z' out) : At H P z us i is z' out := by
  generalize e : valueCode us ++ i :: is = l at h
  cases h with
  | @rule ws vs j js out _ h =>
    rw [← List.append_assoc, ← List.map_append] at e
    obtain ⟨rfl, rfl, rfl⟩ := first_unique none_ h.no_value e
    exact .rule rfl h
  | @leaves ws vs l ks js h some_ =>
    rcases h with rfl | ⟨a, rfl⟩ | ⟨a, k, rfl⟩
    · have e : valueCode us ++ i :: is = valueCode (ws ++ vs) ++ .TRAP :: (ks ++ js) := by simpa using e
      obtain ⟨rfl, rfl, rfl⟩ := first_unique none_ rfl e
      exact .trap rfl rfl rfl some_
    · have e : valueCode us ++ i :: is = valueCode (ws ++ vs ++ [.REF_EXN_ADDR a]) ++ .THROW_REF :: (ks ++ js) := by simpa [Val.toInstr] using e
      obtain ⟨rfl, rfl, rfl⟩ := first_unique none_ rfl e
      exact .exception (.inl rfl) rfl rfl some_
    · have e : valueCode us ++ i :: is = valueCode (ws ++ vs ++ [.REF_EXN_ADDR a]) ++ .DELEGATING k :: (ks ++ js) := by simpa [Val.toInstr] using e
      obtain ⟨rfl, rfl, rfl⟩ := first_unique none_ rfl e
      exact .exception (.inr ⟨k, rfl⟩) rfl rfl some_

theorem At.inList (h : At H P z us i is z' out) : InList H P z (valueCode us ++ i :: is) z' out := by
  cases h with
  | @rule ws vs _ out e h => subst e; simpa using InList.rule (ws := ws) (is := is) h
  | @trap ws vs ks js e e' e'' some_ => subst e e' e''; simpa using InList.leaves (H := H) (P := P) (z := z) (ws := ws) (js := js) (.inl rfl) some_
  | @exception ws vs a ks js e e' e'' some_ =>
    subst e' e''
    have l : Leaves [.REF_EXN_ADDR a, i] := by
      rcases e with rfl | ⟨k, rfl⟩
      · exact .inr (.inl ⟨a, rfl⟩)
      · exact .inr (.inr ⟨a, k, rfl⟩)
    simpa [Val.toInstr] using InList.leaves (H := H) (P := P) (z := z) (ws := ws) (js := js) l some_

/-- spec 016 FR16: **the steps of a list** are those of its first instruction that is no value. -/
theorem step_at (none_ : value? i = none) : Spec.Step H P ⟨z, valueCode us ++ i :: is⟩ ⟨z', out⟩ ↔ At H P z us i is z' out :=
  step_iff.trans ⟨inList_at none_, At.inList⟩

/-- Values alone have no step. -/
theorem no_step_values : ¬ Spec.Step H P ⟨z, valueCode us⟩ ⟨z', out⟩ := by
  intro step
  have h : InList H P z (valueCode us) z' out := step_inList step
  generalize e : valueCode us = l at h
  cases h with
  | @rule ws vs j js out _ h => exact values_ne (us := us) (vs := ws ++ vs) h.no_value (by simpa using e)
  | @leaves ws vs l ks js h some_ =>
    rcases h with rfl | ⟨a, rfl⟩ | ⟨a, k, rfl⟩
    · exact values_ne (us := us) (vs := ws ++ vs) (j := .TRAP) (js := ks ++ js) rfl (by simpa using e)
    · exact values_ne (us := us) (vs := ws ++ vs ++ [.REF_EXN_ADDR a]) (j := .THROW_REF) (js := ks ++ js) rfl (by simpa [Val.toInstr] using e)
    · exact values_ne (us := us) (vs := ws ++ vs ++ [.REF_EXN_ADDR a]) (j := .DELEGATING k) (js := ks ++ js) rfl (by simpa [Val.toInstr] using e)

end Wasm.Steps
