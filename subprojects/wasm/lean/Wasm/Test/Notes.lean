import Wasm.Test.Language
import Wasm.Soundness

/-!
# What the notes of the core specification show

The document explains its rules by examples and by what follows from them. Each of these is a theorem here with its words, and `marks.txt` names it for the unit (spec 016 FR1, spec 010 FR12).
-/

namespace Wasm.Test.Notes

variable {H : Host} {P : Choices} {C : Context}

/-- spec 016 FR1: "the following instruction sequence, `(CONST F64 q_1) (CONST F64 q_2) (UNOP F64 NEG) (CONST F64 q_3) (BINOP F64 ADD) (BINOP F64 MUL)`, terminates after three steps: … where `q_4 = -q_2` and
`q_5 = -q_2 + q_3` and `q_6 = q_1 * (-q_2 + q_3)`". The operators give the set of what can come out, and there is such a step for each of these. -/
theorem three_steps (z : State) (q_1 q_2 q_3 q_4 q_5 q_6 : F64) {sums products : List F64} (h_4 : q_4 ∈ Spec.fneg_ 64 q_2) (sum : Spec.binop_ P .F64 .ADD q_4 q_3 = some sums) (h_5 : q_5 ∈ sums)
    (product : Spec.binop_ P .F64 .MUL q_1 q_5 = some products) (h_6 : q_6 ∈ products) :
    let c (q : F64) : Instr := .CONST .F64 q
    Spec.Step H P ⟨z, [c q_1, c q_2, .UNOP .F64 .NEG, c q_3, .BINOP .F64 .ADD, .BINOP .F64 .MUL]⟩ ⟨z, [c q_1, c q_4, c q_3, .BINOP .F64 .ADD, .BINOP .F64 .MUL]⟩ ∧
      Spec.Step H P ⟨z, [c q_1, c q_4, c q_3, .BINOP .F64 .ADD, .BINOP .F64 .MUL]⟩ ⟨z, [c q_1, c q_5, .BINOP .F64 .MUL]⟩ ∧
      Spec.Step H P ⟨z, [c q_1, c q_5, .BINOP .F64 .MUL]⟩ ⟨z, [c q_6]⟩ :=
  ⟨.ctxt_instrs (vals := [.CONST .F64 q_1]) (instrs := [.CONST .F64 q_2, .UNOP .F64 .NEG]) (instr_1s := [.CONST .F64 q_3, .BINOP .F64 .ADD, .BINOP .F64 .MUL]) (instr's := [.CONST .F64 q_4])
      (.pure (.unop_val (nt := .F64) (unop := .NEG) rfl h_4)) (by simp),
    .ctxt_instrs (vals := [.CONST .F64 q_1]) (instrs := [.CONST .F64 q_4, .CONST .F64 q_3, .BINOP .F64 .ADD]) (instr_1s := [.BINOP .F64 .MUL]) (instr's := [.CONST .F64 q_5])
      (.pure (.binop_val (nt := .F64) sum h_5)) (by simp),
    .pure (.binop_val (nt := .F64) product h_6)⟩

/-- Two sequences that set no locals, one after the other. -/
theorem in_order {as bs : List Instr} {t_1s t_2s t_3s : List ValType} (a : Spec.Instrs_ok C as ⟨t_1s, [], t_2s⟩) (b : Spec.Instrs_ok C bs ⟨t_2s, [], t_3s⟩) :
    Spec.Instrs_ok C (as ++ bs) ⟨t_1s, [], t_3s⟩ := .seq (inits := []) (ts := []) a rfl rfl (by simp) rfl b

theorem numbers_are_ok (nts : List NumType) : Spec.Resulttype_ok C (nts.map NumType.toValType) :=
  .mk fun t h => by obtain ⟨nt, _, rfl⟩ := List.mem_map.mp h; exact .num .mk

/-- A constant goes on top of what is there. -/
theorem constant (nts : List NumType) (nt : NumType) (c : Num_ nt) : Spec.Instrs_ok C [.CONST nt c] ⟨nts.map NumType.toValType, [], nts.map NumType.toValType ++ [nt.toValType]⟩ := by
  simpa using Spec.Instrs_ok.frame (ts := nts.map NumType.toValType) (t_1s := []) (.instr .const) (numbers_are_ok nts)

/-- spec 016 FR1: "the `SELECT` instruction is valid with type `t t I32 -> t`, for any possible number type `t`. Consequently, both instruction sequences `(CONST I32 1) (CONST I32 2) (CONST I32 3) (SELECT)` and
`(CONST F64 1) (CONST F64 2) (CONST I32 3) (SELECT)` are valid, with `t` in the typing of `SELECT` being instantiated to `I32` or `F64`, respectively." -/
theorem select_is_polymorphic (nt : NumType) (c_1 c_2 : Num_ nt) (c_3 : I32) :
    Spec.Instr_ok C (.SELECT none) ⟨[nt.toValType, nt.toValType, .I32], [], [nt.toValType]⟩ ∧
      Spec.Instrs_ok C [.CONST nt c_1, .CONST nt c_2, .CONST .I32 c_3, .SELECT none] ⟨[], [], [nt.toValType]⟩ := by
  have select : Spec.Instr_ok C (.SELECT none) ⟨[nt.toValType, nt.toValType, .I32], [], [nt.toValType]⟩ :=
    .select_impl (t' := nt.toValType) (numtype := nt) (vectype := .V128) (.num .mk) (.num .mk) (.inl rfl)
  exact ⟨select, in_order (as := [_]) (constant [] nt c_1) (in_order (as := [_]) (constant [nt] nt c_2) (in_order (as := [_]) (constant [nt, nt] .I32 c_3) (.instr select)))⟩

/-- spec 016 FR1: "`(UNREACHABLE) (BINOP I32 ADD)` is valid by assuming type `eps -> I32` for the `UNREACHABLE` instruction." It has to be `eps -> I32 I32`, since the sum takes two (`wasm-words-beside-rules`). -/
theorem unreachable_is_polymorphic : Spec.Instrs_ok C [.UNREACHABLE, .BINOP .I32 .ADD] ⟨[], [], [.I32]⟩ :=
  in_order (as := [_]) (.instr (.unreachable (t_2s := [.I32, .I32]) (.mk (lcts := []) (numbers_are_ok []) (numbers_are_ok [.I32, .I32]) rfl (by simp)))) (.instr (.binop (nt := .I32)))

/-! ### A sequence that has no type -/

/-- Below another type is only `BOT`, but for references. -/
theorem sub_cases {t u : ValType} (h : Spec.Valtype_sub C t u) : t = u ∨ t = .BOT ∨ ∃ rt rt' : RefType, t = rt.toValType ∧ u = rt'.toValType := by
  cases h with
  | num h => cases h; exact .inl rfl
  | vec h => cases h; exact .inl rfl
  | ref h => exact .inr (.inr ⟨_, _, rfl, rfl⟩)
  | bot => exact .inr (.inl rfl)

theorem above_I64 {t : ValType} (h : Spec.Valtype_sub C .I64 t) : t = .I64 := by
  rcases sub_cases h with e | e | ⟨rt, _, e, _⟩
  · exact e.symm
  · cases e
  · cases rt; cases e

theorem below_I32 {t : ValType} (h : Spec.Valtype_sub C t .I32) : t = .I32 ∨ t = .BOT := by
  rcases sub_cases h with e | e | ⟨_, rt, _, e⟩
  · exact .inl e
  · exact .inr e
  · cases rt; cases e

theorem below_BOT {t : ValType} (h : Spec.Valtype_sub C t .BOT) : t = .BOT := by
  rcases sub_cases h with e | e | ⟨_, rt, _, e⟩
  · exact e
  · exact e
  · cases rt; cases e

/-- The last types of two sequences where one is below the other. -/
theorem last_sub {ts us : List ValType} (h : Spec.Resulttype_sub C ts us) : (ts = [] ∧ us = []) ∨ ∃ t u, ts.getLast? = some t ∧ us.getLast? = some u ∧ Spec.Valtype_sub C t u := by
  cases h with
  | mk same each =>
    rcases List.eq_nil_or_concat ts with rfl | ⟨ts, t, rfl⟩
    · exact .inl ⟨rfl, List.length_eq_zero_iff.mp (by simpa using same.symm)⟩
    · rcases List.eq_nil_or_concat us with rfl | ⟨us, u, rfl⟩
      · simp at same
      · refine .inr ⟨t, u, by simp, by simp, each _ _ ?_⟩
        rw [List.concat_eq_append, List.concat_eq_append, List.zip_append (by simpa using same)]
        simp

/-- What is on top before a sum, and what is not after a number of 64 bits. -/
def Summand (ts : List ValType) : Prop := ts.getLast? = some .I32 ∨ ts.getLast? = some .BOT

theorem summand_below {ts us : List ValType} (h : Spec.Resulttype_sub C ts us) (s : Summand us) : Summand ts := by
  rcases last_sub h with ⟨rfl, rfl⟩ | ⟨t, u, e, e', sub⟩
  · exact s
  · rcases s with s | s <;> rw [e'] at s <;> cases s
    · rcases below_I32 sub with rfl | rfl
      · exact .inl e
      · exact .inr e
    · exact .inr (below_BOT sub ▸ e)

theorem i64_above {ts us : List ValType} (h : Spec.Resulttype_sub C ts us) (s : ts.getLast? = some .I64) : us.getLast? = some .I64 := by
  rcases last_sub h with ⟨rfl, rfl⟩ | ⟨t, u, e, e', sub⟩
  · cases s
  · rw [e] at s; cases s; rw [e', above_I64 sub]

theorem last_of_append {ts us : List ValType} (h : us ≠ []) : (ts ++ us).getLast? = us.getLast? := by
  rcases List.eq_nil_or_concat us with rfl | ⟨us, u, rfl⟩
  · exact absurd rfl h
  · rw [List.concat_eq_append, ← List.append_assoc]; simp

/-- A property of the sequences' types that holds of each rule holds of all that is derived. -/
theorem by_rules {motive : List Instr → List ValType → List ValType → Prop} (empty : motive [] [] [])
    (instr : ∀ C i t_1s xs t_2s, Spec.Instr_ok C i ⟨t_1s, xs, t_2s⟩ → motive [i] t_1s t_2s)
    (seq : ∀ as bs t_1s t_2s t_3s, motive as t_1s t_2s → motive bs t_2s t_3s → motive (as ++ bs) t_1s t_3s)
    (sub : ∀ C is t_1s t_2s t_1s' t_2s', Spec.Resulttype_sub C t_1s' t_1s → Spec.Resulttype_sub C t_2s t_2s' → motive is t_1s t_2s → motive is t_1s' t_2s')
    (frame : ∀ is ts t_1s t_2s, motive is t_1s t_2s → motive is (ts ++ t_1s) (ts ++ t_2s)) :
    ∀ {C : Context} {is : List Instr} {it : InstrType}, Spec.Instrs_ok C is it → motive is it.resulttype it.resulttype_2
  | _, _, _, .empty => empty
  | _, _, _, .instr h => instr _ _ _ _ _ h
  | _, _, _, .seq (t_1s := t_1s) (t_2s := t_2s) (t_3s := t_3s) a _ _ _ _ b => seq _ _ t_1s t_2s t_3s (by_rules empty instr seq sub frame a) (by_rules empty instr seq sub frame b)
  | _, _, _, .sub h (.mk a b _ _ _) _ => sub _ _ _ _ _ _ a b (by_rules empty instr seq sub frame h)
  | _, _, _, .frame h _ => frame _ _ _ _ (by_rules empty instr seq sub frame h)

/-- What is on top before and after each part of `(UNREACHABLE) (CONST I64 0) (BINOP I32 ADD)`. -/
def Parts (is : List Instr) (t_1s t_2s : List ValType) : Prop :=
  let c : Instr := .CONST .I64 (0 : BitVec 64)
  let sum : Instr := .BINOP .I32 .ADD
  (is = [] → t_1s.length = t_2s.length ∧ (t_1s.getLast? = some .I64 → t_2s.getLast? = some .I64) ∧ (Summand t_2s → Summand t_1s)) ∧
    (is = [c] ∨ is = [.UNREACHABLE, c] → t_2s.getLast? = some .I64) ∧ (is = [sum] → Summand t_1s) ∧ is ≠ [c, sum] ∧ is ≠ [.UNREACHABLE, c, sum]

theorem not_both {ts : List ValType} (h : ts.getLast? = some .I64) : ¬Summand ts := by
  rintro (s | s) <;> rw [h] at s <;> cases s

/-- spec 016 FR1: "In contrast, `(UNREACHABLE) (CONST I64 0) (BINOP I32 ADD)` is invalid, because there is no possible type to pick for the `UNREACHABLE` instruction that would make the sequence well-typed." -/
theorem unreachable_does_not_help (it : InstrType) : ¬Spec.Instrs_ok C [.UNREACHABLE, .CONST .I64 (0 : BitVec 64), .BINOP .I32 .ADD] it := by
  intro h
  refine (by_rules (motive := Parts) ?_ ?_ ?_ ?_ ?_ h).2.2.2.2 rfl
  · simp [Parts, Summand]
  · intro C i t_1s xs t_2s h
    refine ⟨by simp, ?_, ?_, by simp, by simp⟩
    · rintro (e | e) <;> simp at e
      subst e; cases h; rfl
    · intro e; simp at e
      subst e; cases h; exact .inl rfl
  · rintro as bs t_1s t_2s t_3s ⟨a_0, a_1, a_2, a_3, a_4⟩ ⟨b_0, b_1, b_2, b_3, b_4⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro e
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp e
      exact ⟨(a_0 rfl).1.trans (b_0 rfl).1, fun l => (b_0 rfl).2.1 ((a_0 rfl).2.1 l), fun l => (a_0 rfl).2.2 ((b_0 rfl).2.2 l)⟩
    · rintro (e | e)
      · rcases List.append_eq_singleton_iff.mp e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact b_1 (.inl rfl)
        · exact (b_0 rfl).2.1 (a_1 (.inl rfl))
      · rcases as with _ | ⟨x, _ | ⟨y, as⟩⟩ <;> simp at e
        · exact b_1 (.inr e)
        · exact b_1 (.inl e.2)
        · obtain ⟨rfl, rfl, rfl, rfl⟩ := e; exact (b_0 rfl).2.1 (a_1 (.inr rfl))
    · intro e
      rcases List.append_eq_singleton_iff.mp e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (a_0 rfl).2.2 (b_2 rfl)
      · exact a_2 rfl
    · intro e
      rcases as with _ | ⟨x, _ | ⟨y, as⟩⟩ <;> simp at e
      · exact b_3 e
      · obtain ⟨rfl, rfl⟩ := e; exact not_both (a_1 (.inl rfl)) (b_2 rfl)
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := e; exact a_3 rfl
    · intro e
      rcases as with _ | ⟨x, _ | ⟨y, _ | ⟨z, as⟩⟩⟩ <;> simp at e
      · exact b_4 e
      · exact b_3 e.2
      · obtain ⟨rfl, rfl, rfl⟩ := e; exact not_both (a_1 (.inr rfl)) (b_2 rfl)
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := e; exact a_4 rfl
  · rintro C is t_1s t_2s t_1s' t_2s' before behind ⟨h_0, h_1, h_2, h_3, h_4⟩
    have same {ts us : List ValType} (h : Spec.Resulttype_sub C ts us) : ts.length = us.length := by cases h; assumption
    exact ⟨fun e => ⟨(same before).trans ((h_0 e).1.trans (same behind)), fun l => i64_above behind ((h_0 e).2.1 (i64_above before l)), fun l => summand_below before ((h_0 e).2.2 (summand_below behind l))⟩,
      fun e => i64_above behind (h_1 e), fun e => summand_below before (h_2 e), h_3, h_4⟩
  · rintro is ts t_1s t_2s ⟨h_0, h_1, h_2, h_3, h_4⟩
    have some_ {us : List ValType} {t : ValType} (h : us.getLast? = some t) : us ≠ [] := by rintro rfl; cases h
    have summand {us : List ValType} (h : Summand us) : Summand (ts ++ us) := by
      have : us ≠ [] := h.elim some_ some_
      unfold Summand; rw [last_of_append this]; exact h
    refine ⟨fun e => ?_, fun e => by rw [last_of_append (some_ (h_1 e))]; exact h_1 e, fun e => summand (h_2 e), h_3, h_4⟩
    obtain ⟨n, a, b⟩ := h_0 e
    rcases List.eq_nil_or_concat t_1s with rfl | ⟨us, t, rfl⟩
    · obtain rfl := List.length_eq_zero_iff.mp n.symm
      exact ⟨rfl, id, id⟩
    · have n_1 : us.concat t ≠ [] := by simp
      have n_2 : t_2s ≠ [] := by rintro rfl; simp at n
      refine ⟨by simp only [List.length_append, n], ?_, ?_⟩
      · rw [last_of_append n_1, last_of_append n_2]; exact a
      · unfold Summand; rw [last_of_append n_1, last_of_append n_2]; exact b

end Wasm.Test.Notes
