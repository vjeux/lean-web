import Wasm.Steps.Inside

/-!
# Steps inside of blocks and functions

Instructions that have a step have it inside of each block and function that is around them, and then nothing else happens there. What has no step of its own is the end of a block, a branch, a return, a trap or an
exception: there the block goes (spec 016 FR16).
-/

namespace Wasm.Steps

variable {H : Host} {P : Choices} {z z' : State} {us vs : List Val} {i : Instr} {is l l' out : List Instr}

/-! ## The first instruction that is no value -/

/-- The values at the beginning of a list, and what is behind them. -/
def front : List Instr → List Val × List Instr
  | [] => ([], [])
  | i :: is => match value? i with
    | some v => (v :: (front is).1, (front is).2)
    | none => ([], i :: is)

@[simp] theorem front_values : ∀ us : List Val, front (valueCode us) = (us, [])
  | [] => rfl
  | u :: us => by simp [front, front_values us]

theorem front_at (none_ : value? i = none) : ∀ us : List Val, front (valueCode us ++ i :: is) = (us, i :: is)
  | [] => by simp [front, none_]
  | u :: us => by simp [front, front_at none_ us]

theorem front_eq : ∀ l : List Instr, l = valueCode (front l).1 ++ (front l).2
  | [] => rfl
  | i :: is => by
    cases e : value? i with
    | none => simp [front, e]
    | some v =>
      have : i = v.toInstr := by cases i <;> cases e <;> rfl
      simp only [front, e, valueCode, List.map_cons, List.cons_append, ← this]
      exact congrArg (i :: ·) (front_eq is)

/-! ## Every path -/

/-- Every run from the one goes through the other. -/
inductive Must (H : Host) (P : Choices) : Config → Config → Prop where
  | here {c : Config} : Must H P c c
  | on {c d : Config} : (∃ e, Spec.Step H P c e) → (∀ e, Spec.Step H P c e → Must H P e d) → Must H P c d

theorem Must.trans {a b c : Config} (h : Must H P a b) (k : Must H P b c) : Must H P a c := by
  induction h with
  | here => exact k
  | on some_ _ ih => exact .on some_ fun e s => ih e s k

/-- Every run goes from the first to the second, and that is at least one step. -/
def Gets (H : Host) (P : Choices) (c d : Config) : Prop := (∃ e, Spec.Step H P c e) ∧ ∀ e, Spec.Step H P c e → Must H P e d

theorem Gets.must {c d : Config} (h : Gets H P c d) : Must H P c d := .on h.1 h.2

theorem Gets.trans {a b c : Config} (h : Gets H P a b) (k : Must H P b c) : Gets H P a c := ⟨h.1, fun e s => (h.2 e s).trans k⟩

theorem Must.gets {c d : Config} (h : Must H P c d) (other : c ≠ d) : Gets H P c d := by
  cases h with
  | here => exact (other rfl).elim
  | on some_ each => exact ⟨some_, each⟩

theorem Must.then {a b c : Config} (h : Must H P a b) (k : Gets H P b c) : Gets H P a c := by
  cases h with
  | here => exact k
  | on some_ each => exact ⟨some_, fun e s => (each e s).trans k.must⟩

/-- The only step. -/
theorem Must.one {c d : Config} (h : Spec.Step H P c d) (only : ∀ e, Spec.Step H P c e → e = d) : Must H P c d :=
  .on ⟨d, h⟩ fun e s => only e s ▸ .here

/-- A run to the other. -/
theorem Must.steps {c d : Config} (h : Must H P c d) : Spec.Steps H P c d := by
  induction h with
  | here => exact .refl
  | on some_ _ ih => obtain ⟨e, s⟩ := some_; exact .trans s (ih e s)

/-- Where a run ends, it went through the other. -/
theorem Must.through {c d e : Config} (h : Must H P c d) (r : Spec.Steps H P c e) (ended : ∀ f, ¬ Spec.Step H P e f) : Spec.Steps H P d e := by
  induction h with
  | here => exact r
  | on some_ _ ih =>
    cases r with
    | refl => obtain ⟨f, s⟩ := some_; exact (ended f s).elim
    | trans s r => exact ih _ s r

/-! ## What is around instructions -/

/-- What is around the instructions of a block. -/
inductive Around where
  | label (n : Nat) (again : List Instr)
  | handler (n : Nat) (cs : List Catch)
  | legacy (n : Nat) (cs : List Clause)
  | delegate (n : Nat) (l : LabelIdx)
  | caught (n : Nat) (a : ExnAddr)

def Around.wrap : Around → List Instr → Instr
  | .label n again, l => .LABEL n again l
  | .handler n cs, l => .HANDLER n cs l
  | .legacy n cs, l => .LEGACY n cs l
  | .delegate n k, l => .DELEGATE n k l
  | .caught n a, l => .CAUGHT n a l

@[simp] theorem Around.no_value (b : Around) (l : List Instr) : value? (b.wrap l) = none := by cases b <;> rfl

/-- Instructions that have no step of their own, whatever is in the store. -/
def Halts (H : Host) (P : Choices) (l : List Instr) : Prop := ∀ z d, ¬ Spec.Step H P ⟨z, l⟩ d

theorem halts_values (vs : List Val) : Halts H P (valueCode vs) := fun _ _ h => no_step_values h

/-- No rule is for one of these where they stand. -/
theorem halts_at (none_ : value? i = none) (no_rule : ∀ z vs z' out, ¬ Redex H P z vs i z' out) (no_trap : i ≠ .TRAP) (no_throw : i ≠ .THROW_REF) (no_delegating : ∀ k, i ≠ .DELEGATING k) : Halts H P (valueCode us ++ i :: is) := by
  rintro z ⟨z', out⟩ s
  cases (step_at none_).mp s with
  | rule _ r => exact no_rule _ _ _ _ r
  | trap e => exact no_trap e
  | exception e => exact e.elim no_throw fun ⟨k, e⟩ => no_delegating k e

theorem halts_br {l : LabelIdx} : Halts H P (valueCode us ++ .BR l :: is) := halts_at rfl (fun _ _ _ _ h => by cases h) (by simp) (by simp) (by simp)
theorem halts_return : Halts H P (valueCode us ++ .RETURN :: is) := halts_at rfl (fun _ _ _ _ h => by cases h) (by simp) (by simp) (by simp)
theorem halts_return_call {yy : TypeUse} : Halts H P (valueCode us ++ .RETURN_CALL_REF yy :: is) := halts_at rfl (fun _ _ _ _ h => by cases h) (by simp) (by simp) (by simp)
theorem halts_rethrow {l : LabelIdx} : Halts H P (valueCode us ++ .RETHROW l :: is) := halts_at rfl (fun _ _ _ _ h => by cases h) (by simp) (by simp) (by simp)

theorem halts_trap : Halts H P [.TRAP] := by
  rintro z ⟨z', out⟩ s
  cases (step_at (us := []) (is := []) (i := .TRAP) rfl).mp s with
  | rule _ r => cases r
  | trap _ e e' some_ => simp_all
  | exception e => simp at e

theorem halts_throw {a : ExnAddr} {i : Instr} (e : i = .THROW_REF ∨ ∃ k, i = .DELEGATING k) : Halts H P [.REF_EXN_ADDR a, i] := by
  rintro z ⟨z', out⟩ s
  have none_ : value? i = none := by rcases e with rfl | ⟨k, rfl⟩ <;> rfl
  cases (step_at (us := [.REF_EXN_ADDR a]) (is := []) none_).mp s with
  | @rule ws vs _ _ e' r =>
    rcases e with rfl | ⟨k, rfl⟩
    · cases r; have := congrArg List.getLast? e'; simp at this
    · cases r
  | trap e' => rcases e with rfl | ⟨k, rfl⟩ <;> cases e'
  | @exception ws vs b ks js _ e' e'' some_ =>
    have n := congrArg List.length e'
    simp only [List.length_append, List.length_cons, List.length_nil] at n
    obtain ⟨rfl, _⟩ := List.nil_eq_append_iff.mp e''
    have : vs = [] := List.length_eq_zero_iff.mp (by omega)
    simp [this] at some_

theorem front_append : ∀ (us : List Val) (l : List Instr), front (us.map Val.toInstr ++ l) = (us ++ (front l).1, (front l).2)
  | [], _ => rfl
  | u :: us, l => by simp [front, front_append us l]

/-- The instructions that no rule is for where they stand: a block has to go for them. -/
def Stops : List Instr → Prop
  | .BR _ :: _ | .RETURN :: _ | .RETURN_CALL_REF _ :: _ | .RETHROW _ :: _ => True
  | _ => False

theorem halts_front (s : Stops (front l).2) : Halts H P l := by
  rw [front_eq l]
  generalize (front l).2 = m at s ⊢
  rcases m with _ | ⟨i, is⟩
  · cases s
  cases i <;> first
    | exact halts_br
    | exact halts_return
    | exact halts_return_call
    | exact halts_rethrow
    | cases s

/-- Closes a case of a rule about a block whose instructions have no step: `s` says that they have one. -/
macro "no_inside " s:ident : tactic => `(tactic| (exfalso; first
  | exact halts_values _ _ _ $s
  | exact halts_trap _ _ $s
  | exact halts_throw (.inl rfl) _ _ $s
  | exact halts_throw (.inr ⟨_, rfl⟩) _ _ $s
  | (refine halts_front ?_ _ _ $s
     simp only [front_append, front, value?, List.append_assoc, List.cons_append, List.nil_append, Stops])))

/-- The rules about a block: one inside of it, one that lets an exception that was caught go out again, or one about what has no step of its own. -/
theorem wrap_rule (b : Around) (h : Redex H P z vs (b.wrap l) z' out) :
    vs = [] ∧ ((∃ l', Spec.Step H P ⟨z, l⟩ ⟨z', l'⟩ ∧ out = [b.wrap l']) ∨ (∃ n a l', b = .caught n a ∧ Spec.Rethrow a 0 l l') ∨ ∀ d, ¬ Spec.Step H P ⟨z, l⟩ d) := by
  cases b <;> cases h
  case caught.rethrow r => exact ⟨rfl, .inr (.inl ⟨_, _, _, rfl, r⟩)⟩
  all_goals first
    | exact ⟨rfl, .inl ⟨_, by assumption, rfl⟩⟩
    | (refine ⟨rfl, .inr (.inr fun d s => ?_)⟩; no_inside s)

/-- **A step inside of a block is the only one there is**, as long as no exception is to go out again. -/
theorem wrap_only (b : Around) {d e : Config} (s : Spec.Step H P ⟨z, l⟩ d) (own : ∀ n a l', b = .caught n a → ¬ Spec.Rethrow a 0 l l') (h : Spec.Step H P ⟨z, valueCode us ++ b.wrap l :: is⟩ e) :
    ∃ z' l', Spec.Step H P ⟨z, l⟩ ⟨z', l'⟩ ∧ e = ⟨z', valueCode us ++ b.wrap l' :: is⟩ := by
  obtain ⟨z', out⟩ := e
  cases (step_at (b.no_value l)).mp h with
  | rule e r =>
    obtain ⟨rfl, ⟨l', k, rfl⟩ | ⟨n, a, l', e', r⟩ | no⟩ := wrap_rule b r
    · exact ⟨_, l', k, by simp [e]⟩
    · exact (own n a l' e' r).elim
    · exact (no d s).elim
  | trap e => cases b <;> cases e
  | exception e => cases b <;> simp [Around.wrap] at e

theorem wrap_step (b : Around) {l' : List Instr} (s : Spec.Step H P ⟨z, l⟩ ⟨z', l'⟩) (us : List Val) (is : List Instr) : Spec.Step H P ⟨z, valueCode us ++ b.wrap l :: is⟩ ⟨z', valueCode us ++ b.wrap l' :: is⟩ := by
  have : Spec.Step H P ⟨z, [b.wrap l]⟩ ⟨z', [b.wrap l']⟩ := by
    cases b
    · exact .ctxt_label s
    · exact .ctxt_handler s
    · exact .ctxt_legacy s
    · exact .ctxt_delegate s
    · exact .ctxt_caught s
  simpa using step_around this us is

end Wasm.Steps
