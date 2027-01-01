import Wasm.Steps.Context

/-!
# The way out of blocks

Where every run of some instructions goes through others, it does so inside of each block and each function, too (`Goes.wrap`, `Goes.frame`). And what leaves a block goes one way only: its values, a branch, a return, a
trap, an exception (spec 016 FR16).
-/

namespace Wasm.Steps

variable {H : Host} {P : Choices} {z z' : State} {us vs : List Val} {i : Instr} {is l l' out L : List Instr}

theorem front_value (v : Val) (l : List Instr) : front (v.toInstr :: l) = (v :: (front l).1, (front l).2) := by simp [front]

/-- Nothing in these instructions asks that an exception which a block caught goes out again. -/
def Quiet (l : List Instr) : Prop := ∀ a k l', ¬ Spec.Rethrow a k l l'

/-- Every run from the one configuration goes through the other, also where a block is around it. -/
inductive Goes (H : Host) (P : Choices) : Config → Config → Prop where
  | here {c : Config} : Goes H P c c
  | on {c d : Config} : Quiet c.instrs → (∃ e, Spec.Step H P c e) → (∀ e, Spec.Step H P c e → Goes H P e d) → Goes H P c d

theorem Goes.must {c d : Config} (h : Goes H P c d) : Must H P c d := by
  induction h with
  | here => exact .here
  | on _ some_ _ ih => exact .on some_ ih

theorem Goes.trans {a b c : Config} (h : Goes H P a b) (k : Goes H P b c) : Goes H P a c := by
  induction h with
  | here => exact k
  | on quiet some_ _ ih => exact .on quiet some_ fun e s => ih e s k

theorem Goes.one {c d : Config} (quiet : Quiet c.instrs) (h : Spec.Step H P c d) (only : ∀ e, Spec.Step H P c e → e = d) : Goes H P c d :=
  .on quiet ⟨d, h⟩ fun e s => only e s ▸ .here

/-- What an exception that goes out again is about: a `rethrow`, or a block. -/
theorem rethrow_front {a : ExnAddr} {k : Nat} (h : Spec.Rethrow a k l l') :
    ∃ us i is, l = valueCode us ++ i :: is ∧ ((∃ x, i = .RETHROW x ∧ x.toNat = k ∧ l' = valueCode us ++ .REF_EXN_ADDR a :: .THROW_REF :: is) ∨
      ∃ b m m', i = Around.wrap b m ∧ Spec.Rethrow a (match b with | .label .. => k + 1 | _ => k) m m' ∧ l' = valueCode us ++ Around.wrap b m' :: is) := by
  cases h with
  | here e => exact ⟨_, _, _, rfl, .inl ⟨_, rfl, e, rfl⟩⟩
  | label h => exact ⟨_, _, _, rfl, .inr ⟨.label _ _, _, _, rfl, h, rfl⟩⟩
  | handler h => exact ⟨_, _, _, rfl, .inr ⟨.handler _ _, _, _, rfl, h, rfl⟩⟩
  | legacy h => exact ⟨_, _, _, rfl, .inr ⟨.legacy _ _, _, _, rfl, h, rfl⟩⟩
  | delegate h => exact ⟨_, _, _, rfl, .inr ⟨.delegate _ _, _, _, rfl, h, rfl⟩⟩
  | caught h => exact ⟨_, _, _, rfl, .inr ⟨.caught _ _, _, _, rfl, h, rfl⟩⟩

theorem quiet_at (none_ : value? i = none) (no : ∀ x, i ≠ .RETHROW x) (no_block : ∀ b m, i ≠ Around.wrap b m) : Quiet (valueCode us ++ i :: is) := by
  intro a k l' h
  obtain ⟨us', j, is', e, ⟨x, rfl, _⟩ | ⟨b, m, m', rfl, _⟩⟩ := rethrow_front h
  · exact no x (first_unique none_ rfl e).2.1
  · exact no_block b m (first_unique none_ (b.no_value m) e).2.1

theorem wrap_inj {b b' : Around} {m m' : List Instr} (h : b.wrap m = b'.wrap m') : b = b' ∧ m = m' := by
  cases b <;> cases b' <;> simp_all [Around.wrap]

theorem quiet_wrap (b : Around) (h : Quiet l) : Quiet (valueCode us ++ b.wrap l :: is) := by
  intro a k l' r
  obtain ⟨us', j, is', e, ⟨x, rfl, _⟩ | ⟨b', m, m', rfl, r, _⟩⟩ := rethrow_front r
  · have := (first_unique (b.no_value l) rfl e).2.1
    cases b <;> cases this
  · obtain ⟨rfl, rfl⟩ := wrap_inj (first_unique (b.no_value l) (b'.no_value m) e).2.1
    exact h _ _ _ r

theorem quiet_values : Quiet (valueCode us) := by
  intro a k l' h
  obtain ⟨us', j, is', e, ⟨x, rfl, _⟩ | ⟨b, m, m', rfl, _⟩⟩ := rethrow_front h
  · exact values_ne rfl e
  · exact values_ne (b.no_value m) e

/-- Inside of a block. -/
theorem Goes.wrap (b : Around) {c d : Config} (h : Goes H P c d) (us : List Val) (is : List Instr) :
    Goes H P ⟨c.state, valueCode us ++ b.wrap c.instrs :: is⟩ ⟨d.state, valueCode us ++ b.wrap d.instrs :: is⟩ := by
  induction h with
  | here => exact .here
  | @on c d quiet some_ _ ih =>
    obtain ⟨e, s⟩ := some_
    refine .on (quiet_wrap b quiet) ⟨_, wrap_step b s us is⟩ fun e' s' => ?_
    obtain ⟨z', l', k, rfl⟩ := wrap_only b s (fun _ a l' _ r => quiet a 0 l' r) s'
    exact ih _ k

/-! ## Functions -/

/-- The rules about a function: a step inside of it, or one about what has no step of its own. -/
theorem frame_rule {n : Nat} {f : Frame} (h : Redex H P z vs (.FRAME n f l) z' out) :
    vs = [] ∧ ((∃ s' f' l', Spec.Step H P ⟨⟨z.store, f⟩, l⟩ ⟨⟨s', f'⟩, l'⟩ ∧ z' = ⟨s', z.frame⟩ ∧ out = [.FRAME n f' l']) ∨ ∀ d, ¬ Spec.Step H P ⟨⟨z.store, f⟩, l⟩ d) := by
  cases h
  all_goals first
    | exact ⟨rfl, .inl ⟨_, _, _, by assumption, rfl, rfl⟩⟩
    | (refine ⟨rfl, .inr fun d s => ?_⟩; no_inside s)

theorem quiet_frame {n : Nat} {f : Frame} : Quiet (valueCode us ++ .FRAME n f l :: is) := quiet_at rfl (by simp) fun b m => by cases b <;> simp [Around.wrap]

/-- Inside of a function. -/
theorem Goes.frame {c d : Config} (h : Goes H P c d) (n : Nat) (g : Frame) (us : List Val) (is : List Instr) :
    Goes H P ⟨⟨c.state.store, g⟩, valueCode us ++ .FRAME n c.state.frame c.instrs :: is⟩ ⟨⟨d.state.store, g⟩, valueCode us ++ .FRAME n d.state.frame d.instrs :: is⟩ := by
  induction h with
  | here => exact .here
  | @on c d quiet some_ _ ih =>
    obtain ⟨⟨⟨s, f⟩, l⟩, step⟩ := some_
    obtain ⟨⟨s₀, f₀⟩, l₀⟩ := c
    have inside : Spec.Step H P ⟨⟨s₀, g⟩, [.FRAME n f₀ l₀]⟩ ⟨⟨s, g⟩, [.FRAME n f l]⟩ := .ctxt_frame step
    refine .on quiet_frame ⟨_, by simpa using step_around inside us is⟩ fun ⟨z', out⟩ s' => ?_
    cases (step_at rfl).mp s' with
    | @rule ws vs _ out e r =>
      obtain ⟨rfl, ⟨s', f', l', k, rfl, rfl⟩ | no⟩ := frame_rule r
      · have := ih _ k
        simpa [e] using this
      · exact (no _ step).elim
    | trap e => cases e
    | exception e => simp at e

/-! ## Out of a block -/

/-- The fields of an exception if it has the tag `x`. -/
def fieldsOf (z : State) (a : ExnAddr) (x : TagIdx) : Option (List Val) := do
  let e ← z.store.EXNS[a]?
  let t ← z.frame.MODULE.TAGS[x.toNat]?
  if e.TAG = t then some e.FIELDS else none

/-- An exception on its way. -/
abbrev thrown (a : ExnAddr) : List Instr := [.REF_EXN_ADDR a, .THROW_REF]

/-- What an exception does to the block that it comes to. -/
def thrownTo (z : State) (a : ExnAddr) : Around → List Instr
  | .label _ _ | .caught _ _ | .handler _ [] | .legacy _ [] => thrown a
  | .delegate _ l => [.REF_EXN_ADDR a, .DELEGATING l.toNat]
  | .handler n (.CATCH x l :: cs) => match fieldsOf z a x with
    | some vs => valueCode vs ++ [.BR l]
    | none => [.HANDLER n cs (thrown a)]
  | .handler n (.CATCH_REF x l :: cs) => match fieldsOf z a x with
    | some vs => valueCode vs ++ [.REF_EXN_ADDR a, .BR l]
    | none => [.HANDLER n cs (thrown a)]
  | .handler _ (.CATCH_ALL l :: _) => [.BR l]
  | .handler _ (.CATCH_ALL_REF l :: _) => [.REF_EXN_ADDR a, .BR l]
  | .legacy n (.CATCH x is :: cs) => match fieldsOf z a x with
    | some vs => [.CAUGHT n a (valueCode vs ++ is)]
    | none => [.LEGACY n cs (thrown a)]
  | .legacy n (.CATCH_ALL is :: _) => [.CAUGHT n a is]

/-- What leaves a block whose instructions have no step. -/
def exitOf (z : State) (b : Around) (L : List Instr) : Option (List Instr) := match front L with
  | (vs, []) => some (valueCode vs)
  | (vs, .BR l :: _) => match b with
    | .label n again => if l.toNat = 0 then if n ≤ vs.length then some (valueCode (vs.drop (vs.length - n)) ++ again) else none else (uN.mk? 32 (l.toNat - 1)).map fun k => valueCode vs ++ [.BR k]
    | _ => some (valueCode vs ++ [.BR l])
  | (vs, .RETURN :: _) => some (valueCode vs ++ [.RETURN])
  | (vs, .RETURN_CALL_REF yy :: _) => some (valueCode vs ++ [.RETURN_CALL_REF yy])
  | ([], [.TRAP]) => some [.TRAP]
  | ([.REF_EXN_ADDR a], [.THROW_REF]) => some (thrownTo z a b)
  | ([.REF_EXN_ADDR a], [.DELEGATING k]) => match b with
    | .label _ _ => some (if k = 0 then thrown a else [.REF_EXN_ADDR a, .DELEGATING (k - 1)])
    | _ => some [.REF_EXN_ADDR a, .DELEGATING k]
  | _ => none

theorem last_of (us vs : List Val) : (us ++ vs).drop ((us ++ vs).length - vs.length) = vs := by simp

theorem fieldsOf_some {z : State} {a : ExnAddr} {x : TagIdx} {e : ExnInst} {t : TagAddr} (he : z.store.EXNS[a]? = some e) (ht : z.frame.MODULE.TAGS[x.toNat]? = some t) (s : e.TAG = t) : fieldsOf z a x = some e.FIELDS := by
  simp [fieldsOf, he, ht, s]

theorem fieldsOf_eq {z : State} {a : ExnAddr} {x : TagIdx} {vs : List Val} (h : fieldsOf z a x = some vs) :
    ∃ e t, z.store.EXNS[a]? = some e ∧ z.frame.MODULE.TAGS[x.toNat]? = some t ∧ e.TAG = t ∧ vs = e.FIELDS := by
  simp only [fieldsOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨e, he, t, ht, h⟩ := h
  split at h
  · exact ⟨e, t, he, ht, by assumption, (Option.some.inj h).symm⟩
  · cases h

/-- spec 016 FR16: the rules about a block whose instructions have no step say what leaves it. -/
theorem exit_of_rule (b : Around) (no : ∀ d, ¬ Spec.Step H P ⟨z, L⟩ d) (own : ∀ n a l', b = .caught n a → ¬ Spec.Rethrow a 0 L l') (h : Redex H P z vs (b.wrap L) z' out) : vs = [] ∧ z' = z ∧ exitOf z b L = some out := by
  cases b <;> cases h
  case caught.rethrow r => exact (own _ _ _ rfl r).elim
  case label.br_label_zero n again ws vs l is l0 e =>
    refine ⟨rfl, rfl, ?_⟩
    simp only [exitOf, front_append, front, value?, List.append_assoc, List.cons_append, List.nil_append, List.append_nil, l0, ite_true]
    rw [← e, ite_eq_left (by simp), last_of]
  case label.br_label_succ n again vs l is k pos _ e =>
    refine ⟨rfl, rfl, ?_⟩
    have : l.toNat ≠ 0 := by omega
    simp only [exitOf, front_append, front, value?, List.append_assoc, List.cons_append, List.nil_append, List.append_nil, this, ite_false, e, Option.map_some]
  case handler.throw_ref_handler_catch s e he ht => subst e; exact ⟨rfl, rfl, by simp [exitOf, front, value?, thrownTo, fieldsOf_some he ht s]⟩
  case handler.throw_ref_handler_catch_ref s e he ht => subst e; exact ⟨rfl, rfl, by simp [exitOf, front, value?, thrownTo, fieldsOf_some he ht s]⟩
  case legacy.throw_ref_legacy_catch s e he ht => subst e; exact ⟨rfl, rfl, by simp [exitOf, front, value?, thrownTo, fieldsOf_some he ht s]⟩
  case handler.throw_ref_handler_next n c cs a other =>
    refine ⟨rfl, rfl, ?_⟩
    have none_ (x : TagIdx) (l : LabelIdx) (is_ : c = .CATCH x l ∨ c = .CATCH_REF x l) : fieldsOf z a x = none := by
      cases f : fieldsOf z a x with
      | none => rfl
      | some vs =>
        obtain ⟨e, t, he, ht, s, rfl⟩ := fieldsOf_eq f
        rcases is_ with rfl | rfl
        · exact (other (.throw_ref_handler_catch he ht s rfl)).elim
        · exact (other (.throw_ref_handler_catch_ref he ht s rfl)).elim
    cases c with
    | CATCH x l => simp [exitOf, front, value?, thrownTo, none_ x l (.inl rfl)]
    | CATCH_REF x l => simp [exitOf, front, value?, thrownTo, none_ x l (.inr rfl)]
    | CATCH_ALL l => exact (other .throw_ref_handler_catch_all).elim
    | CATCH_ALL_REF l => exact (other .throw_ref_handler_catch_all_ref).elim
  case legacy.throw_ref_legacy_next n c cs a other =>
    refine ⟨rfl, rfl, ?_⟩
    cases c with
    | CATCH x is =>
      have : fieldsOf z a x = none := by
        cases f : fieldsOf z a x with
        | none => rfl
        | some vs => obtain ⟨e, t, he, ht, s, rfl⟩ := fieldsOf_eq f; exact (other (.throw_ref_legacy_catch he ht s rfl)).elim
      simp [exitOf, front, value?, thrownTo, this]
    | CATCH_ALL is => exact (other .throw_ref_legacy_catch_all).elim
  case label.delegating_label_succ k pos _ => exact ⟨rfl, rfl, by simp [exitOf, front, value?, show k ≠ 0 by omega]⟩
  all_goals first
    | exact (no _ (by assumption)).elim
    | exact ⟨rfl, rfl, by simp [exitOf, front_append, front, value?, thrownTo]⟩

/-- The rule for what an exception does to a block. -/
theorem rule_of_thrown (b : Around) (a : ExnAddr) : Redex H P z [] (b.wrap (thrown a)) z (thrownTo z a b) := by
  cases b with
  | label n again => exact .throw_ref_label
  | caught n a' => exact .throw_ref_caught
  | delegate n l => exact .throw_ref_delegate
  | handler n cs =>
    cases cs with
    | nil => exact .throw_ref_handler_empty
    | cons c cs =>
      cases c with
      | CATCH_ALL l => exact .throw_ref_handler_catch_all
      | CATCH_ALL_REF l => exact .throw_ref_handler_catch_all_ref
      | CATCH x l =>
        cases f : fieldsOf z a x with
        | some vs => obtain ⟨e, t, he, ht, s, rfl⟩ := fieldsOf_eq f; simpa [thrownTo, f, valueCode, Around.wrap] using Redex.throw_ref_handler_catch (l := l) (catch's := cs) (n := n) he ht s rfl
        | none =>
          simp only [thrownTo, f]
          refine .throw_ref_handler_next fun h => ?_
          cases h with
          | throw_ref_handler_catch he ht s e => rw [fieldsOf_some he ht s] at f; cases f
      | CATCH_REF x l =>
        cases f : fieldsOf z a x with
        | some vs => obtain ⟨e, t, he, ht, s, rfl⟩ := fieldsOf_eq f; simpa [thrownTo, f, valueCode, Around.wrap] using Redex.throw_ref_handler_catch_ref (l := l) (catch's := cs) (n := n) he ht s rfl
        | none =>
          simp only [thrownTo, f]
          refine .throw_ref_handler_next fun h => ?_
          cases h with
          | throw_ref_handler_catch_ref he ht s e => rw [fieldsOf_some he ht s] at f; cases f
  | legacy n cs =>
    cases cs with
    | nil => exact .throw_ref_legacy_empty
    | cons c cs =>
      cases c with
      | CATCH_ALL is => exact .throw_ref_legacy_catch_all
      | CATCH x is =>
        cases f : fieldsOf z a x with
        | some vs => obtain ⟨e, t, he, ht, s, rfl⟩ := fieldsOf_eq f; simpa [thrownTo, f, valueCode, Around.wrap] using Redex.throw_ref_legacy_catch (instrs := is) (clause's := cs) (n := n) he ht s rfl
        | none =>
          simp only [thrownTo, f]
          refine .throw_ref_legacy_next fun h => ?_
          cases h with
          | throw_ref_legacy_catch he ht s e => rw [fieldsOf_some he ht s] at f; cases f

theorem values_take_drop (vs : List Val) (n : Nat) : valueCode vs = valueCode (vs.take n) ++ valueCode (vs.drop n) := by rw [← List.map_append, List.take_append_drop]

/-- What leaves a block has a rule. -/
theorem rule_of_exit (b : Around) (h : exitOf z b L = some out) : Redex H P z [] (b.wrap L) z out := by
  rw [front_eq L]
  generalize hf : front L = f at h ⊢
  obtain ⟨vs, m⟩ := f
  simp only [exitOf, hf] at h
  split at h <;> rename_i heq <;> (try cases heq)
  · cases h; cases b <;> simp only [List.append_nil] <;> constructor
  · rename_i l is
    cases b with
    | label n again =>
      simp only at h
      split at h
      · split at h
        · next l0 le =>
          cases h
          rw [values_take_drop vs (vs.length - n)]
          simpa [valueCode, Around.wrap] using Redex.br_label_zero (H := H) (P := P) (z := z) (n := n) (instr's := again) (val's := vs.take (vs.length - n)) (vals := vs.drop (vs.length - n)) (instrs := is) (by simp; omega) l0
        · cases h
      · next pos =>
        obtain ⟨k, e, rfl⟩ := Option.map_eq_some_iff.mp h
        simpa [valueCode, Around.wrap] using Redex.br_label_succ (H := H) (P := P) (z := z) (n := n) (instr's := again) (vals := vs) (instrs := is) (by omega) (by omega) e
    | handler => cases h; simpa [valueCode, Around.wrap] using Redex.br_handler (H := H) (P := P) (z := z) (vals := vs) (instrs := is)
    | legacy => cases h; simpa [valueCode, Around.wrap] using Redex.br_legacy (H := H) (P := P) (z := z) (vals := vs) (instrs := is)
    | delegate => cases h; simpa [valueCode, Around.wrap] using Redex.br_delegate (H := H) (P := P) (z := z) (vals := vs) (instrs := is)
    | caught => cases h; simpa [valueCode, Around.wrap] using Redex.br_caught (H := H) (P := P) (z := z) (vals := vs) (instrs := is)
  · rename_i is
    cases h
    cases b
    · simpa [valueCode, Around.wrap] using Redex.return_label (H := H) (P := P) (z := z) (vals := vs) (instrs := is)
    · simpa [valueCode, Around.wrap] using Redex.return_handler (H := H) (P := P) (z := z) (vals := vs) (instrs := is)
    · simpa [valueCode, Around.wrap] using Redex.return_legacy (H := H) (P := P) (z := z) (vals := vs) (instrs := is)
    · simpa [valueCode, Around.wrap] using Redex.return_delegate (H := H) (P := P) (z := z) (vals := vs) (instrs := is)
    · simpa [valueCode, Around.wrap] using Redex.return_caught (H := H) (P := P) (z := z) (vals := vs) (instrs := is)
  · rename_i yy is
    cases h
    cases b
    · simpa [valueCode, Around.wrap] using Redex.return_call_ref_label (H := H) (P := P) (z := z) (vals := vs) (instrs := is)
    · simpa [valueCode, Around.wrap] using Redex.return_call_ref_handler (H := H) (P := P) (z := z) (vals := vs) (instrs := is)
    · simpa [valueCode, Around.wrap] using Redex.return_call_ref_legacy (H := H) (P := P) (z := z) (vals := vs) (instrs := is)
    · simpa [valueCode, Around.wrap] using Redex.return_call_ref_delegate (H := H) (P := P) (z := z) (vals := vs) (instrs := is)
    · simpa [valueCode, Around.wrap] using Redex.return_call_ref_caught (H := H) (P := P) (z := z) (vals := vs) (instrs := is)
  · cases h; cases b <;> constructor
  · cases h; exact rule_of_thrown b _
  · rename_i a k
    cases b with
    | label n again =>
      cases h
      by_cases k0 : k = 0
      · subst k0; exact .delegating_label_zero z
      · simp only [k0, ite_false]; exact .delegating_label_succ z (Nat.pos_of_ne_zero k0) (Nat.pos_of_ne_zero k0)
    | _ => cases h; constructor
  · simp at h

/-- **What leaves a block** whose instructions have no step: that, and nothing else. -/
theorem goes_out (b : Around) (halts : ∀ d, ¬ Spec.Step H P ⟨z, L⟩ d) (quiet : Quiet L) (h : exitOf z b L = some out) (us : List Val) (is : List Instr) :
    Goes H P ⟨z, valueCode us ++ b.wrap L :: is⟩ ⟨z, valueCode us ++ (out ++ is)⟩ := by
  refine .one (quiet_wrap b quiet) ((step_at (b.no_value L)).mpr (.rule (vs := []) (by simp) (rule_of_exit b h))) fun ⟨z', o⟩ s => ?_
  cases (step_at (b.no_value L)).mp s with
  | rule e r =>
    obtain ⟨rfl, rfl, h'⟩ := exit_of_rule b halts (fun _ a l' _ => quiet a 0 l') r
    rw [h] at h'; cases h'
    simp [e]
  | trap e => cases b <;> cases e
  | exception e => cases b <;> simp [Around.wrap] at e

/-- Where nothing leaves it, a block has no step either, as long as no exception of it goes out again. -/
theorem wrap_waits (b : Around) (halts : ∀ d, ¬ Spec.Step H P ⟨z, L⟩ d) (own : ∀ n a l', b = .caught n a → ¬ Spec.Rethrow a 0 L l') (h : exitOf z b L = none) : ∀ d, ¬ Spec.Step H P ⟨z, valueCode us ++ b.wrap L :: is⟩ d := by
  rintro ⟨z', o⟩ s
  cases (step_at (b.no_value L)).mp s with
  | rule e r => rw [(exit_of_rule b halts own r).2.2] at h; cases h
  | trap e => cases b <;> cases e
  | exception e => cases b <;> simp [Around.wrap] at e

theorem wrap_halts (b : Around) (halts : ∀ d, ¬ Spec.Step H P ⟨z, L⟩ d) (quiet : Quiet L) (h : exitOf z b L = none) : ∀ d, ¬ Spec.Step H P ⟨z, valueCode us ++ b.wrap L :: is⟩ d := wrap_waits b halts (fun _ a l' _ => quiet a 0 l') h

/-! ## Out of a function -/

/-- How many arguments a call of the function at an address takes. -/
inductive Takes (s : Store) (a : FuncAddr) (n : Nat) : Prop where
  | mk {f : FuncInst} {ts us : List ValType} : s.FUNCS[a]? = some f → Spec.Expand f.TYPE (.FUNC ts us) → ts.length = n → Takes s a n

/-- What leaves a function with so many results whose instructions have no step. -/
inductive Leave (s : Store) (n : Nat) : List Instr → List Instr → Prop where
  | values {vs : List Val} : vs.length = n → Leave s n (valueCode vs) (valueCode vs)
  | return_ {vs : List Val} {is : List Instr} : n ≤ vs.length → Leave s n (valueCode vs ++ .RETURN :: is) (valueCode (vs.drop (vs.length - n)))
  | call {vs : List Val} {a : FuncAddr} {k : Nat} {yy : TypeUse} {is : List Instr} : Takes s a k → k ≤ vs.length →
      Leave s n (valueCode (vs ++ [.REF_FUNC_ADDR a]) ++ .RETURN_CALL_REF yy :: is) (valueCode (vs.drop (vs.length - k)) ++ [.REF_FUNC_ADDR a, .CALL_REF yy])
  | null {vs : List Val} {yy : TypeUse} {is : List Instr} : Leave s n (valueCode (vs ++ [.REF_NULL_ADDR]) ++ .RETURN_CALL_REF yy :: is) [.TRAP]
  | trap : Leave s n [.TRAP] [.TRAP]
  | exception {a : ExnAddr} : Leave s n (thrown a) (thrown a)

theorem leave_of_rule {n : Nat} {f : Frame} (no : ∀ d, ¬ Spec.Step H P ⟨⟨z.store, f⟩, L⟩ d) (h : Redex H P z vs (.FRAME n f L) z' out) : vs = [] ∧ z' = z ∧ Leave z.store n L out := by
  cases h
  case frame_vals e => exact ⟨rfl, rfl, .values e⟩
  case return_frame ws vs is e =>
    refine ⟨rfl, rfl, ?_⟩
    have := Leave.return_ (s := z.store) (n := n) (vs := ws ++ vs) (is := is) (by simp; omega)
    rw [← e] at this ⊢
    simpa [last_of] using this
  case return_call_ref_frame_null vs yy is => exact ⟨rfl, rfl, by simpa [Val.toInstr] using Leave.null (s := z.store) (n := n) (vs := vs) (yy := yy) (is := is)⟩
  case return_call_ref_frame_addr ws k vs a yy is ts m us fi e1 e2 e3 e4 e5 =>
    refine ⟨rfl, rfl, ?_⟩
    have := Leave.call (s := z.store) (n := n) (vs := ws ++ vs) (yy := yy) (is := is) (k := vs.length) (.mk ‹_› ‹Spec.Expand _ _› (by omega)) (by simp)
    simpa [last_of, Val.toInstr] using this
  case trap_frame => exact ⟨rfl, rfl, .trap⟩
  case throw_ref_frame => exact ⟨rfl, rfl, .exception⟩
  case ctxt_frame s => exact (no _ s).elim

theorem rule_of_leave {n : Nat} {f : Frame} (h : Leave z.store n L out) : Redex H P z [] (.FRAME n f L) z out := by
  cases h with
  | values e => exact .frame_vals z e
  | @return_ vs is le =>
    rw [values_take_drop vs (vs.length - n)]
    simpa using Redex.return_frame (H := H) (P := P) (z := z) (n := n) (f := f) (val's := vs.take (vs.length - n)) (vals := vs.drop (vs.length - n)) (instrs := is) (by simp; omega)
  | @call vs a k yy is t le =>
    obtain ⟨e, x, k_⟩ := t
    have := Redex.return_call_ref_frame_addr (H := H) (P := P) (z := z) (k := n) (f := f) (val's := vs.take (vs.length - k)) (vals := vs.drop (vs.length - k)) (yy := yy) (instrs := is) (by simp; omega) e k_ rfl x
    rw [← List.map_append, List.take_append_drop] at this
    simpa [Val.toInstr] using this
  | @null vs yy is => simpa [Val.toInstr] using Redex.return_call_ref_frame_null (H := H) (P := P) (z := z) (k := n) (f := f) (vals := vs) (yy := yy) (instrs := is)
  | trap => exact .trap_frame z
  | exception => exact .throw_ref_frame

/-- What leaves a function is one thing. -/
theorem leave_unique {s : Store} {n : Nat} {o o' : List Instr} (h : Leave s n L o) (k : Leave s n L o') (same : ∀ {a m m'}, Takes s a m → Takes s a m' → m = m') : o = o' := by
  cases h with
  | @values vs e =>
    generalize m : valueCode vs = L at k
    cases k with
    | values => rfl
    | return_ => exact (values_ne rfl m).elim
    | call => exact (values_ne rfl m).elim
    | null => exact (values_ne rfl m).elim
    | trap => exact (values_ne (vs := []) (js := []) (j := .TRAP) rfl m).elim
    | exception => exact (values_ne (vs := [.REF_EXN_ADDR _]) (js := []) (j := .THROW_REF) rfl m).elim
  | return_ le =>
    generalize m : valueCode _ ++ _ :: _ = L at k
    cases k with
    | values => exact (values_ne rfl m.symm).elim
    | return_ => obtain ⟨rfl, -, rfl⟩ := first_unique rfl rfl m; rfl
    | call => cases (first_unique rfl rfl m).2.1
    | null => cases (first_unique rfl rfl m).2.1
    | trap => cases (first_unique (vs := []) (js := []) (j := .TRAP) rfl rfl m).2.1
    | exception => cases (first_unique (vs := [.REF_EXN_ADDR _]) (js := []) (j := .THROW_REF) rfl rfl m).2.1
  | @call vs a n' yy is t le =>
    generalize m : valueCode (vs ++ [.REF_FUNC_ADDR a]) ++ .RETURN_CALL_REF yy :: is = L at k
    cases k with
    | values => exact (values_ne rfl m.symm).elim
    | return_ => cases (first_unique rfl rfl m).2.1
    | @call ws b k' yy' js t' =>
      obtain ⟨e, i, -⟩ := first_unique rfl rfl m
      obtain ⟨e₁, e₂⟩ := List.append_inj' e rfl
      cases e₁; cases e₂; cases i
      rw [same t t']
    | null => have := (first_unique rfl rfl m).1; have := congrArg List.getLast? this; simp at this
    | trap => cases (first_unique (vs := []) (js := []) (j := .TRAP) rfl rfl m).2.1
    | exception => cases (first_unique (vs := [.REF_EXN_ADDR _]) (js := []) (j := .THROW_REF) rfl rfl m).2.1
  | null =>
    generalize m : valueCode _ ++ _ :: _ = L at k
    cases k with
    | values => exact (values_ne rfl m.symm).elim
    | return_ => cases (first_unique rfl rfl m).2.1
    | call => have := (first_unique rfl rfl m).1; have := congrArg List.getLast? this; simp at this
    | null => rfl
    | trap => cases (first_unique (vs := []) (js := []) (j := .TRAP) rfl rfl m).2.1
    | exception => cases (first_unique (vs := [.REF_EXN_ADDR _]) (js := []) (j := .THROW_REF) rfl rfl m).2.1
  | trap =>
    generalize m : [Instr.TRAP] = L at k
    cases k with
    | values => exact (values_ne (vs := []) (js := []) (j := .TRAP) rfl m.symm).elim
    | return_ => cases (first_unique (us := []) (is := []) (i := .TRAP) rfl rfl m).2.1
    | call => cases (first_unique (us := []) (is := []) (i := .TRAP) rfl rfl m).2.1
    | null => cases (first_unique (us := []) (is := []) (i := .TRAP) rfl rfl m).2.1
    | trap => rfl
    | exception => cases m
  | @exception a =>
    generalize m : thrown a = L at k
    cases k with
    | values => exact (values_ne (vs := [.REF_EXN_ADDR _]) (js := []) (j := .THROW_REF) rfl m.symm).elim
    | return_ => cases (first_unique (us := [.REF_EXN_ADDR _]) (is := []) (i := .THROW_REF) rfl rfl m).2.1
    | call => cases (first_unique (us := [.REF_EXN_ADDR _]) (is := []) (i := .THROW_REF) rfl rfl m).2.1
    | null => cases (first_unique (us := [.REF_EXN_ADDR _]) (is := []) (i := .THROW_REF) rfl rfl m).2.1
    | trap => cases m
    | exception => cases m; rfl

theorem expand_one {d : DefType} {a b : CompType} (h : Spec.Expand d a) (k : Spec.Expand d b) : a = b := by
  cases h with | mk h => cases k with | mk k => cases h.symm.trans k; rfl

theorem takes_unique {s : Store} {a : FuncAddr} {m m' : Nat} (h : Takes s a m) (k : Takes s a m') : m = m' := by
  obtain ⟨e, x, rfl⟩ := h
  obtain ⟨e', x', rfl⟩ := k
  cases e.symm.trans e'
  cases expand_one x x'; rfl

/-- **What leaves a function** whose instructions have no step: that, and nothing else. -/
theorem goes_back {n : Nat} {f : Frame} (halts : ∀ d, ¬ Spec.Step H P ⟨⟨z.store, f⟩, L⟩ d) (h : Leave z.store n L out) (us : List Val) (is : List Instr) :
    Goes H P ⟨z, valueCode us ++ .FRAME n f L :: is⟩ ⟨z, valueCode us ++ (out ++ is)⟩ := by
  refine .one quiet_frame ((step_at rfl).mpr (.rule (vs := []) (by simp) (rule_of_leave h))) fun ⟨z', o⟩ s => ?_
  cases (step_at rfl).mp s with
  | rule e r =>
    obtain ⟨rfl, rfl, h'⟩ := leave_of_rule halts r
    cases leave_unique h h' takes_unique
    simp [e]
  | trap e => cases e
  | exception e => simp at e

/-- Where nothing leaves it, a function has no step either. -/
theorem frame_halts {n : Nat} {f : Frame} (halts : ∀ d, ¬ Spec.Step H P ⟨⟨z.store, f⟩, L⟩ d) (h : ∀ out, ¬ Leave z.store n L out) : ∀ d, ¬ Spec.Step H P ⟨z, valueCode us ++ .FRAME n f L :: is⟩ d := by
  rintro ⟨z', o⟩ s
  cases (step_at rfl).mp s with
  | rule e r => exact h _ (leave_of_rule halts r).2.2
  | trap e => cases e
  | exception e => simp at e

/-! ## What is beside a trap or an exception -/

theorem quiet_leaves (l : Leaves L) (us : List Val) (is : List Instr) : Quiet (valueCode us ++ (L ++ is)) := by
  have block {b : Around} {m : List Instr} {i : Instr} (e : i = .TRAP ∨ i = .THROW_REF ∨ ∃ k, i = .DELEGATING k) : i ≠ b.wrap m := by
    rcases e with rfl | rfl | ⟨k, rfl⟩ <;> cases b <;> simp [Around.wrap]
  rcases l with rfl | ⟨a, rfl⟩ | ⟨a, k, rfl⟩
  · exact quiet_at rfl (by simp) fun b m => block (.inl rfl)
  · rw [show valueCode us ++ ([.REF_EXN_ADDR a, .THROW_REF] ++ is) = valueCode (us ++ [.REF_EXN_ADDR a]) ++ .THROW_REF :: is by simp [Val.toInstr]]
    exact quiet_at rfl (by simp) fun b m => block (.inr (.inl rfl))
  · rw [show valueCode us ++ ([.REF_EXN_ADDR a, .DELEGATING k] ++ is) = valueCode (us ++ [.REF_EXN_ADDR a]) ++ .DELEGATING k :: is by simp [Val.toInstr]]
    exact quiet_at rfl (by simp) fun b m => block (.inr (.inr ⟨k, rfl⟩))

/-- A step beside a trap or an exception on its way takes some of what is there away. -/
theorem leaves_step (l : Leaves L) {us : List Val} {is : List Instr} {d : Config} (h : Spec.Step H P ⟨z, valueCode us ++ (L ++ is)⟩ d) :
    ∃ ws vs ks js, us = ws ++ vs ∧ is = ks ++ js ∧ (vs ≠ [] ∨ ks ≠ []) ∧ d = ⟨z, valueCode ws ++ (L ++ js)⟩ := by
  obtain ⟨z', out⟩ := d
  rcases l with rfl | ⟨a, rfl⟩ | ⟨a, k, rfl⟩
  · cases (step_at (i := .TRAP) rfl).mp h with
    | rule e r => cases r
    | trap _ e e' some_ => exact ⟨_, _, _, _, e, e', some_, rfl⟩
    | exception e => simp at e
  · have h : Spec.Step H P ⟨z, valueCode (us ++ [.REF_EXN_ADDR a]) ++ .THROW_REF :: is⟩ ⟨z', out⟩ := by simpa [Val.toInstr] using h
    cases (step_at rfl).mp h with
    | @rule ws vs _ _ e r => cases r; have := congrArg List.getLast? e; simp at this
    | trap e => cases e
    | exception _ e e' some_ => obtain ⟨e₁, e₂⟩ := List.append_inj' e rfl; cases e₂; exact ⟨_, _, _, _, e₁, e', some_, rfl⟩
  · have h : Spec.Step H P ⟨z, valueCode (us ++ [.REF_EXN_ADDR a]) ++ .DELEGATING k :: is⟩ ⟨z', out⟩ := by simpa [Val.toInstr] using h
    cases (step_at rfl).mp h with
    | rule e r => cases r
    | trap e => cases e
    | exception _ e e' some_ => obtain ⟨e₁, e₂⟩ := List.append_inj' e rfl; cases e₂; exact ⟨_, _, _, _, e₁, e', some_, rfl⟩

/-- **Beside a trap or an exception on its way** nothing stays. -/
theorem leaves_rest (l : Leaves L) (us : List Val) (is : List Instr) : Goes H P ⟨z, valueCode us ++ (L ++ is)⟩ ⟨z, L⟩ := by
  generalize size : us.length + is.length = n
  induction n using Nat.strongRecOn generalizing us is with
  | ind n ih =>
    by_cases some_ : us ≠ [] ∨ is ≠ []
    · refine .on (quiet_leaves l us is) ⟨_, InList.step (by simpa using InList.leaves (H := H) (P := P) (z := z) (ws := []) (js := []) l some_)⟩ fun d s => ?_
      obtain ⟨ws, vs, ks, js, rfl, rfl, less, rfl⟩ := leaves_step l s
      refine ih (ws.length + js.length) ?_ ws js rfl
      have : 0 < vs.length + ks.length := by
        rcases less with h | h
        · have := List.length_pos_iff.mpr h; omega
        · have := List.length_pos_iff.mpr h; omega
      simp at size; omega
    · obtain ⟨rfl, rfl⟩ : us = [] ∧ is = [] := by simpa [not_or] using some_
      simpa using .here

end Wasm.Steps
