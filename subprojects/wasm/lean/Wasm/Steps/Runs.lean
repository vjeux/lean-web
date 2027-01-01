import Wasm.Steps.Kept

/-!
# Whole runs

A run of the machine goes from step to step. Where the specification leaves something open it takes one of the results, and where a function of the host is called it goes on with what that gives. It ends with values, a trap or an
exception exactly where a run of the source's relation does, in the same store (spec 016 FR16).
-/

namespace Wasm.Machine

open Steps Types Validation

variable {H : Host} {P : Profile}

/-- The instructions that a result of the host is for the machine: its values are on the stack, and a trap or an exception comes next. -/
inductive Answers (c : Config) : Result → Config → Prop where
  | values (vs : List Val) : Answers c (.VALS vs) (answered c vs)
  | exception (a : ExnAddr) : Answers c (.REF_EXN_ADDR_THROW_REF a) { c with frame := { c.frame with code := .REF_EXN_ADDR a :: .THROW_REF :: c.frame.code } }

/-- **A run of the machine to its end**, with a host that does what the relation `H` says. What the host leaves of the store has to be a store of the machine that is as good as the one before. -/
inductive Comes (H : Host) (P : Profile) : Config → Store → Outcome → Prop where
  | done {c : Config} {s : Store} {o : Outcome} : next P c = .done s o → Comes H P c s o
  | step {c c' : Config} {s : Store} {o : Outcome} : next P c = .step c' → Comes H P c' s o → Comes H P c s o
  | ask {c c' : Config} {cs : Results Config} {s : Store} {o : Outcome} : next P c = .ask cs → cs.Has c' → Comes H P c' s o → Comes H P c s o
  /-- The host gives values or an exception. -/
  | host {c d d' : Config} {name : String} {arguments : List Val} {s s' : Store} {r : Result} {o : Outcome} : next P c = .host name arguments d → H.hostcall (.HOSTFUNC name) d.store.spec arguments (.RES s'.spec r) → StoreKept s' →
      Answers { d with store := s' } r d' → Comes H P d' s o → Comes H P c s o
  /-- It traps. -/
  | trap {c d : Config} {name : String} {arguments : List Val} {s' : Store} {why : Trap} : next P c = .host name arguments d → H.hostcall (.HOSTFUNC name) d.store.spec arguments (.RES s'.spec .TRAP) → StoreKept s' → Comes H P c s' (.trap why)

/-- What the source has where a run ends so. -/
def Outcome.code : Outcome → List Instr
  | .values vs => valueCode vs
  | .trap _ => [.TRAP]
  | .exception a => thrown a
  | .exhausted _ _ => []

/-- A machine without limits of its own. -/
structure Unlimited (P : Profile) : Prop where
  frames : P.frames = none
  most : P.most = none
  pages : P.pages = none
  entries : P.entries = none

theorem Unlimited.allowed (u : Unlimited P) (d : Limit.Execution) : P.allowed d = none := by
  unfold Profile.allowed
  cases d with
  | frames => exact u.frames
  | _ => simp only [u.most, Option.bind_none]

theorem Profile.unlimited_is (P : Profile) : Unlimited P.unlimited := ⟨rfl, rfl, rfl, rfl⟩

/-- The source's runs, with how many steps they have. -/
inductive Path (H : Host) (P : Choices) : Nat → Wasm.Config → Wasm.Config → Prop where
  | here {C : Wasm.Config} : Path H P 0 C C
  | on {n : Nat} {C D E : Wasm.Config} : Spec.Step H P C D → Path H P n D E → Path H P (n + 1) C E

theorem Path.steps {P : Choices} {n : Nat} {C D : Wasm.Config} (h : Path H P n C D) : Spec.Steps H P C D := by
  induction h with
  | here => exact .refl
  | on s _ ih => exact .trans s ih

theorem path_of {P : Choices} {C D : Wasm.Config} (h : Spec.Steps H P C D) : ∃ n, Path H P n C D := by
  induction h with
  | refl => exact ⟨0, .here⟩
  | trans s _ ih => obtain ⟨n, p⟩ := ih; exact ⟨n + 1, .on s p⟩

theorem steps_trans {P : Choices} {C D E : Wasm.Config} (h : Spec.Steps H P C D) (k : Spec.Steps H P D E) : Spec.Steps H P C E := by
  induction h with
  | refl => exact k
  | trans s _ ih => exact .trans s (ih k)

/-- No step goes on from here. -/
def Halted (H : Host) (P : Choices) (D : Wasm.Config) : Prop := ∀ E, ¬ Spec.Step H P D E

/-- A run to its end goes through what every run goes through, and is not longer from there. -/
theorem must_rest {P : Choices} {C D E : Wasm.Config} (h : Must H P C D) : ∀ {n : Nat}, Path H P n C E → Halted H P E → ∃ m, m ≤ n ∧ Path H P m D E := by
  induction h with
  | here => exact fun p _ => ⟨_, Nat.le_refl _, p⟩
  | on some_ _ ih =>
    intro n p halted
    cases p with
    | here => obtain ⟨e, s⟩ := some_; exact (halted e s).elim
    | on s p => obtain ⟨m, le, q⟩ := ih _ s p halted; exact ⟨m, Nat.le_succ_of_le le, q⟩

theorem gets_rest {P : Choices} {C D E : Wasm.Config} (h : Gets H P C D) {n : Nat} (p : Path H P n C E) (halted : Halted H P E) : ∃ m, m < n ∧ Path H P m D E := by
  cases p with
  | here => obtain ⟨e, s⟩ := h.1; exact (halted e s).elim
  | on s p => obtain ⟨m, le, q⟩ := must_rest (h.2 _ s) p halted; exact ⟨m, Nat.lt_succ_of_le le, q⟩

theorem path_halted {P : Choices} {n : Nat} {C D : Wasm.Config} (p : Path H P n C D) (halted : Halted H P C) : D = C := by
  cases p with
  | here => rfl
  | on s _ => exact (halted _ s).elim

/-- Nothing ends a run early on such a machine. -/
theorem Unlimited.next (u : Unlimited P) (c : Config) : next P c = advance P c := by
  unfold Machine.next Profile.over
  simp only [u.most, Option.bind_none]

/-! ## What runs end with -/

theorem code_result (o : Outcome) (no : ∀ d most, o ≠ .exhausted d most) : IsResult o.code := by
  cases o with
  | values vs => exact .inl ⟨vs, rfl⟩
  | trap why => exact .inr (.inl rfl)
  | exception a => exact .inr (.inr ⟨a, rfl⟩)
  | exhausted d most => exact (no d most rfl).elim

/-! ## Where the host is called -/

theorem firm_call (args : List Val) (a : FuncAddr) (yy : TypeUse) : Firm (valueCode args ++ [.REF_FUNC_ADDR a, .CALL_REF yy]) := ⟨args ++ [.REF_FUNC_ADDR a], .CALL_REF yy, [], by simp [valueCode, Val.toInstr], rfl⟩

theorem Firm.around {l : List Instr} (us : List Val) (is : List Instr) : Firm l → Firm (valueCode us ++ (l ++ is)) := fun ⟨vs, i, js, e, solid⟩ => ⟨us ++ vs, i, js ++ is, by rw [e]; simp [valueCode], solid⟩

/-- Where no result stands in the innermost function, the whole is none. -/
theorem firm_no_result {s : Wasm.Store} : ∀ (gs : List Frame) {n : Nat} {f : Wasm.Frame} {l : List Instr}, Firm l → ¬ IsResult (inCallers s n f gs l).instrs
  | [], _, _, _, ⟨_, _, _, e, solid⟩ => by subst e; exact solid_no_result solid
  | g :: gs, n, f, l, _ => firm_no_result gs (firm_blocks g.blocks (Firm.around g.vals.reverse g.code ⟨[], .FRAME n f [.LABEL n [] l], [], rfl, rfl⟩))

/-- The host's answer, as the source has it, is one of the machine. -/
theorem answer_spec {d d' : Config} {r : Result} (h : Answers d r d') : d'.spec = d.before d.store.spec (Spec.lift_result r) := by
  cases h with
  | values vs =>
    show inCallers _ _ _ _ (inBlocks d.frame.blocks (valueCode (vs.reverse ++ d.frame.vals).reverse ++ d.frame.code)) = inCallers _ _ _ _ (inBlocks d.frame.blocks (valueCode d.frame.vals.reverse ++ (valueCode vs ++ d.frame.code)))
    simp [valueCode]; rfl
  | exception a => rfl

theorem answer_kept {d d' : Config} {r : Result} (k : Kept d) (h : Answers d r d') : Kept d' := by
  cases h with
  | values vs => exact k.put _
  | exception a => exact ⟨k.store, ⟨k.frame.home, k.frame.blocks, code_cons (runs_value (.REF_EXN_ADDR a)) (code_cons (runs_written trivial trivial) k.frame.code)⟩, k.callers, k.deep⟩

/-- A trap of the host goes out of everything. -/
theorem host_trap {P : Choices} (d : Config) : ∃ f, Must H P (d.before d.store.spec [.TRAP]) ⟨⟨d.store.spec, f⟩, [.TRAP]⟩ := by
  obtain ⟨f, g⟩ := config_traps (H := H) (P := P) d
  exact ⟨f, (Goes.trans (goes_inCallers (goes_inBlocks (leaves_rest (.inl rfl) d.frame.vals.reverse d.frame.code))) g).must⟩

/-! ## Both directions -/

/-- **Each run of the machine is one of the source.** -/
theorem run_sound (u : Unlimited P) {c : Config} {s : Store} {o : Outcome} (h : Comes H P c s o) (k : Kept c) : (∀ d most, o ≠ .exhausted d most) ∧ ∃ f, Spec.Steps H P.choices c.spec ⟨⟨s.spec, f⟩, o.code⟩ := by
  induction h with
  | @done c s o e =>
    have := step_spec (H := H) (P := P) k.sound ⟨u.pages, u.entries⟩ k.next_runs
    have keeps := next_keeps (P := P) k
    rw [e] at this keeps
    refine ⟨fun d most h => absurd ((u.allowed d).symm.trans (keeps.2 d most h)) (by simp), ?_⟩
    cases o with
    | values vs =>
      obtain ⟨e₁, e₂⟩ := this
      refine ⟨c.spec.state.frame, ?_⟩
      rw [← e₁]
      show Spec.Steps H P.choices c.spec ⟨c.spec.state, valueCode vs⟩
      rw [← e₂]; exact .refl
    | trap why => obtain ⟨f, m⟩ := this; exact ⟨f, m.steps⟩
    | exception a => obtain ⟨f, m⟩ := this; exact ⟨f, m.steps⟩
    | exhausted d most => exact absurd ((u.allowed d).symm.trans (keeps.2 d most rfl)) (by simp)
  | @step c c' s o e _ ih =>
    have := step_spec (H := H) (P := P) k.sound ⟨u.pages, u.entries⟩ k.next_runs
    have keeps := next_keeps (P := P) k
    rw [e] at this keeps
    obtain ⟨no, f, r⟩ := ih keeps
    exact ⟨no, f, steps_trans (Must.steps this) r⟩
  | @ask c c' cs s o e has _ ih =>
    have := step_spec (H := H) (P := P) k.sound ⟨u.pages, u.entries⟩ k.next_runs
    have keeps := next_keeps (P := P) k
    rw [e] at this keeps
    obtain ⟨no, f, r⟩ := ih (keeps _ has)
    exact ⟨no, f, .trans ((this.1 _).mpr ⟨c', has, rfl⟩) r⟩
  | @host c d d' name args s s' r o e called good answers _ ih =>
    have := step_spec (H := H) (P := P) k.sound ⟨u.pages, u.entries⟩ k.next_runs
    have keeps := next_keeps (P := P) k
    rw [e] at this keeps
    have kept : Kept { d with store := s' } := Kept.withStore keeps good
    obtain ⟨no, f, run⟩ := ih (answer_kept kept answers)
    obtain ⟨a, yy, m, steps⟩ := this
    refine ⟨no, f, steps_trans m.steps (.trans ((steps _).mpr (.inl ⟨s'.spec, r, called, rfl⟩)) ?_)⟩
    rw [answer_spec answers] at run; exact run
  | @trap c d name args s' why e called good =>
    have := step_spec (H := H) (P := P) k.sound ⟨u.pages, u.entries⟩ k.next_runs
    rw [e] at this
    obtain ⟨a, yy, m, steps⟩ := this
    obtain ⟨f, out⟩ := host_trap (H := H) (P := P.choices) { d with store := s' }
    exact ⟨by simp, f, steps_trans m.steps (.trans ((steps _).mpr (.inl ⟨s'.spec, .TRAP, called, rfl⟩)) out.steps)⟩

/-! ## The other direction -/

/-- What the host leaves is a store of the machine, as good as the one before. -/
def GoodHost (H : Host) : Prop := ∀ (name : String) (s : Store) (args : List Val) (s' : Wasm.Store) (r : Result), StoreKept s → H.hostcall (.HOSTFUNC name) s.spec args (.RES s' r) → ∃ t : Store, s' = t.spec ∧ StoreKept t

/-- How many values stand at the front of the code. The machine takes them without a step of the source. -/
def valuesFirst (c : Config) : Nat := (front c.frame.code).1.length

/-- A call that doesn't come back can be made again and again, and a run to an end goes on from it by another step at last. -/
theorem out_of_loop {P : Choices} {C E : Wasm.Config} (other : C ≠ E) : ∀ {n : Nat}, Path H P n C E → ∃ D m, Spec.Step H P C D ∧ D ≠ C ∧ m < n ∧ Path H P m D E
  | 0, p => by cases p; exact (other rfl).elim
  | n + 1, p => by
    cases p with
    | @on _ _ D _ s p =>
      by_cases same : D = C
      · subst same
        obtain ⟨D', m, s', no, less, q⟩ := out_of_loop other p
        exact ⟨D', m, s', no, Nat.lt_succ_of_lt less, q⟩
      · exact ⟨D, n, s, same, Nat.lt_succ_self n, p⟩

/-- **Each run of the source to an end is one of the machine**, to the same end in the same store. -/
theorem run_complete (u : Unlimited P) (good : GoodHost H) : ∀ (n m : Nat) {c : Config} {E : Wasm.Config}, valuesFirst c = m → Kept c → Path H P.choices n c.spec E → IsResult E.instrs →
    ∃ s o, Comes H P c s o ∧ E.state.store = s.spec ∧ E.instrs = o.code := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n steps =>
    intro m
    induction m using Nat.strongRecOn with
    | ind m values =>
      intro c E first k p result
      have halted : Halted H P.choices E := Wasm.Machine.result_halts result
      have keeps := next_keeps (P := P) k
      -- A step without a value at the front is at least one of the source.
      have says := step_spec (H := H) (P := P) k.sound ⟨u.pages, u.entries⟩ k.next_runs
      cases e : next P c with
      | step c' =>
        rw [e] at keeps says
        by_cases h : ∀ i is, c.frame.code = i :: is → value? i = none
        · have gets := step_goes (H := H) (P := P) k.sound ⟨u.pages, u.entries⟩ fun i is e => ⟨k.next_runs i is e, h i is e⟩
          rw [e] at gets
          obtain ⟨n', less, q⟩ := gets_rest gets p halted
          obtain ⟨s, o, run, same⟩ := steps n' less _ rfl keeps q result
          exact ⟨s, o, .step e run, same⟩
        · obtain ⟨n', le, q⟩ := must_rest says p halted
          -- One value less at the front.
          have fewer : valuesFirst c' < m := by
            obtain ⟨i, v, is, code, hv⟩ : ∃ i v is, c.frame.code = i :: is ∧ value? i = some v := by
              cases code : c.frame.code with
              | nil => exact (h fun _ _ e => by rw [code] at e; cases e).elim
              | cons i is =>
                cases hv : value? i with
                | some v => exact ⟨i, v, is, rfl, hv⟩
                | none => exact (h fun j js e' => by rw [code] at e'; cases e'; exact hv).elim
            obtain rfl := value?_some hv
            have : advance P c = .step ({ c with frame := { c.frame with code := is } }.put (v :: c.frame.vals)) := by
              unfold advance
              simp only
              rw [code]
              simp only
              rw [exec_value]
            rw [u.next, this] at e
            cases e
            rw [← first]
            show (front is).1.length < (front c.frame.code).1.length
            rw [code, front_value]; exact Nat.lt_succ_self _
          rcases Nat.lt_or_eq_of_le le with less | rfl
          · obtain ⟨s, o, run, same⟩ := steps n' less _ rfl keeps q result
            exact ⟨s, o, .step e run, same⟩
          · obtain ⟨s, o, run, same⟩ := values _ fewer rfl keeps q result
            exact ⟨s, o, .step e run, same⟩
      | ask cs =>
        rw [e] at keeps says
        cases p with
        | here => exact (says.2 result).elim
        | on st p =>
          obtain ⟨c', has, rfl⟩ := (says.1 _).mp st
          obtain ⟨s, o, run, same⟩ := steps _ (Nat.lt_succ_self _) _ rfl (keeps _ has) p result
          exact ⟨s, o, .ask e has run, same⟩
      | host name args d =>
        rw [e] at keeps says
        obtain ⟨a, yy, m', each⟩ := says
        obtain ⟨n', le, q⟩ := must_rest m' p halted
        have open_ : ¬ IsResult (d.before d.store.spec (valueCode args ++ [.REF_FUNC_ADDR a, .CALL_REF yy])).instrs := firm_no_result d.callers (firm_blocks d.frame.blocks (Firm.around _ _ (firm_call args a yy)))
        obtain ⟨D, l, st, other, less, q⟩ := out_of_loop (fun e => open_ (by rw [e]; exact result)) q
        have less : l < n := Nat.lt_of_lt_of_le less le
        rcases (each _).mp st with ⟨s', r, called, rfl⟩ | ⟨_, rfl⟩
        · obtain ⟨t, rfl, kept⟩ := good name d.store args s' r keeps.store called
          cases r with
          | VALS vs =>
            have answers : Answers { d with store := t } (.VALS vs) (answered { d with store := t } vs) := .values vs
            have q : Path H P.choices l (answered { d with store := t } vs).spec E := by rw [answer_spec answers]; exact q
            obtain ⟨s, o, run, same⟩ := steps l less _ rfl (answer_kept (Kept.withStore keeps kept) answers) q result
            exact ⟨s, o, .host e called kept answers run, same⟩
          | REF_EXN_ADDR_THROW_REF x =>
            have answers : Answers { d with store := t } (.REF_EXN_ADDR_THROW_REF x) { d with store := t, frame := { d.frame with code := .REF_EXN_ADDR x :: .THROW_REF :: d.frame.code } } := .exception x
            have q : Path H P.choices l (Config.spec { d with store := t, frame := { d.frame with code := .REF_EXN_ADDR x :: .THROW_REF :: d.frame.code } }) E := by rw [answer_spec answers]; exact q
            obtain ⟨s, o, run, same⟩ := steps l less _ rfl (answer_kept (Kept.withStore keeps kept) answers) q result
            exact ⟨s, o, .host e called kept answers run, same⟩
          | TRAP =>
            obtain ⟨f, out⟩ := host_trap (H := H) (P := P.choices) { d with store := t }
            obtain ⟨_, _, q⟩ := must_rest (show Must H P.choices _ _ from out) q halted
            have := path_halted q (halts_trap _)
            subst this
            exact ⟨t, .trap .unreachable, .trap e called kept, rfl, rfl⟩
        · exact (other rfl).elim
      | done s o =>
        rw [e] at keeps says
        cases o with
        | values vs =>
          obtain ⟨e₁, e₂⟩ := says
          have := path_halted p (Wasm.Machine.result_halts (.inl ⟨vs, e₂⟩))
          subst this
          exact ⟨s, .values vs, .done e, e₁, e₂⟩
        | trap why =>
          obtain ⟨f, m'⟩ := says
          obtain ⟨_, _, q⟩ := must_rest m' p halted
          have := path_halted q (halts_trap _)
          subst this
          exact ⟨s, .trap why, .done e, rfl, rfl⟩
        | exception a =>
          obtain ⟨f, m'⟩ := says
          obtain ⟨_, _, q⟩ := must_rest m' p halted
          have := path_halted q (halts_throw (.inl rfl) _)
          subst this
          exact ⟨s, .exception a, .done e, rfl, rfl⟩
        | exhausted d most => exact absurd ((u.allowed d).symm.trans (keeps.2 d most rfl)) (by simp)
      | wait => rw [e] at says; exact says.elim
      | notify => rw [e] at says; exact says.elim
      | stuck what =>
        rw [e] at says
        obtain ⟨D, m', stuck⟩ := says
        obtain ⟨_, _, q⟩ := must_rest m' p halted
        have := path_halted q stuck.1
        subst this
        exact (stuck.2 result).elim

/-- spec 016 FR16: **whole runs.** The machine comes from a configuration to an end, with some choice wherever the specification leaves one open and with what the host gives, exactly where a run of the source's relation does: with the same values,
with a trap or with the same exception, in the same store. -/
theorem run_spec (u : Unlimited P) (good : GoodHost H) {c : Config} (k : Kept c) (S : Wasm.Store) {l : List Instr} (result : IsResult l) :
    (∃ s o, Comes H P c s o ∧ S = s.spec ∧ l = o.code) ↔ ∃ f, Spec.Steps H P.choices c.spec ⟨⟨S, f⟩, l⟩ := by
  constructor
  · rintro ⟨s, o, run, rfl, rfl⟩; exact (run_sound u run k).2
  · rintro ⟨f, steps⟩
    obtain ⟨n, p⟩ := path_of steps
    exact run_complete u good n _ rfl k p result

/-! ## The function that runs -/

/-- What `run` answers as the end is one to which the machine comes, whatever `pick` chooses. -/
theorem run_comes {pick : Nat → Nat} : ∀ (n : Nat) {c : Config} {s : Store} {o : Outcome}, run P pick n c = .done s o → Comes H P c s o
  | 0, _, _, _, h => by cases h
  | n + 1, c, s, o, h => by
    unfold run at h
    cases e : next P c with
    | step c' => rw [e] at h; exact .step e (run_comes n h)
    | ask cs =>
      rw [e] at h
      simp only at h
      split at h
      · next less =>
        cases got : cs.get (pick cs.count) with
        | none => rw [got] at h; cases h
        | some c' => rw [got] at h; exact .ask e ⟨_, less, got⟩ (run_comes n h)
      · cases h
    | done s' o' => rw [e] at h; cases h; exact .done e
    | host | wait | notify | stuck => rw [e] at h; cases h

/-- spec 016 FR16: so **what `run` answers is an end of the source's relation**. -/
theorem run_is_a_run (u : Unlimited P) {pick : Nat → Nat} {n : Nat} {c : Config} (k : Kept c) {s : Store} {o : Outcome} (h : run P pick n c = .done s o) : ∃ f, Spec.Steps H P.choices c.spec ⟨⟨s.spec, f⟩, o.code⟩ := (run_sound u (run_comes (H := H) n h) k).2

end Wasm.Machine
