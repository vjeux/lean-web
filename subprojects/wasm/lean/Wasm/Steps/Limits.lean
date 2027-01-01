import Wasm.Limits.Modules
import Wasm.Steps.Runs

/-!
# Machines with limits

"If the runtime limits of an implementation are exceeded during execution of a computation, then it may terminate that computation" (`appendix/implementation.rst`, Execution). A profile says how much is allowed of each dimension of
the appendix. Under it the machine does what the rules say for as long as nothing is over a limit, and ends where something is: `Limit.runs_end_at_a_limit` (spec 016 FR13).

Only growth is another thing under a limit: `Profile.pages` and `Profile.entries` say when it fails, which the specification lets it at any time.
-/

namespace Wasm.Machine

open Steps Types

variable {H : Host} {P : Profile} {c : Config}

/-! ## Growth that fails -/

/-- The same profile, where growth can succeed up to every size. -/
def Profile.growing (P : Profile) : Profile := { P with pages := none, entries := none }

/-- What one machine answers, and what one does whose memories and tables have less room: the same, or a growth fails there that could have succeeded. -/
inductive Lesser : Option Next → Option Next → Prop where
  | same (o : Option Next) : Lesser o o
  | fails {cs : Results Config} {c : Config} : cs.Has c → Lesser (some (.ask cs)) (some (.step c))

theorem lesser_of {a b : Option Next} (h : a = b) : Lesser a b := h ▸ .same a

theorem lesser_bind {α : Type} {o : Option α} {f g : α → Option Next} (h : ∀ a, Lesser (f a) (g a)) : Lesser (o.bind f) (o.bind g) := by
  cases o with
  | none => exact .same _
  | some a => exact h a

theorem lesser_growth {at_ : AddrType} {old : Nat} {fits fits' : Bool} {vs : List Val} {grown : Config → Config} (h : fits = true → fits' = true) : Lesser (growth at_ old fits' c vs grown) (growth at_ old fits c vs grown) := by
  unfold growth
  cases fits with
  | true => rw [h rfl]; exact .same _
  | false => cases fits' with
    | false => exact .same _
    | true => exact .fails ⟨1, Nat.lt_succ_self 1, rfl⟩

theorem not_over (n : Nat) : ¬ exceeds n none = true := by simp [exceeds]

theorem memory_same {i : Instr} (no : ∀ x, i ≠ .MEMORY_GROW x) (c : Config) : memory P.growing i c = memory P i c := by
  obtain ⟨s, ⟨ar, lo, ho, bl, va, co⟩, ca, de⟩ := c
  cases i with
  | MEMORY_GROW x => exact (no x rfl).elim
  | _ => rcases va with _ | ⟨v, _ | ⟨v', vs⟩⟩ <;> first | rfl | (cases v <;> rfl)

theorem tables_same {i : Instr} (no : ∀ x, i ≠ .TABLE_GROW x) (c : Config) : tables P.growing i c = tables P i c := by
  obtain ⟨s, ⟨ar, lo, ho, bl, va, co⟩, ca, de⟩ := c
  cases i with
  | TABLE_GROW x => exact (no x rfl).elim
  | _ => rcases va with _ | ⟨v, _ | ⟨v', vs⟩⟩ <;> first | rfl | (cases v <;> rfl)

theorem memory_lesser (i : Instr) (c : Config) : Lesser (memory P.growing i c) (memory P i c) := by
  by_cases grow : ∃ x, i = .MEMORY_GROW x
  · obtain ⟨x, rfl⟩ := grow
    unfold memory
    obtain ⟨s, ⟨ar, lo, ho, bl, va, co⟩, ca, de⟩ := c
    cases va with
    | nil => exact .same _
    | cons v vs =>
      refine lesser_bind fun ⟨at', n⟩ => ?_
      dsimp only
      split
      · exact .same _
      · refine lesser_bind fun m => ?_
        obtain ⟨⟨at_, lim, share?⟩, bytes⟩ := m
        refine lesser_growth fun h => decide_eq_true ?_
        have h := of_decide_eq_true h
        exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, not_over _⟩
  · exact lesser_of (memory_same (fun x e => grow ⟨x, e⟩) c)

theorem tables_lesser (i : Instr) (c : Config) : Lesser (tables P.growing i c) (tables P i c) := by
  by_cases grow : ∃ x, i = .TABLE_GROW x
  · obtain ⟨x, rfl⟩ := grow
    unfold tables
    obtain ⟨s, ⟨ar, lo, ho, bl, va, co⟩, ca, de⟩ := c
    rcases va with _ | ⟨n, _ | ⟨w, vs⟩⟩
    · exact .same _
    · exact .same _
    · refine lesser_bind fun r => lesser_bind fun ⟨at', n⟩ => ?_
      dsimp only
      split
      · exact .same _
      · refine lesser_bind fun m => ?_
        obtain ⟨⟨at_, lim, rt⟩, refs⟩ := m
        refine lesser_growth fun h => decide_eq_true ?_
        have h := of_decide_eq_true h
        exact ⟨h.1, h.2.1, h.2.2.1, not_over _⟩
  · exact lesser_of (tables_same (fun x e => grow ⟨x, e⟩) c)

/-- Which function has the rules of an instruction, for the families that stand alone. -/
theorem exec_family (Q : Profile) (i : Instr) (c : Config) : match family i with
    | .memory => exec Q i c = memory Q i c
    | .table => exec Q i c = tables Q i c
    | _ => True := by
  obtain ⟨s, ⟨ar, lo, ho, bl, va, co⟩, ca, de⟩ := c
  cases i <;> first | trivial | (cases va <;> rfl)

/-- A call, a branch and an operator ask for no size of a memory or a table. -/
theorem exec_same {i : Instr} (no : family i ≠ .memory) (no' : family i ≠ .table) (c : Config) : exec P.growing i c = exec P i c := by
  unfold exec
  dsimp only
  split <;> first
    | rfl
    | (split
       · next h => exact (no h).elim
       · next h => exact (no' h).elim
       · rfl
       · rfl
       · rfl)

theorem exec_lesser (i : Instr) (c : Config) : Lesser (exec P.growing i c) (exec P i c) := by
  have e (Q : Profile) := exec_family Q i c
  cases f : family i with
  | memory => simp only [f] at e; rw [e, e]; exact memory_lesser i c
  | table => simp only [f] at e; rw [e, e]; exact tables_lesser i c
  | _ => exact lesser_of (exec_same (by rw [f]; simp) (by rw [f]; simp) c)

theorem next_lesser (c : Config) : Lesser (some (next P.growing c)) (some (next P c)) := by
  unfold next
  rw [show P.growing.over c = P.over c from rfl]
  cases P.over c with
  | some over => exact .same _
  | none =>
    unfold advance
    dsimp only
    split
    · next i is code =>
      have w := exec_lesser (P := P) i { c with frame := { c.frame with code := is } }
      generalize exec P.growing i _ = a at w ⊢
      generalize exec P i _ = b at w ⊢
      cases w with
      | same => exact .same _
      | fails has => exact .fails has
    · exact .same _

/-! ## Steps and runs -/

/-- A configuration of the source where a run of the machine ends so: one with the same result, or one with more of a dimension than the profile allows. -/
def EndsAt (P : Profile) (s : Store) (D : Wasm.Config) : Outcome → Prop
  | .exhausted d most => P.allowed d = some most ∧ most < d.of s.instances.size D
  | o => D.instrs = o.code

/-- What the next step of a machine with limits is for the source. -/
theorem next_steps (k : Kept c) : match next P c with
    | .step c' => Spec.Steps H P.choices c.spec c'.spec ∧ Kept c'
    | .ask cs => ∀ c', cs.Has c' → Spec.Steps H P.choices c.spec c'.spec ∧ Kept c'
    | .host name args d => Kept d ∧ ∀ (s' : Store) (r : Result), H.hostcall (.HOSTFUNC name) d.store.spec args (.RES s'.spec r) → Spec.Steps H P.choices c.spec (d.before s'.spec (Spec.lift_result r))
    | .done s o => ∃ D, Spec.Steps H P.choices c.spec D ∧ D.state.store = s.spec ∧ EndsAt P s D o
    | _ => True := by
  have says := step_spec (H := H) (P := P.growing) k.sound ⟨rfl, rfl⟩ k.next_runs
  have keeps := next_keeps (P := P.growing) k
  have w := next_lesser (P := P) c
  generalize next P c = b at w ⊢
  generalize next P.growing c = a at w says keeps
  cases w with
  | same =>
    cases b with
    | step c' => exact ⟨Must.steps says, keeps⟩
    | ask cs => exact fun c' has => ⟨.trans ((says.1 _).mpr ⟨c', has, rfl⟩) .refl, keeps c' has⟩
    | host name args d =>
      obtain ⟨a, yy, m, steps⟩ := says
      exact ⟨keeps, fun s' r called => steps_trans m.steps (.trans ((steps _).mpr (.inl ⟨s'.spec, r, called, rfl⟩)) .refl)⟩
    | done s o =>
      cases o with
      | values vs => exact ⟨_, .refl, says.1, says.2⟩
      | trap why => obtain ⟨f, m⟩ := says; exact ⟨_, Must.steps m, rfl, rfl⟩
      | exception a => obtain ⟨f, m⟩ := says; exact ⟨_, Must.steps m, rfl, rfl⟩
      | exhausted d most =>
        obtain ⟨D, m, same, more⟩ := says
        exact ⟨D, Must.steps m, same, keeps.2 d most rfl, more⟩
    | _ => trivial
  | fails has => exact ⟨.trans ((says.1 _).mpr ⟨_, has, rfl⟩) .refl, keeps _ has⟩

/-- Where a run ends, the source comes to such an end; or a limit of the profile is exceeded there. -/
theorem comes_to {s : Store} {o : Outcome} (h : Comes H P c s o) (k : Kept c) : ∃ D, Spec.Steps H P.choices c.spec D ∧ D.state.store = s.spec ∧ EndsAt P s D o := by
  induction h with
  | @done c s o e => have := next_steps (H := H) (P := P) k; rw [e] at this; exact this
  | @step c c' s o e _ ih =>
    have first := next_steps (H := H) (P := P) k
    rw [e] at first
    obtain ⟨D, steps, rest⟩ := ih first.2
    exact ⟨D, steps_trans first.1 steps, rest⟩
  | @ask c c' cs s o e has _ ih =>
    have first := next_steps (H := H) (P := P) k
    rw [e] at first
    obtain ⟨D, steps, rest⟩ := ih (first c' has).2
    exact ⟨D, steps_trans (first c' has).1 steps, rest⟩
  | @host c d d' name args s s' r o e called good answers _ ih =>
    have first := next_steps (H := H) (P := P) k
    rw [e] at first
    have run := first.2 s' r called
    rw [show d.before s'.spec (Spec.lift_result r) = d'.spec from (answer_spec answers).symm] at run
    obtain ⟨D, steps, rest⟩ := ih (answer_kept (Kept.withStore first.1 good) answers)
    exact ⟨D, steps_trans run steps, rest⟩
  | @trap c d name args s' why e called _ =>
    have first := next_steps (H := H) (P := P) k
    rw [e] at first
    obtain ⟨f, out⟩ := host_trap (H := H) (P := P.choices) { d with store := s' }
    exact ⟨_, steps_trans (first.2 s' .TRAP called) out.steps, rfl, rfl⟩

end Wasm.Machine

namespace Wasm.Limit

open Machine

variable {H : Host} {P : Profile} {c : Machine.Config}

/-- The limits of a profile, as the appendix has them. -/
def _root_.Wasm.Machine.Profile.limits (P : Profile) : Allowed := { execution := P.allowed }

/-- spec 016 FR13: **a run ends early only at a limit.** A machine with any limits comes to an end of the source's relation, with the same values, a trap or the same exception, in the same store; or it says that there is more of a
dimension than its profile allows, and then that relation comes to a configuration, in the same store, where that limit of the appendix is exceeded. -/
theorem runs_end_at_a_limit {s : Machine.Store} {o : Outcome} (k : Kept c) (h : Comes H P c s o) :
    ((∀ d most, o ≠ .exhausted d most) ∧ ∃ f, Spec.Steps H P.choices c.spec ⟨⟨s.spec, f⟩, o.code⟩) ∨
      ∃ d most, o = .exhausted d most ∧ P.allowed d = some most ∧ ∃ D, Spec.Steps H P.choices c.spec D ∧ D.state.store = s.spec ∧ MayEnd P.limits s.instances.size D d := by
  obtain ⟨⟨⟨S, f⟩, l⟩, steps, same, rest⟩ := comes_to h k
  cases same
  cases o with
  | exhausted d most => exact .inr ⟨d, most, rfl, rest.1, _, steps, rfl, most, rest⟩
  | _ =>
    have rest : l = _ := rest
    subst rest
    exact .inl ⟨by simp, f, steps⟩

/-- spec 016 FR13, FR16: so it is of what the function `run` answers, whatever it picks where something is open. -/
theorem run_ends_at_a_limit {pick : Nat → Nat} {n : Nat} {s : Machine.Store} {o : Outcome} (k : Kept c) (h : run P pick n c = .done s o) :
    ((∀ d most, o ≠ .exhausted d most) ∧ ∃ f, Spec.Steps H P.choices c.spec ⟨⟨s.spec, f⟩, o.code⟩) ∨
      ∃ d most, o = .exhausted d most ∧ P.allowed d = some most ∧ ∃ D, Spec.Steps H P.choices c.spec D ∧ D.state.store = s.spec ∧ MayEnd P.limits s.instances.size D d :=
  runs_end_at_a_limit k (run_comes n h)

/-- spec 016 FR13: a run without an end that is early is one of the machine without limits, so nothing else of the answers depends on them. -/
theorem an_end_is_the_rules {s : Machine.Store} {o : Outcome} (k : Kept c) (h : Comes H P c s o) (no : ∀ d most, o ≠ .exhausted d most) : ∃ f, Spec.Steps H P.choices c.spec ⟨⟨s.spec, f⟩, o.code⟩ := by
  rcases runs_end_at_a_limit k h with h | ⟨d, most, e, _⟩
  · exact h.2
  · exact (no d most e).elim

end Wasm.Limit
