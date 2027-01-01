import Wasm.Steps.Exceptions
import Wasm.Steps.Room

/-!
# What the relation does where the machine says what comes next

`Follows C n` says that the relation does from `C` what the machine's answer `n` says: every run goes through the next configuration, or the steps are those to the configurations that the machine asks about, or the run
ends so. Where the machine is stuck, every run goes to a configuration that has no step and is no result (spec 016 FR16).
-/

namespace Wasm.Machine

open Steps

variable {H : Host} {P : Choices} {z : State} {s : Wasm.Store} {us : List Val} {i : Instr} {is l l' : List Instr}

/-- What a run can end with. -/
def IsResult (l : List Instr) : Prop := (∃ vs, l = valueCode vs) ∨ l = [.TRAP] ∨ ∃ a, l = thrown a

/-- No rule is about these instructions, and nothing of them goes out of what is around them. -/
structure Stays (H : Host) (P : Choices) (z : State) (l : List Instr) : Prop where
  halts : ∀ d, ¬ Spec.Step H P ⟨z, l⟩ d
  quiet : Quiet l
  no_exit : ∀ o, exitOf z o l = none
  no_leave : ∀ n out, ¬ Leave z.store n l out
  no_result : ¬ IsResult l

/-- An instruction that is no value and goes nowhere by itself. -/
def Solid : Instr → Prop
  | .BR _ | .RETURN | .RETURN_CALL_REF _ | .TRAP | .THROW_REF | .DELEGATING _ => False
  | i => value? i = none

theorem Solid.none_ (h : Solid i) : value? i = none := by
  cases i <;> first | rfl | cases h

theorem solid_wrap (o : Around) (l : List Instr) : Solid (o.wrap l) := by cases o <;> rfl

theorem solid_no_exit (solid : Solid i) (o : Around) : exitOf z o (valueCode us ++ i :: is) = none := by
  simp only [exitOf, front_at solid.none_]
  cases i <;> first | rfl | cases solid

theorem solid_no_leave (solid : Solid i) (n : Nat) (out : List Instr) : ¬ Leave s n (valueCode us ++ i :: is) out := by
  intro h
  generalize e : valueCode us ++ i :: is = m at h
  have other {j : Instr} {vs : List Val} {js : List Instr} (none_ : value? j = none) (no : ¬ Solid j) (e : valueCode us ++ i :: is = valueCode vs ++ j :: js) : False :=
    no ((first_unique solid.none_ none_ e).2.1 ▸ solid)
  cases h with
  | values => exact values_ne solid.none_ e.symm
  | return_ => exact other rfl (by simp [Solid]) e
  | call => exact other rfl (by simp [Solid]) e
  | null => exact other rfl (by simp [Solid]) e
  | trap => exact other (vs := []) (js := []) (j := .TRAP) rfl (by simp [Solid]) e
  | exception => exact other (vs := [.REF_EXN_ADDR _]) (js := []) (j := .THROW_REF) rfl (by simp [Solid]) e

theorem solid_no_result (solid : Solid i) : ¬ IsResult (valueCode us ++ i :: is) := by
  rintro (⟨vs, e⟩ | e | ⟨a, e⟩)
  · exact values_ne solid.none_ e.symm
  · have := (first_unique (vs := []) (js := []) (j := .TRAP) solid.none_ rfl e).2.1; subst this; cases solid
  · have := (first_unique (vs := [.REF_EXN_ADDR a]) (js := []) (j := .THROW_REF) solid.none_ rfl e).2.1; subst this; cases solid

theorem stays_solid (solid : Solid i) (halts : ∀ d, ¬ Spec.Step H P ⟨z, valueCode us ++ i :: is⟩ d) (quiet : Quiet (valueCode us ++ i :: is)) : Stays H P z (valueCode us ++ i :: is) :=
  ⟨halts, quiet, solid_no_exit solid, solid_no_leave solid, solid_no_result solid⟩

/-- A block that nothing leaves. -/
theorem stays_wrap (o : Around) (halts : ∀ d, ¬ Spec.Step H P ⟨z, l⟩ d) (quiet : Quiet l) (h : exitOf z o l = none) (us : List Val) (is : List Instr) : Stays H P z (valueCode us ++ o.wrap l :: is) :=
  stays_solid (solid_wrap o l) (wrap_halts o halts quiet h) (quiet_wrap o quiet)

theorem Stays.wrap (h : Stays H P z l) (o : Around) (us : List Val) (is : List Instr) : Stays H P z (valueCode us ++ o.wrap l :: is) := stays_wrap o h.halts h.quiet (h.no_exit o) us is

/-- A function that nothing leaves. -/
theorem stays_frame {n : Nat} {f g : Wasm.Frame} (halts : ∀ d, ¬ Spec.Step H P ⟨⟨s, f⟩, l⟩ d) (h : ∀ out, ¬ Leave s n l out) (us : List Val) (is : List Instr) : Stays H P ⟨s, g⟩ (valueCode us ++ .FRAME n f l :: is) :=
  stays_solid (i := .FRAME n f l) rfl (frame_halts (z := ⟨s, g⟩) halts h) quiet_frame

theorem Stays.within (h : Stays H P z l) (b : Block) : Stays H P z (b.within l) := by
  unfold Block.within
  rcases around_cases b with ⟨a, e⟩ | ⟨a, a', e⟩ <;> rw [e]
  · simpa [wraps] using h.wrap a b.below.reverse b.rest
  · simpa [wraps] using (by simpa using h.wrap a [] [] : Stays H P z [a.wrap l]).wrap a' b.below.reverse b.rest

theorem Stays.inBlocks : ∀ (bs : List Block) {l : List Instr}, Stays H P z l → Stays H P z (inBlocks bs l)
  | [], _, h => h
  | b :: bs, _, h => Stays.inBlocks bs (h.within b)

/-- A configuration that has no step and is no result. -/
def Stuck (H : Host) (P : Choices) (c : Wasm.Config) : Prop := (∀ d, ¬ Spec.Step H P c d) ∧ ¬ IsResult c.instrs

theorem Stays.inCallers : ∀ (gs : List Frame) {n : Nat} {f : Wasm.Frame} {l : List Instr}, Stays H P ⟨s, f⟩ l → Stuck H P (inCallers s n f gs l)
  | [], _, _, _, h => ⟨h.halts, h.no_result⟩
  | g :: gs, n, f, l, h => by
    have body : Stays H P ⟨s, f⟩ [.LABEL n [] l] := by simpa [Around.wrap] using h.wrap (.label n []) [] []
    exact Stays.inCallers gs (Stays.inBlocks g.blocks (by simpa using stays_frame (g := g.spec) body.halts (body.no_leave n) g.vals.reverse g.code))

theorem Stays.at_ (c : Config) (h : Stays H P ⟨c.store.spec, c.frame.spec⟩ l) : Stuck H P (c.at_ l) := (h.inBlocks c.frame.blocks).inCallers c.callers

/-- Every run goes to a configuration that has no step and is no result. -/
def Ends (H : Host) (P : Choices) (c : Wasm.Config) : Prop := ∃ d, Must H P c d ∧ Stuck H P d

/-- Every run comes to a configuration with this store that has more than `most` of a dimension. -/
def TooMuch (H : Host) (P : Choices) (C : Wasm.Config) (s : Store) (d : Limit.Execution) (most : Nat) : Prop :=
  ∃ D, Must H P C D ∧ D.state.store = s.spec ∧ most < d.of s.instances.size D

/-- The configuration in which the instructions `l` come next, in the store `s`, and then those of the machine's configuration. -/
def Config.before (c : Config) (s : Wasm.Store) (l : List Instr) : Wasm.Config := inCallers s c.frame.arity c.frame.spec c.callers (c.frame.within l)

/-- The relation does from `C` what the machine says. -/
def Follows (H : Host) (P : Choices) (C : Wasm.Config) : Next → Prop
  | .step c => Must H P C c.spec
  | .ask cs => (∀ D, Spec.Step H P C D ↔ ∃ c, cs.Has c ∧ D = c.spec) ∧ ¬ IsResult C.instrs
  /- The call of a function of the host, which goes on with what that gives, or does not come back. -/
  | .host name arguments c => ∃ a yy, let call := valueCode arguments ++ [.REF_FUNC_ADDR a, .CALL_REF yy]
      Must H P C (c.before c.store.spec call) ∧ ∀ D, Spec.Step H P (c.before c.store.spec call) D ↔
        (∃ s r, H.hostcall (.HOSTFUNC name) c.store.spec arguments (.RES s r) ∧ D = c.before s (Spec.lift_result r)) ∨
        (H.hostcall (.HOSTFUNC name) c.store.spec arguments .BOT ∧ D = c.before c.store.spec call)
  | .done s (.values vs) => C.state.store = s.spec ∧ C.instrs = valueCode vs
  | .done s (.trap _) => ∃ f, Must H P C ⟨⟨s.spec, f⟩, [.TRAP]⟩
  | .done s (.exception a) => ∃ f, Must H P C ⟨⟨s.spec, f⟩, thrown a⟩
  /- There is more of a dimension than the profile allows, and the relation comes to where that is so. -/
  | .done s (.exhausted d most) => TooMuch H P C s d most
  /- Only a shared memory has threads that wait. -/
  | .wait .. | .notify .. => False
  | .stuck _ => Ends H P C

theorem Follows.after {C D : Wasm.Config} {n : Next} (g : Must H P C D) (h : Follows H P D n) (no_ask : ∀ cs, n ≠ .ask cs) (no_values : ∀ s vs, n ≠ .done s (.values vs)) : Follows H P C n := by
  cases n with
  | step c => exact g.trans h
  | ask cs => exact (no_ask cs rfl).elim
  | host name arguments c => obtain ⟨a, yy, m, steps⟩ := h; exact ⟨a, yy, g.trans m, steps⟩
  | wait => exact h
  | notify => exact h
  | stuck => obtain ⟨d, m, e⟩ := h; exact ⟨d, g.trans m, e⟩
  | done s o => cases o with
    | values vs => exact (no_values s vs rfl).elim
    | trap w => obtain ⟨f, m⟩ := h; exact ⟨f, g.trans m⟩
    | exception a => obtain ⟨f, m⟩ := h; exact ⟨f, g.trans m⟩
    | exhausted d most => obtain ⟨D, m, e, k⟩ := h; exact ⟨D, g.trans m, e, k⟩

theorem Ends.behind {C D : Wasm.Config} (g : Must H P C D) (h : Ends H P D) : Ends H P C := by obtain ⟨d, m, e⟩ := h; exact ⟨d, g.trans m, e⟩

theorem Ends.after {C D : Wasm.Config} (g : Goes H P C D) (h : Ends H P D) : Ends H P C := h.behind g.must

/-- A trap, wherever the machine is. -/
theorem follows_trap (c : Config) (why : Trap) : Follows H P (c.at_ [.TRAP]) (.done c.store (.trap why)) := by
  obtain ⟨f, g⟩ := config_traps (H := H) (P := P) c; exact ⟨f, g.must⟩

/-! ## Different configurations

A step of the machine is at least one of the rules, where the configuration after it isn't the one before it. -/

theorem inBlocks_append : ∀ (as bs : List Block) (m : List Instr), inBlocks (as ++ bs) m = inBlocks bs (inBlocks as m)
  | [], _, _ => rfl
  | a :: as, bs, m => inBlocks_append as bs (a.within m)

theorem wraps_inj : ∀ (as : List Around) {l l' : List Instr}, wraps as l = wraps as l' → l = l'
  | [], _, _, h => h
  | _ :: as, _, _, h => (wrap_inj (List.cons.inj (wraps_inj as h)).1).2

theorem within_inj {b : Block} {l l' : List Instr} (h : b.within l = b.within l') : l = l' := wraps_inj _ (List.append_cancel_right (List.append_cancel_left h))

theorem inBlocks_inj : ∀ (bs : List Block) {l l' : List Instr}, inBlocks bs l = inBlocks bs l' → l = l'
  | [], _, _, h => h
  | _ :: bs, _, _, h => within_inj (inBlocks_inj bs h)

theorem inCallers_inj {s s' : Wasm.Store} : ∀ (gs : List Frame) {n : Nat} {f f' : Wasm.Frame} {l l' : List Instr}, inCallers s n f gs l = inCallers s' n f' gs l' → l = l'
  | [], _, _, _, _, _, h => (Wasm.Config.mk.inj h).2
  | g :: gs, n, f, f', l, l', h => by
    have h := List.append_cancel_right (List.append_cancel_left (inBlocks_inj g.blocks (inCallers_inj gs h)))
    simp only [List.cons.injEq, Instr.FRAME.injEq, Instr.LABEL.injEq, and_true, true_and] at h
    exact h.2

/-- What is in a block: values, something around instructions, and what is behind it. -/
theorem within_wrap (b : Block) (l : List Instr) : ∃ (a : Around) (m : List Instr), b.within l = valueCode b.below.reverse ++ a.wrap m :: b.rest := by
  unfold Block.within
  rcases around_cases b with ⟨a, e⟩ | ⟨a, a', e⟩ <;> rw [e]
  · exact ⟨a, l, rfl⟩
  · exact ⟨a', [a.wrap l], rfl⟩

/-- Behind these values there is an instruction more, which is no value. -/
theorem code_ne {us vs : List Val} {i : Instr} {is : List Instr} (none_ : value? i = none) : valueCode us ++ i :: is ≠ valueCode vs ++ is := by
  intro h
  have shorter : ∀ l : List Instr, (front l).2.length ≤ l.length := fun l => by
    have := congrArg List.length (front_eq l)
    simp at this; omega
  have h := congrArg front h
  rw [front_at none_, front_append] at h
  have := congrArg List.length (Prod.mk.inj h).2
  have := shorter is
  simp at *; omega

/-- An instruction was taken from the code, whatever came on the stack. -/
theorem taken_ne {s s' : Wasm.Store} {n : Nat} {f f' : Wasm.Frame} {gs : List Frame} {bs : List Block} {us vs : List Val} {i : Instr} {is : List Instr} (none_ : value? i = none) :
    inCallers s n f gs (inBlocks bs (valueCode us ++ i :: is)) ≠ inCallers s' n f' gs (inBlocks bs (valueCode vs ++ is)) := fun h => code_ne none_ (inBlocks_inj bs (inCallers_inj gs h))

/-- In fewer blocks there is an exception alone. -/
theorem fewer_ne {blocks bs : List Block} {l : List Instr} {a : ExnAddr} (fewer : ∃ left b, blocks = left ++ b :: bs) : inBlocks blocks l ≠ inBlocks bs (thrown a) := by
  obtain ⟨left, b, rfl⟩ := fewer
  rw [inBlocks_append]
  intro h
  obtain ⟨o, m, e⟩ := within_wrap b (inBlocks left l)
  have h : b.within (inBlocks left l) = thrown a := inBlocks_inj bs h
  rw [e] at h
  have := (first_unique (vs := [.REF_EXN_ADDR a]) (js := []) (j := .THROW_REF) (o.no_value m) rfl h).2.1
  cases o <;> cases this

/-! ## What the machine's functions answer -/

/-- The relation does from `C` what this answer says, and a next configuration is at least one step on. Without an answer, every run stands still at a place that is no result. -/
def Does (H : Host) (P : Choices) (C : Wasm.Config) : Option Next → Prop
  | some (.step c) => Gets H P C c.spec
  | some n => Follows H P C n
  | none => Ends H P C

/-- The same, where the next configuration can be the one at hand. -/
def Reaches (H : Host) (P : Choices) (C : Wasm.Config) : Option Next → Prop
  | some n => Follows H P C n
  | none => Ends H P C

theorem Does.reaches {C : Wasm.Config} {o : Option Next} (h : Does H P C o) : Reaches H P C o := by
  cases o with
  | none => exact h
  | some n => cases n with
    | step c => exact Gets.must h
    | _ => exact h

/-- Whether an answer is one that what comes before it does not change. -/
def Later : Option Next → Prop
  | some (.ask _) | some (.done _ (.values _)) => False
  | _ => True

theorem Does.behind {C D : Wasm.Config} {o : Option Next} (g : Must H P C D) (h : Does H P D o) (later : Later o) : Does H P C o := by
  cases o with
  | none => exact Ends.behind g h
  | some n =>
    have other (e : ∀ c, n ≠ .step c) : Does H P C (some n) := by
      have h' : Follows H P D n := by cases n with | step c => exact (e c rfl).elim | _ => exact h
      have := Follows.after g h' (fun cs e => by subst e; exact later) fun s vs e => by subst e; exact later
      cases n with | step c => exact (e c rfl).elim | _ => exact this
    cases n with
    | step c => exact Must.then g h
    | _ => exact other (by simp)

/-- After a first step, the machine's next configuration can be the one that it gave. -/
theorem Reaches.behind {C D : Wasm.Config} {o : Option Next} (g : Gets H P C D) (h : Reaches H P D o) (later : Later o) : Does H P C o := by
  cases o with
  | none => exact Ends.behind g.must h
  | some n =>
    have h : Follows H P D n := h
    have this : Follows H P C n := Follows.after g.must h (fun cs e => by subst e; exact later) fun s vs e => by subst e; exact later
    cases n with
    | step c => exact g.trans h
    | _ => exact this

theorem Does.after {C D : Wasm.Config} {o : Option Next} (g : Goes H P C D) (h : Does H P D o) (later : Later o) : Does H P C o := h.behind g.must later

theorem does_step {C : Wasm.Config} {c : Config} (g : Goes H P C c.spec) (other : C ≠ c.spec) : Does H P C (some (.step c)) := g.must.gets other

theorem within_eq (g : Frame) (i : Instr) : g.within [i] = inBlocks g.blocks (valueCode g.vals.reverse ++ i :: g.code) := rfl

/-- Back in the function that called, whose instructions go on. -/
theorem in_caller {c : Config} {g : Frame} {callers : List Frame} (e : c.callers = g :: callers) {l : List Instr} {vals : List Val} {code : List Instr}
    (h : Goes H P ⟨⟨c.store.spec, g.spec⟩, valueCode g.vals.reverse ++ c.frame.called (inBlocks c.frame.blocks l) :: g.code⟩ ⟨⟨c.store.spec, g.spec⟩, valueCode vals.reverse ++ code⟩) :
    Goes H P (c.at_ l) (Config.spec { c with frame := { g with vals := vals, code := code }, callers := callers, depth := c.depth - 1 }) := by
  unfold Config.at_
  rw [e]
  exact goes_inCallers (gs := callers) (goes_inBlocks (bs := g.blocks) h)

/-- The end of a function that was called, with as many values as it has results. -/
theorem does_end {c : Config} (some_ : c.callers ≠ []) (no_blocks : c.frame.blocks = []) (h : c.frame.vals.length = c.frame.arity) : Does H P (c.at_ (valueCode c.frame.vals.reverse)) (leave c c.frame.vals) := by
  cases e : c.callers with
  | nil => exact (some_ e).elim
  | cons g gs =>
    simp only [leave, e]
    refine does_step (in_caller e ?_) (by unfold Config.at_; rw [e]; exact taken_ne rfl)
    rw [no_blocks]
    have := end_of_function (H := H) (P := P) (s := c.store.spec) (f := c.frame) (g := g.spec) h g.vals.reverse g.code
    rw [List.reverse_append]
    exact this

/-- What nothing leaves a function with, stands still where it is called. -/
theorem ends_in_caller {c : Config} (some_ : c.callers ≠ []) {l m : List Instr} (body : Goes H P ⟨⟨c.store.spec, c.frame.spec⟩, inBlocks c.frame.blocks l⟩ ⟨⟨c.store.spec, c.frame.spec⟩, m⟩)
    {out : List Instr} (o : Out H P m) (h : exitOf ⟨c.store.spec, c.frame.spec⟩ (.label c.frame.arity []) m = some out) (o' : Out H P out) (no : ∀ x, ¬ Leave c.store.spec c.frame.arity out x) : Ends H P (c.at_ l) := by
  cases e : c.callers with
  | nil => exact (some_ e).elim
  | cons g gs =>
    unfold Config.at_
    rw [e]
    have inside : Goes H P ⟨⟨c.store.spec, c.frame.spec⟩, [.LABEL c.frame.arity [] (inBlocks c.frame.blocks l)]⟩ ⟨⟨c.store.spec, c.frame.spec⟩, out⟩ :=
      .trans (by simpa [Around.wrap] using body.wrap (.label c.frame.arity []) [] []) (out_of (.label _ _) o h)
    refine .after (goes_inCallers (gs := gs) (goes_inBlocks (bs := g.blocks) (goes_called (g := g.spec) inside g.vals.reverse g.code))) ⟨_, .here, ?_⟩
    exact Stays.inCallers gs (Stays.inBlocks g.blocks (stays_frame (o'.halts _) no _ _))

/-- Values alone leave a function that has as many results. -/
theorem no_leave_values {n : Nat} {vs : List Val} (h : vs.length ≠ n) (out : List Instr) : ¬ Leave s n (valueCode vs) out := by
  intro l
  generalize m : valueCode vs = v at l
  cases l with
  | values n => exact h (by have := congrArg List.length m; simp at this; omega)
  | return_ => exact values_ne rfl m
  | call => exact values_ne rfl m
  | null => exact values_ne rfl m
  | trap => exact values_ne (vs := []) (js := []) (j := .TRAP) rfl m
  | exception => exact values_ne (vs := [.REF_EXN_ADDR _]) (js := []) (j := .THROW_REF) rfl m

/-- And with another number of them, no rule applies. -/
theorem ends_end {c : Config} (some_ : c.callers ≠ []) (no_blocks : c.frame.blocks = []) (h : c.frame.vals.length ≠ c.frame.arity) : Ends H P (c.at_ (valueCode c.frame.vals.reverse)) :=
  ends_in_caller some_ (by rw [no_blocks]; exact .here) (out_values _) (exit_values _ _) (out_values _) (no_leave_values (by simpa using h))

/-! ## Branches and returns -/

/-- An instruction that leaves blocks, at the outermost level. -/
theorem stuck_out {z : State} {us : List Val} {i : Instr} {is : List Instr} (none_ : value? i = none) (halts : ∀ d, ¬ Spec.Step H P ⟨z, valueCode us ++ i :: is⟩ d) (no : i ≠ .TRAP ∧ i ≠ .THROW_REF) :
    Stuck H P ⟨z, valueCode us ++ i :: is⟩ := by
  refine ⟨halts, ?_⟩
  rintro (⟨vs, e⟩ | e | ⟨a, e⟩)
  · exact values_ne none_ e.symm
  · exact no.1 (first_unique (vs := []) (js := []) (j := .TRAP) none_ rfl e).2.1
  · exact no.2 (first_unique (vs := [.REF_EXN_ADDR a]) (js := []) (j := .THROW_REF) none_ rfl e).2.1

theorem ends_outermost {c : Config} (outer : c.callers = []) {l : List Instr} {us : List Val} {i : Instr} {is : List Instr} (body : Goes H P ⟨⟨c.store.spec, c.frame.spec⟩, inBlocks c.frame.blocks l⟩ ⟨⟨c.store.spec, c.frame.spec⟩, valueCode us ++ i :: is⟩)
    (none_ : value? i = none) (halts : Halts H P (valueCode us ++ i :: is)) (no : i ≠ .TRAP ∧ i ≠ .THROW_REF) : Ends H P (c.at_ l) := by
  unfold Config.at_
  rw [outer]
  exact .after body ⟨_, .here, stuck_out none_ (halts _) no⟩

/-- All blocks are gone with a branch, whose label is one behind them. -/
theorem branch_out {z : State} (bs : List Block) {vals : List Val} {l : LabelIdx} {is : List Instr} (h : bs.length ≤ l.toNat) :
    ∃ (k : LabelIdx) (is' : List Instr), k.toNat = l.toNat - bs.length ∧ Goes H P ⟨z, inBlocks bs (valueCode vals.reverse ++ .BR l :: is)⟩ ⟨z, valueCode (along vals bs).reverse ++ .BR k :: is'⟩ := by
  have small := l.isLt
  have k : (BitVec.ofNat 32 (l.toNat - bs.length) : LabelIdx).toNat = l.toNat - bs.length := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨is', g⟩ := branch_through (H := H) (P := P) (z := z) bs (bs := []) (vals := vals) (l := l) (k := BitVec.ofNat 32 (l.toNat - bs.length)) (is := is) (by rw [k]; omega)
  exact ⟨_, is', k, by simpa [inBlocks] using g⟩

/-- Values enough leave a function that was called. -/
theorem goes_leave {c : Config} {g : Frame} {gs : List Frame} (e : c.callers = g :: gs) {l m : List Instr} {vals : List Val} (body : Goes H P ⟨⟨c.store.spec, c.frame.spec⟩, [.LABEL c.frame.arity [] (inBlocks c.frame.blocks l)]⟩ ⟨⟨c.store.spec, c.frame.spec⟩, m⟩)
    (o : Out H P m) (h : Leave c.store.spec c.frame.arity m (valueCode vals.reverse)) : Does H P (c.at_ l) (leave c vals) := by
  simp only [leave, e]
  refine does_step (in_caller e ?_) (by unfold Config.at_; rw [e]; exact taken_ne rfl)
  refine .trans (goes_called body g.vals.reverse g.code) ?_
  have := back (H := H) (P := P) (f := c.frame.spec) (g := g.spec) o h g.vals.reverse g.code
  rw [List.reverse_append]
  simpa using this

theorem no_leave_br {n : Nat} {us : List Val} {k : LabelIdx} {is : List Instr} (out : List Instr) : ¬ Leave s n (valueCode us ++ .BR k :: is) out := by
  intro l
  generalize m : valueCode us ++ .BR k :: is = v at l
  cases l with
  | values => exact values_ne rfl m.symm
  | return_ => cases (first_unique rfl rfl m).2.1
  | call => cases (first_unique rfl rfl m).2.1
  | null => cases (first_unique rfl rfl m).2.1
  | trap => cases (first_unique (vs := []) (js := []) (j := .TRAP) rfl rfl m).2.1
  | exception => cases (first_unique (vs := [.REF_EXN_ADDR _]) (js := []) (j := .THROW_REF) rfl rfl m).2.1

/-- spec 016 FR16: **a branch**, from wherever it stands, goes where the rules bring it. -/
theorem does_goTo {c : Config} (good : ∀ b ∈ c.frame.blocks, b.Good) {l : LabelIdx} {is : List Instr} : Does H P (c.at_ (valueCode c.frame.vals.reverse ++ .BR l :: is)) (goTo c l.toNat) := by
  unfold goTo
  simp only
  cases d : c.frame.blocks.drop l.toNat with
  | cons b bs =>
    have le : l.toNat < c.frame.blocks.length := by
      refine Nat.lt_of_not_le fun le => ?_
      rw [List.drop_eq_nil_of_le le] at d; cases d
    have whole : c.frame.blocks = c.frame.blocks.take l.toNat ++ b :: bs := by rw [← d, List.take_append_drop]
    have size : l.toNat = (c.frame.blocks.take l.toNat).length := by simp; omega
    have good_b := good b (by rw [whole]; simp)
    simp only
    cases t : taking b.arity c.frame.vals (c.frame.blocks.take l.toNat) with
    | some p =>
      obtain ⟨taken, below⟩ := p
      refine does_step ?_ fun h => ?_
      rotate_left
      · have h := inCallers_inj c.callers h
        rw [whole, inBlocks_append] at h
        have h := inBlocks_inj bs h
        obtain ⟨o, m, e⟩ := within_wrap b (inBlocks (c.frame.blocks.take l.toNat) (valueCode c.frame.vals.reverse ++ .BR l :: is))
        have h : b.within _ = valueCode (taken ++ b.below).reverse ++ (b.again ++ b.rest) := h
        rw [e, List.reverse_append, show valueCode (b.below.reverse ++ taken.reverse) = valueCode b.below.reverse ++ valueCode taken.reverse from List.map_append, List.append_assoc] at h
        have h := List.append_cancel_left h
        rw [← List.append_assoc] at h
        have h : [o.wrap m] = valueCode taken.reverse ++ b.again := List.append_cancel_right (show [o.wrap m] ++ b.rest = _ from h)
        cases r : taken.reverse with
        | nil => rw [r] at h; exact good_b.closed o m h.symm
        | cons v vs =>
          rw [r] at h
          have := congrArg value? (List.cons.inj h).1
          rw [o.no_value, value?_toInstr] at this; cases this
      unfold Config.at_ Config.spec Config.at_
      refine goes_inCallers ?_
      have := branch_to (H := H) (P := P) (z := ⟨c.store.spec, c.frame.spec⟩) (bs := bs) good_b (vals := c.frame.vals) (is := is) size t
      rw [← whole] at this
      exact this
    | none =>
      have less := taking_none.mp t
      obtain ⟨is', g⟩ := branch_through (H := H) (P := P) (z := ⟨c.store.spec, c.frame.spec⟩) (c.frame.blocks.take l.toNat) (bs := b :: bs) (vals := c.frame.vals) (l := l) (k := 0) (is := is) (by simpa using size)
      rw [← whole] at g
      generalize along c.frame.vals (c.frame.blocks.take l.toNat) = us at less g
      have short (js : List Instr) := branch_short (z := ⟨c.store.spec, c.frame.spec⟩) (b := b) (vals := us) (l := 0) rfl less js
      have inner : ∃ m, Goes H P ⟨⟨c.store.spec, c.frame.spec⟩, b.within (valueCode us.reverse ++ .BR 0 :: is')⟩ ⟨⟨c.store.spec, c.frame.spec⟩, m⟩ ∧ Stays H P ⟨c.store.spec, c.frame.spec⟩ m := by
        unfold Block.within
        rcases around_label b with e | ⟨a, no, e⟩ | ⟨a, no, e⟩ <;> rw [e]
        · exact ⟨_, .here, by simpa [wraps] using stays_wrap (.label b.arity b.again) (halts_br _) quiet_br (short is') b.below.reverse b.rest⟩
        · refine ⟨_, .here, ?_⟩
          have : Stays H P ⟨c.store.spec, c.frame.spec⟩ [Around.wrap (.label b.arity b.again) (valueCode us.reverse ++ .BR 0 :: is')] := by
            simpa using stays_wrap (.label b.arity b.again) (halts_br _) quiet_br (short is') [] []
          simpa [wraps] using this.wrap a b.below.reverse b.rest
        · exact ⟨_, (out_of a out_br (exit_br a no us.reverse 0 is')).wrap (.label b.arity b.again) b.below.reverse b.rest, stays_wrap (.label b.arity b.again) (halts_br _) quiet_br (short []) b.below.reverse b.rest⟩
      obtain ⟨m, g', stays⟩ := inner
      have all : Goes H P (c.at_ (valueCode c.frame.vals.reverse ++ .BR l :: is)) (inCallers c.store.spec c.frame.arity c.frame.spec c.callers (inBlocks bs m)) := goes_inCallers (g.trans (goes_inBlocks (bs := bs) g'))
      exact Ends.after all ⟨_, .here, (stays.inBlocks bs).inCallers c.callers⟩
  | nil =>
    have le : c.frame.blocks.length ≤ l.toNat := List.drop_eq_nil_iff.mp d
    obtain ⟨k, is', e, g⟩ := branch_out (H := H) (P := P) (z := ⟨c.store.spec, c.frame.spec⟩) c.frame.blocks (vals := c.frame.vals) (l := l) (is := is) le
    simp only
    cases cs : c.callers with
    | nil =>
      have : (if l.toNat = c.frame.blocks.length then (do leave c (← taking c.frame.arity c.frame.vals c.frame.blocks).1) else none : Option Next) = none := by
        split
        · simp only [leave, cs]; cases taking c.frame.arity c.frame.vals c.frame.blocks <;> rfl
        · rfl
      rw [this]
      exact ends_outermost cs g rfl halts_br ⟨by simp, by simp⟩
    | cons f fs =>
      have called : c.callers ≠ [] := by rw [cs]; simp
      by_cases here : l.toNat = c.frame.blocks.length
      · rw [ite_eq_left here]
        have zero : k.toNat = 0 := by omega
        cases t : taking c.frame.arity c.frame.vals c.frame.blocks with
        | some p =>
          obtain ⟨taken, below⟩ := p
          obtain ⟨rfl, enough⟩ := taking_some t
          refine goes_leave cs (m := valueCode ((along c.frame.vals c.frame.blocks).take c.frame.arity).reverse) ?_ (out_values _) (.values (by simp; omega))
          refine .trans (g.wrap (.label c.frame.arity []) [] []) (out_of (.label c.frame.arity []) out_br ?_)
          rw [exit_br_zero zero (by simpa using enough), reverse_last _ _ enough, List.append_nil]
        | none =>
          have less := taking_none.mp t
          simp only [Option.bind_eq_bind, Option.bind_none]
          generalize along c.frame.vals c.frame.blocks = us at less g
          cases c' : c.callers with
          | nil => rw [c'] at cs; cases cs
          | cons f' fs' =>
            have stays : Stays H P ⟨c.store.spec, c.frame.spec⟩ [.LABEL c.frame.arity [] (valueCode us.reverse ++ .BR k :: is')] := by
              have less' : ¬ c.frame.arity ≤ us.reverse.length := by simpa using less
              refine stays_wrap (us := []) (is := []) (.label c.frame.arity []) (halts_br _) quiet_br ?_
              generalize us.reverse = vs at less'
              simp [exitOf, front_append, front, value?, zero, less']
            have all : Goes H P (c.at_ (valueCode c.frame.vals.reverse ++ .BR l :: is)) (inCallers c.store.spec c.frame.arity c.frame.spec c.callers (valueCode us.reverse ++ .BR k :: is')) := goes_inCallers g
            refine Ends.after all ⟨_, .here, ?_⟩
            rw [c']
            exact Stays.inCallers fs' (Stays.inBlocks f'.blocks (by simpa using stays_frame (g := f'.spec) stays.halts (stays.no_leave _) f'.vals.reverse f'.code))
      · rw [ite_eq_right here]
        have pos : k.toNat - 1 + 1 = k.toNat := by omega
        have small := k.isLt
        have k' : (BitVec.ofNat 32 (k.toNat - 1) : LabelIdx).toNat = k.toNat - 1 := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        exact ends_in_caller called g out_br (exit_br_succ (k := BitVec.ofNat 32 (k.toNat - 1)) (by rw [k']; omega)) out_br (fun x => no_leave_br x)

/-- spec 016 FR16: **a `return`**, from wherever it stands. -/
theorem does_return {c : Config} {is : List Instr} : Does H P (c.at_ (valueCode c.frame.vals.reverse ++ .RETURN :: is)) ((taking c.frame.arity c.frame.vals c.frame.blocks).bind fun p => leave c p.1) := by
  obtain ⟨is', g⟩ := all_pass (H := H) (P := P) (z := ⟨c.store.spec, c.frame.spec⟩) passes_return (fun _ _ => out_return) c.frame.blocks c.frame.vals is
  cases cs : c.callers with
  | nil =>
    have : ((taking c.frame.arity c.frame.vals c.frame.blocks).bind fun p => leave c p.1) = none := by
      simp only [leave, cs]; cases taking c.frame.arity c.frame.vals c.frame.blocks <;> rfl
    rw [this]
    exact ends_outermost cs g rfl halts_return ⟨by simp, by simp⟩
  | cons f fs =>
    have body : Goes H P ⟨⟨c.store.spec, c.frame.spec⟩, [.LABEL c.frame.arity [] (inBlocks c.frame.blocks (valueCode c.frame.vals.reverse ++ .RETURN :: is))]⟩
        ⟨⟨c.store.spec, c.frame.spec⟩, valueCode (along c.frame.vals c.frame.blocks).reverse ++ [.RETURN]⟩ := .trans (g.wrap (.label c.frame.arity []) [] []) (past_body passes_return (fun _ _ => out_return) rfl)
    cases t : taking c.frame.arity c.frame.vals c.frame.blocks with
    | some p =>
      obtain ⟨taken, below⟩ := p
      obtain ⟨rfl, enough⟩ := taking_some t
      refine goes_leave cs body out_return ?_
      have := Leave.return_ (s := c.store.spec) (n := c.frame.arity) (vs := (along c.frame.vals c.frame.blocks).reverse) (is := []) (by simpa using enough)
      rwa [reverse_last _ _ enough] at this
    | none =>
      have less := taking_none.mp t
      refine ends_in_caller (by rw [cs]; simp) g out_return (passes_return _ _ _ _) out_return fun x l => ?_
      generalize along c.frame.vals c.frame.blocks = us at less l
      have less' : ¬ c.frame.arity ≤ us.reverse.length := by simpa using less
      generalize us.reverse = vs at less' l
      generalize m : valueCode vs ++ [.RETURN] = v at l
      cases l with
      | values => exact values_ne rfl m.symm
      | return_ le => cases (first_unique rfl rfl m).1; exact less' le
      | call => cases (first_unique rfl rfl m).2.1
      | null => cases (first_unique rfl rfl m).2.1
      | trap => cases (first_unique (vs := []) (js := []) (j := .TRAP) rfl rfl m).2.1
      | exception => cases (first_unique (vs := [.REF_EXN_ADDR _]) (js := []) (j := .THROW_REF) rfl rfl m).2.1

/-! ## Exceptions -/

theorem exit_delegating_label {z : State} {n : Nat} {again : List Instr} {a : ExnAddr} (k : Nat) : exitOf z (.label n again) [.REF_EXN_ADDR a, .DELEGATING k] = some (if k = 0 then thrown a else [.REF_EXN_ADDR a, .DELEGATING (k - 1)]) := by
  simp [exitOf, front, value?]

theorem exit_delegating {z : State} {o : Around} (no_label : ∀ n again, o ≠ .label n again) {a : ExnAddr} (k : Nat) : exitOf z o [.REF_EXN_ADDR a, .DELEGATING k] = some [.REF_EXN_ADDR a, .DELEGATING k] := by
  cases o with
  | label n again => exact (no_label n again rfl).elim
  | _ => simp [exitOf, front, value?]

/-- An exception that is delegated goes out of a block and counts its label. -/
theorem delegating_past {z : State} {b : Block} {a : ExnAddr} (k : Nat) : Goes H P ⟨z, b.within [.REF_EXN_ADDR a, .DELEGATING (k + 1)]⟩ ⟨z, [.REF_EXN_ADDR a, .DELEGATING k]⟩ := by
  have label := exit_delegating_label (z := z) (n := b.arity) (again := b.again) (a := a) (k + 1)
  simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel] at label
  refine .trans ?_ (leaves_rest (.inr (.inr ⟨a, k, rfl⟩)) b.below.reverse b.rest)
  rcases around_label b with e | ⟨o, no, e⟩ | ⟨o, no, e⟩
  · exact out_one e (out_delegating a _) label
  · exact out_two e (out_delegating a _) label (out_delegating a k) (exit_delegating no k)
  · exact out_two e (out_delegating a _) (exit_delegating no _) (out_delegating a _) label

theorem delegating_through {z : State} {a : ExnAddr} : ∀ (left : List Block) {bs : List Block} (k : Nat), Goes H P ⟨z, inBlocks (left ++ bs) [.REF_EXN_ADDR a, .DELEGATING (left.length + k)]⟩ ⟨z, inBlocks bs [.REF_EXN_ADDR a, .DELEGATING k]⟩
  | [], bs, k => by simpa using .here
  | b :: left, bs, k => by
    have e : (b :: left).length + k = (left.length + k) + 1 := by simp; omega
    rw [e]
    exact .trans (goes_inBlocks (bs := left ++ bs) (delegating_past (b := b) _)) (delegating_through left k)

/-- An exception goes out of a block that has nothing to say of it. -/
theorem thrown_past {z : State} {b : Block} {a : ExnAddr} (h : ∀ o ∈ b.around, exitOf z o (thrown a) = some (thrown a)) : Goes H P ⟨z, b.within (thrown a)⟩ ⟨z, thrown a⟩ :=
  .trans (passes (out_thrown a) h) (leaves_rest (.inr (.inl ⟨a, rfl⟩)) _ _)

theorem spec_step (c : Config) (f : Frame) (e : f.arity = c.frame.arity) (h : f.home = c.frame.home) (l : f.locals = c.frame.locals) :
    Config.spec { c with frame := f } = inCallers c.store.spec c.frame.arity c.frame.spec c.callers (inBlocks f.blocks f.here) := by
  have : f.spec = c.frame.spec := by simp [Frame.spec, h, l]
  simp [Config.spec, Config.at_, e, this]

/-- On its way in fewer blocks. -/
theorem does_on {c : Config} {a : ExnAddr} {blocks : List Block} {l : List Instr} (fewer : ∃ left b, c.frame.blocks = left ++ b :: blocks) (g : Goes H P ⟨⟨c.store.spec, c.frame.spec⟩, inBlocks c.frame.blocks l⟩ ⟨⟨c.store.spec, c.frame.spec⟩, inBlocks blocks (thrown a)⟩) :
    Does H P (c.at_ l) (throwing.on c a blocks) := by
  let f : Frame := { c.frame with blocks := blocks, vals := [], code := thrown a }
  have : Goes H P (c.at_ l) (Config.spec { c with frame := f }) := by rw [spec_step c f rfl rfl rfl]; exact goes_inCallers g
  refine does_step this fun h => ?_
  rw [spec_step c f rfl rfl rfl] at h
  exact fewer_ne fewer (inCallers_inj c.callers h)

theorem later_leave (c : Config) (vs : List Val) : Later (leave c vs) := by unfold leave; cases c.callers <;> trivial

theorem later_goTo (c : Config) (l : Nat) : Later (goTo c l) := by
  unfold goTo
  simp only
  split
  · next b bs _ => cases taking b.arity c.frame.vals (c.frame.blocks.take l) <;> trivial
  · split
    · cases taking c.frame.arity c.frame.vals c.frame.blocks with
      | none => trivial
      | some p => exact later_leave c p.1
    · trivial

/-- spec 016 FR13, FR16: the same for a machine with limits, which ends where the branch drops too much. -/
theorem does_branch {P : Profile} {c : Config} (good : ∀ b ∈ c.frame.blocks, b.Good) {l : LabelIdx} {is : List Instr} : Does H P.choices (c.at_ (valueCode c.frame.vals.reverse ++ .BR l :: is)) (branch P c l.toNat) := by
  unfold branch
  cases h : P.dropping c l.toNat with
  | some over => exact ⟨_, .here, at_store _ _ _ _ _, (dropping_some is h).2⟩
  | none => exact does_goTo good

theorem later_branch (P : Profile) (c : Config) (l : Nat) : Later (branch P c l) := by
  unfold branch
  split
  · trivial
  · exact later_goTo c l

/-- At the clauses of a `try_table`, which are outside of its label. -/
theorem does_caught {c : Config} (good : ∀ b ∈ c.frame.blocks, b.Good) {a : ExnAddr} {cs : List Catch} {b : Block} {blocks : List Block} (fewer : ∃ left b, c.frame.blocks = left ++ b :: blocks) {l : List Instr}
    (g : Goes H P ⟨⟨c.store.spec, c.frame.spec⟩, inBlocks c.frame.blocks l⟩ ⟨⟨c.store.spec, c.frame.spec⟩, inBlocks blocks (valueCode b.below.reverse ++ ([.HANDLER b.arity cs (thrown a)] ++ b.rest))⟩) :
    Does H P (c.at_ l) (throwing.caughtBy c a cs b blocks) := by
  have sub : ∀ b ∈ blocks, b ∈ c.frame.blocks := fun x m => by obtain ⟨left, b', e⟩ := fewer; rw [e]; simp [m]
  unfold throwing.caughtBy
  have inside := clauses (H := H) (P := P) (a := a) (s := c.store) (f := c.frame) (n := b.arity) (us := b.below.reverse) (is := b.rest) cs
  split at inside
  · next k vals e =>
    obtain ⟨k', rfl, h⟩ := inside
    rw [e]
    let c' : Config := { c with frame := { c.frame with blocks := blocks, vals := vals ++ b.below, code := b.rest } }
    refine Does.after (D := c'.at_ (valueCode c'.frame.vals.reverse ++ .BR k' :: b.rest)) ?_ (does_goTo (c := c') (fun b m => good b (sub b m))) (later_goTo _ _)
    have same : valueCode b.below.reverse ++ (valueCode vals.reverse ++ [.BR k'] ++ b.rest) = valueCode (vals ++ b.below).reverse ++ .BR k' :: b.rest := by simp
    rw [same] at h
    exact goes_inCallers (g.trans (goes_inBlocks (bs := blocks) h))
  · next e =>
    rw [e]
    exact does_on fewer (g.trans (goes_inBlocks (bs := blocks) (.trans inside (leaves_rest (.inr (.inl ⟨a, rfl⟩)) _ _))))

/-- Out of the function, where no block is left. -/
theorem does_out {c : Config} {a : ExnAddr} {l : List Instr} (called : c.callers ≠ [])
    (g : Goes H P ⟨⟨c.store.spec, c.frame.spec⟩, [.LABEL c.frame.arity [] (inBlocks c.frame.blocks l)]⟩ ⟨⟨c.store.spec, c.frame.spec⟩, thrown a⟩) : Does H P (c.at_ l) (throwing.out c a) := by
  unfold throwing.out
  cases e : c.callers with
  | nil => exact (called e).elim
  | cons f fs =>
    simp only
    refine does_step (in_caller (vals := []) (code := thrown a) e ?_) fun h => ?_
    rotate_left
    · unfold Config.at_ at h
      rw [e] at h
      have h : valueCode f.vals.reverse ++ c.frame.called (inBlocks c.frame.blocks l) :: f.code = thrown a := inBlocks_inj f.blocks (inCallers_inj fs h)
      cases (first_unique (vs := [.REF_EXN_ADDR a]) (js := []) (j := .THROW_REF) rfl rfl h).2.1
    refine .trans (goes_called g f.vals.reverse f.code) ?_
    exact .trans (back (out_thrown a) .exception _ _) (leaves_rest (.inr (.inl ⟨a, rfl⟩)) _ _)

/-- An exception that is delegated out of a function has no rule. -/
theorem stuck_delegating {z : State} (a : ExnAddr) (k : Nat) : Stuck H P ⟨z, [.REF_EXN_ADDR a, .DELEGATING k]⟩ :=
  stuck_out (us := [.REF_EXN_ADDR a]) (is := []) rfl ((out_delegating a k).halts z) ⟨by simp, by simp⟩

theorem no_leave_delegating {n : Nat} (a : ExnAddr) (k : Nat) (out : List Instr) : ¬ Leave s n [.REF_EXN_ADDR a, .DELEGATING k] out := by
  intro l
  generalize m : ([.REF_EXN_ADDR a, .DELEGATING k] : List Instr) = v at l
  have m' : valueCode [.REF_EXN_ADDR a] ++ .DELEGATING k :: [] = v := m
  cases l with
  | values => exact values_ne rfl m'.symm
  | return_ => cases (first_unique rfl rfl m').2.1
  | call => cases (first_unique rfl rfl m').2.1
  | null => cases (first_unique rfl rfl m').2.1
  | trap => cases m
  | exception => cases m

/-- What the inner one of two things around the instructions of a block does. -/
theorem goes_inner {z : State} {b : Block} {o o' : Around} (e : b.around = [o, o']) {l l' : List Instr} (h : Goes H P ⟨z, [o.wrap l]⟩ ⟨z, l'⟩) :
    Goes H P ⟨z, b.within l⟩ ⟨z, valueCode b.below.reverse ++ o'.wrap l' :: b.rest⟩ := by
  unfold Block.within
  rw [e]
  exact h.wrap o' b.below.reverse b.rest

/-- spec 016 FR16: **an exception**, from wherever it stands, goes to the handler that the rules find for it, or out of everything. -/
theorem does_throw {c : Config} (good : ∀ b ∈ c.frame.blocks, b.Good) {a : ExnAddr} {us : List Val} {is : List Instr} : Does H P (c.at_ (valueCode us ++ (thrown a ++ is))) (throwing c a) := by
  -- What stands beside it goes first.
  have alone : Goes H P (c.at_ (valueCode us ++ (thrown a ++ is))) (c.at_ (thrown a)) := goes_inCallers (goes_inBlocks (leaves_rest (.inr (.inl ⟨a, rfl⟩)) us is))
  unfold throwing
  simp only
  cases bs : c.frame.blocks with
  | nil =>
    cases cs : c.callers with
    | nil =>
      obtain ⟨f, g⟩ : ∃ f, Goes H P (c.at_ (valueCode us ++ (thrown a ++ is))) ⟨⟨c.store.spec, f⟩, thrown a⟩ := ⟨c.frame.spec, by unfold Config.at_ at alone ⊢; rw [cs, bs] at alone ⊢; exact alone⟩
      exact ⟨f, g.must⟩
    | cons f fs =>
      refine Does.after alone ?_ (by unfold throwing.out; rw [cs]; trivial)
      refine does_out (by rw [cs]; simp) ?_
      rw [bs]
      exact out_of (.label _ _) (out_thrown a) (exit_thrown _)
  | cons b blocks =>
    have sub : ∀ x ∈ blocks, x ∈ c.frame.blocks := fun x m => by rw [bs]; exact .tail _ m
    have inner {m : List Instr} (g : Goes H P ⟨⟨c.store.spec, c.frame.spec⟩, b.within (thrown a)⟩ ⟨⟨c.store.spec, c.frame.spec⟩, m⟩) :
        Goes H P ⟨⟨c.store.spec, c.frame.spec⟩, inBlocks c.frame.blocks (valueCode us ++ (thrown a ++ is))⟩ ⟨⟨c.store.spec, c.frame.spec⟩, inBlocks blocks m⟩ := by
      rw [bs]
      exact goes_inBlocks (bs := blocks) (.trans (goes_within (leaves_rest (.inr (.inl ⟨a, rfl⟩)) us is)) g)
    have one : ∃ left b', c.frame.blocks = left ++ b' :: blocks := ⟨[], b, bs⟩
    have past (h : ∀ o ∈ b.around, exitOf ⟨c.store.spec, c.frame.spec⟩ o (thrown a) = some (thrown a)) := does_on (c := c) one (inner (thrown_past h))
    have label {n : Nat} {again : List Instr} : exitOf ⟨c.store.spec, c.frame.spec⟩ (.label n again) (thrown a) = some (thrown a) := exit_thrown _
    simp only
    cases h : b.handler with
    | none => exact past fun o m => by simp [Block.around, h] at m; subst m; exact label
    | caught x => exact past fun o m => by simp [Block.around, h] at m; rcases m with rfl | rfl <;> exact exit_thrown _
    | table cs =>
      refine does_caught good one (inner ?_)
      have e : b.around = [.label b.arity b.again, .handler b.arity cs] := by simp [Block.around, h]
      exact goes_inner e (out_of (.label b.arity b.again) (out_thrown (H := H) (P := P) a) label)
    | legacy cs =>
      have e : b.around = [.legacy b.arity cs, .label b.arity b.again] := by simp [Block.around, h]
      have inside := legacy_clauses (H := H) (P := P) (a := a) (s := c.store) (f := c.frame) (n := b.arity) cs
      simp only
      split at inside
      · next vals body f =>
        rw [f]
        let f' : Frame := { c.frame with blocks := { b with handler := .caught a } :: blocks, vals := vals, code := body }
        have : Goes H P (c.at_ (valueCode us ++ (thrown a ++ is))) (Config.spec { c with frame := f' }) := by
          rw [spec_step c f' rfl rfl rfl]
          exact goes_inCallers (inner (goes_inner (o := .legacy b.arity cs) e inside))
        refine does_step this fun h => ?_
        rw [spec_step c f' rfl rfl rfl] at h
        unfold Config.at_ at h
        have h := inCallers_inj c.callers h
        rw [bs] at h
        have h : b.within _ = Block.within { b with handler := .caught a } _ := inBlocks_inj blocks h
        unfold Block.within at h
        rw [e] at h
        have h := List.append_cancel_right (List.append_cancel_left h)
        simp [wraps, Block.around, Around.wrap] at h
      · next f =>
        rw [f]
        refine does_on one (inner ?_)
        refine .trans (goes_inner (o := .legacy b.arity cs) e inside) ?_
        exact .trans (goes_out (.label b.arity b.again) ((out_thrown a).halts _) (out_thrown (H := H) (P := P) a).quiet label b.below.reverse b.rest) (leaves_rest (.inr (.inl ⟨a, rfl⟩)) _ _)
    | delegate l =>
      have e : b.around = [.delegate b.arity l, .label b.arity b.again] := by simp [Block.around, h]
      have first : Goes H P ⟨⟨c.store.spec, c.frame.spec⟩, b.within (thrown a)⟩
          ⟨⟨c.store.spec, c.frame.spec⟩, valueCode b.below.reverse ++ .LABEL b.arity b.again [.REF_EXN_ADDR a, .DELEGATING l.toNat] :: b.rest⟩ :=
        goes_inner e (out_of (.delegate b.arity l) (out_thrown (H := H) (P := P) a) (exit_thrown _))
      have second := goes_out (H := H) (P := P) (z := ⟨c.store.spec, c.frame.spec⟩) (.label b.arity b.again) ((out_delegating a l.toNat).halts _) (out_delegating (H := H) (P := P) a l.toNat).quiet
        (exit_delegating_label l.toNat) b.below.reverse b.rest
      simp only
      by_cases zero : l.toNat = 0
      · rw [ite_eq_left zero]
        refine does_on one (inner (.trans first (.trans second ?_)))
        rw [ite_eq_left zero]
        exact leaves_rest (.inr (.inl ⟨a, rfl⟩)) _ _
      · rw [ite_eq_right zero]
        have here : Goes H P ⟨⟨c.store.spec, c.frame.spec⟩, inBlocks c.frame.blocks (valueCode us ++ (thrown a ++ is))⟩ ⟨⟨c.store.spec, c.frame.spec⟩, inBlocks blocks [.REF_EXN_ADDR a, .DELEGATING (l.toNat - 1)]⟩ := by
          refine inner (.trans first (.trans second ?_))
          rw [ite_eq_right zero]
          exact leaves_rest (.inr (.inr ⟨a, _, rfl⟩)) _ _
        cases d : blocks.drop (l.toNat - 1) with
        | cons b' blocks' =>
          have le : l.toNat - 1 < blocks.length := by
            refine Nat.lt_of_not_le fun le => ?_
            rw [List.drop_eq_nil_of_le le] at d; cases d
          have whole : blocks = blocks.take (l.toNat - 1) ++ b' :: blocks' := by rw [← d, List.take_append_drop]
          have size : (blocks.take (l.toNat - 1)).length = l.toNat - 1 := by simp; omega
          have more : ∃ left b, c.frame.blocks = left ++ b :: blocks' := ⟨b :: blocks.take (l.toNat - 1), b', by rw [bs, List.cons_append, ← whole]⟩
          have there := delegating_through (H := H) (P := P) (z := ⟨c.store.spec, c.frame.spec⟩) (a := a) (blocks.take (l.toNat - 1)) (bs := b' :: blocks') 0
          rw [← whole, size, Nat.add_zero] at there
          have before := here.trans there
          have zero' (n : Nat) (again : List Instr) := exit_delegating_label (z := ⟨c.store.spec, c.frame.spec⟩) (n := n) (again := again) (a := a) 0
          simp only [ite_true] at zero'
          have plain (o : Around) (no : ∀ n again, o ≠ .label n again) (e' : b'.around = [o, .label b'.arity b'.again]) :
              Goes H P ⟨⟨c.store.spec, c.frame.spec⟩, b'.within [.REF_EXN_ADDR a, .DELEGATING 0]⟩ ⟨⟨c.store.spec, c.frame.spec⟩, thrown a⟩ :=
            .trans (out_two e' (out_delegating a 0) (exit_delegating no 0) (out_delegating a 0) (zero' _ _)) (leaves_rest (.inr (.inl ⟨a, rfl⟩)) _ _)
          simp only
          cases h' : b'.handler with
          | table cs =>
            have e' : b'.around = [.label b'.arity b'.again, .handler b'.arity cs] := by simp [Block.around, h']
            refine does_caught good more (before.trans (goes_inBlocks (bs := blocks') ?_))
            exact goes_inner e' (out_of (.label b'.arity b'.again) (out_delegating (H := H) (P := P) a 0) (zero' _ _))
          | none =>
            have e' : b'.around = [.label b'.arity b'.again] := by simp [Block.around, h']
            exact does_on more (before.trans (goes_inBlocks (bs := blocks') (.trans (out_one e' (out_delegating a 0) (zero' _ _)) (leaves_rest (.inr (.inl ⟨a, rfl⟩)) _ _))))
          | legacy cs => exact does_on more (before.trans (goes_inBlocks (bs := blocks') (plain (.legacy b'.arity cs) (by simp) (by simp [Block.around, h']))))
          | delegate l' => exact does_on more (before.trans (goes_inBlocks (bs := blocks') (plain (.delegate b'.arity l') (by simp) (by simp [Block.around, h']))))
          | caught x => exact does_on more (before.trans (goes_inBlocks (bs := blocks') (plain (.caught b'.arity x) (by simp) (by simp [Block.around, h']))))
        | nil =>
          have le : blocks.length ≤ l.toNat - 1 := List.drop_eq_nil_iff.mp d
          have there := delegating_through (H := H) (P := P) (z := ⟨c.store.spec, c.frame.spec⟩) (a := a) blocks (bs := []) (l.toNat - 1 - blocks.length)
          rw [List.append_nil, show blocks.length + (l.toNat - 1 - blocks.length) = l.toNat - 1 by omega] at there
          have before := here.trans there
          simp only [inBlocks] at before
          simp only
          by_cases last : l.toNat = blocks.length + 1
          · rw [ite_eq_left last]
            rw [show l.toNat - 1 - blocks.length = 0 by omega] at before
            cases cs : c.callers with
            | nil =>
              have : throwing.out c a = none := by unfold throwing.out; rw [cs]
              rw [this]
              have all : Goes H P (c.at_ (valueCode us ++ (thrown a ++ is))) ⟨⟨c.store.spec, c.frame.spec⟩, [.REF_EXN_ADDR a, .DELEGATING 0]⟩ := by unfold Config.at_; rw [cs]; exact before
              exact Ends.after all ⟨_, .here, stuck_delegating a 0⟩
            | cons f fs =>
              refine does_out (by rw [cs]; simp) (.trans (before.wrap (.label c.frame.arity []) [] []) ?_)
              exact out_of (.label _ _) (out_delegating a 0) (by simpa using exit_delegating_label (n := c.frame.arity) (again := []) 0)
          · rw [ite_eq_right last]
            cases cs : c.callers with
            | nil =>
              have all : Goes H P (c.at_ (valueCode us ++ (thrown a ++ is))) ⟨⟨c.store.spec, c.frame.spec⟩, [.REF_EXN_ADDR a, .DELEGATING (l.toNat - 1 - blocks.length)]⟩ := by unfold Config.at_; rw [cs]; exact before
              exact Ends.after all ⟨_, .here, stuck_delegating a _⟩
            | cons f fs =>
              refine ends_in_caller (by rw [cs]; simp) before (out_delegating a _) (exit_delegating_label _) ?_ ?_
              · rw [ite_eq_right (by omega)]; exact out_delegating a _
              · rw [ite_eq_right (by omega)]; exact no_leave_delegating a _

end Wasm.Machine
