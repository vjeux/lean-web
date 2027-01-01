import Wasm.Limits.Execution
import Wasm.Machine.Room
import Wasm.Steps.Machine

/-!
# As much as the machine counts

Of each dimension that a profile can limit, the configuration of the source has as much as the machine counts (spec 016 FR13). So where the machine ends a run because there is too much of something, there is.
-/

namespace Wasm.Machine

open Steps
open Limit (Entry firstOver firstOver_some)

/-! ## The stack -/

theorem isValue_toInstr (v : Val) : Limit.isValue v.toInstr = true := by cases v <;> rfl

theorem isValue_wrap (a : Around) (l : List Instr) : Limit.isValue (a.wrap l) = false := by cases a <;> rfl

theorem stack_values (vs : List Val) (l : List Instr) : Limit.stack (valueCode vs ++ l) = vs.map (fun _ => .value) ++ Limit.stack l := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    show Limit.stack (v.toInstr :: (valueCode vs ++ l)) = _
    rw [Limit.stack, ite_eq_left (isValue_toInstr v), ih]; rfl

theorem stack_within (b : Block) (l : List Instr) : Limit.stack (b.within l) = b.entries ++ Limit.stack l := by
  unfold Block.within Block.entries Block.around
  rw [stack_values, List.append_assoc]
  congr 1
  · rw [List.map_const', List.map_const', List.length_reverse]
  · cases b.handler <;> simp [wraps, Around.wrap, Limit.stack, Limit.stackIn, Limit.isValue]

theorem entriesIn_append : ∀ (bs : List Block) (as more : List Entry), entriesIn bs (as ++ more) = entriesIn bs as ++ more
  | [], _, _ => rfl
  | b :: bs, as, more => by show entriesIn bs (b.entries ++ (as ++ more)) = entriesIn bs (b.entries ++ as) ++ more; rw [← List.append_assoc, entriesIn_append bs]

theorem stack_inBlocks : ∀ (bs : List Block) (l : List Instr), Limit.stack (inBlocks bs l) = entriesIn bs (Limit.stack l)
  | [], _ => rfl
  | b :: bs, l => by show Limit.stack (inBlocks bs (b.within l)) = entriesIn bs (b.entries ++ Limit.stack l); rw [stack_inBlocks bs, stack_within]

/-- The values of a function in front of its instructions. -/
theorem stack_frame (bs : List Block) (vals : List Val) (l : List Instr) : Limit.stack (inBlocks bs (valueCode vals.reverse ++ l)) = entriesIn bs (vals.map fun _ => .value) ++ Limit.stack l := by
  rw [stack_inBlocks, stack_values, entriesIn_append]
  congr 2
  rw [List.map_const', List.map_const', List.length_reverse]

theorem entriesOf_append : ∀ (gs : List Frame) (n : Nat) (as more : List Entry), entriesOf gs n (as ++ more) = entriesOf gs n as ++ more
  | [], _, _, _ => rfl
  | g :: gs, n, as, more => by
    show entriesOf gs g.arity (g.entries ++ .frame :: .label n :: (as ++ more)) = entriesOf gs g.arity (g.entries ++ .frame :: .label n :: as) ++ more
    rw [← entriesOf_append gs]; simp

theorem stack_inCallers (s : Wasm.Store) : ∀ (gs : List Frame) (n : Nat) (f : Wasm.Frame) (l : List Instr), Limit.stack (inCallers s n f gs l).instrs = entriesOf gs n (Limit.stack l)
  | [], _, _, _ => rfl
  | g :: gs, n, f, l => by
    show Limit.stack (inCallers s g.arity g.spec gs (g.within [.FRAME n f [.LABEL n [] l]])).instrs = entriesOf gs g.arity (g.entries ++ .frame :: .label n :: Limit.stack l)
    rw [stack_inCallers s gs]
    congr 1
    unfold Frame.within Frame.entries
    rw [stack_frame]
    simp [Limit.stack, Limit.stackIn, Limit.isValue]

/-- **The stack of the source's configuration** is the one that the machine counts, with the values that the code begins with and what is in the instruction behind them. -/
theorem stack_at (c : Config) (l : List Instr) : Limit.stack (c.at_ (valueCode c.frame.vals.reverse ++ l)).instrs = c.entries ++ Limit.stack l := by
  unfold Config.at_ Config.entries Frame.entries
  rw [stack_inCallers, stack_frame, entriesOf_append]

theorem leading_there : ∀ l : List Instr, leading l ≤ (Limit.stack l).count .value
  | [] => Nat.zero_le _
  | i :: is => by
    unfold leading Limit.stack
    by_cases h : Limit.isValue i = true
    · rw [ite_eq_left h, ite_eq_left h, List.count_cons_self]; exact Nat.succ_le_succ (leading_there is)
    · rw [ite_eq_right h]; exact Nat.zero_le _

theorem at_store (s : Wasm.Store) : ∀ (gs : List Frame) (n : Nat) (f : Wasm.Frame) (l : List Instr), (inCallers s n f gs l).state.store = s
  | [], _, _, _ => rfl
  | _ :: gs, _, _, _ => at_store s gs _ _ _

/-! ## The store -/

theorem largest_eq {α : Type} (as : Array α) (size : α → Nat) : largest as size = Limit.most (as.toList.map size) := by
  unfold largest Limit.most
  rw [List.foldl_map, Array.foldl_toList]

/-- spec 016 FR13: **as much as the machine counts of a dimension is in the configuration of the source.** -/
theorem much_there (c : Config) (d : Limit.Execution) : c.much d ≤ d.of c.store.instances.size c.spec := by
  have store : c.spec.state.store = c.store.spec := at_store _ _ _ _ _
  have stack : Limit.stack c.spec.instrs = c.entries ++ Limit.stack c.frame.code := stack_at c c.frame.code
  cases d with
  | moduleInstances => exact Nat.le_refl _
  | frames | labels | handlers =>
    unfold Config.much Limit.Execution.of
    simp only
    rw [stack]
    simp only [List.count_append, List.countP_append]
    exact Nat.le_add_right _ _
  | values =>
    unfold Config.much Limit.Execution.of
    simp only
    rw [stack, List.count_append]
    exact Nat.add_le_add_left (leading_there _) _
  | droppedLabels | droppedValues => exact Nat.zero_le _
  | table | memory | array =>
    unfold Config.much Limit.Execution.of
    simp only
    rw [store, largest_eq]
    simp only [Store.spec, List.map_map]
    refine Nat.le_of_eq (congrArg _ (List.map_congr_left fun x _ => ?_))
    exact Array.length_toList.symm
  | _ =>
    unfold Config.much Limit.Execution.of
    simp only
    rw [store]
    simp [Store.spec]

/-! ## Branches -/

theorem next_values (vs : List Val) (l : List Instr) : Limit.next (valueCode vs ++ l) = Limit.next l := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    show Limit.next (v.toInstr :: (valueCode vs ++ l)) = _
    rw [Limit.next, ite_eq_left (isValue_toInstr v), ih]

theorem next_within (b : Block) (l : List Instr) : Limit.next (b.within l) = Limit.next l := by
  unfold Block.within Block.around
  rw [next_values]
  cases b.handler <;> simp [wraps, Around.wrap, Limit.next, Limit.nextIn, Limit.isValue]

theorem next_inBlocks : ∀ (bs : List Block) (l : List Instr), Limit.next (inBlocks bs l) = Limit.next l
  | [], _ => rfl
  | b :: bs, l => by show Limit.next (inBlocks bs (b.within l)) = _; rw [next_inBlocks bs, next_within]

theorem next_inCallers (s : Wasm.Store) : ∀ (gs : List Frame) (n : Nat) (f : Wasm.Frame) (l : List Instr), Limit.next (inCallers s n f gs l).instrs = Limit.next l
  | [], _, _, _ => rfl
  | g :: gs, n, f, l => by
    show Limit.next (inCallers s g.arity g.spec gs (g.within [.FRAME n f [.LABEL n [] l]])).instrs = _
    rw [next_inCallers s gs]
    unfold Frame.within
    rw [next_inBlocks, next_values]
    simp [Limit.next, Limit.nextIn, Limit.isValue]

/-- spec 016 FR13: **what a branch drops** is what the source has there, where the branch is the next instruction. -/
theorem drops_there (c : Config) (l : LabelIdx) (is : List Instr) (d : Limit.Execution) : c.drops l.toNat d ≤ d.of c.store.instances.size (c.at_ (valueCode c.frame.vals.reverse ++ .BR l :: is)) := by
  have stack : Limit.stack (c.at_ (valueCode c.frame.vals.reverse ++ .BR l :: is)).instrs = c.entries := by rw [stack_at]; simp [Limit.stack, Limit.stackIn, Limit.isValue]
  have next : Limit.next (c.at_ (valueCode c.frame.vals.reverse ++ .BR l :: is)).instrs = some (.BR l) := by
    unfold Config.at_
    rw [next_inCallers, next_inBlocks, next_values]; rfl
  cases d with
  | droppedLabels | droppedValues =>
    unfold Config.drops Limit.Execution.of Limit.Execution.of.drops
    simp only
    rw [next, stack]
    exact Nat.le_refl _
  | _ => exact Nat.zero_le _

/-! ## What is over a limit -/

variable {P : Profile}

theorem allowed_some {ds : List Limit.Execution} (no : .frames ∉ ds) {much : Limit.Execution → Nat} {d : Limit.Execution} {n : Nat} (h : P.most.bind (fun most => firstOver most much ds) = some (d, n)) : P.allowed d = some n ∧ n < much d := by
  obtain ⟨most, e, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨m, allowed, less⟩ := firstOver_some h
  refine ⟨?_, less⟩
  cases d with
  | frames => exact (no m).elim
  | _ => unfold Profile.allowed; simp only [e, Option.bind_some]; exact allowed

theorem over_some {c : Config} {d : Limit.Execution} {n : Nat} (h : P.over c = some (d, n)) : P.allowed d = some n ∧ n < d.of c.store.instances.size c.spec := by
  obtain ⟨allowed, less⟩ := allowed_some (by decide) h
  exact ⟨allowed, Nat.lt_of_lt_of_le less (much_there c d)⟩

theorem dropping_some {c : Config} {l : LabelIdx} {d : Limit.Execution} {n : Nat} (is : List Instr) (h : P.dropping c l.toNat = some (d, n)) :
    P.allowed d = some n ∧ n < d.of c.store.instances.size (c.at_ (valueCode c.frame.vals.reverse ++ .BR l :: is)) := by
  obtain ⟨allowed, less⟩ := allowed_some (by decide) h
  exact ⟨allowed, Nat.lt_of_lt_of_le less (drops_there c l is d)⟩

/-- There is a frame on the stack for each function that waits for a call to come back. -/
theorem frames_there (c : Config) : c.callers.length ≤ Limit.Execution.of c.store.instances.size c.spec .frames := by
  refine Nat.le_trans ?_ (much_there c .frames)
  show _ ≤ (entriesOf c.callers c.frame.arity c.frame.entries).count .frame
  have all : ∀ (gs : List Frame) (n : Nat) (as : List Entry), gs.length + as.count .frame ≤ (entriesOf gs n as).count .frame := by
    intro gs
    induction gs with
    | nil => intro n as; exact Nat.le_of_eq (Nat.zero_add _)
    | cons g gs ih =>
      intro n as
      refine Nat.le_trans ?_ (ih g.arity (g.entries ++ .frame :: .label n :: as))
      rw [List.count_append, List.count_cons_self, List.count_cons_of_ne (by simp), List.length_cons]; omega
  exact Nat.le_trans (Nat.le_add_right _ _) (all c.callers c.frame.arity c.frame.entries)

end Wasm.Machine
