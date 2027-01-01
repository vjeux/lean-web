import Wasm.Machine.Step
import Wasm.Steps.Goes

/-!
# The configuration of the relation that one of the machine stands for

The machine has the innermost instructions at hand, with their values, and a list of what is around them. The relation has one list of instructions, in which blocks and functions are instructions that have others in
them. `Config.spec` puts the one together from the other (spec 016 FR16).
-/

namespace Wasm.Machine

open Steps

def Instance.spec (i : Instance) : ModuleInst where
  TYPES := i.types.toList
  TAGS := i.tags.toList
  GLOBALS := i.globals.toList
  MEMS := i.mems.toList
  TABLES := i.tables.toList
  FUNCS := i.funcs.toList
  DATAS := i.datas.toList
  ELEMS := i.elems.toList
  EXPORTS := i.exports

def Memory.spec (m : Memory) : MemInst := ⟨m.type, m.bytes.data.toList⟩
def Table.spec (t : Table) : TableInst := ⟨t.type, t.refs.toList⟩
def Elem.spec (e : Elem) : ElemInst := ⟨e.type, e.refs.toList⟩
def Struct.spec (s : Struct) : StructInst := ⟨s.type, s.fields.toList⟩
def Arr.spec (a : Arr) : ArrayInst := ⟨a.type, a.fields.toList⟩
def Exn.spec (e : Exn) : ExnInst := ⟨e.tag, e.fields⟩

/-- The instance of a function's module. A function of the host has none, and gets an empty one (`func_alloc` in `appendix/embedding.rst`). -/
def Function.module (instances : Array Instance) (f : Function) : Instance := match f.code with
  | .FUNC .. => instances[f.home]?.getD {}
  | .HOSTFUNC _ => {}

def Function.spec (instances : Array Instance) (f : Function) : FuncInst := ⟨f.type, (f.module instances).spec, f.code⟩

def Store.spec (s : Store) : Wasm.Store where
  TAGS := s.tags.toList.map fun d => ⟨d.toTypeUse⟩
  GLOBALS := s.globals.toList
  MEMS := s.mems.toList.map Memory.spec
  TABLES := s.tables.toList.map Table.spec
  FUNCS := s.funcs.toList.map (Function.spec s.instances)
  DATAS := s.datas.toList.map fun b => ⟨b.data.toList⟩
  ELEMS := s.elems.toList.map Elem.spec
  STRUCTS := s.structs.toList.map Struct.spec
  ARRAYS := s.arrays.toList.map Arr.spec
  EXNS := s.exns.toList.map Exn.spec

/-- The block with its label, and with what handles the exceptions in it: the clauses of a `try_table` are outside of its label, and those of a legacy `try` inside. -/
def Block.around (b : Block) : List Around := match b.handler with
  | .none => [.label b.arity b.again]
  | .table cs => [.label b.arity b.again, .handler b.arity cs]
  | .legacy cs => [.legacy b.arity cs, .label b.arity b.again]
  | .delegate l => [.delegate b.arity l, .label b.arity b.again]
  | .caught a => [.caught b.arity a, .label b.arity b.again]

/-- Instructions inside of these, the first one innermost. -/
def wraps : List Around → List Instr → List Instr
  | [], l => l
  | a :: as, l => wraps as [a.wrap l]

/-- Instructions in a block, with the values below it and the instructions behind it. -/
def Block.within (b : Block) (l : List Instr) : List Instr := valueCode b.below.reverse ++ (wraps b.around l ++ b.rest)

def inBlocks : List Block → List Instr → List Instr
  | [], l => l
  | b :: bs, l => inBlocks bs (b.within l)

/-- The instructions of a function, with `l` where it goes on. -/
def Frame.within (f : Frame) (l : List Instr) : List Instr := inBlocks f.blocks (valueCode f.vals.reverse ++ (l ++ f.code))

def Frame.spec (f : Frame) : Wasm.Frame := ⟨f.locals.toList, f.home.spec⟩

/-- The call of a function: its body is in a label of its own. -/
def Frame.called (f : Frame) (l : List Instr) : Instr := .FRAME f.arity f.spec [.LABEL f.arity [] l]

/-- Instructions `l` in a function with `n` results, which is called by these. -/
def inCallers (s : Wasm.Store) : (n : Nat) → Wasm.Frame → List Frame → List Instr → Wasm.Config
  | _, f, [], l => ⟨⟨s, f⟩, l⟩
  | n, f, g :: gs, l => inCallers s g.arity g.spec gs (g.within [.FRAME n f [.LABEL n [] l]])

/-- Instructions `l` where the machine is: in the innermost block of the innermost function. -/
def Config.at_ (c : Config) (l : List Instr) : Wasm.Config := inCallers c.store.spec c.frame.arity c.frame.spec c.callers (inBlocks c.frame.blocks l)

/-- The instructions that the machine has at hand. -/
def Frame.here (f : Frame) : List Instr := valueCode f.vals.reverse ++ f.code

/-- The configuration that one of the machine stands for. -/
def Config.spec (c : Config) : Wasm.Config := c.at_ c.frame.here

variable {H : Host} {P : Choices}

theorem goes_wraps {z z' : State} : ∀ {as : List Around} {l l' : List Instr}, Goes H P ⟨z, l⟩ ⟨z', l'⟩ → Goes H P ⟨z, wraps as l⟩ ⟨z', wraps as l'⟩
  | [], _, _, h => h
  | a :: as, _, _, h => goes_wraps (as := as) (by simpa using h.wrap a [] [])

/-- Around instructions that go on alone, there can be others. -/
theorem goes_within {z z' : State} {b : Block} {l l' : List Instr} (h : Goes H P ⟨z, l⟩ ⟨z', l'⟩) : Goes H P ⟨z, b.within l⟩ ⟨z', b.within l'⟩ := by
  have last (a : Around) {l l' : List Instr} (h : Goes H P ⟨z, l⟩ ⟨z', l'⟩) : Goes H P ⟨z, valueCode b.below.reverse ++ ([a.wrap l] ++ b.rest)⟩ ⟨z', valueCode b.below.reverse ++ ([a.wrap l'] ++ b.rest)⟩ := by
    simpa using h.wrap a b.below.reverse b.rest
  have one (a : Around) {l l' : List Instr} (h : Goes H P ⟨z, l⟩ ⟨z', l'⟩) : Goes H P ⟨z, [a.wrap l]⟩ ⟨z', [a.wrap l']⟩ := by simpa using h.wrap a [] []
  unfold Block.within Block.around
  cases b.handler with
  | none => exact last _ h
  | _ => exact last _ (one _ h)

theorem goes_inBlocks {z z' : State} : ∀ {bs : List Block} {l l' : List Instr}, Goes H P ⟨z, l⟩ ⟨z', l'⟩ → Goes H P ⟨z, inBlocks bs l⟩ ⟨z', inBlocks bs l'⟩
  | [], _, _, h => h
  | _ :: bs, _, _, h => goes_inBlocks (bs := bs) (goes_within h)

/-- **What happens in the innermost function** happens where it is called, too. -/
theorem goes_inCallers {s s' : Wasm.Store} : ∀ {gs : List Frame} {n : Nat} {f f' : Wasm.Frame} {l l' : List Instr}, Goes H P ⟨⟨s, f⟩, l⟩ ⟨⟨s', f'⟩, l'⟩ → Goes H P (inCallers s n f gs l) (inCallers s' n f' gs l')
  | [], _, _, _, _, _, h => h
  | g :: gs, n, f, f', l, l', h => by
    refine goes_inCallers (gs := gs) ?_
    have inside : Goes H P ⟨⟨s, f⟩, [Instr.LABEL n [] l]⟩ ⟨⟨s', f'⟩, [Instr.LABEL n [] l']⟩ := by simpa [Around.wrap] using h.wrap (.label n []) [] []
    exact goes_inBlocks (by simpa using inside.frame n g.spec g.vals.reverse g.code)

theorem goes_at {c c' : Config} {l l' : List Instr} (a : c'.frame.arity = c.frame.arity) (b : c'.frame.blocks = c.frame.blocks) (d : c'.callers = c.callers)
    (h : Goes H P ⟨⟨c.store.spec, c.frame.spec⟩, l⟩ ⟨⟨c'.store.spec, c'.frame.spec⟩, l'⟩) : Goes H P (c.at_ l) (c'.at_ l') := by
  unfold Config.at_
  rw [d, b, a]
  exact goes_inCallers (goes_inBlocks h)

/-! ## The steps inside -/

/-- Instructions that have a step, and hold no `rethrow`: they alone go on, whatever is around them. -/
structure Moves (H : Host) (P : Choices) (c : Wasm.Config) : Prop where
  quiet : Quiet c.instrs
  some_ : ∃ d, Spec.Step H P c d

theorem moves_wrap {z : State} {l : List Instr} (m : Moves H P ⟨z, l⟩) (a : Around) (us : List Val) (is : List Instr) : Moves H P ⟨z, valueCode us ++ a.wrap l :: is⟩ ∧
    ∀ e, Spec.Step H P ⟨z, valueCode us ++ a.wrap l :: is⟩ e ↔ ∃ z' l', Spec.Step H P ⟨z, l⟩ ⟨z', l'⟩ ∧ e = ⟨z', valueCode us ++ a.wrap l' :: is⟩ := by
  obtain ⟨quiet, d, s⟩ := m
  refine ⟨⟨quiet_wrap a quiet, _, wrap_step a s us is⟩, fun e => ⟨fun h => wrap_only a s (fun _ x l' _ r => quiet x 0 l' r) h, ?_⟩⟩
  rintro ⟨z', l', s', rfl⟩
  exact wrap_step a s' us is

theorem moves_within {z : State} {l : List Instr} (m : Moves H P ⟨z, l⟩) (b : Block) : Moves H P ⟨z, b.within l⟩ ∧
    ∀ e, Spec.Step H P ⟨z, b.within l⟩ e ↔ ∃ z' l', Spec.Step H P ⟨z, l⟩ ⟨z', l'⟩ ∧ e = ⟨z', b.within l'⟩ := by
  have two (a a' : Around) (us : List Val) (is : List Instr) : Moves H P ⟨z, valueCode us ++ a'.wrap [a.wrap l] :: is⟩ ∧
      ∀ e, Spec.Step H P ⟨z, valueCode us ++ a'.wrap [a.wrap l] :: is⟩ e ↔ ∃ z' l', Spec.Step H P ⟨z, l⟩ ⟨z', l'⟩ ∧ e = ⟨z', valueCode us ++ a'.wrap [a.wrap l'] :: is⟩ := by
    obtain ⟨m₁, s₁⟩ := moves_wrap m a [] []
    obtain ⟨m₂, s₂⟩ := moves_wrap m₁ a' us is
    refine ⟨m₂, fun e => (s₂ e).trans ⟨?_, ?_⟩⟩
    · rintro ⟨z', l', s, rfl⟩
      obtain ⟨z'', l'', s', e⟩ := (s₁ _).mp s
      cases e
      exact ⟨_, _, s', rfl⟩
    · rintro ⟨z', l', s, rfl⟩
      exact ⟨z', _, (s₁ _).mpr ⟨z', l', s, rfl⟩, rfl⟩
  unfold Block.within Block.around
  cases b.handler with
  | none => exact moves_wrap m _ _ _
  | _ => exact two _ _ _ _

theorem moves_inBlocks {z : State} : ∀ (bs : List Block) {l : List Instr}, Moves H P ⟨z, l⟩ → Moves H P ⟨z, inBlocks bs l⟩ ∧
    ∀ e, Spec.Step H P ⟨z, inBlocks bs l⟩ e ↔ ∃ z' l', Spec.Step H P ⟨z, l⟩ ⟨z', l'⟩ ∧ e = ⟨z', inBlocks bs l'⟩
  | [], _, m => ⟨m, fun _ => ⟨fun s => ⟨_, _, s, rfl⟩, fun ⟨_, _, s, e⟩ => e ▸ s⟩⟩
  | b :: bs, l, m => by
    obtain ⟨m₁, s₁⟩ := moves_within m b
    obtain ⟨m₂, s₂⟩ := moves_inBlocks bs m₁
    refine ⟨m₂, fun e => (s₂ e).trans ⟨?_, ?_⟩⟩
    · rintro ⟨z', l', s, rfl⟩
      obtain ⟨z'', l'', s', e⟩ := (s₁ _).mp s
      cases e
      exact ⟨_, _, s', rfl⟩
    · rintro ⟨z', l', s, rfl⟩
      exact ⟨z', _, (s₁ _).mpr ⟨z', l', s, rfl⟩, rfl⟩

theorem moves_frame {s : Wasm.Store} {f g : Wasm.Frame} {l : List Instr} (m : Moves H P ⟨⟨s, f⟩, l⟩) (n : Nat) (us : List Val) (is : List Instr) : Moves H P ⟨⟨s, g⟩, valueCode us ++ .FRAME n f l :: is⟩ ∧
    ∀ e, Spec.Step H P ⟨⟨s, g⟩, valueCode us ++ .FRAME n f l :: is⟩ e ↔ ∃ s' f' l', Spec.Step H P ⟨⟨s, f⟩, l⟩ ⟨⟨s', f'⟩, l'⟩ ∧ e = ⟨⟨s', g⟩, valueCode us ++ .FRAME n f' l' :: is⟩ := by
  have up {s' : Wasm.Store} {f' : Wasm.Frame} {l' : List Instr} (h : Spec.Step H P ⟨⟨s, f⟩, l⟩ ⟨⟨s', f'⟩, l'⟩) :
      Spec.Step H P ⟨⟨s, g⟩, valueCode us ++ .FRAME n f l :: is⟩ ⟨⟨s', g⟩, valueCode us ++ .FRAME n f' l' :: is⟩ := by
    simpa using step_around (.ctxt_frame (n := n) (f := g) h) us is
  obtain ⟨quiet, ⟨⟨⟨s₁, f₁⟩, l₁⟩, step⟩⟩ := m
  refine ⟨⟨quiet_frame, _, up step⟩, fun e => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨z', out⟩ := e
    cases (step_at rfl).mp h with
    | rule e r =>
      obtain ⟨rfl, ⟨s', f', l', k, rfl, rfl⟩ | no⟩ := frame_rule r
      · exact ⟨s', f', l', k, by simp [e]⟩
      · exact (no _ step).elim
    | trap e => cases e
    | exception e => simp at e
  · rintro ⟨s', f', l', k, rfl⟩
    exact up k

theorem moves_inCallers {s : Wasm.Store} : ∀ (gs : List Frame) {n : Nat} {f : Wasm.Frame} {l : List Instr}, Moves H P ⟨⟨s, f⟩, l⟩ → Moves H P (inCallers s n f gs l) ∧
    ∀ e, Spec.Step H P (inCallers s n f gs l) e ↔ ∃ s' f' l', Spec.Step H P ⟨⟨s, f⟩, l⟩ ⟨⟨s', f'⟩, l'⟩ ∧ e = inCallers s' n f' gs l'
  | [], _, _, _, m => ⟨m, fun _ => ⟨fun s => ⟨_, _, _, s, rfl⟩, fun ⟨_, _, _, s, e⟩ => e ▸ s⟩⟩
  | g :: gs, n, f, l, m => by
    obtain ⟨m₁, s₁⟩ := moves_wrap m (.label n []) [] []
    obtain ⟨m₂, s₂⟩ := moves_frame (g := g.spec) m₁ n g.vals.reverse g.code
    obtain ⟨m₃, s₃⟩ := moves_inBlocks g.blocks m₂
    obtain ⟨m₄, s₄⟩ := moves_inCallers gs (n := g.arity) m₃
    refine ⟨m₄, fun e => (s₄ e).trans ⟨?_, ?_⟩⟩
    · rintro ⟨s', f', l', k, rfl⟩
      obtain ⟨z, l₁, k₁, e₁⟩ := (s₃ _).mp k
      obtain ⟨s₅, f₅, l₅, k₅, e₅⟩ := (s₂ _).mp k₁
      obtain ⟨⟨s₆, f₆⟩, l₆, k₆, e₆⟩ := (s₁ _).mp k₅
      cases e₆; cases e₅; cases e₁
      exact ⟨_, _, _, k₆, rfl⟩
    · rintro ⟨s', f', l', k, rfl⟩
      exact ⟨s', g.spec, _, (s₃ _).mpr ⟨_, _, (s₂ _).mpr ⟨_, _, _, (s₁ _).mpr ⟨_, _, k, rfl⟩, rfl⟩, rfl⟩, rfl⟩

/-- **The steps of a configuration** are those of the instructions that the machine has at hand, if they have any. -/
theorem moves_at (c : Config) {l : List Instr} (m : Moves H P ⟨⟨c.store.spec, c.frame.spec⟩, l⟩) :
    ∀ e, Spec.Step H P (c.at_ l) e ↔ ∃ s' f' l', Spec.Step H P ⟨⟨c.store.spec, c.frame.spec⟩, l⟩ ⟨⟨s', f'⟩, l'⟩ ∧ e = inCallers s' c.frame.arity f' c.callers (inBlocks c.frame.blocks l') := by
  obtain ⟨m₁, s₁⟩ := moves_inBlocks c.frame.blocks m
  obtain ⟨-, s₂⟩ := moves_inCallers c.callers (n := c.frame.arity) m₁
  refine fun e => (s₂ e).trans ⟨?_, ?_⟩
  · rintro ⟨s', f', l', k, rfl⟩
    obtain ⟨z, l₁, k₁, e₁⟩ := (s₁ _).mp k
    cases e₁
    exact ⟨_, _, l₁, k₁, rfl⟩
  · rintro ⟨s', f', l', k, rfl⟩
    exact ⟨s', f', _, (s₁ _).mpr ⟨_, _, k, rfl⟩, rfl⟩

/-! ## The ways out of a block -/

/-- Instructions that have no step, and hold no `rethrow`: what leaves a block. -/
structure Out (H : Host) (P : Choices) (l : List Instr) : Prop where
  halts : Halts H P l
  quiet : Quiet l

theorem out_values (vs : List Val) : Out H P (valueCode vs) := ⟨halts_values vs, quiet_values⟩
theorem quiet_br {us : List Val} {l : LabelIdx} {is : List Instr} : Quiet (valueCode us ++ .BR l :: is) := quiet_at rfl (by simp) fun b m => by cases b <;> simp [Around.wrap]
theorem out_br {us : List Val} {l : LabelIdx} {is : List Instr} : Out H P (valueCode us ++ .BR l :: is) := ⟨halts_br, quiet_br⟩
theorem out_return {us : List Val} {is : List Instr} : Out H P (valueCode us ++ .RETURN :: is) := ⟨halts_return, quiet_at rfl (by simp) fun b m => by cases b <;> simp [Around.wrap]⟩
theorem out_return_call {us : List Val} {yy : TypeUse} {is : List Instr} : Out H P (valueCode us ++ .RETURN_CALL_REF yy :: is) :=
  ⟨halts_return_call, quiet_at rfl (by simp) fun b m => by cases b <;> simp [Around.wrap]⟩
theorem out_trap : Out H P [.TRAP] := ⟨halts_trap, quiet_at (us := []) (is := []) rfl (by simp) fun b m => by cases b <;> simp [Around.wrap]⟩
theorem out_thrown (a : ExnAddr) : Out H P (thrown a) := ⟨halts_throw (.inl rfl), quiet_at (us := [.REF_EXN_ADDR a]) (is := []) rfl (by simp) fun b m => by cases b <;> simp [Around.wrap]⟩
theorem out_delegating (a : ExnAddr) (k : Nat) : Out H P [.REF_EXN_ADDR a, .DELEGATING k] :=
  ⟨halts_throw (.inr ⟨k, rfl⟩), quiet_at (us := [.REF_EXN_ADDR a]) (is := []) rfl (by simp) fun b m => by cases b <;> simp [Around.wrap]⟩

/-- What leaves something that is around instructions, with nothing beside it. -/
theorem out_of (a : Around) {z : State} {l out : List Instr} (o : Out H P l) (h : exitOf z a l = some out) : Goes H P ⟨z, [a.wrap l]⟩ ⟨z, out⟩ := by
  simpa using goes_out a (o.halts z) o.quiet h [] []

/-- And the same with what stands below and behind the block. -/
theorem out_of_block (a : Around) {z : State} {l out : List Instr} (o : Out H P l) (h : exitOf z a l = some out) (b : Block) :
    Goes H P ⟨z, valueCode b.below.reverse ++ ([a.wrap l] ++ b.rest)⟩ ⟨z, valueCode b.below.reverse ++ (out ++ b.rest)⟩ := by
  simpa using goes_out a (o.halts z) o.quiet h b.below.reverse b.rest

/-- Out of a block in which one thing is around the instructions. -/
theorem out_one {z : State} {b : Block} {a : Around} {l l' : List Instr} (e : b.around = [a]) (o : Out H P l) (h : exitOf z a l = some l') :
    Goes H P ⟨z, b.within l⟩ ⟨z, valueCode b.below.reverse ++ (l' ++ b.rest)⟩ := by
  unfold Block.within
  rw [e]
  exact out_of_block a o h b

/-- And in which two are. -/
theorem out_two {z : State} {b : Block} {a a' : Around} {l l' l'' : List Instr} (e : b.around = [a, a']) (o : Out H P l) (h : exitOf z a l = some l') (o' : Out H P l') (h' : exitOf z a' l' = some l'') :
    Goes H P ⟨z, b.within l⟩ ⟨z, valueCode b.below.reverse ++ (l'' ++ b.rest)⟩ := by
  unfold Block.within
  rw [e]
  refine .trans ?_ (out_of_block a' o' h' b)
  simpa [wraps] using (out_of a o h).wrap a' b.below.reverse b.rest

/-- One thing is around the instructions of a block, or two. -/
theorem around_cases (b : Block) : (∃ a, b.around = [a]) ∨ ∃ a a', b.around = [a, a'] := by
  unfold Block.around
  cases b.handler
  · exact .inl ⟨_, rfl⟩
  all_goals exact .inr ⟨_, _, rfl⟩

/-- What passes each part of a block as it is, leaves the block. -/
theorem passes {z : State} {b : Block} {l : List Instr} (o : Out H P l) (h : ∀ a ∈ b.around, exitOf z a l = some l) : Goes H P ⟨z, b.within l⟩ ⟨z, valueCode b.below.reverse ++ (l ++ b.rest)⟩ := by
  rcases around_cases b with ⟨a, e⟩ | ⟨a, a', e⟩ <;> rw [e] at h
  · exact out_one e o (h _ (.head _))
  · exact out_two e o (h _ (.head _)) o (h _ (.tail _ (.head _)))

theorem exit_values {z : State} (a : Around) (vs : List Val) : exitOf z a (valueCode vs) = some (valueCode vs) := by
  simp [exitOf]

/-- The values of a block whose instructions are done are on the stack. -/
theorem values_leave {z : State} {b : Block} (vs : List Val) : Goes H P ⟨z, b.within (valueCode vs.reverse)⟩ ⟨z, valueCode (vs ++ b.below).reverse ++ b.rest⟩ := by
  simpa using passes (out_values vs.reverse) fun a _ => exit_values a _

/-! ## Values for a way out -/

theorem split_some : ∀ {n : Nat} {vs taken below : List Val}, split n vs = some (taken, below) ↔ vs = taken ++ below ∧ taken.length = n
  | 0, vs, taken, below => by
    simp only [split, Option.some.injEq, Prod.mk.injEq, List.length_eq_zero_iff]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  | n + 1, [], taken, below => by
    simp only [split, reduceCtorEq, false_iff, not_and]
    intro e h
    have := congrArg List.length e
    simp at this; omega
  | n + 1, v :: vs, taken, below => by
    simp only [split, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists]
    constructor
    · rintro ⟨t, b, h, rfl, rfl⟩
      obtain ⟨rfl, rfl⟩ := split_some.mp h
      exact ⟨rfl, rfl⟩
    · rintro ⟨e, h⟩
      cases taken with
      | nil => cases h
      | cons t ts => cases e; exact ⟨ts, below, split_some.mpr ⟨rfl, by simpa using h⟩, rfl, rfl⟩

theorem split_none {n : Nat} {vs : List Val} : split n vs = none ↔ vs.length < n := by
  constructor
  · intro h
    refine Nat.lt_of_not_le fun le => ?_
    rw [split_some.mpr ⟨(List.take_append_drop n vs).symm, by simp; omega⟩] at h; cases h
  · intro h
    cases e : split n vs with
    | none => rfl
    | some p => obtain ⟨rfl, rfl⟩ := split_some.mp (e : split n vs = some (p.1, p.2)); simp at h; omega

/-- All values that go along on a way out of these blocks. -/
def along (vals : List Val) (left : List Block) : List Val := vals ++ left.flatMap (·.below)

theorem taking_some {n : Nat} {vals taken below : List Val} {left : List Block} (h : taking n vals left = some (taken, below)) : taken = (along vals left).take n ∧ n ≤ (along vals left).length := by
  unfold taking at h
  split at h
  · next e =>
    cases h
    obtain ⟨rfl, rfl⟩ := split_some.mp e
    simp [along]
  · obtain ⟨e, rfl⟩ := split_some.mp h
    simp [along, e]

theorem taking_none {n : Nat} {vals : List Val} {left : List Block} : taking n vals left = none ↔ (along vals left).length < n := by
  unfold taking
  split
  · next e =>
    obtain ⟨rfl, rfl⟩ := split_some.mp (e : split n vals = some (_, _))
    simp [along]
  · exact split_none

/-! ## Out of several blocks -/

variable {s : Wasm.Store} {z : State}

/-- Instructions that go through every block as they are, with the values below it. -/
def Passes (i : Instr) : Prop := ∀ (z : State) (a : Around) (us : List Val) (is : List Instr), exitOf z a (valueCode us ++ i :: is) = some (valueCode us ++ [i])

theorem passes_return : Passes .RETURN := fun z a us is => by simp [exitOf, front_append, front, value?]
theorem passes_return_call (yy : TypeUse) : Passes (.RETURN_CALL_REF yy) := fun z a us is => by simp [exitOf, front_append, front, value?]

theorem exit_trap (a : Around) : exitOf z a [.TRAP] = some [.TRAP] := by simp [exitOf, front, value?]

/-- Out of one block. -/
theorem one_passes {i : Instr} (p : Passes i) (o : ∀ us is, Out H P (valueCode us ++ i :: is)) {b : Block} {vals : List Val} {is : List Instr} :
    Goes H P ⟨z, b.within (valueCode vals.reverse ++ i :: is)⟩ ⟨z, valueCode (vals ++ b.below).reverse ++ i :: b.rest⟩ := by
  have first : Goes H P ⟨z, b.within (valueCode vals.reverse ++ i :: is)⟩ ⟨z, valueCode b.below.reverse ++ ((valueCode vals.reverse ++ [i]) ++ b.rest)⟩ := by
    rcases around_cases b with ⟨a, e⟩ | ⟨a, a', e⟩
    · exact out_one e (o _ _) (p ..)
    · exact out_two e (o _ _) (p ..) (o _ _) (p ..)
  simpa using first

/-- Out of all of these blocks. -/
theorem all_pass {i : Instr} (p : Passes i) (o : ∀ us is, Out H P (valueCode us ++ i :: is)) : ∀ (bs : List Block) (vals : List Val) (is : List Instr),
    ∃ is', Goes H P ⟨z, inBlocks bs (valueCode vals.reverse ++ i :: is)⟩ ⟨z, valueCode (along vals bs).reverse ++ i :: is'⟩
  | [], vals, is => ⟨is, by simpa [along, inBlocks] using .here⟩
  | b :: bs, vals, is => by
    obtain ⟨is', g⟩ := all_pass p o bs (vals ++ b.below) b.rest
    refine ⟨is', .trans (goes_inBlocks (bs := bs) (one_passes (b := b) p o)) ?_⟩
    simpa [along, List.append_assoc] using g

/-- A trap goes out of everything that is around it. -/
theorem trap_out : ∀ bs : List Block, Goes H P ⟨z, inBlocks bs [.TRAP]⟩ ⟨z, [.TRAP]⟩
  | [] => .here
  | b :: bs => by
    have inside : Goes H P ⟨z, b.within [.TRAP]⟩ ⟨z, valueCode b.below.reverse ++ ([.TRAP] ++ b.rest)⟩ := passes out_trap fun a _ => exit_trap a
    exact .trans (goes_inBlocks (bs := bs) inside) (.trans (goes_inBlocks (bs := bs) (leaves_rest (.inl rfl) _ _)) (trap_out bs))

/-! ## Branches -/

theorem exit_br (a : Around) (no_label : ∀ n again, a ≠ .label n again) (us : List Val) (l : LabelIdx) (is : List Instr) : exitOf z a (valueCode us ++ .BR l :: is) = some (valueCode us ++ [.BR l]) := by
  cases a with
  | label n again => exact (no_label n again rfl).elim
  | _ => simp [exitOf, front_append, front, value?]

theorem exit_br_succ {n : Nat} {again : List Instr} {us : List Val} {l k : LabelIdx} {is : List Instr} (h : l.toNat = k.toNat + 1) :
    exitOf z (.label n again) (valueCode us ++ .BR l :: is) = some (valueCode us ++ [.BR k]) := by
  have e : uN.mk? 32 (l.toNat - 1) = some k := by
    have := k.isLt
    simp only [uN.mk?]
    rw [ite_eq_left (by omega)]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp; omega
  simp [exitOf, front_append, front, value?, h, show k.toNat + 1 - 1 = k.toNat by omega] at e ⊢
  simpa using e

theorem exit_br_zero {n : Nat} {again : List Instr} {us : List Val} {l : LabelIdx} {is : List Instr} (h : l.toNat = 0) (le : n ≤ us.length) :
    exitOf z (.label n again) (valueCode us ++ .BR l :: is) = some (valueCode (us.drop (us.length - n)) ++ again) := by
  simp [exitOf, front_append, front, value?, h, le]

/-- The label of a block, and what else is around its instructions, which a branch does not see. -/
theorem around_label (b : Block) : b.around = [.label b.arity b.again] ∨
    (∃ a, (∀ n again, a ≠ .label n again) ∧ b.around = [.label b.arity b.again, a]) ∨ ∃ a, (∀ n again, a ≠ .label n again) ∧ b.around = [a, .label b.arity b.again] := by
  unfold Block.around
  cases b.handler with
  | none => exact .inl rfl
  | table cs => exact .inr (.inl ⟨_, by simp, rfl⟩)
  | _ => exact .inr (.inr ⟨_, by simp, rfl⟩)

/-- A branch out of a block whose label it is not about. -/
theorem branch_past {b : Block} {vals : List Val} {l k : LabelIdx} {is : List Instr} (h : l.toNat = k.toNat + 1) :
    Goes H P ⟨z, b.within (valueCode vals.reverse ++ .BR l :: is)⟩ ⟨z, valueCode (vals ++ b.below).reverse ++ .BR k :: b.rest⟩ := by
  have first : Goes H P ⟨z, b.within (valueCode vals.reverse ++ .BR l :: is)⟩ ⟨z, valueCode b.below.reverse ++ ((valueCode vals.reverse ++ [.BR k]) ++ b.rest)⟩ := by
    rcases around_label b with e | ⟨a, no, e⟩ | ⟨a, no, e⟩
    · exact out_one e out_br (exit_br_succ h)
    · exact out_two e out_br (exit_br_succ h) out_br (exit_br a no _ _ _)
    · exact out_two e out_br (exit_br a no _ _ _) out_br (exit_br_succ h)
  simpa using first

theorem reverse_last (vals : List Val) (n : Nat) (le : n ≤ vals.length) : vals.reverse.drop (vals.reverse.length - n) = (vals.take n).reverse := by
  rw [List.length_reverse, List.drop_reverse, Nat.sub_sub_self le]

/-- Only a loop is begun again, and it has no clauses: what a branch to a `try_table` goes on with is behind it. -/
structure Block.Good (b : Block) : Prop where
  table : ∀ cs, b.handler = .table cs → b.again = []
  /-- What a loop is begun again with is the loop, and no block that is open. -/
  closed : ∀ (a : Around) (m : List Instr), b.again ≠ [a.wrap m]

theorem around_label_good {b : Block} (good : b.Good) : b.around = [.label b.arity b.again] ∨
    (∃ a, (∀ n again, a ≠ .label n again) ∧ b.around = [.label b.arity b.again, a] ∧ b.again = []) ∨ ∃ a, (∀ n again, a ≠ .label n again) ∧ b.around = [a, .label b.arity b.again] := by
  unfold Block.around
  cases e : b.handler with
  | none => exact .inl rfl
  | table cs => exact .inr (.inl ⟨_, by simp, rfl, good.table cs e⟩)
  | _ => exact .inr (.inr ⟨_, by simp, rfl⟩)

/-- A branch to the label of a block. -/
theorem branch_here {b : Block} (good : b.Good) {vals : List Val} {l : LabelIdx} {is : List Instr} (h : l.toNat = 0) (le : b.arity ≤ vals.length) :
    Goes H P ⟨z, b.within (valueCode vals.reverse ++ .BR l :: is)⟩ ⟨z, valueCode (vals.take b.arity ++ b.below).reverse ++ (b.again ++ b.rest)⟩ := by
  have le' : b.arity ≤ vals.reverse.length := by simpa using le
  have out (us : List Instr) : exitOf z (.label b.arity b.again) (valueCode vals.reverse ++ .BR l :: us) = some (valueCode (vals.take b.arity).reverse ++ b.again) := by
    rw [exit_br_zero h le', reverse_last vals _ le]
  have first : Goes H P ⟨z, b.within (valueCode vals.reverse ++ .BR l :: is)⟩ ⟨z, valueCode b.below.reverse ++ ((valueCode (vals.take b.arity).reverse ++ b.again) ++ b.rest)⟩ := by
    rcases around_label_good good with e | ⟨a, no, e, none_⟩ | ⟨a, no, e⟩
    · exact out_one e out_br (out is)
    · rw [none_] at e out ⊢
      refine out_two e out_br (out is) ?_ ?_ <;> rw [List.append_nil]
      · exact out_values _
      · rw [exit_values a]
    · exact out_two e out_br (exit_br a no _ _ _) out_br (out [])
  simpa using first

/-- Without values enough, a branch to the label of a block stands still. -/
theorem branch_short {b : Block} {vals : List Val} {l : LabelIdx} (h : l.toNat = 0) (less : vals.length < b.arity) (us : List Instr) :
    exitOf z (.label b.arity b.again) (valueCode vals.reverse ++ .BR l :: us) = none := by
  have less' : ¬ b.arity ≤ vals.reverse.length := by simpa using less
  generalize vals.reverse = us' at less'
  simp [exitOf, front_append, front, value?, h, less']

/-- **A branch through blocks**, to the label of the one behind them. -/
theorem branch_through : ∀ (left : List Block) {bs : List Block} {vals : List Val} {l k : LabelIdx} {is : List Instr}, l.toNat = left.length + k.toNat →
    ∃ is', Goes H P ⟨z, inBlocks (left ++ bs) (valueCode vals.reverse ++ .BR l :: is)⟩ ⟨z, inBlocks bs (valueCode (along vals left).reverse ++ .BR k :: is')⟩
  | [], bs, vals, l, k, is, h => by
    obtain rfl : l = k := BitVec.eq_of_toNat_eq (by simpa using h)
    exact ⟨is, by simpa [along] using .here⟩
  | b :: left, bs, vals, l, k, is, h => by
    have small := l.isLt
    have next : (BitVec.ofNat 32 (left.length + k.toNat) : LabelIdx).toNat = left.length + k.toNat := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by simp at h; omega)
    obtain ⟨is', g⟩ := branch_through left (bs := bs) (vals := vals ++ b.below) (l := BitVec.ofNat 32 (left.length + k.toNat)) (k := k) (is := b.rest) next
    refine ⟨is', .trans (goes_inBlocks (bs := left ++ bs) (branch_past (b := b) (by rw [next]; simp at h; omega))) ?_⟩
    simpa [along, List.append_assoc] using g

/-- A branch to a block. -/
theorem branch_to {left : List Block} {b : Block} {bs : List Block} (good : b.Good) {vals taken below : List Val} {l : LabelIdx} {is : List Instr} (h : l.toNat = left.length)
    (take : taking b.arity vals left = some (taken, below)) :
    Goes H P ⟨z, inBlocks (left ++ b :: bs) (valueCode vals.reverse ++ .BR l :: is)⟩ ⟨z, inBlocks bs (valueCode (taken ++ b.below).reverse ++ (b.again ++ b.rest))⟩ := by
  obtain ⟨is', g⟩ := branch_through (H := H) (P := P) (z := z) left (bs := b :: bs) (vals := vals) (l := l) (k := 0) (is := is) (by simpa using h)
  obtain ⟨rfl, le⟩ := taking_some take
  exact .trans g (goes_inBlocks (bs := bs) (branch_here (b := b) good rfl le))

/-! ## Out of a function -/

/-- The body of a function is in a label, which what goes out of the function passes. -/
theorem past_body {n : Nat} {l : List Instr} {i : Instr} {vals : List Val} {is : List Instr} (p : Passes i) (o : ∀ us is, Out H P (valueCode us ++ i :: is)) (e : l = valueCode vals ++ i :: is) :
    Goes H P ⟨z, [.LABEL n [] l]⟩ ⟨z, valueCode vals ++ [i]⟩ := by
  subst e; exact out_of (.label n []) (o _ _) (p ..)

/-- What is in a function, where it is called. -/
theorem goes_called {s s' : Wasm.Store} {n : Nat} {f f' g : Wasm.Frame} {l l' : List Instr} (h : Goes H P ⟨⟨s, f⟩, [.LABEL n [] l]⟩ ⟨⟨s', f'⟩, l'⟩) (us : List Val) (is : List Instr) :
    Goes H P ⟨⟨s, g⟩, valueCode us ++ .FRAME n f [.LABEL n [] l] :: is⟩ ⟨⟨s', g⟩, valueCode us ++ .FRAME n f' l' :: is⟩ := by
  simpa using h.frame n g us is

/-- What goes out of a function, where it is called. -/
theorem back {n : Nat} {f g : Wasm.Frame} {l out : List Instr} (o : Out H P l) (h : Leave s n l out) (us : List Val) (is : List Instr) :
    Goes H P ⟨⟨s, g⟩, valueCode us ++ .FRAME n f l :: is⟩ ⟨⟨s, g⟩, valueCode us ++ (out ++ is)⟩ :=
  goes_back (z := ⟨s, g⟩) (o.halts _) h us is

/-- The end of a function: its values are on the stack of the one that called it. -/
theorem end_of_function {f : Frame} {g : Wasm.Frame} {vals : List Val} (h : vals.length = f.arity) (us : List Val) (is : List Instr) :
    Goes H P ⟨⟨s, g⟩, valueCode us ++ f.called (valueCode vals.reverse) :: is⟩ ⟨⟨s, g⟩, valueCode (us ++ vals.reverse) ++ is⟩ := by
  have body : Goes H P ⟨⟨s, f.spec⟩, [.LABEL f.arity [] (valueCode vals.reverse)]⟩ ⟨⟨s, f.spec⟩, valueCode vals.reverse⟩ := out_of (.label _ _) (out_values _) (exit_values _ _)
  refine .trans (goes_called body us is) ?_
  simpa using back (out_values vals.reverse) (.values (by simpa using h)) us is

/-- A `return` with values enough. -/
theorem return_from {f : Frame} {g : Wasm.Frame} {vals : List Val} {js : List Instr} (h : f.arity ≤ vals.length) (us : List Val) (is : List Instr) :
    Goes H P ⟨⟨s, g⟩, valueCode us ++ f.called (valueCode vals.reverse ++ .RETURN :: js) :: is⟩ ⟨⟨s, g⟩, valueCode (us ++ (vals.take f.arity).reverse) ++ is⟩ := by
  refine .trans (goes_called (past_body passes_return (fun _ _ => out_return) rfl) us is) ?_
  have := back (H := H) (P := P) (f := f.spec) (g := g) (s := s) (n := f.arity) (out_return (us := vals.reverse) (is := [])) (.return_ (by simpa using h)) us is
  rw [reverse_last vals _ h] at this
  simpa using this

/-- A tail call with arguments enough: the call, where the function is called. -/
theorem return_call_from {f : Frame} {g : Wasm.Frame} {vals : List Val} {a : FuncAddr} {k : Nat} {yy : TypeUse} {js : List Instr} (t : Takes s a k) (h : k ≤ vals.length) (us : List Val) (is : List Instr) :
    Goes H P ⟨⟨s, g⟩, valueCode us ++ f.called (valueCode (.REF_FUNC_ADDR a :: vals).reverse ++ .RETURN_CALL_REF yy :: js) :: is⟩
      ⟨⟨s, g⟩, valueCode (us ++ (vals.take k).reverse) ++ .REF_FUNC_ADDR a :: .CALL_REF yy :: is⟩ := by
  refine .trans (goes_called (past_body (passes_return_call yy) (fun _ _ => out_return_call) rfl) us is) ?_
  rw [List.reverse_cons]
  have := back (H := H) (P := P) (f := f.spec) (g := g) (s := s) (n := f.arity) (out_return_call (us := vals.reverse ++ [.REF_FUNC_ADDR a]) (yy := yy) (is := [])) (.call t (by simpa using h)) us is
  rw [reverse_last vals _ h] at this
  simpa using this

theorem return_call_null {f : Frame} {g : Wasm.Frame} {vals : List Val} {yy : TypeUse} {js : List Instr} (us : List Val) (is : List Instr) :
    Goes H P ⟨⟨s, g⟩, valueCode us ++ f.called (valueCode (.REF_NULL_ADDR :: vals).reverse ++ .RETURN_CALL_REF yy :: js) :: is⟩ ⟨⟨s, g⟩, valueCode us ++ ([.TRAP] ++ is)⟩ := by
  refine .trans (goes_called (past_body (passes_return_call yy) (fun _ _ => out_return_call) rfl) us is) ?_
  rw [List.reverse_cons]
  exact back (out_return_call (us := vals.reverse ++ [.REF_NULL_ADDR]) (yy := yy) (is := [])) .null us is

/-- A trap out of a function. -/
theorem trap_from (n : Nat) (f : Wasm.Frame) {g : Wasm.Frame} (us : List Val) (is : List Instr) : Goes H P ⟨⟨s, g⟩, valueCode us ++ .FRAME n f [.LABEL n [] [.TRAP]] :: is⟩ ⟨⟨s, g⟩, [.TRAP]⟩ := by
  have body : Goes H P ⟨⟨s, f⟩, [.LABEL n [] [.TRAP]]⟩ ⟨⟨s, f⟩, [.TRAP]⟩ := out_of (.label _ _) out_trap (exit_trap _)
  exact .trans (goes_called body us is) (.trans (back out_trap .trap us is) (leaves_rest (.inl rfl) us is))

/-- And an exception. -/
theorem exception_from {f : Frame} {g : Wasm.Frame} {a : ExnAddr} (us : List Val) (is : List Instr) : Goes H P ⟨⟨s, g⟩, valueCode us ++ f.called (thrown a) :: is⟩ ⟨⟨s, g⟩, thrown a⟩ := by
  have body : Goes H P ⟨⟨s, f.spec⟩, [.LABEL f.arity [] (thrown a)]⟩ ⟨⟨s, f.spec⟩, thrown a⟩ := out_of (.label _ _) (out_thrown a) (by simp [exitOf, front, value?, thrownTo])
  exact .trans (goes_called body us is) (.trans (back (out_thrown a) .exception us is) (leaves_rest (.inr (.inl ⟨a, rfl⟩)) us is))

/-- **A trap ends the run**: it goes out of every block and every function. -/
theorem trap_ends : ∀ (gs : List Frame) (n : Nat) (f : Wasm.Frame), ∃ f', Goes H P (inCallers s n f gs [.TRAP]) ⟨⟨s, f'⟩, [.TRAP]⟩
  | [], _, f => ⟨f, .here⟩
  | g :: gs, n, f => by
    obtain ⟨f', rest⟩ := trap_ends gs g.arity g.spec
    refine ⟨f', .trans (goes_inCallers (gs := gs) ?_) rest⟩
    exact .trans (goes_inBlocks (by simpa using trap_from n f g.vals.reverse g.code)) (trap_out g.blocks)

theorem config_traps (c : Config) : ∃ f', Goes H P (c.at_ [.TRAP]) ⟨⟨c.store.spec, f'⟩, [.TRAP]⟩ := by
  obtain ⟨f', rest⟩ := trap_ends (H := H) (P := P) (s := c.store.spec) c.callers c.frame.arity c.frame.spec
  exact ⟨f', .trans (goes_inCallers (trap_out c.frame.blocks)) rest⟩

end Wasm.Machine
