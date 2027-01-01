import Wasm.Gen.ExecutionConfigurations

/-!
# How much a running program has

The dimensions of a run that an implementation may limit (`appendix/implementation.rst`, Execution), and how much of each a configuration has (spec 016 FR13).
-/

namespace Wasm

namespace Limit

/-- "Restrictions on the following dimensions may be imposed during execution of a WebAssembly program" (Execution). -/
inductive Execution where
  /-- "the number of allocated module instances". The store has none of its own, so its owner counts them. -/
  | moduleInstances
  /-- "the number of allocated function instances" -/
  | functionInstances
  /-- "the number of allocated table instances" -/
  | tableInstances
  /-- "the number of allocated memory instances" -/
  | memoryInstances
  /-- "the number of allocated global instances" -/
  | globalInstances
  /-- "the number of allocated tag instances" -/
  | tagInstances
  /-- "the number of allocated structure instances" -/
  | structureInstances
  /-- "the number of allocated array instances" -/
  | arrayInstances
  /-- "the number of allocated exception instances" -/
  | exceptionInstances
  /-- "the size of a table instance" -/
  | table
  /-- "the size of a memory instance" -/
  | memory
  /-- "the size of an array instance" -/
  | array
  /-- "the number of frames on the stack" -/
  | frames
  /-- "the number of labels on the stack" -/
  | labels
  /-- "the number of values on the stack" -/
  | values
  /-- "the number of handlers on the stack" -/
  | handlers
  /-- "the number of labels dropped from the stack by a branch instruction" -/
  | droppedLabels
  /-- "the number of values dropped from the stack by a branch instruction" -/
  | droppedValues
deriving DecidableEq, Repr

def Execution.all : List Execution :=
  [.moduleInstances, .functionInstances, .tableInstances, .memoryInstances, .globalInstances, .tagInstances, .structureInstances, .arrayInstances, .exceptionInstances, .table, .memory, .array, .frames, .labels, .values, .handlers,
    .droppedLabels, .droppedValues]

theorem Execution.every (d : Execution) : d ∈ Execution.all := by cases d <;> simp [Execution.all]

/-- What it is, for a message. -/
def Execution.text : Execution → String
  | .moduleInstances => "the number of module instances"
  | .functionInstances => "the number of function instances"
  | .tableInstances => "the number of table instances"
  | .memoryInstances => "the number of memory instances"
  | .globalInstances => "the number of global instances"
  | .tagInstances => "the number of tag instances"
  | .structureInstances => "the number of structures"
  | .arrayInstances => "the number of arrays"
  | .exceptionInstances => "the number of exceptions"
  | .table => "the size of a table"
  | .memory => "the size of a memory"
  | .array => "the size of an array"
  | .frames => "the number of frames on the stack"
  | .labels => "the number of labels on the stack"
  | .values => "the number of values on the stack"
  | .handlers => "the number of handlers on the stack"
  | .droppedLabels => "the number of labels that a branch drops"
  | .droppedValues => "the number of values that a branch drops"

/-- What is said where there is more than is allowed. -/
def above (what : String) (most : Nat) : String := s!"{what} is above the limit of {most}"

/-- The largest of them. -/
def most (ns : List Nat) : Nat := ns.foldl max 0

/-! ## How much a running program has -/

/-- What can be on the stack. A label has the number of values that a branch to it takes along. -/
inductive Entry where
  | value
  | label (arity : Nat)
  | frame
  | handler
deriving DecidableEq

def isValue : Instr → Bool
  | .CONST _ _ | .VCONST _ _ | .REF_I31_NUM _ | .REF_NULL_ADDR | .REF_STRUCT_ADDR _ | .REF_ARRAY_ADDR _ | .REF_FUNC_ADDR _ | .REF_EXN_ADDR _ | .REF_HOST_ADDR _ | .REF_EXTERN _ => true
  | _ => false

mutual
/-- The stack, from its bottom: the values in front of the next instruction, and what is in that one, if it is a label, a frame or a handler. What stands behind it is still to be
executed. -/
def stack : List Instr → List Entry
  | [] => []
  | i :: is => if isValue i then .value :: stack is else stackIn i
def stackIn : Instr → List Entry
  | .LABEL n _ is => .label n :: stack is
  | .FRAME _ _ is => .frame :: stack is
  | .HANDLER _ _ is | .LEGACY _ _ is | .DELEGATE _ _ is | .CAUGHT _ _ is => .handler :: stack is
  | _ => []
end

mutual
/-- The next instruction. -/
def next : List Instr → Option Instr
  | [] => none
  | i :: is => if isValue i then next is else nextIn i
def nextIn : Instr → Option Instr
  | .LABEL _ _ is | .FRAME _ _ is | .HANDLER _ _ is | .LEGACY _ _ is | .DELEGATE _ _ is | .CAUGHT _ _ is => next is
  | i => some i
end

/-- What a branch to the label `l` drops from the stack, whose top is in front here: how many labels, the one that it goes to included, and how many values. `values` are those that were seen; as many as the label
says go along with the branch. -/
def dropped (labels values : Nat) : (l : Nat) → List Entry → Nat × Nat
  | _, [] => (labels, values)
  | 0, .label n :: _ => (labels + 1, values - n)
  | l + 1, .label _ :: es => dropped (labels + 1) values l es
  | l, .value :: es => dropped labels (values + 1) l es
  | l, _ :: es => dropped labels values l es

/-- How much of a dimension a program has while it runs. `modules` is the number of module instances that were allocated. -/
def Execution.of (modules : Nat) (c : Config) : Execution → Nat
  | .moduleInstances => modules
  | .functionInstances => c.state.store.FUNCS.length
  | .tableInstances => c.state.store.TABLES.length
  | .memoryInstances => c.state.store.MEMS.length
  | .globalInstances => c.state.store.GLOBALS.length
  | .tagInstances => c.state.store.TAGS.length
  | .structureInstances => c.state.store.STRUCTS.length
  | .arrayInstances => c.state.store.ARRAYS.length
  | .exceptionInstances => c.state.store.EXNS.length
  | .table => most (c.state.store.TABLES.map fun t => t.REFS.length)
  | .memory => most (c.state.store.MEMS.map fun m => m.BYTES.length)
  | .array => most (c.state.store.ARRAYS.map fun a => a.FIELDS.length)
  | .frames => (stack c.instrs).count .frame
  | .labels => (stack c.instrs).countP fun | .label _ => true | _ => false
  | .values => (stack c.instrs).count .value
  | .handlers => (stack c.instrs).count .handler
  | .droppedLabels => (drops c).1
  | .droppedValues => (drops c).2
where
  /-- What the next instruction drops, if it is a branch. -/
  drops (c : Config) : Nat × Nat := match next c.instrs with
    | some (.BR l) => dropped 0 0 l.toNat (stack c.instrs).reverse
    | _ => (0, 0)

/-! ## What is exceeded -/

/-- "If the limits of an implementation are exceeded for a given module, then the implementation may reject the validation, compilation, or instantiation of that module with an
implementation-specific error": the error is the dimension that is exceeded. -/
def Exceeded {δ : Type} (limit : δ → Option Nat) (much : δ → Nat) (d : δ) : Prop := ∃ n, limit d = some n ∧ n < much d

/-- spec 016 FR13: without limits nothing is exceeded. -/
theorem nothing_is_exceeded {δ : Type} (much : δ → Nat) (d : δ) : ¬Exceeded (fun _ => none) much d := by
  rintro ⟨n, h, _⟩; cases h

/-- The first of some dimensions of which there is more than is allowed, with what is allowed. -/
def firstOver {δ : Type} (most : δ → Option Nat) (much : δ → Nat) (ds : List δ) : Option (δ × Nat) :=
  ds.findSome? fun d => (most d).bind fun n => if n < much d then some (d, n) else none

theorem firstOver_some {δ : Type} {most : δ → Option Nat} {much : δ → Nat} {ds : List δ} {d : δ} {n : Nat} (h : firstOver most much ds = some (d, n)) : d ∈ ds ∧ most d = some n ∧ n < much d := by
  unfold firstOver at h
  obtain ⟨d', m, e⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨n', e', h⟩ := Option.bind_eq_some_iff.mp e
  split at h
  · next less => cases h; exact ⟨m, e', less⟩
  · cases h

/-- spec 016 FR13: **nothing is found exactly where nothing is exceeded**, when all dimensions are looked at. -/
theorem firstOver_none {δ : Type} {most : δ → Option Nat} {much : δ → Nat} {ds : List δ} (all : ∀ d, d ∈ ds) : firstOver most much ds = none ↔ ∀ d, ¬Exceeded most much d := by
  unfold firstOver
  rw [List.findSome?_eq_none_iff]
  constructor
  · rintro h d ⟨n, e, less⟩
    have := h d (all d)
    rw [e, Option.bind_some, ite_eq_left less] at this; cases this
  · intro h d _
    cases e : most d with
    | none => rfl
    | some n => rw [Option.bind_some, ite_eq_right fun less => h d ⟨n, e, less⟩]

end Limit

end Wasm
