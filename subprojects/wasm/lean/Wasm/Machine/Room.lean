import Wasm.Machine.Config

/-!
# What there is room for

How much of each dimension of the document's appendix (`appendix/implementation.rst`, Execution) a configuration has, as the machine keeps it, and which dimension is over the limit of a profile (spec 016 FR13). That the
source's configuration has as much is `Steps.much_there`.
-/

namespace Wasm.Machine

open Limit (Entry firstOver)

/-- What a block has on the stack, from below: the values under it, and its label with what handles the exceptions in it. -/
def Block.entries (b : Block) : List Entry := b.below.map (fun _ => .value) ++ match b.handler with
  | .none => [.label b.arity]
  | .table _ => [.handler, .label b.arity]
  | .legacy _ | .delegate _ | .caught _ => [.label b.arity, .handler]

/-- What stands on the stack for these blocks, the first one innermost, below `above`. -/
def entriesIn : List Block → (above : List Entry) → List Entry
  | [], above => above
  | b :: bs, above => entriesIn bs (b.entries ++ above)

def Frame.entries (f : Frame) : List Entry := entriesIn f.blocks (f.vals.map fun _ => .value)

/-- The same for the functions that wait for a call to come back, the first one innermost. `arity` is that of the function that was called, whose body has a label. -/
def entriesOf : List Frame → (arity : Nat) → (above : List Entry) → List Entry
  | [], _, above => above
  | g :: gs, arity, above => entriesOf gs g.arity (g.entries ++ .frame :: .label arity :: above)

/-- The stack, from its bottom, without the values that the code begins with. -/
def Config.entries (c : Config) : List Entry := entriesOf c.callers c.frame.arity c.frame.entries

/-- How many values the code begins with. The rules see them on the stack. -/
def leading : List Instr → Nat
  | [] => 0
  | i :: is => if Limit.isValue i then leading is + 1 else 0

def largest {α : Type} (as : Array α) (size : α → Nat) : Nat := as.foldl (init := 0) fun n a => max n (size a)

/-- How much of a dimension there is. What a branch drops is known where it branches (`Profile.dropping`). -/
def Config.much (c : Config) : Limit.Execution → Nat
  | .moduleInstances => c.store.instances.size
  | .functionInstances => c.store.funcs.size
  | .tableInstances => c.store.tables.size
  | .memoryInstances => c.store.mems.size
  | .globalInstances => c.store.globals.size
  | .tagInstances => c.store.tags.size
  | .structureInstances => c.store.structs.size
  | .arrayInstances => c.store.arrays.size
  | .exceptionInstances => c.store.exns.size
  | .table => largest c.store.tables fun t => t.refs.size
  | .memory => largest c.store.mems fun m => m.bytes.size
  | .array => largest c.store.arrays fun a => a.fields.size
  | .frames => c.entries.count .frame
  | .labels => c.entries.countP fun | .label _ => true | _ => false
  | .values => c.entries.count .value + leading c.frame.code
  | .handlers => c.entries.count .handler
  | .droppedLabels | .droppedValues => 0

/-- The dimensions that are looked at before each step. Frames are counted by the calls. -/
def dimensions : List Limit.Execution :=
  [.moduleInstances, .functionInstances, .tableInstances, .memoryInstances, .globalInstances, .tagInstances, .structureInstances, .arrayInstances, .exceptionInstances, .table, .memory, .array, .labels, .values, .handlers]

/-- What is over the limit of a profile before a step. Nobody counts where a profile has no such limits. -/
def Profile.over (P : Profile) (c : Config) : Option (Limit.Execution × Nat) := P.most.bind fun most => firstOver most c.much dimensions

/-- What a branch to the label `l` drops. -/
def Config.drops (c : Config) (l : Nat) : Limit.Execution → Nat
  | .droppedLabels => (Limit.dropped 0 0 l c.entries.reverse).1
  | .droppedValues => (Limit.dropped 0 0 l c.entries.reverse).2
  | _ => 0

/-- What is over the limit of a profile when a branch goes to the label `l`. -/
def Profile.dropping (P : Profile) (c : Config) (l : Nat) : Option (Limit.Execution × Nat) := P.most.bind fun most => firstOver most (c.drops l) [.droppedLabels, .droppedValues]

/-- The most that a profile allows of a dimension. -/
def Profile.allowed (P : Profile) : Limit.Execution → Option Nat
  | .frames => P.frames
  | d => P.most.bind (· d)

end Wasm.Machine
