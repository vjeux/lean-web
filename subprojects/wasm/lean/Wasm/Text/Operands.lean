import Wasm.Gen.ExecutionConfigurations

/-!
# What follows the keyword of a plain instruction

The rows of `Wasm.Gen.Keywords` are made from the productions of `Tplaininstr_`: each says what is read behind a keyword, and which instruction it is
(spec 016 FR2).
-/

namespace Wasm.Text

/-- What an index counts, under the names of the grammars. -/
inductive Space where
  | typeidx | tagidx | globalidx | memidx | tableidx | funcidx | dataidx | elemidx | localidx | labelidx
deriving DecidableEq

/-- "All table indices may be omitted from table instructions, defaulting to `0`", and "the memory index can be omitted in all memory instructions" (`text/instructions.rst`). -/
def Space.isOptional : Space → Bool
  | .tableidx | .memidx => true
  | _ => false

/-- The operands of a plain instruction. -/
inductive Row where
  | alone (i : Instr)
  | index (s : Space) (f : Idx → Instr)
  | indices (s_1 s_2 : Space) (f : Idx → Idx → Instr)
  /-- A type, and a field of it. -/
  | field (f : Idx → Idx → Instr)
  | lane (f : LaneIdx → Instr)
  /-- A memory, and a place in it with the alignment that it has where none is written. -/
  | memory (natural : Nat) (f : Idx → MemArg → Instr)
  | memoryLane (natural : Nat) (f : Idx → MemArg → LaneIdx → Instr)

end Wasm.Text
