import Host.Interface
import Wasm.Embedding

/-!
# What an agent has of WebAssembly

“Each agent has an associated store” (WebAssembly JavaScript Interface, 4). The steps of that text hand a store on as a value; here there is one, which changes, as in every engine: an operation on “_store_” is one on
the store as it is then (`docs/spec-issues/wasm-js-store-is-a-value.md`). With shared memories the store is the agent cluster's (the threads proposal, Internal storage, 1 to 3), and a page has one agent.

A Data Block that is “identified with” a memory has the bytes while code of the language runs, and the memory has them while WebAssembly runs: only one of the two runs at a time.
-/

namespace Web

open Ecma

/-- What `module_instantiate` and `func_invoke` call `error`, told apart for the exception that a program sees. -/
inductive Failure (M : Model) where
  | link
  /-- A memory or a table of the module is larger than an implementation may have. -/
  | limit
  /-- An active segment goes beyond its memory or its table. -/
  | segment
  | trap
  | exhausted
  /-- An exception that nothing in WebAssembly caught. -/
  | exception (a : Wasm.ExnAddr)
  /-- An error that JavaScript threw and that WebAssembly can't catch. -/
  | uncatchable (error : Value M)

structure Assembly (M : Model) where
  /-- The proposals that are on, by the profile (spec 016 FR4). -/
  features : Wasm.Features := {}
  store : Wasm.Embedding.Store := {}
  /-- The modules that were decoded, each with its bytes, and with its type when it is valid. A value names one by its number. -/
  modules : Array (Wasm.Module × ByteArray × Option Wasm.ModuleType) := #[]
  /-- The defined types that values name by their number. -/
  types : Array Wasm.DefType := #[]
  /-- The functions of the host, each an Abstract Closure of the text. In the store a function has the number of one as its name. -/
  hosts : Array (Value M) := #[]
  /-- The runs that wait for the host, the newest first, each with its number. The store is in `store`, and none is in them. -/
  runs : List (Nat × Wasm.Embedding.Config) := []
  /-- How many runs there were. -/
  made : Nat := 0
  /-- The Data Block that is identified with a memory. That of a shared memory is a Shared Data Block, which stays the same for as long as the memory is there. -/
  blocks : List (Wasm.MemAddr × Ref) := []
  /-- The memories whose Data Block a program can look into, for it has got a buffer over one. The bytes of the others are copied for nobody: every element of their blocks is a word, and whoever reads one stops, so that no
  run goes on with bytes that are not the memory's. -/
  shown : List Wasm.MemAddr := []
  /-- The Shared Data Block with the length of a shared memory, for one that has a growable buffer. -/
  lengths : List (Wasm.MemAddr × Ref) := []
  /-- Why the last instantiation or call failed. -/
  failure : Failure M := .trap

/-- Every value of the language that is only here. -/
def Assembly.values {M : Model} (a : Assembly M) : List (Value M) :=
  let error : List (Value M) := match a.failure with
    | .uncatchable v => [v]
    | _ => []
  error ++ a.hosts.toList ++ (a.blocks ++ a.lengths).map fun (_, r) => .record r

end Web
