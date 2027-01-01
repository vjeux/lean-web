import Wasm.Embedding

/-!
# A program that embeds WebAssembly with the embedding interface alone

It decodes, parses, validates and instantiates a module, calls it, answers the function of the host that it calls, and uses every other operation at least once. What each answers is from the document's words (`appendix/embedding.rst`).
-/

namespace Wasm.Test.Embedding

open Wasm.Embedding
open Machine (Profile Outcome)

abbrev Store := Wasm.Embedding.Store

def P : Profile := Profile.deterministic

def i32 (n : Nat) : Val := Machine.i32 n

def functype (ts us : List ValType) : DefType := defined (.FUNC ts us)

/-- What it imports is what the host makes below, and `add` calls the host. -/
def text : String := "
  (import \"host\" \"double\" (func $double (param i32) (result i32)))
  (import \"host\" \"memory\" (memory 1))
  (import \"host\" \"table\" (table 2 funcref))
  (import \"host\" \"count\" (global $count (mut i32)))
  (import \"host\" \"bad\" (tag $bad (param i32)))
  (export \"double\" (func $double))
  (func (export \"add\") (param i32 i32) (result i32) (global.set $count (i32.add (global.get $count) (i32.const 1))) (i32.add (call $double (local.get 0)) (local.get 1)))
  (func (export \"throw\") (param i32) (throw $bad (local.get 0)))
  (func (export \"stop\") (i32.store8 (i32.const 7) (i32.const 42)) (unreachable))
  (func (export \"grow\") (result i32) (memory.grow (i32.const 2)))"

/-- A run with a host that doubles the number it is given. `memory.grow` is no end. -/
def finish : (times : Nat) → Paused → Option (Store × Outcome)
  | 0, _ => none
  | n + 1, .calls "double" [.CONST .I32 k] c => finish n (Embedding.run P 1000 (answered c [i32 (2 * k.toNat)]))
  | n + 1, .grown _ c => finish n (Embedding.run P 1000 c)
  | _, .ends s o => some (s, o)
  | _, _ => none

/-- The call of a function that an instance exports. -/
def callName (s : Store) (i : Nat) (name : String) (arguments : List Val) : Option (Store × Outcome) := do
  let .FUNC a ← instance_export s i name.toList | none
  finish 5 (Embedding.run P 1000 (← func_invoke s a arguments))

def embeds : Option Bool := do
  let m ← module_parse text
  let mt ← module_validate m
  let (s, double) ← func_alloc store_init (functype [.I32] [.I32]) "double"
  let (s, memory) ← mem_alloc P s (.PAGE .I32 ⟨1, none⟩ none)
  let (s, table) ← table_alloc P s ⟨.I32, ⟨2, none⟩, .REF (some .NULL) .FUNC⟩ .REF_NULL_ADDR
  let (s, count) := global_alloc s ⟨some .MUT, .I32⟩ (i32 5)
  let (s, bad) := tag_alloc s (functype [.I32] [])
  let imports : List ExternAddr := [.FUNC double, .MEM memory, .TABLE table, .GLOBAL count, .TAG bad]
  -- The types of what is given are those of the imports, in their order.
  let wanted := module_imports m mt
  let (i, c) ← (module_instantiate P s m imports).toOption
  let (s, .values []) ← finish 1 (Embedding.run P 1000 c) | none
  let (s, sum) ← callName s i "add" [i32 20, i32 2]
  let (s, thrown_) ← callName s i "throw" [i32 9]
  let (s, trap) ← callName s i "stop" []
  let (s, old) ← callName s i "grow" []
  let .exception x := thrown_ | none
  let refuses (given : List ExternAddr) (why : Machine.LinkError) : Bool := match module_instantiate P s m given with
    | .error (.link w) => w = why
    | _ => false
  return wanted.map (fun (a, b, _) => (String.ofList a, String.ofList b)) = [("host", "double"), ("host", "memory"), ("host", "table"), ("host", "count"), ("host", "bad")] ∧
    (module_exports m mt).map (fun (a, _) => String.ofList a) = ["double", "add", "throw", "stop", "grow"] ∧
    sum = .values [i32 42] ∧ global_read s count = some (i32 6) ∧
    -- The exception of the tag `bad` has the number.
    exn_tag s x = some bad ∧ exn_read s x = some [i32 9] ∧
    -- What a call wrote before its trap stays.
    trap = .trap .unreachable ∧ mem_read s memory 7 = some 42 ∧
    old = .values [i32 1] ∧ mem_size s memory = some 3 ∧
    -- An import is exported again as the same function, and nothing has this name.
    instance_export s i "double".toList = some (.FUNC double) ∧ instance_export s i "nothing".toList = none ∧
    -- A call with another number of arguments is none, and so is an instance with fewer imports, or others.
    (func_invoke s double []).isNone ∧ refuses imports.tail .missing ∧ refuses (imports.take 4 ++ [.GLOBAL count]) (.incompatible 4)

/-- spec 016 FR15: **modules, instances and calls** by the interface alone. -/
def a_program_embeds_a_module : Bool := embeds = some true

#guard a_program_embeds_a_module

def allocates : Option Bool := do
  let (s, f) ← func_alloc store_init (functype [.I32] [.I32]) "f"
  let (s, t) ← table_alloc P s ⟨.I32, ⟨2, some 4⟩, .REF (some .NULL) .FUNC⟩ .REF_NULL_ADDR
  let s ← table_write s t 1 (.REF_FUNC_ADDR f)
  let s ← table_grow P s t 2 (.REF_FUNC_ADDR f)
  let (s, m) ← mem_alloc P s (.PAGE .I64 ⟨1, some 2⟩ none)
  let s ← mem_write s m 65535 7
  let s ← mem_grow P s m 1
  let (s, g) := global_alloc s ⟨none, .I32⟩ (i32 1)
  let (s, v) := global_alloc s ⟨some .MUT, .I32⟩ (i32 1)
  let s ← global_write s v (i32 2)
  let (s, e) := tag_alloc s (functype [] [])
  let (s, x) := exn_alloc s e [i32 3]
  return func_type s f = some (functype [.I32] [.I32]) ∧ (func_alloc s (defined (.STRUCT [])) "f").isNone ∧
    table_type s t = some ⟨.I32, ⟨4, some 4⟩, .REF (some .NULL) .FUNC⟩ ∧ table_size s t = some 4 ∧ (List.range 5).map (table_read s t) = [some .REF_NULL_ADDR, some (.REF_FUNC_ADDR f), some (.REF_FUNC_ADDR f), some (.REF_FUNC_ADDR f), none] ∧
    (table_write s t 4 .REF_NULL_ADDR).isNone ∧ (table_grow P s t 1 .REF_NULL_ADDR).isNone ∧
    mem_type s m = some (.PAGE .I64 ⟨2, some 2⟩ none) ∧ mem_size s m = some 2 ∧ mem_read s m 65535 = some 7 ∧ mem_read s m 131071 = some 0 ∧ mem_read s m 131072 = none ∧ (mem_write s m 131072 0).isNone ∧ (mem_grow P s m 1).isNone ∧
    -- A global that is not mutable can't be written.
    (global_write s g (i32 2)).isNone ∧ global_read s v = some (i32 2) ∧ global_type s g = some ⟨none, .I32⟩ ∧
    tag_type s e = some (functype [] []) ∧ exn_tag s x = some e ∧ exn_read s x = some [i32 3] ∧
    -- A function has its own type, `(ref func)` is above it, and `(ref extern)` is not.
    ref_type s (.REF_FUNC_ADDR f) = some (.REF none (functype [.I32] [.I32]).toHeapType) ∧ match_valtype (.REF none (functype [.I32] [.I32]).toHeapType) (.REF none .FUNC) ∧ !match_valtype (.REF none .FUNC) (.REF none .EXTERN) ∧
    ref_type s (.REF_FUNC_ADDR 1) = none ∧ val_default .I64 = some (.CONST .I64 0) ∧ val_default (.REF none .FUNC) = none ∧
    -- A memory with more pages can stand where one with fewer is asked for, and one with a smaller maximum where a larger one is.
    match_externtype (.MEM (.PAGE .I32 ⟨2, some 3⟩ none)) (.MEM (.PAGE .I32 ⟨1, some 4⟩ none)) ∧ !match_externtype (.MEM (.PAGE .I32 ⟨2, none⟩ none)) (.MEM (.PAGE .I32 ⟨1, some 4⟩ none))

/-- spec 016 FR15: what a store gives back, and what is an error. -/
def what_is_allocated_is_there : Bool := allocates = some true

#guard what_is_allocated_is_there

/-- spec 016 FR15: what is no module, and what is not valid. -/
def errors_are_told : Bool :=
  let empty : ByteArray := ⟨#[0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00]⟩
  (module_decode empty).isSome ∧ (module_decode (empty.extract 0 7)).isNone ∧ (module_parse "(module)").isSome ∧ (module_parse "(modul)").isNone ∧
    ((module_parse "(func (result i32))").bind (module_validate ·)).isNone

#guard errors_are_told

end Wasm.Test.Embedding
