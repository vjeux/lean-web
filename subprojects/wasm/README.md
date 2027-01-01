# WebAssembly

The core language of WebAssembly, from its formal source, and the machine that runs it. Its JavaScript and Web APIs are in the main project.

This is a sub-project of lean-web: it uses nothing of JavaScript, and everything of it is in this folder ([spec 060](../../specs/060-sub-projects/spec.md)).

## Use it from Lean

**You can read a module from its text or its bytes, check it, and run it.** The definitions of the WebAssembly standard are here too, generated from its own formal source: its types and modules, its grammars, its validation and execution rules, and its arithmetic. So you can also prove things about them.

Reading from bytes, the check of a module and the arithmetic are proved to be what the standard says: `validate` accepts a module exactly if the standard's rules derive a type for it, and answers that type. The parser of the text and the machine are not yet: they give the answer of the standard's own test suite for each of its 65,535 commands, and the right one for the 1,132 commands of the scripts on annotations, the legacy exceptions and the proposals. Thirteen commands of the threads proposal on shared memories don't run yet.

How to add lean-web to your project is in the [main README](../../README.md#use-it-from-lean); build this library with `lake build Wasm`.

**Run a module.** Its text is parsed, checked and instantiated, and then a function that it exports is called:

```lean
import Wasm.Machine.Instance
import Wasm.Text.Parser
import Wasm.Validation.Modules

open Wasm Machine

/-- What a function that a module exports gives for these arguments. -/
def call (text name : String) (arguments : List Val) : Except String String := do
  let m ← (Text.parse text).mapError toString
  let _ ← (validate m).mapError toString
  let P := Profile.deterministic
  let (i, start) ← (instantiate P {} m []).mapError toString
  let .done store (.values _) := run P first 1000 start | throw "the module has no instance"
  let some c := callExport store i name arguments | throw "no such function"
  match run P first 100000 c with
  | .done _ outcome => return toString outcome
  | _ => throw "it goes on"

def factorial := "(module
  (func $f (export \"f\") (param $n i64) (result i64)
    (if (result i64) (i64.eqz (local.get $n))
      (then (i64.const 1))
      (else (i64.mul (local.get $n) (call $f (i64.sub (local.get $n) (i64.const 1))))))))"

#eval call factorial "f" [.CONST .I64 20]
-- Except.ok "[i64 2432902008176640000]"
#eval call "(func (export \"f\") (param i32) (result i32) (i32.div_s (i32.const 1) (local.get 0)))" "f" [i32 0]
-- Except.ok "trap: an integer is divided by 0"
#eval call "(func (export \"f\") (result f32) (f32.demote_f64 (f64.const 0.1)))" "f" []
-- Except.ok "[f32 13421773/134217728]"
#eval call "(func (export \"f\") (result i32) (i64.const 1))" "f" []
-- Except.error "[i32] is needed, and [i64] is there"
#eval call "(func (export \"f\") (i32.push 1))" "f" []
-- Except.error "the format does not have the word i32.push (at character 20)"
```

`run` goes on until the end, or for as many steps as you say, and answers with `Next`: `.done`, a call of a function that you have to answer (`.host`), or that it is not at its end yet (`.step`). Where the standard leaves something open, such as whether a memory grows or which NaN an operator gives, it asks for the number of a result, of so many: `first` takes the first one. `Outcome` tells values, traps, exceptions and a full stack apart, and each trap has its own name (`Trap.memoryBounds`). `Profile` has what the operators may choose, and room for frames, pages and table entries, which has no limit unless you give one.

**Read a module from its bytes.** `Binary.decode` takes the bytes of a `.wasm` file, and gives the module or says what is wrong with them, and where:

```lean
import Wasm.Binary.Modules

open Wasm

/-- `(module (func (export "add") (param i32 i32) (result i32) (i32.add (local.get 0) (local.get 1))))` -/
def add : ByteArray := ⟨#[
  0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00,
  0x01, 0x07, 0x01, 0x60, 0x02, 0x7F, 0x7F, 0x01, 0x7F,
  0x03, 0x02, 0x01, 0x00,
  0x07, 0x07, 0x01, 0x03, 0x61, 0x64, 0x64, 0x00, 0x00,
  0x0A, 0x09, 0x01, 0x07, 0x00, 0x20, 0x00, 0x20, 0x01, 0x6A, 0x0B]⟩

/-- How many instructions each function has, and what the module exports. -/
def about (bytes : ByteArray) : String := match Binary.decode bytes with
  | .ok m => s!"{m.funcs.map (·.expr.length)} {m.exports.map fun e => String.ofList e.name}"
  | .error why => toString why

#eval about add
-- "[3] [add]"
#eval about (add.extract 0 40)
-- "a length reaches beyond the end (at byte 32)"
#eval about "<html>".toUTF8
-- "the first four bytes are not those of a module (at byte 0)"

-- What is read is what the standard's grammar derives from these bytes, and there is no other module. A module of the release has nothing of a proposal
example (bytes : ByteArray) (m : Module) : Binary.decode bytes = .ok m ↔ Spec.Bmodule bytes.data.toList m ∧ m.IsRelease := Binary.decode_iff
```

A few bytes can ask for billions of locals, so a program that reads what others send gives a limit, as in `Binary.decode bytes { locals := some 50000 }`. It counts the locals that a function declares, and not its parameters. The limit of 50,000 in the JavaScript API counts both, so a module that is read with this one can still be too large for a browser.

**Set other limits.** The standard's appendix lists 61 things that an implementation may limit, from the number of types to the values that a branch drops, and here none has a limit until you give it one. `Limit.decode` and `Limit.parse` refuse a module that has more than you allow, and a run ends where there is more than its profile allows:

```lean
import Wasm.Limits.Refuse
import Wasm.Machine.Instance

open Wasm Machine

/-- Two functions in a module. -/
def small : Limit.Allowed := { structure_ := fun | .functions => some 2 | _ => none }

/-- A hundred calls in one another, and 1,000 values on the stack. -/
def P : Profile := { Profile.deterministic with frames := some 100, most := some fun | .values => some 1000 | _ => none }

/-- What becomes of a module's start function. -/
def start (text : String) : Except String String := do
  let m ← (Limit.parse small text).mapError toString
  let (_, c) ← (instantiate P {} m []).mapError toString
  match run P first 100000 c with
  | .done _ outcome => return toString outcome
  | _ => throw "it goes on"

#eval start "(func) (func) (func)"
-- Except.error "the number of functions is above the limit of 2"
#eval start "(func $f (call $f)) (start $f)"
-- Except.ok "the number of frames on the stack is above the limit of 100"
```

That a run ends so only where the standard's own stack or store has more is a theorem, `Limit.runs_end_at_a_limit`.

**Turn a proposal on.** Threads, the legacy exceptions, wide arithmetic and compact imports are not in the standard, though browsers have some or all of them. A module that has one is refused, unless you say that it is on:

```lean
import Wasm.Text.Parser
import Wasm.Validation.Modules

open Wasm

/-- Whether a text is a valid module with these proposals on, or what is wrong with it. -/
def check (text : String) (on : Features) : String := match Text.parse text on with
  | .error why => toString why
  | .ok m => match validate m on with
    | .error why => toString why
    | .ok _ => "valid"

def counter := "(memory 1 1 shared) (func (export \"next\") (result i32) (i32.atomic.rmw.add (i32.const 0) (i32.const 1)))"

#eval check counter {}
-- "the module needs threads (at character 12)"
#eval check counter { threads := true }
-- "valid"
#eval check "(memory 1 shared)" { threads := true }
-- "a shared memory has no maximum"
```

A thread that waits stops with `Next.wait`, and one that wakes others with `Next.notify`: your program says when a thread goes on, for the machine runs one of them at a time.

**Calculate as the standard does:**

```lean
import Wasm.Gen.NumericsScalar

open Wasm

-- i32.add wraps around; i32.div_s rounds toward zero, and by zero it traps
#eval Spec.iadd_ 32 0xFFFFFFFF 2
-- 0x00000001#32
#eval Spec.idiv_ 32 .S (-7) 2
-- some (some 0xfffffffd#32)
#eval Spec.idiv_ 32 .S 1 0
-- some none

/-- 1/10 as an `f32`: the nearest number that there is. -/
def tenth : Option (fN 32) := Spec.float_ 32 (1 / 10)

#eval tenth.bind (Spec.fval_ 32)
-- some (13421773 : Rat)/134217728
#eval tenth.bind (Spec.fbytes_ 32)
-- some [205, 204, 204, 61]
```

A name in `Spec` is the standard's own: `$iadd_` is `Spec.iadd_`, and `N` comes first, so `Spec.iadd_ 64` is `i64.add`. A number of N bits is Lean's own `BitVec N`; 0xfffffffd is -3. The outer `some` says that the standard has an answer, and the inner `none` is the trap. Where it allows several answers, such as the NaN of 0/0, you get all of them in a list.

**Use a store as an embedder does.** `Wasm.Embed` has the operations of the standard's embedding interface, each under its name there. What needs a run, such as `func_invoke`, is a relation: you can state and prove what it gives. To run it, use the machine above, which has a store of its own, or the interface below.

```lean
import Wasm.Embed

open Wasm

/-- A memory of one page that is not shared, with 42 at the address 7. -/
def written : Option (Store × MemAddr) := do
  let (s, a) := Embed.mem_alloc Embed.store_init (.PAGE .I32 (.mk 1 none) none)
  return (← Embed.mem_write s a 7 42, a)

#eval written.bind fun (s, a) => Embed.mem_read s a 7
-- some 42
#eval written.bind fun (s, a) => Embed.mem_read s a 65536
-- none

-- What is written is read, whatever the store and the address
example {s s' : Store} {a : MemAddr} {i : U64} {b : Byte} (h : Embed.mem_write s a i b = some s') : Embed.mem_read s' a i = some b := by
  simpa using Embed.mem_read_write (a' := a) (j := i) h
```

**Embed it in a program.** `Wasm.Embedding` has the same operations as functions, on the machine's store, and `Embedding.is_the_documents` proves that each of them does what the standard says. A run goes on until your program has to do something, and here it answers a call:

```lean
import Wasm.Embedding

open Wasm Embedding

/-- It imports a function, and `f` calls it. -/
def caller := "(import \"host\" \"double\" (func $double (param i32) (result i32)))
  (func (export \"f\") (param i32) (result i32) (i32.add (call $double (local.get 0)) (i32.const 1)))"

/-- A run to its end, in at most so many parts. The host has one function, which doubles a number. -/
def finish : (parts : Nat) → Paused → Option (Embedding.Store × Machine.Outcome)
  | n + 1, .calls "double" [.CONST .I32 k] c => finish n (run .deterministic 1000 (answered c [.CONST .I32 (k + k)]))
  | _, .ends s outcome => some (s, outcome)
  | _, _ => none

/-- What `f` gives for 20. -/
def twenty : Option Machine.Outcome := do
  let m ← module_parse caller
  let _ ← module_validate m
  let (s, double) ← func_alloc store_init (defined (.FUNC [.I32] [.I32])) "double"
  let (i, c) ← (module_instantiate .deterministic s m [.FUNC double]).toOption
  let (s, _) ← finish 1 (run .deterministic 1000 c)
  let .FUNC f ← instance_export s i "f".toList | none
  let (_, outcome) ← finish 2 (run .deterministic 1000 (← func_invoke s f [.CONST .I32 20]))
  return outcome

#eval twenty.map toString
-- some "[i32 41]"
```

**Prove something about it.** `Wasm.Integers` has what each operation on integers is in Lean's own terms, so everything that Lean knows about bits can be used:

```lean
import Wasm.Integers

open Wasm

/-- Shifting left by one doubles a number, by the standard's definitions of `i32.shl` and `i32.add`. -/
example (a : iN 32) : Spec.ishl_ 32 a 1 = some (Spec.iadd_ 32 a a) := by
  rw [Integers.ishl_ (by decide)]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [Spec.iadd_, Nat.shiftLeft_eq, Nat.mul_two]
```

For floats, `Wasm.Numbers.float_iff` says that `Spec.float_` rounds as the standard defines it, for every rational number, and `Wasm.Nans.mem_nans` which NaNs an operation can give.

**What can be calculated today:** every operation on integers, floats and vectors, and every conversion, exactly as the standard defines them. Every module of the standard can be read, checked and run. Where the standard allows several results, a run can take any of them, also one of the 2^52 NaNs that an operation on a NaN may give, and nothing makes a list of them. Names, custom sections and branch hints that a text has as annotations are read by `Annotations.ofText`, with the module, and `Annotations.order` says where the sections go. From the bytes of a module `Extended.ofBytes` reads the names, and `Metadata.likelihoods` what is known of each branch. Where its text contradicts itself, [DIFFERENCES.md](../../DIFFERENCES.md#webassembly) says what runs here, and the same for [the proposals](../../DIFFERENCES.md#webassemblys-proposals). **Not there yet:** the proofs about the parser, the check and the machine; and the JavaScript API.

- [Spec 016](specs/016-webassembly/spec.md) says what it has to do, and which tests hold it to that.
- `lean/Wasm/` is its library, `Wasm`. It imports nothing but Lean's own library.
- `crates/spectec` reads the standard's formal source, `crates/wasm-gen` writes `lean/Wasm/Gen/` from it, and `crates/wasm-tests` asks the library what the suites say: `cargo xtask conformance wasm/core`, and `wasm/custom`, `wasm/legacy`, `wasm/proposals` and `wasm/threads`. `wasm/js-api`, `wasm/js-promise-integration` and `wasm/esm-integration` are programs in JavaScript, and ask all of it with the JavaScript API (`lean/Web/Assembly/` of the main project). `crates/wasm-texts` lists what the proposals and the legacy instructions say, for `cargo xtask coverage`. `spec-data/` has the corrections of the standard's text, and which theorem says what each of its sentences says.

To build it and to check it alone, from the root of the repository:

```
lake build Wasm
cargo xtask full-check --cycle --sub-project wasm
```
