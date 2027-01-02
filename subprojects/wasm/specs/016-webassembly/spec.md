**ID**: `016-webassembly` · **Created**: 2026-12-28 · **Status**: Draft · **Decider**: vjeux · **Owner**: wasm · **Builds on**: spec 010, spec 011, spec 014, spec 060

# WebAssembly

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

WebAssembly as browsers and Node run it: the core language, its JavaScript API and its Web API, whole. Its core specification is written formally, in SpecTec, so its text is read from that source, checked against the published text like ECMA-262 (spec 010), and made into Lean's own types, functions and relations; a machine of its own, proved to take exactly the steps the relations allow, runs it. Its memories, tables, globals, tags and garbage-collected objects are what JavaScript shares through the bindings. Where the core specification allows more than one result (the bits of a NaN, relaxed SIMD, whether memory grows, when resources run out), the semantics gives exactly the allowed set, and each engine profile pins what its engine does (spec 001 FR13). The core language is the sub-project `subprojects/wasm/` (spec 060) and knows nothing of JavaScript; the JavaScript and Web APIs are bindings in the main project's environments.

## Terms

- **Core specification**: the WebAssembly Core Specification at its latest published version (spec 003 FR7): the W3C Candidate Recommendation Draft of December 11 2026, version `20261211`, whose content is release 3.0.
- **The source**: the core specification's SpecTec text, the files `specification/wasm-latest/*.spectec` of the commit the published version was built from. **The document**: its prose, `document/core/`, with the formulas the source is spliced into.
- **JS API** and **Web API**: the WebAssembly JavaScript Interface and the WebAssembly Web API at their latest published versions, the drafts of the same day and commit.
- **Allowed set**: everything the core specification permits as the result of one operation.
- **Profile**: what one engine on one kind of processor does wherever an allowed set has more than one element (spec 012 FR8). The specification has *profiles* of its own, subsets of the language; they are called **language profiles** here.
- **Outcome**: how an invocation ends: with values, with a trap, with an uncaught exception, or out of resources.
- **Embedder**: what hosts the core language: the bindings, or a runner.
- **Proposal**: an extension that is not in the pinned version, with its own specification and tests.

## What there is

**The source**, 37 files, 9,357 lines. Every one MUST be read, and every definition in it is generated or listed (FR1).

| Part | Files | What it defines |
|---|---|---|
| Auxiliaries | `0.1-aux.vars`, `0.2-aux.num`, `0.3-aux.seq` | Sums, minima, operations on sequences |
| Syntax | `1.0-syntax.profiles`, `1.1-syntax.values`, `1.2-syntax.types`, `1.3-syntax.instructions`, `1.4-syntax.modules` | Bytes, integers, floating-point numbers, names; every type; every instruction; modules; free indices; substitution, rolling and unrolling of recursive types |
| Validation | `2.0-validation.contexts`, `2.1-validation.types`, `2.2-validation.subtyping`, `2.3-validation.instructions`, `2.4-validation.modules` | Contexts; well-formed types; matching; the typing of each instruction, of constant expressions and of modules |
| Numerics | `3.0-numerics.relaxed`, `3.1-numerics.scalar`, `3.2-numerics.vector` | Parameters of relaxed operations; every scalar and vector operation |
| Execution | `4.0-execution.configurations`, `4.1-execution.values`, `4.2-execution.types`, `4.3-execution.instructions`, `4.4-execution.modules` | The store, frames, labels and handlers; the reduction of each instruction; allocation, instantiation, invocation |
| Binary format | `5.1-binary.values`, `5.2-binary.types`, `5.3-binary.instructions`, `5.4-binary.modules` | LEB128 integers, names, every opcode, every section |
| Text format | `6.0-text.lexical`, `6.1-text.values`, `6.2-text.types`, `6.3-text.instructions`, `6.4-text.modules` | Tokens, numbers and strings, identifiers, folded instructions, abbreviations |
| Soundness | `7.0-soundness.contexts`, `7.1-soundness.configurations` | Typing of stores and configurations |
| Notation | `X.1` to `X.5` | The conventions the document explains |

**The document's appendices** that carry requirements: the embedding interface (`embedding.rst`, FR15), implementation limitations (`implementation.rst`, FR13), the validation algorithm (`algorithm.rst`, FR16), custom sections and annotations (`custom.rst`, FR17), language profiles (`profiles.rst`, FR3), soundness (`properties.rst`, FR16), and the indices of types, instructions and rules, which are the check that nothing is missing (FR1).

**What release 3.0 holds.** All of it is in, on by default:

| Release | Features |
|---|---|
| 1.0 | The first version, with imported and exported mutable globals |
| 2.0 | Sign extension; conversions that saturate instead of trapping; several values for blocks and functions; reference types and the table instructions; several tables; bulk memory and table instructions; 128-bit vectors |
| 3.0 | Constant expressions with arithmetic; tail calls; exceptions with `exnref`; several memories; 64-bit memories and tables; typed function references; garbage-collected structs, arrays and `i31`; relaxed vector instructions; language profiles; annotations in the text format; branch hints; in the JS API, string builtins |

**The instructions**, by the families of the source. Each family has its typing rules, its reduction rules, its opcodes and its text, and its files in the core suite:

| Family | Instructions |
|---|---|
| Parametric | `nop`, `unreachable`, `drop`, `select` with and without types |
| Blocks | `block`, `loop`, `if`/`else`, with block types that take parameters |
| Branches | `br`, `br_if`, `br_table`, `br_on_null`, `br_on_non_null`, `br_on_cast`, `br_on_cast_fail` |
| Calls | `call`, `call_ref`, `call_indirect`, `return`, `return_call`, `return_call_ref`, `return_call_indirect` |
| Exceptions | `throw`, `throw_ref`, `try_table` with `catch`, `catch_ref`, `catch_all`, `catch_all_ref` |
| Variables | `local.get`, `local.set`, `local.tee`, `global.get`, `global.set` |
| Tables and element segments | `table.get`, `table.set`, `table.size`, `table.grow`, `table.fill`, `table.copy`, `table.init`, `elem.drop` |
| Memories and data segments | Loads and stores of every number type, with every narrower width and sign; vector loads and stores, extending, splatting, zero-extending and by lane; `memory.size`, `memory.grow`, `memory.fill`, `memory.copy`, `memory.init`, `data.drop`; on any memory, with 32-bit or 64-bit addresses |
| References | `ref.null`, `ref.is_null`, `ref.as_non_null`, `ref.eq`, `ref.test`, `ref.cast`, `ref.func`, `ref.i31`, `i31.get_s`, `i31.get_u`, `any.convert_extern`, `extern.convert_any` |
| Structs | `struct.new`, `struct.new_default`, `struct.get`, `struct.get_s`, `struct.get_u`, `struct.set` |
| Arrays | `array.new`, `array.new_default`, `array.new_fixed`, `array.new_data`, `array.new_elem`, `array.get`, `array.get_s`, `array.get_u`, `array.set`, `array.len`, `array.fill`, `array.copy`, `array.init_data`, `array.init_elem` |
| Numbers | Constants; unary, binary, test and comparison operators of `i32`, `i64`, `f32` and `f64`; every conversion |
| Vectors | Constants, bitwise operators, and for every shape its unary, binary, ternary, test, comparison, shift, bitmask, swizzle, shuffle, extending, pairwise, dot product, narrowing and conversion operators, splats and lanes; the relaxed operators |

**Proposals beyond the pinned version** (FR4). Phases are those of the proposals' own list; the release where a feature came is from the engines' table on webassembly.org. Whether it is on is what the pinned engines do without any option, seen on Dec 29 2026 with a small module or program for each: V8 14.6 in Node 26.15.1, and the shells of SpiderMonkey 162.0.2 and of JavaScriptCore 331672. "Flag" is that they have an option for it, and "no" that they have none:

| Proposal | Phase | V8 | SpiderMonkey | JavaScriptCore | Version set |
|---|---|---|---|---|---|
| Threads: shared memories, atomic instructions, waiting (FR7) | 4 | on (Chrome 74, Node 16.4) | on (79) | on (14.1) | `wasm-shipped` |
| JS Promise Integration: `WebAssembly.Suspending`, `promising`, `SuspendError` (FR5) | 5, not merged | on (Chrome 137, Node 26.0) | on (153) | on (27) | `wasm-shipped` |
| Web Content Security Policy: `'wasm-unsafe-eval'` (FR6) | 5, not merged | on (Chrome 97), which no shell shows | on (102), the same | on (16), the same | `wasm-shipped` |
| Legacy exceptions: `try`, `catch`, `catch_all`, `rethrow`, `delegate` | inactive, still shipped | on (Chrome 95, Node 17.0) | on (100) | on (15.2) | `wasm-shipped` |
| ES module integration: modules imported with `import`, and as source (FR5) | 3 | on in Node, both | flag, both | on, `import source` is no syntax | `wasm-shipped` |
| Wide arithmetic | 4 | no | on | on | `wasm-shipped` |
| Compact import section | 4 | no | on | no | `wasm-shipped` |
| Stack switching | 3 | flag | flag | no | `wasm-proposals` |
| Custom descriptors | 3 | flag | no | no | `wasm-proposals` |
| Custom page sizes | 3 | no | flag, without effect in a release | no | `wasm-proposals` |
| Extended name section | 3 | not listed: it only shows in names | the same | the same | `wasm-proposals` |
| Type reflection: `type()` methods, `WebAssembly.Function` | 1 | flag | no | flag | `wasm-proposals` |
| Acquire-release atomics; compilation hints | 2 | flag | no | no | `wasm-proposals` |

Every other proposal is without an engine that ships it, and out until one does (DEC-6). The pinned engines lack none of the parts of release 3.0 that the same table misses in some release: several memories, memories with 64-bit addresses, string builtins, imported string constants, branch hints, structures, tail calls, exceptions as references and relaxed vector operations each ran in all three on Dec 29 2026. So far no profile has to turn a part of the release off.

## The shape in Lean

What the bindings, the runners and the proofs are written against. Names under `Wasm.Gen` are generated from the source and keep its names, in Lean's casing; the rest is written by hand.

```lean
namespace Wasm

-- Generated (`Wasm.Gen.*`): the abstract syntax, the runtime's structures, the source's functions,
-- and its relations and grammars as inductive propositions.
--   Module, Func, Instr, ValType, RefType, HeapType, RecType, DefType, ExternType, ModuleType, …
--   Num, Vec, Ref, Val, Store, ModuleInst, FuncInst, MemInst, TableInst, …, Config
--   Module_ok : Module → ModuleType → Prop        Step : Config → Config → Prop
--   Bmodule : List Byte → Module → Prop           Tmodule : List Char → Module → Prop

/-- Why bytes, a text or a module is refused. The specification says only that it is an error;
    the reason is the condition that failed: one constructor
    for each condition (FR12), with a byte offset, or a line and a column. -/
inductive Binary.Error where
  | malformed (why : Malformed) (place : Nat)
  | tooManyLocals                       -- of a limit (FR13)

def Binary.decode  (bytes : ByteArray) (limits : Limits := {}) (f : Features := {}) : Except Binary.Error Module
def Text.parse     (source : String) (f : Features := {})                           : Except Text.Error Module
def validate       (m : Module) (f : Features := {})                                : Except Validation.Invalid ModuleType
-- `Features` says which proposals of FR4 are on. None is, unless it is said, and that is release 3.0.

/-- What an engine does where the specification leaves a choice (FR3). -/
structure Profile where
  features : Features
  nan      : NanChoice                  -- the bits of each NaN an operation makes
  relaxed  : Relaxed                    -- the ten parameters of the relaxed operations
  limits   : Limits                     -- syntactic, of instances and of growth (FR13)
  …

/-- How an invocation ends. -/
inductive Outcome where
  | values    (vs : List Val)
  | trap      (why : Trap)              -- one constructor for each condition (FR11)
  | exception (exn : ExnAddr)
  | exhausted (which : Limit)

namespace Machine
structure Config where …                -- first order, with decidable equality (FR14)
inductive Next where
  | step (c : Config)
  | ask  (p : ChoicePoint) (c : Config) -- a choice the profile leaves open; `Config.answer`
  | host (f : HostFunc) (args : List Val) (c : Config)  -- `Config.resume` with the outcome
  | done (r : Outcome) (s : Store)
def step (p : Profile) (c : Config) : Next
end Machine

/-- The embedding interface of the specification's appendix, an operation each (FR15). -/
-- An operation has the document's own name; `none` is its `error`.
namespace Embed
def store_init : Store
def module_decode (bytes : ByteArray) : Option Module
def mem_read (s : Store) (a : MemAddr) (i : U64) : Option Byte
…
-- What asks for a derivation, or runs the machine, is a relation until the algorithm and its theorem are there.
def module_parse (source : List Char) (m : Module) : Prop
def module_validate (m : Module) : Prop
inductive module_instantiate (H : Host) (P : Choices) (s : Store) (m : Module) (imports : List ExternAddr) :
    Store → Except Failure ModuleInst → Prop
inductive func_invoke (H : Host) (P : Choices) (s : Store) (a : FuncAddr) (args : List Val) :
    Store → Except Failure (List Val) → Prop
…
end Embed
```

## Requirements

- **FR1 — The core language from its formal source.** The syntax, validation and execution of the core specification MUST be read from its SpecTec source by a reader whose result equals the official tool's, checked by a round trip against the published text (spec 010 FR3), and generated into Lean as types, functions and inductive relations (DEC-2). Every definition of the 37 files MUST be generated, or be listed as written by hand with its reason; the ones the source leaves to its prose (`hint(builtin)`: the operators on integers, floating-point numbers and vectors, serialization to bytes, the call of a host function) are of the second kind, each with the clauses of the document it follows, quoted and compared with the pinned text. Where the source does not say what the document, the core suite and the parsers of the text format agree on, the generated Lean is from the source with a correction, which has a name, a page in `docs/spec-issues/` and an entry in `DIFFERENCES.md` (DEC-8). A machine in `subprojects/wasm/lean/Wasm/`, whose configurations hold the store of modules, functions, memories, tables, globals, tags and structured data, MUST run it, with the theorem that its steps are those of the generated relation. The document's indices of types, instructions and rules MUST be covered entry by entry.
- **FR2 — Binary and text formats.** Decoding and parsing MUST accept exactly what the grammars of the source derive, with the module they give, and refuse the rest with an error of FR12:
  1. *Binary*: the magic number and version; LEB128 integers of each width with their length and unused bits; the order of the sections, each at most once, their sizes; the custom sections between them; the agreement of the function and code sections and of the data count section; every opcode, with its prefixes; the flags of limits, segments and memory arguments; names in UTF-8.
  2. *Text*: tokens, white space, comments and nested block comments, annotations; every form of integer and floating-point literal, hexadecimal ones and `nan:0x…` included, with rounding to nearest; strings with their escapes, and UTF-8 where a name is meant; symbolic identifiers with their own index spaces, those of locals, labels and fields included; folded instructions; and every abbreviation the source writes with `==`.
  3. *Scripts*: the format of the core suite (`interpreter/README.md` at the pinned commit): modules in text, quoted and binary form, module definitions and instances, `register`, `invoke`, `get`, every assertion, and results with `nan:canonical`, `nan:arithmetic`, `either` and types of references.
- **FR3 — Nondeterminism as allowed sets.** Each of these MUST be a set of allowed results, and a field of the engine profile where engines differ:
  1. the bits of a NaN that an operation makes: the sign, and the payload, canonical when all NaN operands are canonical and otherwise any arithmetic one;
  2. the ten parameters of the relaxed vector operations: `R_fmadd`, `R_idot`, `R_idot_add`, `R_iq15mulr`, `R_trunc_u`, `R_trunc_s`, `R_swizzle` and `R_laneselect` with two values each, `R_fmin` and `R_fmax` with four, constant during a run, and where such an operation is itself undetermined, its set;
  3. whether `memory.grow` and `table.grow` fail below the maximum of the type;
  4. when an implementation limit ends a run (FR13), and what the embedder is told;
  5. what a host function answers, which is the embedder's, not the profile's;
  6. in the JS API: the bits a JavaScript *NaN* gets when it becomes an `f32` or `f64`, the exception for a full stack and for exhausted memory, the content of `WebAssembly.Exception`'s `stack`, and the order in which work that the text runs in parallel finishes;
  7. with threads: which of the writes a read may see (FR7), and which waiting agent is woken.

  The language profiles of the specification (full and deterministic) MUST be values of the same type. The engine profiles are `v8` and `spidermonkey` and `javascriptcore`, on x86-64 and on arm64, because the processor decides about NaNs and relaxed operations. A profile MUST pin: its features (the table above); the NaN of each operation and operand; the ten parameters; the sizes at which growth fails, for each address type; the depth of nested calls it reaches and the exception it then throws; its deviations from the limits of FR13; whether it reports an invalid function when the module is compiled or when the function is first called; the texts of its `CompileError`, `LinkError` and `RuntimeError`, for comparisons that ask for them (spec 004 FR7). Each value MUST say how it is known: *seen* in the pinned engine, or from its sources, and MUST be in `docs/open-points.md` (spec 012 FR8).
- **FR4 — Features by version.** Every feature of the pinned version of the core specification MUST be in. A proposal outside it MAY be enabled only by a version set that names it (spec 003 FR12), as an input of its own in `external.toml` with its specification and its tests: `wasm-shipped` holds those that a pinned engine has on by default, `wasm-proposals` also those behind a flag, and `latest` none beyond release 3.0. Each engine profile MUST turn on exactly the sets of what its engine has on by default and turn off what it lacks, checked by running it, so that a module is accepted or refused as that engine does (DEC-4). The table of proposals above MUST be brought up to date whenever a version is moved.
- **FR5 — JavaScript API.** Every definition of the JS API MUST be transcribed with the web standards' tools (spec 020 FR1, FR2) and bound over FR15:
  1. the store of each agent, its nine object caches, and the identity of a memory with the Data Block of its buffer;
  2. `WebAssembly.validate`, `compile`, both forms of `instantiate`, `JSTag`, and their options `builtins` and `importedStringConstants`;
  3. `Module` with `exports`, `imports` and `customSections`; `Instance` and its frozen exports object;
  4. `Memory` with `grow`, `buffer`, `toFixedLengthBuffer`, `toResizableBuffer`, the detaching of its buffers and `HostResizeArrayBuffer`; `Table`; `Global`, whose `value` can be set; `Tag`; `Exception` with `getArg`, `is` and `stack`; memories and tables with 64-bit addresses, whose sizes and indices are BigInts;
  5. exported functions (their names, lengths, identity, realms) and calls both ways, with several results through an iterable or an array; host functions with the incumbent settings of the import;
  6. `ToJSValue` and `ToWebAssemblyValue` for every type, `v128` and `exnref` refused; structs and arrays as exotic objects with a null prototype;
  7. exceptions across the boundary, JavaScript values wrapped with the JavaScript exception tag, and traps, which WebAssembly cannot catch;
  8. the string builtins `cast`, `test`, `fromCharCodeArray`, `intoCharCodeArray`, `fromCharCode`, `fromCodePoint`, `charCodeAt`, `codePointAt`, `length`, `concat`, `substring`, `equals` and `compare`, their checks when a module is compiled, and imported string constants;
  9. the mapping of errors (FR12) and the limits (FR13);
  10. of the proposals: JS Promise Integration, ES module integration with source phase imports, type reflection, each from its own text.
- **FR6 — Web API.** `compileStreaming` and `instantiateStreaming` MUST follow the Web API: the promise of a response, the exact `application/wasm` media type without parameters, CORS-same-origin and an ok status, each refused with a `TypeError`, the body consumed as a request effect (spec 020 FR8), and compilation on the networking task source. A `Module` MUST be serializable (structured clone, `postMessage`, a refusal for storage and across agent clusters), as the Web API defines it. Compilation MUST ask the page's Content Security Policy first (`'wasm-unsafe-eval'`, `'unsafe-eval'`; spec 029 FR4), once for each call of FR5 and here that compiles bytes; `validate` does not ask ([wasm-js-asks-to-compile](../../../../docs/spec-issues/wasm-js-asks-to-compile.md)). Locations in stack traces and names of functions MUST follow the Web API's display conventions, `${url}:wasm-function[${funcIndex}]:${pcOffset}`, where a profile pins them.
- **FR7 — Threads.** Shared memories, every atomic load, store, read-modify-write, compare-exchange and fence, `memory.atomic.wait32`, `memory.atomic.wait64` and `memory.atomic.notify` MUST follow the threads proposal and the same memory model as ECMA-262's, with agents that are workers (spec 024 FR1, FR2): one model, over which both languages' events are defined, so that a page's JavaScript and WebAssembly can race on one memory. The proposal's text has no SpecTec source; it MUST be transcribed from its document, with each clause cited by its section and place, and quoted where spec 003 FR14 allows it. The traps of misaligned atomic accesses and of waiting on an unshared memory, and shared memories without a maximum, which are invalid, MUST be as it says.
- **FR8 — Conformance.** These MUST run under spec 004 FR2 at the versions of the version set, each with its expectations:

  | Suite | What runs | Where |
  |---|---|---|
  | `wasm/core` | The 260 scripts of `test/core/**/*.wast`: 97 at the top, and `bulk-memory`, `exceptions`, `gc`, `memory64`, `multi-memory`, `relaxed-simd`, `simd` | the pinned commit of WebAssembly/spec |
  | `wasm/custom` | `test/custom/{custom,metadata.code.branch_hint,name}/*.wast` | the same, and the extended name section's for names |
  | `wasm/legacy` | `test/legacy/exceptions/**` | the same, and the one script that wide arithmetic and compact imports each add |
  | `wasm/threads` | `test/core/threads/*.wast`, the commands on shared memories in the scripts beside them, and `test/js-api/memory/wait-notify-*` | WebAssembly/threads |
  | `wasm/proposals` | `test/core/wide-arithmetic.wast` and `test/core/compact-import-section/`; the scripts of the six proposals that wait come with them (DEC-4) | each proposal's repository |
  | `wpt/wasm/jsapi` | `wasm/jsapi/**`: `constructor`, `module`, `instance`, `memory`, `table`, `global`, `tag`, `exception`, `function`, `functions`, `gc`, `js-string`, `jspi`, `esm-integration`, `custom-descriptors`, and the files at its top | WPT |
  | `wpt/wasm/webapi` | `wasm/webapi/**` with `esm-integration` | WPT |
  | `wpt/wasm/serialization` | `wasm/serialization/{module,memory,arraybuffer}/**`, and `wasm/create_multiple_memory.worker.js` | WPT |
  | `wpt/wasm/core` | `wasm/core/**/*.wast.js.html`: the core scripts through the JS API, a check of the two against each other | WPT |
  | `wpt/wasm/proposals` | `wasm/proposals/**`: wide arithmetic through the JS API; the 14 pages of custom descriptors come with that proposal (DEC-4) | WPT |
  | `wpt/content-security-policy/wasm-unsafe-eval` | `content-security-policy/wasm-unsafe-eval/**` | WPT |
  | `wasm/js-api`, `wasm/js-promise-integration`, `wasm/esm-integration` | `test/js-api/**` of the specification, and what two proposals add to it: of these 70 files WPT has 22 as they are here, 40 in another version, and eight not at all | the pinned commits of WebAssembly/spec and of the two proposals |
  | `node/wasm` | `test/es-module/{test-esm-wasm-*,test-wasm-*,test-esm-extensionless-esm-and-wasm.mjs}`, `test/parallel/{test-wasm.mjs,test-worker-message-port-wasm-*}`. Six tests are not in the pin yet: `test/module-hooks/test-module-hooks-{import,require}-wasm.*` and `test/wasm-allocation/**` | the pinned Node |

  Every assertion of a script is a case of its own. `cargo xtask differential wasm/node`, `wasm/spidermonkey` and `wasm/javascriptcore` MUST compare generated modules with the pinned engines (spec 004 FR6), by outcome, values, memories, tables and globals, over: modules that are valid by construction, from the typing rules; valid modules with a byte changed; and each numeric operator on its edge cases and random operands. The modules have what the engine has: threads and legacy exceptions in all three, wide arithmetic in SpiderMonkey and JavaScriptCore, compact imports in SpiderMonkey. What an engine does otherwise is known only by a row of `docs/disagreements.md` that is about what the module has (spec 004 FR26). `cargo xtask differential wasm/js-api` MUST do the same with the JavaScript interface, in all three engines at once: a program that nobody wrote makes modules, instances, memories, tables, globals, tags and exceptions with values of every kind, and calls what they have and export. It compares what each call gives or throws, and what it asks of the program's own objects, in their order. A row explains a call only when it is about that call, and nothing else differs. `cargo xtask differential wasm/js-promise-integration` MUST do so with functions that wait for promises: what happens is compared in its order and in its turn of the job queue, over modules whose loops, handlers, calls through tables and tail calls keep what they know across each call that waits, with several calls under way at once.
- **FR9 — Types.** Number, vector, packed and reference types; the three hierarchies of heap types with their bottoms (`none`, `nofunc`, `noextern`, `noexn`); recursive types, closed by rolling and unrolling and equal up to that (iso-recursive); final and open types with their supertypes; limits with 32-bit and 64-bit addresses; and matching of every one MUST be decidable functions, proved to answer what the source's relations say.
- **FR10 — Numbers.** The integer operators MUST be exact on bits. The floating-point operators MUST be the exact real operation rounded to the nearest value, ties to even, for every format the source names, with `sqrt`, `ceil`, `floor`, `trunc`, `nearest` and the fused multiply-add among them, never the processor's; conversions between all formats, trapping and saturating, MUST be exact; subnormals, signed zeros, infinities and NaN payloads MUST be as the document says. A compiled run MAY use hardware only through a proved equality (spec 012 DEC-1).
- **FR11 — Execution.** Every instruction of the table MUST be executed by its rules. The conditions that end a run in a trap are, and each MUST be told apart: `unreachable`; division or remainder by zero; the overflow of a signed division; a conversion of a NaN, an infinity or a value out of range by a trapping conversion; an access out of the bounds of a memory, a table, an array, or a data or element segment; an element of a table that is undefined or null where a function is called; a function of another type in `call_indirect`; a failed `ref.cast`; a null reference in `call_ref`, `return_call_ref`, `throw_ref`, `ref.as_non_null`, `i31.get_s`, `i31.get_u` and every struct and array instruction. Bulk operations that trap MUST change nothing; instantiation that traps MUST leave what it wrote before, as the specification says. Tail calls MUST NOT grow the stack, those to host functions included.
- **FR12 — Errors.** The core specification says that decoding, validation and instantiation answer with an error, not which one. The semantics MUST name the condition that failed, with the place where it did, one name for each condition, in words of its own. The runner of the core suite says which words of the suite mean which condition (DEC-5), and compares how they begin, as the reference interpreter does, so that a module refused for another reason is a failure. In the bindings each condition MUST become the exception that the JS API names:

  | Where | Exception |
  |---|---|
  | `compile`, `new Module`, `instantiate` on bytes | `CompileError` for bytes that do not decode or validate, that exceed a limit of FR13, or whose imports of builtins or strings have the wrong type or name a builtin set twice; `validate` answers *false* |
  | Reading the imports | `TypeError` when the imports object, or a module name's object in it, is missing or no object; what a getter throws, as it is; `LinkError` for a function that is not callable, a memory, table or tag of another class, and a value that is not one of its global's type |
  | Instantiation | `LinkError` when an import does not match its type; `RuntimeError` for a trap of a segment or of the start function; what JavaScript threw in it, as it is |
  | Calls of exported functions | `TypeError` for `v128` or `exnref` in the type and for arguments that do not convert; `RuntimeError` for a trap; a `WebAssembly.Exception`, or the JavaScript value it wraps, for an exception; the exception of a full stack is the profile's |
  | Host functions | `TypeError` for a result that does not convert, that is not iterable where several are expected, or whose number is wrong |
  | `Memory` | `RangeError` for a type that is not valid, a failed allocation, growth that fails, a resize that shrinks or is no multiple of the page size; `TypeError` for a resizable buffer without a maximum, and for sizes that do not convert |
  | `Table` | `TypeError` for an element type that is no reference type, `exnref`, and values that do not convert or are missing without a default; `RangeError` for a type that is not valid, a failed allocation or growth, and an index out of range |
  | `Global` | `TypeError` for `v128` and `exnref`, for a value that does not convert, and for setting one that is immutable |
  | `Tag`, `Exception` | `TypeError` for the JavaScript exception tag, for a payload of the wrong length or type, and for `getArg` with another tag; `RangeError` for an index out of range |
  | Structs and arrays | `TypeError` for setting or deleting a property |
  | String builtins | `RuntimeError`, which a WebAssembly caller sees as a trap |
  | `compileStreaming`, `instantiateStreaming` | `TypeError` for the response (FR6), then as above; what the body's stream was aborted with, as it is |
- **FR13 — Limits.** The core specification lets an implementation limit every dimension of its appendix (31 of the structure of a module, 6 of its bytes, 6 of its text, 18 of execution); each MUST be a parameter of the profile, unlimited by default. The JS API fixes these, which the bindings MUST enforce with a `CompileError`: a module of 1,073,741,824 bytes; 1,000,000 types, recursion groups, types in one group, functions, imports, exports, globals and tags each; 63 levels of subtyping; 100,000 data segments; 100,000 tables, 10,000,000 entries in a table and in a table's initialization; 100 memories; 65,536 pages in the limits of a 32-bit memory and 2^37 - 1 in those of a 64-bit one; 1,000 parameters and 1,000 results of a function or block; 7,654,321 bytes in a function's body; 50,000 locals; 10,000 fields of a struct; 10,000 operands of `array.new_fixed`. During a run, with a `RuntimeError`: 10,000,000 entries in a table, 65,536 pages in a 32-bit memory, 262,144 pages in a 64-bit one. A run that stops at a limit of the machine itself, not of the profile, MUST say so and is no answer (spec 004 FR4).
- **FR14 — The machine.** Its configurations MUST be first-order data with decidable equality and a canonical form up to the names of addresses, so that the model checker can compare and store them with the page's (spec 050); one step MUST be a structurally recursive function that the kernel can evaluate, with its cost bounded by the instruction (spec 011 FR13, FR14); a run MUST take its choices from the same stream as the page's (spec 014 FR3); a call of a host function MUST suspend the machine with a configuration that the embedder resumes, so that JavaScript and WebAssembly nest to any depth and an agent has one stack. Compiled runs MUST be fast enough for the core suite in the landing check's time (spec 004 FR10), with any faster representation of memories and code behind its simulation theorem (spec 001 FR1).
- **FR15 — The embedding interface.** `Wasm.Embed` MUST have every operation of the document's appendix, under its name, total and with its pre- and postconditions as theorems: the store, modules (`module_decode`, `module_parse`, `module_validate`, `module_instantiate`, `module_imports`, `module_exports`), instances, functions, tables, memories, tags, exceptions, globals (allocation, type, reading, writing, size and growth of each), references (`ref_type`, `val_default`) and matching (`match_valtype`, `match_externtype`). The bindings and the runners MUST use nothing else of `Wasm`. Reading and writing a range of a memory at once MUST be part of it, with the theorem that it is the operation for each byte, because a buffer in JavaScript is the memory itself.
- **FR16 — Theorems.** These MUST be proved, for every module and configuration: the decoder and the text parser accept exactly what the grammars derive; the validator accepts exactly the valid modules, with their types; matching and the operators are decided as the relations say; from a valid configuration the machine takes exactly the steps of the relation, over all choices. Preservation and progress, the document's soundness theorem, SHOULD be proved after them. Until a theorem is there, the coverage report lists its algorithm as unproved and nothing rests on it (DEC-2).
- **FR17 — Custom sections and annotations.** The name section with all 14 of its subsections (module, functions, locals, types, fields, tags and, of the extended name section, labels, tables, memories, globals, element and data segments, parameters of functions and of tags), its annotations in the text format, and the branch hints of the metadata document (`document/metadata/code/`) MUST be read, because names show in stack traces and `customSections` returns the bytes. An error in the data of a custom section, or in its place, MUST NOT make a module malformed; one in its name or size does.
- **FR18 — Used by the rest.** *(review)* The semantics MUST serve, without changes to `Wasm`: the bindings of the browser and of Node, the model checker with configurations that contain a store, and proofs about modules (spec 051), which can state a property of an exported function with `Wasm.Step` and `Wasm.Embed` alone. WASI in Node (`node:wasi`) is a client of FR15 and belongs to spec 021 (DEC-6).

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `xtask gen --check` (the internal form of the 37 files, printed, is what the official tool prints, byte for byte); `notation_is_resolved_by_types`; `types_depend_on_values`; `definitions_are_ordered_and_doubled`; `wrong_spectec_is_refused`; `TODO xtask gen --check` (every formula of the published pages; every quoted clause); `xtask gen` (every definition is in a module, or in the list of `gen --coverage` with its reason); `types_keep_their_side_conditions`; `own_types_are_what_the_source_says`; `functions_are_defined_where_their_clauses_are`; `functions_that_only_say_what_holds_are_relations`; `rules_are_constructors`; `grammars_are_relations_of_bytes_and_values`; `sequences_are_computed`; `elements_are_computed_with_their_values`; `optional_values_are_computed`; `values_are_of_larger_types`; `functions_are_arguments`; `records_are_computed`; `fields_have_conditions`; `open_clauses_stop_the_strict_evaluator`; `the_evaluator_passes_undefined_premises`; `undefined_premises_lead_to_the_next_clause`; `both_sides_of_an_or_are_defined`; `examples_have_the_evaluators_results` and `examples_compute_what_premises_define` (Lean computes in the generated modules of examples what the source's own evaluator does); `xtask gen` (it stops when no example shows something that can become of a clause, when a function has no example with a result, and when a single mistake in a clause would pass every example, unless a reason is known); `a_function_has_an_example_with_a_result`; `a_mistake_that_no_example_finds_is_said`; `what_is_missing_is_found` (`xtask gen` stops when a rule or a production says something else than the source); `every_single_change_is_found` (`xtask gen --check` does the same for the whole source); `lengths_are_written_or_refused`; `each_paragraph_is_in_one_place`, `definitions_of_the_document_are_units`, `appendices_have_their_units` and `definitions_wait_for_what_is_not_generated` (what `xtask coverage` counts); `literals_are_computed`; `corrections_change_what_they_quote`; `corrections_that_do_not_fit_are_refused`; `corrections_have_a_page_and_an_entry`; `every_formula_is_there` (each formula of the document's chapter on numerics, printed back sign for sign, and what defines its function); `quotes_are_in_the_document`; `nothing_of_a_formula_is_passed_over`; `conversions_that_are_left_out_have_theorems`; `marks_count_when_somebody_has_read_them`; `marks_of_the_document_name_what_there_is`; `theorem Wasm.Document.vcvtop__` (what the source and the document both define is the same, here and for the other functions of `Wasm.Document`); `Wasm.Test.one_value_to_one` (the rule `Context_ok` as it is written); `theorem Wasm.Test.growing_a_table`; `theorem Wasm.Test.growing_a_memory`; `theorem Wasm.Test.allocating_a_memory`; `theorem Wasm.Integers.division_has_no_result`; `theorem Wasm.Test.relaxed_swizzle_lane`; `theorem Wasm.Test.min_and_max_are_whole`; `theorem Wasm.Test.functions_get_the_next_addresses`; `theorem Wasm.Test.unrollrt_defined`; `theorem Wasm.Test.clos_deftypes_defined`; `theorem Wasm.Test.alloctypes_defined`; `theorem Wasm.Test.growing_too_far`; `theorem Wasm.functions_with_undefined_premises`; `theorem Wasm.uses_that_matter`; `theorem Wasm.readings_differ_at_zero`; `theorem Wasm.lanes_have_a_width`; `theorem Wasm.abs_of_vectors`; `theorem Wasm.min_and_max_of_vectors`; `theorem Wasm.uses_of_sat_s`; `theorem Wasm.Spec.utf8single_iff`; what these theorems refuse (spec 005 FR13): `Wasm.Test.one_byte_is_refused`, `Wasm.Test.overlong_is_refused`, `Wasm.Test.from_the_last_is_refused`, `Wasm.Test.only_the_first_is_refused`, `Wasm.Test.growing_without_addresses_is_refused`, `Wasm.Test.growing_by_bytes_is_refused`, `Wasm.Test.allocating_nothing_is_refused`, `Wasm.Test.trapping_for_zero_only_is_refused`, `Wasm.Test.the_plain_swizzle_is_refused`, `Wasm.Test.a_gap_is_refused`, `Wasm.Test.counting_from_one_is_refused`, `Wasm.Test.closing_the_rest_is_refused`, `Wasm.Test.one_type_for_each_definition_is_refused`, `Wasm.Test.growing_for_ever_is_refused`, `Wasm.Test.something_new_is_refused`, `Wasm.Test.the_other_reading_is_refused`, `Wasm.Test.a_sum_from_the_last_is_refused`, `Wasm.Test.no_bits_are_refused`, `Wasm.Test.unrolling_with_a_variable_too_few_is_refused`; `TODO wrong_readings_of_vectors_are_refused` (it needs `$lanes_`, which has no value before task 5); `Wasm.Test.sum_is_typed`; `Wasm.Test.unknown_local_is_not_typed`; `Wasm.Test.empty_module_is_valid`; `Wasm.Test.numbers_are_computed`; `Wasm.Test.steps_in_context`; `Wasm.Test.local_is_set`; `Wasm.Test.nop_goes_away`; `Wasm.Test.is_null`; `Wasm.Test.copies_trap`; `Wasm.Test.copies_need_both`; `Wasm.Test.leb128`; `Wasm.Test.leb128_is_refused`; `Wasm.Test.empty_module`; `Wasm.Test.data_indices_are_defined`; `Wasm.Test.modules_start`; `TODO` the functions of the document's prose, which that list has as not there yet; `theorem Wasm.indices_are_open`; `theorem Wasm.Test.Notes.three_steps`; `theorem Wasm.Test.Notes.select_is_polymorphic`; `theorem Wasm.Test.Notes.unreachable_is_polymorphic`; `theorem Wasm.Test.Notes.unreachable_does_not_help` (what the document's notes show); `a_whole_name_asks_for_one_unit`; `the_indices_of_the_document_are_covered`; `every_judgement_of_the_index_is_a_relation`; `theorem Wasm.Index.codes_are_numbers`; `theorem Wasm.Index.codes_of_types`; `theorem Wasm.Index.every_code_is_there`; `theorem Wasm.Index.reserved_begin_no_type` | integration, unit |
| FR2 | `a_phrase_can_stand_for_several_of_another_grammar` | conformance, proof |
| FR2 | `declarations_stand_for_sequences` | conformance, proof |
| FR2 | `equations_only_use_what_the_left_side_has` | conformance, proof |
| FR2 | `every_plain_instruction_has_its_case` | conformance, proof |
| FR2 | `keywords_have_rows` | conformance, proof |
| FR2 | `repeated_texts_are_told_apart` | conformance, proof |
| FR2 | `suite wasm/core` (every module in both formats, and every `assert_malformed`) | conformance, proof |
| FR2 | `suite wasm/custom` (annotations, in their places) | conformance, proof |
| FR2 | `text_grammars_are_relations_of_characters_and_tokens` | conformance, proof |
| FR2 | `theorem Wasm.Binary.dataidx_funcs_iff` | conformance, proof |
| FR2 | `theorem Wasm.Binary.decode_iff` (the decoder accepts exactly what the grammar derives, for all bytes and modules) | conformance, proof |
| FR2 | `theorem Wasm.Binary.decode_wf` | conformance, proof |
| FR2 | `theorem Wasm.Binary.reads_instr` | conformance, proof |
| FR2 | `theorem Wasm.Binary.reads_name` | conformance, proof |
| FR2 | `theorem Wasm.Binary.reads_sections` | conformance, proof |
| FR2 | `theorem Wasm.Sentences.module_is_unique` | conformance, proof |
| FR2 | `theorem Wasm.Sentences.sections_are_there_once` | conformance, proof |
| FR2 | `theorem Wasm.Sentences.sections_fit_together` | conformance, proof |
| FR2 | `theorem Wasm.Sentences.signed_format` | conformance, proof |
| FR2 | `theorem Wasm.Sentences.unsigned_format` | conformance, proof |
| FR2 | `theorem Wasm.Test.Corrections.annotation_is_balanced` | conformance, proof |
| FR2 | `theorem Wasm.Test.Corrections.atomics_without_a_memory` | conformance, proof |
| FR2 | `theorem Wasm.Test.Corrections.comments_are_closed` | conformance, proof |
| FR2 | `theorem Wasm.Test.Corrections.each_function_is_an_element` | conformance, proof |
| FR2 | `theorem Wasm.Test.Corrections.empty_groups_declare_nothing` | conformance, proof |
| FR2 | `theorem Wasm.Test.Corrections.functions_can_be_exported` | conformance, proof |
| FR2 | `theorem Wasm.Test.Corrections.globals_can_be_exported` | conformance, proof |
| FR2 | `theorem Wasm.Test.Corrections.imports_come_first` | conformance, proof |
| FR2 | `theorem Wasm.Test.Corrections.memories_can_be_exported` | conformance, proof |
| FR2 | `theorem Wasm.Test.Corrections.memories_can_have_data` | conformance, proof |
| FR2 | `theorem Wasm.Test.Corrections.named_locals_need_a_function_type` | conformance, proof |
| FR2 | `theorem Wasm.Test.Corrections.one_meaning` | conformance, proof |
| FR2 | `theorem Wasm.Test.Corrections.parameters_can_have_one_name` | conformance, proof |
| FR2 | `theorem Wasm.Test.Corrections.plus_signs_change_nothing` | conformance, proof |
| FR2 | `theorem Wasm.Test.Corrections.tables_can_be_exported` | conformance, proof |
| FR2 | `theorem Wasm.Test.Corrections.tables_can_have_elements` | conformance, proof |
| FR2 | `theorem Wasm.Test.Corrections.tables_can_have_functions` | conformance, proof |
| FR2 | `theorem Wasm.Test.Corrections.tags_can_be_exported` | conformance, proof |
| FR2 | `theorem Wasm.Test.Corrections.two_imports_as_one` | conformance, proof |
| FR2 | `theorem Wasm.Test.Reading.copy_order` | conformance, proof |
| FR2 | `theorem Wasm.Test.Reading.one_value` | conformance, proof |
| FR2 | `theorem Wasm.Test.Reading.unsigned` | conformance, proof |
| FR2 | `theorem Wasm.Text.behindBlock_iff` | conformance, proof |
| FR2 | `theorem Wasm.Text.blocktype_complete` | conformance, proof |
| FR2 | `theorem Wasm.Text.blocktype_sound` | conformance, proof |
| FR2 | `theorem Wasm.Text.catches_iff` | conformance, proof |
| FR2 | `theorem Wasm.Text.char_iff` | conformance, proof |
| FR2 | `theorem Wasm.Text.comptype_iff` | conformance, proof |
| FR2 | `theorem Wasm.Text.declarations_spec` (the declarations of a module, with their names, in an order that is allowed) | conformance, proof |
| FR2 | `theorem Wasm.Text.decls_iff` (declarations one behind the other, with what an abbreviation is written out as) | conformance, proof |
| FR2 | `theorem Wasm.Text.derived_seq` | conformance, proof |
| FR2 | `theorem Wasm.Text.element_iff` | conformance, proof |
| FR2 | `theorem Wasm.Text.entries_iff` (what one declaration adds) | conformance, proof |
| FR2 | `theorem Wasm.Text.expr_iff` | conformance, proof |
| FR2 | `theorem Wasm.Text.fieldtype_iff` | conformance, proof |
| FR2 | `theorem Wasm.Text.float_iff` | conformance, proof |
| FR2 | `theorem Wasm.Text.folded_iff` | conformance, proof |
| FR2 | `theorem Wasm.Text.globaltype_iff` | conformance, proof |
| FR2 | `theorem Wasm.Text.heaptype_iff` | conformance, proof |
| FR2 | `theorem Wasm.Text.hexnum_iff` | conformance, proof |
| FR2 | `theorem Wasm.Text.idchar_iff` | conformance, proof |
| FR2 | `theorem Wasm.Text.implicit_spec` (the types that are inserted for uses without an index) | conformance, proof |
| FR2 | `theorem Wasm.Text.index_iff` | conformance, proof |
| FR2 | `theorem Wasm.Text.instrs_spec` (sequences of instructions, with blocks and folded ones) | conformance, proof |
| FR2 | `theorem Wasm.Text.integer_iff` | conformance, proof |
| FR2 | `theorem Wasm.Text.IsLine.comment` (characters, numbers, strings and comments of a text are read exactly as their grammars have them, whatever stands behind them) | conformance, proof |
| FR2 | `theorem Wasm.Text.label_iff` | conformance, proof |
| FR2 | `theorem Wasm.Text.memtype_iff` | conformance, proof |
| FR2 | `theorem Wasm.Text.nodes_spec` (brackets) | conformance, proof |
| FR2 | `theorem Wasm.Text.number_iff` | conformance, proof |
| FR2 | `theorem Wasm.Text.parse_spec` (all of it: the parser answers with a module exactly where the grammars derive one, and with the one that is meant where they derive several) | conformance, proof |
| FR2 | `theorem Wasm.Text.plain_found` | conformance, proof |
| FR2 | `theorem Wasm.Text.plain_spec` (plain instructions) | conformance, proof |
| FR2 | `theorem Wasm.Text.rectype_iff` (the definitions of types, with the names that they add) | conformance, proof |
| FR2 | `theorem Wasm.Text.reftype_iff` | conformance, proof |
| FR2 | `theorem Wasm.Text.rows_sound` | conformance, proof |
| FR2 | `theorem Wasm.Text.seq_derived` | conformance, proof |
| FR2 | `theorem Wasm.Text.seq_iff` | conformance, proof |
| FR2 | `theorem Wasm.Text.string_iff` | conformance, proof |
| FR2 | `theorem Wasm.Text.subtype_iff` | conformance, proof |
| FR2 | `theorem Wasm.Text.tabletype_iff` (indices and types) | conformance, proof |
| FR2 | `theorem Wasm.Text.text_divided` (between the tokens that are read stands what the grammar has as white space) | conformance, proof |
| FR2 | `theorem Wasm.Text.tokens_spec` (the tokens of a text, with what stands between them) | conformance, proof |
| FR2 | `theorem Wasm.Text.typedef_iff` | conformance, proof |
| FR2 | `theorem Wasm.Text.typeuse_spec` (the uses of types, where all types of the module are there) | conformance, proof |
| FR2 | `theorem Wasm.Text.typeuse_words` | conformance, proof |
| FR2 | `theorem Wasm.Text.valtype_iff` | conformance, proof |
| FR2 | `Wasm.Test.comments_can_be_nested` | conformance, proof |
| FR2 | `Wasm.Test.Corrections.annotations_are_nested` | conformance, proof |
| FR2 | `Wasm.Test.Corrections.annotations_can_have_brackets` | conformance, proof |
| FR2 | `Wasm.Test.Corrections.blocks_can_have_parameters` | conformance, proof |
| FR2 | `Wasm.Test.Corrections.bodies_know_their_parameters` | conformance, proof |
| FR2 | `Wasm.Test.Corrections.calls_can_have_parameters` | conformance, proof |
| FR2 | `Wasm.Test.Corrections.comments_can_end_with_semicolons` | conformance, proof |
| FR2 | `Wasm.Test.Corrections.comments_nest_after_a_semicolon` | conformance, proof |
| FR2 | `Wasm.Test.Corrections.counted_parameters_have_no_names` | conformance, proof |
| FR2 | `Wasm.Test.Corrections.data_can_be_inline` | conformance, proof |
| FR2 | `Wasm.Test.Corrections.elements_can_be_inline` | conformance, proof |
| FR2 | `Wasm.Test.Corrections.empty_context_is_ok` | conformance, proof |
| FR2 | `Wasm.Test.Corrections.every_table_has_an_initializer` | conformance, proof |
| FR2 | `Wasm.Test.Corrections.exponents_can_be_left_out` | conformance, proof |
| FR2 | `Wasm.Test.Corrections.exponents_can_be_negative` | conformance, proof |
| FR2 | `Wasm.Test.Corrections.exponents_have_signs` | conformance, proof |
| FR2 | `Wasm.Test.Corrections.exports_and_elements` | conformance, proof |
| FR2 | `Wasm.Test.Corrections.exports_can_be_inline` | conformance, proof |
| FR2 | `Wasm.Test.Corrections.fields_are_unique_in_a_type` | conformance, proof |
| FR2 | `Wasm.Test.Corrections.fields_of_unknown_types` | conformance, proof |
| FR2 | `Wasm.Test.Corrections.hexadecimal_exponents_can_be_left_out` | conformance, proof |
| FR2 | `Wasm.Test.Corrections.ids_are_not_empty` | conformance, proof |
| FR2 | `Wasm.Test.Corrections.ids_can_be_strings` | conformance, proof |
| FR2 | `Wasm.Test.Corrections.if_has_its_label` | conformance, proof |
| FR2 | `Wasm.Test.Corrections.instructions_can_be_mixed` | conformance, proof |
| FR2 | `Wasm.Test.Corrections.modules_can_have_inline_declarations` | conformance, proof |
| FR2 | `Wasm.Test.Corrections.open_types_can_be_used` | conformance, proof |
| FR2 | `Wasm.Test.Corrections.open_types_can_have_parameters` | conformance, proof |
| FR2 | `Wasm.Test.Corrections.other_types_can_be_used` | conformance, proof |
| FR2 | `Wasm.Test.Corrections.short_segments_can_have_names` | conformance, proof |
| FR2 | `Wasm.Test.Corrections.two_digits_are_hundredths` | conformance, proof |
| FR2 | `Wasm.Test.Corrections.two_hexadecimal_digits` | conformance, proof |
| FR2 | `Wasm.Test.Corrections.unknown_types_can_be_used` | conformance, proof |
| FR2 | `Wasm.Test.Corrections.unknown_types_can_have_locals` | conformance, proof |
| FR2 | `Wasm.Test.Corrections.unknown_types_have_no_parameters` | conformance, proof |
| FR2 | `Wasm.Test.Corrections.unnamed_blocks_count` | conformance, proof |
| FR2 | `Wasm.Test.Corrections.unnamed_memory` | conformance, proof |
| FR2 | `Wasm.Test.Proposals.one_type_has_no_name` | conformance, proof |
| FR2 | `Wasm.Test.Reading.load` | conformance, proof |
| FR2 | `Wasm.Test.Reading.minus_one` | conformance, proof |
| FR2 | `Wasm.Test.Reading.numbers_are_in_range` | conformance, proof |
| FR2 | `Wasm.Test.Runs.annotations_are_read_as_the_grammar_has_them` | conformance, proof |
| FR2 | `Wasm.Test.Runs.empty_groups_are_nothing` | conformance, proof |
| FR2 | `Wasm.Test.Runs.functions_inside_of_a_table` | conformance, proof |
| FR2 | `Wasm.Test.Runs.signs_of_integers` | conformance, proof |
| FR2 | `Wasm.Test.Runs.texts_are_refused_for_a_reason` | conformance, proof |
| FR2 | `Wasm.Test.Runs.type_uses_are_refused_for_a_reason` | conformance, proof |
| FR2 | `Wasm.Test.Runs.types_are_inserted_in_order` | conformance, proof |
| FR2 | `Wasm.Test.Runs.types_can_be_inserted_later` | conformance, proof |
| FR2 | `Wasm.Test.several_results_in_one` | conformance, proof |
| FR2 | `Wasm.Test.TwoMeanings.line_comments_end_anywhere` | conformance, proof |
| FR2 | `Wasm.Test.TwoMeanings.operands_need_not_be_folded` | conformance, proof |
| FR3 | `theorem Wasm.Nans.mem_nans` (which NaNs an operation can give, for all operands); `theorem Wasm.Nans.nans_deterministic`; `theorem Wasm.Document.parameters_are_defined`; `theorem Wasm.Sentences.payloads_may_be_kept`; `theorem Wasm.Sentences.madd_gives`; `theorem Wasm.Sentences.relaxed_min_of_a_nan`; `theorem Wasm.Sentences.relaxed_trunc_out_of_range`; `theorem Wasm.Sentences.choices_make_a_difference`; `TODO relaxed_simd_per_profile`; `Wasm.Test.Runs.growth_is_a_choice`; `theorem Wasm.Operators.Open.unop_same`, `Wasm.Operators.Open.binop_same`, `Wasm.Operators.Open.cvtop_same`, `Wasm.Operators.Open.vunop_same`, `Wasm.Operators.Open.vbinop_same`, `Wasm.Operators.Open.vternop_same` and `Wasm.Operators.Open.convertLane_same` (the machine numbers the results of an operator instead of listing them, and they are those of the source: for all operands and choices); `Wasm.Test.OpenResults.every_result_can_be_taken` (the last one of 2^52 NaNs, and of 2^128 vectors); `Wasm.Test.OpenResults.truncations_out_of_range_have_a_result`; `TODO profile_answers_are_allowed` (each field of each profile picks from its allowed set); `TODO xtask profiles` (each profile against its engine) | unit, integration |
| FR4 | `a_copy_counts_by_what_it_changes`, `pages_have_short_names`, `documents_have_sections`, `descriptions_have_sections`, `drafts_of_the_api_have_sections` and `definitions_are_found` (what `xtask coverage` counts of the proposals and of the legacy instructions); `Wasm.Test.Proposals.wide_arithmetic`; `Wasm.Test.Proposals.compact_imports`; `Wasm.Test.Proposals.legacy_exceptions`; `Wasm.Test.Proposals.legacy_beside_the_newer`; `Wasm.Test.Proposals.release_is_the_same` (a proposal's modules are refused by its name while it is off, and run while it is on); `Wasm.Test.Proposals.proposals_go_by_their_words`; `suite wasm/proposals`; `TODO features_follow_the_version_set`; `TODO profiles_refuse_what_their_engines_lack` | unit, conformance |
| FR5 | `a_file_is_right_when_every_test_passed` (what the harness of web-platform-tests says of a file, and that no test of it is missing) | unit |
| FR5 | `a_file_names_its_scripts_and_scopes` (how the files of `test/js-api` are run) | unit |
| FR5 | `suite idl` (the names in the namespace, those of Promise Integration among them, and what each interface has, in a window and in a worker; and of a realm `held/what_engines_agree_on`, `held/webassembly_catches_no_trap`, `held/a_wait_needs_an_agent_that_can_suspend`, `held/a_source_of_bytes_has_the_length_of_now`, `held/a_memory_is_what_everyone_writes` and `held/steps_in_parallel_have_a_realm`) | conformance |
| FR5 | `suite wasm/esm-integration` (the 41 tests of the proposal's 16 files, each the script of a page) | conformance |
| FR5 | `suite wasm/js-api` (52 of the 53 files of the specification's `test/js-api`, without `limits`, whose modules of up to ten million definitions JavaScript would write here step by step; three of their tests fail in every engine and here, for they use a function that their file does not have) | conformance |
| FR5 | `suite wasm/js-promise-integration` (the 20 tests of the proposal's file) | conformance |
| FR5 | `TODO suite node/wasm` | conformance |
| FR5 | `TODO suite wpt/wasm/jsapi` | conformance |
| FR5 | `what_proposals_add_is_in_their_documents` | unit |
| FR5 | `xtask gen --check` (each step of the interface, printed back, is what the page says) | integration |
| FR6 | `TODO suite wpt/wasm/webapi`; `TODO suite wpt/wasm/serialization`; `TODO suite wpt/content-security-policy/wasm-unsafe-eval`; `xtask gen --check` (each step, printed back, is what the page says) | conformance, integration |
| FR7 | `suite wasm/threads` (each of the 551 commands of `test/core/threads`, in one of the orders that the rules allow); `Wasm.Test.Proposals.threads`; `Wasm.Test.Proposals.waiting_alone_traps`; `Wasm.Test.Threads.a_lock_has_one_owner`; `Wasm.Test.Threads.a_free_lock_is_taken`; `Wasm.Test.Threads.data_is_written_once` (the programs of the proposal's overview); `TODO` the 13 commands on shared memories beside that directory, and the two files of the JS API's; `TODO litmus_tests_of_both_languages` (the outcomes of each litmus test are those the model allows, with accesses of JavaScript and WebAssembly mixed); `TODO theorem Wasm.Threads.runs_spec` (what the machine and its host do with a shared memory is a run of the relations with threads, whose events are consistent) | conformance, unit, proof |
| FR8 | `annotations_are_judged` | conformance, differential, unit |
| FR8 | `another_order_is_a_difference` | conformance, differential, unit |
| FR8 | `broken_scripts_are_refused` | conformance, differential, unit |
| FR8 | `commands_are_cases` | conformance, differential, unit |
| FR8 | `numbers_are_read` | conformance, differential, unit |
| FR8 | `other_answers_are_differences` | conformance, differential, unit |
| FR8 | `other_lines_are_differences` | conformance, differential, unit |
| FR8 | `patterns_match` (what a script expects is read without Lean) | conformance, differential, unit |
| FR8 | `programs_call_what_modules_export` (what counts as the same there, and what the programs reach) | conformance, differential, unit |
| FR8 | `programs_wait_in_many_ways` (what counts as the same there, and what the programs have) | conformance, differential, unit |
| FR8 | `reasons_and_values_are_judged` | conformance, differential, unit |
| FR8 | `refusals_have_their_reasons` (what counts as the same, and what is known of an engine) | conformance, differential, unit |
| FR8 | `rows_are_about_their_bytes` | conformance, differential, unit |
| FR8 | `scripts_are_lists` | conformance, differential, unit |
| FR8 | `suite wasm/core` (each of its 65,535 commands, none left out) | conformance, differential, unit |
| FR8 | `suite wasm/js-api` (the two files on legacy exceptions, too, of `test/legacy/exceptions/js-api`) | conformance, differential, unit |
| FR8 | `suite wasm/legacy` (each of the 244 commands of its scripts) | conformance, differential, unit |
| FR8 | `suite wasm/proposals` (each of its 179 commands) | conformance, differential, unit |
| FR8 | `threads_have_commands` | conformance, differential, unit |
| FR8 | `TODO suite wpt/wasm/core` | conformance, differential, unit |
| FR8 | `traps_have_their_messages` | conformance, differential, unit |
| FR8 | `Wasm.Run.ModuleTest.odd_labels_are_told_apart` | conformance, differential, unit |
| FR8 | `Wasm.Run.ModuleTest.unreached_code_is_told_apart` | conformance, differential, unit |
| FR8 | `xtask differential wasm/javascriptcore` (modules that nobody wrote) | conformance, differential, unit |
| FR8 | `xtask differential wasm/js-api` (programs that nobody wrote, for the JavaScript interface) | conformance, differential, unit |
| FR8 | `xtask differential wasm/js-promise-integration` (programs that nobody wrote, whose WebAssembly waits for promises) | conformance, differential, unit |
| FR8 | `xtask differential wasm/node` | conformance, differential, unit |
| FR8 | `xtask differential wasm/spidermonkey` | conformance, differential, unit |
| FR9 | `theorem Wasm.matches_spec`, `theorem Wasm.matches_extern_spec` and `theorem Wasm.Types.comp_iff` (matching of value types, external types and composite types answers what the rules derive, for every context whose types are valid); `theorem Wasm.Types.heaptype_sub_iff` (what the rules derive of heap types, said without a rule for transitivity); `theorem Wasm.Embedding.match_valtype_iff`; `theorem Wasm.Embedding.match_externtype_iff`; `theorem Wasm.Types.module_types` and `theorem Wasm.Binary.decoded_types` (the types of a valid module are such a context, `addType` makes their closures, and no chain of supertypes is too long); `theorem Wasm.Types.Group.subtype_ok` (a group that is checked as it is written is valid when it is rolled); `suite wasm/core/gc`; `Wasm.Test.Runs.recursive_types_are_iso_recursive` | proof, conformance, unit |
| FR10 | `theorem Wasm.Numbers.float_iff` (rounding is what the document defines, for every rational number); `theorem Wasm.Numbers.sqrt_iff`; `theorem Wasm.Numbers.fmag_eq`; `theorem Wasm.Sentences.fadd_rounds`; `theorem Wasm.Sentences.fsub_rounds`; `theorem Wasm.Sentences.fmul_rounds`; `theorem Wasm.Sentences.fdiv_rounds`; `theorem Wasm.Sentences.fma_rounds` (each operation rounds the exact result once); `theorem Wasm.Sentences.every_operator_has_a_result`; `theorem Wasm.Sentences.results_are_whole`; `theorem Wasm.Sentences.promote_keeps_the_value`; `theorem Wasm.Sentences.truncation_has_no_result`; `theorem Wasm.Integers.iand_`; `theorem Wasm.Integers.idiv_s` (the operations on integers are those of Lean's bit vectors, here and for the others of `Wasm.Integers`); `theorem Wasm.Numbers.inv_fbits_iff`; `theorem Wasm.Numbers.lanes_iff`; `suite wasm/core` (the numeric scripts); `xtask differential wasm/node`, `xtask differential wasm/spidermonkey`, `xtask differential wasm/javascriptcore` (each operator on edge cases and random operands); `only_open_bits_are_free` (a NaN has the bits that are open, and no number has any) | proof, conformance, differential, unit |
| FR11 | `Wasm.Test.Runs.every_trap_is_reached` (a case for each condition of the list, told apart); `Wasm.Test.Runs.programs_give_their_results`; `Wasm.Test.Runs.stores_give_back_what_they_have`; `Wasm.Test.Runs.bulk_operations_that_trap_change_nothing`; `suite wasm/core`; `Wasm.Test.Runs.tail_calls_do_not_grow_the_stack` | unit, conformance |
| FR12 | `reasons_and_values_are_judged` (a module has to be refused for the reason that the suite gives); `conditions_have_the_words_of_the_suite`; `suite wasm/core`; `Wasm.Test.Runs.texts_are_refused_for_a_reason`; `Wasm.Test.Runs.modules_are_refused_for_a_reason` (which condition failed, of the text format and of validation); `TODO suite wpt/wasm/jsapi` (exception classes); `review: the table against the JS API's steps, at every version` | unit, conformance, review |
| FR13 | `theorem Wasm.Limit.runs_end_at_a_limit` (a run that ends early does so where one of the appendix's dimensions is exceeded, and every other end is one of the rules); `theorem Wasm.Limit.decode_iff`, `theorem Wasm.Limit.parse_iff`, `theorem Wasm.Limit.decode_refuses` and `theorem Wasm.Limit.parse_refuses` (a module is refused for its size exactly where a limit on it is exceeded); `theorem Wasm.Validation.later_iff` (what runs when functions are validated at their first call); `theorem Wasm.Limit.nothing_is_exceeded`; `Wasm.Test.Limits.runs_end_at_each_limit` and `Wasm.Test.Limits.frames_have_a_limit` (each dimension of a run is a parameter of the profile); `Wasm.Test.Limits.modules_are_refused_for_their_size`, `Wasm.Test.Limits.functions_are_measured`, `Wasm.Test.Limits.bytes_are_refused_for_their_size`, `Wasm.Test.Limits.texts_are_refused_for_their_size` and `Wasm.Test.Limits.locals_are_counted_first` (each other one at its value and one below it); `Wasm.Test.Limits.functions_can_be_validated_later`; `Wasm.Test.Runs.a_module_needs_room_for_what_it_defines`; `Web.Assembly.LimitsTest.limits_of_the_js_api`, `Web.Assembly.LimitsTest.limits_of_bytes` and `Web.Assembly.LimitsTest.limits_of_a_run` (each limit of the JS API at its value and one above it); `TODO a_nest_that_is_too_deep_is_said` (a module whose blocks are in one another beyond the machine's own stack) | unit, proof |
| FR14 | `TODO wasm_config_has_decidable_eq`; `TODO theorem Wasm.Kernel.runs_small` (a small module run by the kernel); `TODO calls_nest_both_ways`; `TODO xtask bench` (the core suite's time) | unit, proof, integration |
| FR15 | `theorem Wasm.Embed.module_decode_iff`; `theorem Wasm.Embed.mem_read_write`; `theorem Wasm.Embed.mem_write_iff`; `theorem Wasm.Embed.mem_read_range_each`; `theorem Wasm.Embed.mem_write_range_each`; `theorem Wasm.Embed.table_read_write`; `theorem Wasm.Embed.global_read_write`; `theorem Wasm.Embed.allocated`; `theorem Wasm.Embed.allocated_is_new`; `theorem Wasm.Embed.allocated_storage` (what each operation promises, but that what it gives is valid: `TODO theorem Wasm.Embed.returned_is_valid`, which follows from soundness); `theorem Wasm.Embedding.is_the_documents` (each operation that runs does what the appendix says of the one with its name, on every store that the interface gives), `theorem Wasm.Embedding.module_instantiate_within` and `theorem Wasm.Embedding.func_invoke_within` (with any limits), `theorem Wasm.Embedding.run_says` (a run up to the host is one of the machine), `theorem Wasm.Embedding.store_init_kept` and those of the other operations (what they leave is such a store); `theorem Wasm.Embedding.module_parse_is` (the text that the parser reads); `the_embedding_interface_is_complete` (each operation of the appendix exists, as the document says it and as it runs); `Wasm.Test.Embedding.a_program_embeds_a_module`, `Wasm.Test.Embedding.what_is_allocated_is_there` and `Wasm.Test.Embedding.errors_are_told` (a program that uses the interface alone); `xtask deps` (nothing else of `Wasm` is imported by a binding) | proof, unit, integration |
| FR16 | `the_validation_algorithm_is_quoted_whole` (`Wasm.Algorithm` has every line of the appendix's pseudo code beside its function) | proof, integration |
| FR16 | `theorem Wasm.Algorithm.checks_right` (the checks of types that the appendix's algorithm assumes are there, and say what the rules say) | proof, integration |
| FR16 | `theorem Wasm.Algorithm.is_the_rules` (the appendix's own sketch of the algorithm accepts exactly what the rules derive, for the instructions that it shows, in blocks of any depth) | proof, integration |
| FR16 | `theorem Wasm.Binary.decode_iff` (the decoder accepts exactly the bytes that the binary grammar derives, and gives the module that they are) | proof, integration |
| FR16 | `theorem Wasm.Machine.allocate_spec` (what a module gets in the store) | proof, integration |
| FR16 | `theorem Wasm.Machine.clos_valtype_eq` (types are closed as the document says) | proof, integration |
| FR16 | `theorem Wasm.Machine.constant_spec` (the values of constant expressions) | proof, integration |
| FR16 | `theorem Wasm.Machine.does_array_copy` and its neighbours (what the machine does with many places at once is where the rules come to, place by place) | proof, integration |
| FR16 | `theorem Wasm.Machine.does_block_` (blocks) | proof, integration |
| FR16 | `theorem Wasm.Machine.does_br_table` (a branch by the value of its operand) | proof, integration |
| FR16 | `theorem Wasm.Machine.does_branch` (out of blocks of any depth) | proof, integration |
| FR16 | `theorem Wasm.Machine.does_call_indirect` (calls through a table) | proof, integration |
| FR16 | `theorem Wasm.Machine.does_calling` (calls) | proof, integration |
| FR16 | `theorem Wasm.Machine.does_if` (`if`, which asks its operand) | proof, integration |
| FR16 | `theorem Wasm.Machine.does_memory_copy` (many places of a memory) | proof, integration |
| FR16 | `theorem Wasm.Machine.does_rethrow` (the exception of a reference, and that of a legacy handler) | proof, integration |
| FR16 | `theorem Wasm.Machine.does_return` (out of functions, from blocks of any depth) | proof, integration |
| FR16 | `theorem Wasm.Machine.does_table_copy` (many places of a table) | proof, integration |
| FR16 | `theorem Wasm.Machine.does_tail` (calls in the place of the function that runs) | proof, integration |
| FR16 | `theorem Wasm.Machine.does_throw` (an exception goes to its handler, or out of everything) | proof, integration |
| FR16 | `theorem Wasm.Machine.does_throw_tag` (a new exception) | proof, integration |
| FR16 | `theorem Wasm.Machine.finds` (what the document's functions on a state find is what the machine finds) | proof, integration |
| FR16 | `theorem Wasm.Machine.inst_valtype_eq` (types are instantiated as the document says) | proof, integration |
| FR16 | `theorem Wasm.Machine.instantiate_kept` (what an instance begins with is one that `run_spec` is about) | proof, integration |
| FR16 | `theorem Wasm.Machine.instantiate_spec` (the machine makes an instance exactly where `$instantiate` does, and both go on with the same configuration) | proof, integration |
| FR16 | `theorem Wasm.Machine.invoke_spec` (calls from outside begin where `$invoke` does) | proof, integration |
| FR16 | `theorem Wasm.Machine.linked_spec` (whether an external address has the type of an import) | proof, integration |
| FR16 | `theorem Wasm.Machine.next_keeps` (what `step_spec` asks of a configuration, each step keeps) | proof, integration |
| FR16 | `theorem Wasm.Machine.right_atomic_rmw` (atomic instructions on memories that nobody shares) | proof, integration |
| FR16 | `theorem Wasm.Machine.right_cvtop` (conversions of numbers) | proof, integration |
| FR16 | `theorem Wasm.Machine.right_load_any` (reading from a memory) | proof, integration |
| FR16 | `theorem Wasm.Machine.right_store_any` (writing to a memory) | proof, integration |
| FR16 | `theorem Wasm.Machine.right_vcvtop` and its neighbours (the machine's answer is what the rules for the instruction give) | proof, integration |
| FR16 | `theorem Wasm.Machine.run_is_a_run` (what `run` answers is an end of the relation) | proof, integration |
| FR16 | `theorem Wasm.Machine.run_spec` (the machine comes to an end exactly where a run of the relation does, to the same one in the same store) | proof, integration |
| FR16 | `theorem Wasm.Machine.step_goes` (a step of the machine is at least one of the rules, or takes a value from the code to the stack) | proof, integration |
| FR16 | `theorem Wasm.Machine.step_spec` (every instruction, in one step of the machine, over all choices) | proof, integration |
| FR16 | `theorem Wasm.Principal.conditionalLeastUpperBounds` (two value types have a least upper bound, or none) | proof, integration |
| FR16 | `theorem Wasm.Principal.disjointHierarchies` (two value types have no common supertype exactly where their lower bound is a bottom) | proof, integration |
| FR16 | `theorem Wasm.Principal.greatestLowerBounds` (two value types have a greatest lower bound) | proof, integration |
| FR16 | `theorem Wasm.Principal.typeLattice` (with a top, value types are a lattice) | proof, integration |
| FR16 | `theorem Wasm.Steps.step_iff` (every step of the relation is one rule for one instruction with values in front of it, or something that leaves others behind) | proof, integration |
| FR16 | `theorem Wasm.Types.closures_closed` (what validation and execution have of a module's types is closed as the document says) | proof, integration |
| FR16 | `theorem Wasm.Types.heaptype_closed_ok` (closing keeps a type valid) | proof, integration |
| FR16 | `theorem Wasm.validate_spec` (a module is accepted exactly where the rules derive a type for it, and with that type) | proof, integration |
| FR16 | `theorem Wasm.Validation.constantExpr_ok` (a constant expression is accepted exactly where the rules do) | proof, integration |
| FR16 | `theorem Wasm.Validation.every` (each instruction of a module is accepted exactly where the rules derive a type for it) | proof, integration |
| FR16 | `theorem Wasm.Validation.instrs_iff` (each sequence of instructions is accepted exactly where the rules derive a type for it) | proof, integration |
| FR16 | `TODO theorem Wasm.Principal.closedPrincipalForwardTypes` (what follows from given operands, the appendix's theorem on principal types going forward) | proof, integration |
| FR16 | `TODO theorem Wasm.Principal.preservation` (a step leaves a configuration valid, and its store an extension of the one before) | proof, integration |
| FR16 | `TODO theorem Wasm.Principal.principalTypes` (every valid sequence of instructions has a least type) | proof, integration |
| FR16 | `TODO theorem Wasm.Principal.progress` (a valid configuration is at its end or has a step) | proof, integration |
| FR16 | `TODO theorem Wasm.Principal.soundness` (a run of a valid configuration goes on forever or comes to an end of its type) | proof, integration |
| FR16 | `TODO xtask gen --coverage` (algorithms without their theorem) | proof, integration |
| FR16 | `Wasm.Test.Algorithm.the_algorithm_says_what_the_rules_say` (the algorithm and validation, run on functions of each kind) | proof, integration |
| FR17 | `productions_of_custom_sections_are_quoted`; `productions_of_extended_names_are_quoted`; `theorem Wasm.Extended.nameData_iff`; `theorem Wasm.Extended.namesec_iff`; `theorem Wasm.Extended.check_iff`; `theorem Wasm.Extended.ofContents_iff` (what is read of a name section is what its grammar derives, and it fits its module); `Wasm.Test.Names.every_subsection_of_names_is_read`; `Wasm.Test.Names.name_sections_are_refused_for_a_reason`; `Wasm.Test.Names.names_fit_their_module`; `Wasm.Test.Names.labels_of_a_function_are_counted`; `Wasm.Test.Names.everything_can_have_a_name_annotation`; `Wasm.Test.Names.name_annotations_are_refused_for_a_reason`; `Wasm.Test.Sections.annotations_in_annotations_are_white_space`; `theorem Wasm.Metadata.hints_iff` (branch hints are read from a module's bytes exactly where their grammar derives them); `TODO theorem Wasm.Metadata.instructions_iff` (the offsets that they name are those of the branches); `TODO theorem Wasm.customs_spec` (what is read of annotations is what their grammars derive); `theorem Wasm.order_of_the_example` (where the document places the sections of its example); `theorem Wasm.names_in_place` and `theorem Wasm.Annotations.beside_iff` (where the names go, and which sections are placed beside one that is not there); `Wasm.Test.Sections.sections_stand_where_annotations_place_them`; `Wasm.Test.Sections.hints_are_found_in_blocks`; `Wasm.Test.Sections.hints_are_refused_for_a_reason`; `theorem Wasm.metadata_is_custom`; `theorem Wasm.Test.Metadata.section_of_a_hint`; `theorem Wasm.Test.Metadata.hints_of_a_module` (a section with one hint, and the instruction that it is for); `suite wasm/custom` (each of its 158 commands: custom sections, names and hints, in a text and in bytes); `TODO names_reach_stack_traces` | conformance, unit |
| FR18 | `review: what the bindings, the checker and the library of proofs asked of Wasm, each milestone` | review |

## Decision log

### DEC-1 — From the official formal source

vjeux, Dec 28 2026, 11:47 Paris: "Please add all of them to the plan, even a ttf font rasterizer. I want to have the entire stack formalized in lean so we can check browsers against it". WebAssembly is part of that stack, and its core specification is maintained in SpecTec; transcribing that source keeps the transcription close to the standard by construction, leaving only the JS and Web APIs to read from prose. Coordinator's decision, Dec 28 2026.

### DEC-2 — Lean's own types and relations, not data in the notation

The core specification is formal already: its source has types, functions and inductive relations, and says nothing about how to compute with them (validation picks types it does not name, instantiation quantifies over the addresses it will allocate, a grammar only derives). Data in the notation of ECMA-262 would need an interpreter that decides what the source leaves open, and theorems would be about that interpreter. Generated as Lean's own types, definitions and inductive propositions, the source is the semantics itself, Lean checks everything the generator writes, functions run as compiled code, and what runs (decoder, validator, machine) is an algorithm proved to answer what the relations say. Until that proof is done for an algorithm, the coverage report lists it as unproved, and no theorem rests on it (spec 005). Proposed by the wasm lane; coordinator's decision, Dec 28 2026.

### DEC-3 — The latest published draft, and its commit

Spec 003 FR7 asks for the latest published version. The W3C's page of the core specification shows Candidate Recommendation Drafts up to December 11 2026, built from one commit of the specification's repository; the source, the document, the JS API, the Web API and the core suite of that commit are one input. The tag `wg-3.0` is of September 2025 and 429 commits older, many of them corrections of the source. The published pages render their formulas without their TeX, so the round trip reads the same commit's pages from the project's own site. Proposed by the wasm lane, accepted by the coordinator, Dec 28 2026.

### DEC-4 — What browsers ship comes with their profiles

Threads, promise integration, `'wasm-unsafe-eval'` and the legacy exception instructions are outside release 3.0 but on by default in all three browser engines, and module imports are on in Node. The wasm lane proposed putting them in `latest`. Instead, `latest` stays the published standard, release 3.0, as for every other input (spec 003 FR7), and each of them is an input of its own in the set `wasm-shipped`, which every engine profile whose engine has it on turns on, checked by running it (FR4). A page is checked under a browser's profile, so a page that works in every browser runs under each of theirs; the standard alone, as the core suite checks it, keeps release 3.0. Coordinator's decision, Dec 28 2026, on the wasm lane's proposal. The same day's table was held to the pinned engines on Dec 29 2026: wide arithmetic, which SpiderMonkey and JavaScriptCore have on, and the compact import section, which SpiderMonkey has on, belong to `wasm-shipped` too, each for the profiles of the engines that have it. By the coordinator's decision of that day (spec 010 FR10) these seven join what WebAssembly needs to be complete, after the published standard, threads first; those that no pinned engine has on wait.

Six wait, and `spec-data/scope.txt` says that nothing of them counts: no browser and no Node reaches them (spec 006 DEC-16), for no pinned engine has one on by default. What each engine can be asked for is in its own list of options, read on Dec 30 2026:

| Proposal | V8 14.6 (Node 26.15.1) | SpiderMonkey 162.0.2 | JavaScriptCore 331672 |
|---|---|---|---|
| Custom descriptors | `--experimental-wasm-custom-descriptors`, `--experimental-wasm-js-interop` | none | none |
| Stack switching | `--experimental-wasm-wasmfx` | `wasm_stack_switching` | none |
| Custom page sizes | none | `wasm_custom_page_sizes` | none |
| Type reflection | `--experimental-wasm-type-reflection` | none | `useWasmJSTypes` |
| Acquire-release atomics | `--experimental-wasm-acquire-release` | none | none |
| Compilation hints | `--experimental-wasm-compilation-hints` | none | none |

Every option in the table is off by default there. One comes back when a pinned engine has it on. The extended name section is not among them: it changes what a name in an error or a stack trace can be, and whether an engine shows it nobody has looked at yet. Coordinator's decision, Dec 30 2026, on the wasm lane's question.

### DEC-5 — Errors say which condition failed

The specification gives an error without saying which. The core suite expects a message, and the reference interpreter compares its start; WPT expects the class of the exception. A semantics that only answered "error" could refuse a module for the wrong reason and pass. So each condition has a name. Engines' texts are the profile's and are not compared unless asked for (spec 004 FR7). Proposed by the wasm lane; coordinator's decision, Dec 28 2026.

At first the text of each condition began as the suite's does. Since Dec 30 2026 the library has words of its own, and the runner, `wasm-tests`, has those of the suite for each name: what a suite says is no part of a library (spec 002 FR17). Coordinator's decision.

### DEC-6 — WASI, proposals no engine ships, and arm64

The wasm lane's three open points, settled as it proposed. WASI (`node:wasi`) runs modules against a system interface that is no part of the JS API and needs only FR15; spec 021 names it, after Node's bindings. Proposals that no pinned engine ships (rounding variants, half precision, flexible vectors, memory control, reference-typed strings, shared-everything threads, more array constructors, type imports, the component model and the others of the list) stay out until a pinned engine has them at least behind a flag, and the list is looked at whenever a version is moved (FR4). The profiles on arm64 (FR3) are taken from the engines' sources, marked as such, until the project has an arm64 machine to run them on. Coordinator's decision, Dec 28 2026.

### DEC-7 — An undefined premise leads to the next clause

The official texts of SpecTec disagree about a clause with a premise that is undefined, such as `i < 2^(N-1)` for N = 0: the tool's evaluator goes on to the next clause, and the formal semantics makes the whole call undefined ([spectec-undefined-premise](../../../../docs/spec-issues/spectec-undefined-premise.md)). The generated functions do as the evaluator does. FR1 holds the reader to the official tool's result, and the examples check it; and no module can tell the two apart, which `Wasm/Undefined.lean` proves for the 25 functions that have such a premise before another clause. So it is no difference from the reference. Proposed by the wasm lane; coordinator's decision, Dec 28 2026.

### DEC-8 — The source and the document are corrected where they do not say what is meant

The grammars of the text format were written in SpecTec between July and October 2025. Read as they are written, they derive few modules: no declaration without a name, no number without an exponent, no export inside of a function. Nothing upstream runs them (the official tool prints them, and its interpreter takes its modules from the reference interpreter's parser), so a mistake in them shows only to a reader. The core suite, the reference interpreter and the document's own sentences agree on what is meant. So the generated Lean is from the source with 16 corrections of these grammars (`spec-data/wasm/20261211/corrections.txt`), and with one of the binary format: the functions of an element segment are written there so that they are one expression, and not one for each ([wasm-functions-in-elements](../../../../docs/spec-issues/wasm-functions-in-elements.md)), against the text format's own words for the same segment, the core suite and the three engines. Each quotes the lines that it changes, which have to be there exactly once, so that one that no longer fits a new version stops the generator.

The document's chapter on numerics, whose formulas define what the source leaves to it, has 10 more corrections in the same file: a formula without a sign that the prose has, two cases that are missing, a clause in the wrong place, a set without a definition. There the prose beside the formula, the source where it has the function too, the core suite and the three engines say what is meant. Where only the words are wrong, the formulas and the grammars run and nothing is corrected; a page says so ([wasm-words-beside-formulas](../../../../docs/spec-issues/wasm-words-beside-formulas.md), [wasm-words-beside-grammars](../../../../docs/spec-issues/wasm-words-beside-grammars.md), [wasm-nans-of-pmin](../../../../docs/spec-issues/wasm-nans-of-pmin.md)). The reader stays held to the official tool on the source as it is written.

vjeux, Dec 28 2026, 08:49 Paris, about the first differences from ECMA-262: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". The coordinator decided on Dec 29 2026 that this covers a place where the document or the core suite and the parsers say the same against the source: SpiderMonkey, which is the only engine with a parser of the text format, and the reference interpreter. A place where only one of them does so stays as it is written until there is a second witness. So does one where both parsers read more than the document's own words allow, and the suite has no case for it; `docs/disagreements.md` has these.
