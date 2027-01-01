# WebAssembly modules in a graph of ECMAScript modules

**Clause**: WebAssembly's proposal for ECMAScript modules at its commit of Dec 16 2026 ([`4a59bf0e`](https://github.com/WebAssembly/esm-integration/tree/4a59bf0e62037d5643215f63fc14a919175b4f11)), `document/js-api/index.bs`, Integration with ECMAScript modules, and `proposals/esm-integration/`: `README.md` and `EXAMPLES.md`.

**The problem.** The steps rest on ECMA-262, and do not fit ES2026:

- **What a module asks for.** “Append _moduleName_ to _requestedModules_” makes a set of names, and “GetImportedModule(_record_, _importedModuleName_)” gives a name. ES2026 has a ModuleRequest Record in both places (§16.2.1.3, §16.2.1.9), and loading a module reads its [[Specifier]].
- **The Record.** It has `[[EvaluationError]]: undefined`, where every other value than ~empty~ says that the module has failed (§16.2.1.6.1.3). `[[Status]]` is the String "new", `[[DFSAncestorIndex]]` is *undefined*, and `[[DFSIndex]]` and `[[AsyncEvaluation]]` are gone from ES2026, which has `[[AsyncEvaluationOrder]]`.
- **The environment.** “NewModuleEnvironment(null)” gives an operation *null* that takes an Environment Record.
- **HostGetModuleSourceModuleRecord** asks for “_specifier_.[[Module]].[[ModuleRecord]]”. The slot [[ModuleRecord]] is one of the `Module` object itself, and [[Module]] is a module of the core, which has no slots.

Two steps of ExecuteModule are not what linking means:

- **“If _importtype_ is not an extern subtype of _externtype_, throw a `LinkError` exception.”** It is the other way around: what is exported has to match what is asked for (core, Instantiation), as a memory of two pages does for `(memory 1)`.
- **The type of an export is taken from the module**, “module_exports(_importedCoreModule_)”, and not from what is exported. A memory of one page that has grown to three would be no import for `(memory 3)`, though the core links it.

And the parts of the proposal contradict each other:

- Two WebAssembly modules that import each other: a `ReferenceError` by the README (“Snapshotting” imports), a `LinkError` by step 9.8.1 of ExecuteModule.
- Who has only the source phase shall let ResolveExport return *null* by the document, and throw a `SyntaxError` by the README (Progressive Implementation Support).
- An exported global is a `WebAssembly.Global` object in two sentences (README, Import & Export Embedding; EXAMPLES, JS imports ← wasm exports), and its value by the steps and by all others.
- EXAMPLES, wasm exports of the first cycle: what is imported holds *undefined* before the module has run. By the steps it has no value, and reading it is a `ReferenceError`.
- EXAMPLES, wasm imports ← wasm exports: `main.wat` imports as `(global i32)` what `counter.wat` exports as `(mut i32)`. That is a `LinkError`.
- EXAMPLES, Value imports: `export let count = 42` is said to do for `(global (mut i32))`. Only a `WebAssembly.Global` does.
- Three of the examples are no text of a module: `(func $getCount (func (result i32)))`, and twice an import behind a memory.

**A program.** `b.wasm` is `(module (import "./a.wasm" "m" (memory 1)))` and `a.wasm` is `(module (memory (export "m") 2))`. By the step as written `import('./b.wasm')` is rejected with a `LinkError`.

**What engines do.** Node 26.15.1 and JavaScriptCore 331672 load WebAssembly modules without a flag. Both were run on Dec 31 2026:

- Both load `b.wasm` above, and both link a memory and a table that have grown to what is asked for.
- Both refuse `main.wat` with a `LinkError`, and `(global (mut i32))` for a number.
- Modules that import each other are a `LinkError` in JavaScriptCore and a `ReferenceError` in Node. That and what else the two do otherwise is in [disagreements.md](../disagreements.md#webassembly-modules-as-ecmascript-modules).

**What the transcription does** (`ecmascript-modules.notation` of `wasm-js-api`). A request has the name and no attributes, and each module is asked for once. The Record has the fields and the first values of ES2026, and [[DeferredNamespace]], which TC39's Deferred Imports Evaluation adds. “GetModuleNamespace(_resolvedModule_)” asks for the namespace of the phase ~evaluation~, as that proposal has the operation: in ES2026 alone it takes no phase, so the steps are linked with the texts that came after it. An environment of WebAssembly is a Module Environment Record of its own kind without an outer one. The slot [[ModuleRecord]] is read from the `Module` object. What is exported has to match what is asked for, by the type that it has when the import is read. Where the document and its two companions differ, the document's steps hold.

**Known elsewhere.** Not searched yet.
