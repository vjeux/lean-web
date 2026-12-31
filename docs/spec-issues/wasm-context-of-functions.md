# A context is only valid when its functions take one value and give one

**Clause**: the source of the WebAssembly core specification at the commit of the W3C draft of Dec 11 2026, `7.0-soundness.contexts.spectec` line 30, the rule `Context_ok`.

**What the text says.** A context is valid when everything in it is. Of its functions the rule says:

```
  -- (Deftype_ok: C_0 |- dt_F : OK)*
  -- (Expand: dt_F ~~ FUNC t_1 -> t_2)*
```

**The problem.** `t_1` and `t_2` are one type each, and a function's parameters and results are lists of types. A single type is read as a list of one. So a context with a function that takes two values, or none, is not valid. The lane that read our transcription proved it on Dec 29 2026: `one_value_to_one`.

**A module.**

```wat
(module (func))
```

**What the transcription does.** It stays as it is written. Nothing in the source uses the rule, and the document has its section on valid contexts commented out. `Wasm.Test.one_value_to_one` is the proof, so that nobody builds on the rule unawares. The theorems of the appendix are about valid contexts, and `Wasm.Principal` states them with this rule. So that they say something of modules, those that are proved are proved for more: for every context whose types are valid, whatever its functions are (`Wasm.Types.ValidTypes`, `Wasm.Lattice`).

**What others do.** Nothing here reaches them.

**Known elsewhere.** The rule had the same mistake for labels and for the result of a function, which was corrected on Sep 11 2026 ([#2249](https://github.com/WebAssembly/spec/pull/2249)). That it is there for functions too is not reported, as far as we found: we searched the issues and pull requests of WebAssembly/spec on Dec 29 2026, and the source on its main branch is the same that day.
