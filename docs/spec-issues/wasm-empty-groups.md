# `(param)` beside the index of a type declares no parameters in the text format of WebAssembly

**Clause**: the source of the WebAssembly core specification at the commit of the W3C draft of Dec 11 2026, `6.2-text.types.spectec` lines 88, 94 and 161 to 171, the grammars `Tparam_`, `Tresult_` and `Ttypeuse_`, `6.3-text.instructions.spectec` lines 56 to 60, the grammar `Tblocktype_`, and `document/core/text/conventions.rst`, Abbreviations.

**What the text says.** A group with any number of types stands for as many groups with one type each, so `(param)` stands for nothing:

```
grammar Tparam_(I)/abbrev : (valtype, name?) = ... | "(" "param" Tvaltype_(I)* ")" == ("(" "param" Tvaltype_(I) ")")*
```

Of abbreviations the document says: “These expansions are assumed to be applied, recursively and in order of appearance, before applying the core grammar rules to construct the abstract syntax.”

So `(type 0) (param)` is `(type 0)`, whatever the type 0 is, and `(block (param) (result i32) …)` is a block with one result, which needs no function type.

**The problem.** The source has the rewrite rules beside the other rules of a grammar, and does not say in itself that they come first. Who takes them as further rules has two forms of a type use, an index alone and an index with the parameters and results of its type, and `(param)` is the second one, which is wrong beside a type with a parameter. And a block type is a type use wherever `param` stands. Our transcription had read them so.

**Two modules.**

```wat
(module (type (func (param i32))) (func (type 0) (param)))
(module (func (param i32) (block (param))))
```

**What the transcription does.** The generated Lean doesn't rewrite a text: each abbreviation is a rule beside the others. So an index alone and a block with at most one result can have groups beside them that stand for nothing (`corrections.txt`, `wasm-empty-groups`). `Wasm.Test.Corrections.empty_groups_declare_nothing` has both, and `Wasm.Test.Runs.empty_groups_are_nothing` what the parser makes of the second.

**What others do.** On Jan 2 2027 the reference interpreter of the same commit read both modules as the text has them: the first one's function has the type 0, and the second one's block has no function type, as with any number of such groups and also in `loop`, `if`, `try_table` and beside one result. SpiderMonkey 162.0.2 does the same with the second, and refuses the first: “inline function type doesn't match type reference”; this is a row in `docs/disagreements.md`. The core suite has `(param)` and `(result)` beside an index in `stack.wast`, each time of a function without parameters and results. V8 and JavaScriptCore have no parser of the text format.

**Known elsewhere.** Not searched yet.
