# `select` and a block without a type have two meanings in the text format of WebAssembly

**Clause**: the source of the WebAssembly core specification at the commit of the W3C draft of Dec 11 2026, `6.3-text.instructions.spectec` line 50, `select` in `Tplaininstr_`, and lines 56 to 60, the grammar `Tblocktype_`; `document/core/text/instructions.rst`, Control Instructions.

**What the text says.**

```
grammar Tplaininstr_(I)/parametric : instr = ...
  | "select" (t*:Tresult_(I)*)? => SELECT (t*)?

grammar Tblocktype_(I) : blocktype =
  | t?:Tresult_(I)? => _RESULT t?
  | (x,I'):Ttypeuse_(I) => _IDX x
```

Of block types the document says: “the special case of a type use that is syntactically empty or consists of only a single result is not regarded as an abbreviation for an inline function type, but is parsed directly into an optional value type”.

**The problem.** `Tresult_(I)*` derives nothing, too, so `select` alone is the instruction without types and also the one with a list of no types, which is never valid. An empty text is also a type use, whose function type has no parameters and no results, so `block end` has no type and also the index of that type. The sentence on block types says which one is meant, and no rule of the source does. For `select` nothing is said, and the document has “at most one synthesized attribute” for each production (`text/conventions.rst`).

**A module.**

```wat
(module (func (result i32) (block) (select (i32.const 1) (i32.const 2) (i32.const 3))))
```

**What the transcription does.** The generated Lean has the first meaning of each where both are there (`corrections.txt`, `wasm-one-meaning`): `select` is the instruction without types, and its list of types is read only where a `result` stands; a block type is a type use only where it isn't at most one result. `Wasm.Test.Corrections.one_meaning` has both.

**What others do.** The reference interpreter of the same commit and SpiderMonkey 162.0.2 read the module as the sentence says: the bytes of the block type are `40`, and `select` is `1b`. Both give the instruction with a list of no types to `select (result)`, `1c 00`, asked on Jan 2 2027, and `select.wast` of the core suite wants that one to be invalid. V8 and JavaScriptCore have no parser of the text format.

**Known elsewhere.** Not searched yet.
