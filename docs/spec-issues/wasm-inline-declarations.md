# Inline exports, data and elements lead nowhere in the text format of WebAssembly

**Clause**: the source of the WebAssembly core specification at the commit of the W3C draft of Dec 11 2026, `6.4-text.modules.spectec` lines 167 to 250: the grammars `Texporttagdots_` to `Telemtable_`, and `Tmodule` and `Tdecldots_`.

**What the text says.** A declaration can have exports in it, a memory its data, and a table its elements. The document has them as abbreviations for several declarations, as `(func (export "a"))` for a function and an export of it. The source has a grammar for each, and says of the exports itself:

```
;; TODO(5, rossberg): These abbreviations are currently not formally reachable
;; and their types don't match up with anything.
```

**The problem.** No grammar of a module leads to `Texportfunc_`, `Tdatamem_`, `Telemtable_` and the others, so a module with an inline export has no derivation. Seven things stand in the way of using them:

1. They have no value, where a sequence of declarations with their contexts is needed.
2. The memory that a segment is for, or the function that is exported, gets a *fresh* identifier: “any syntactically valid identifier that does not already occur in the given source text”. No grammar can say that of its own text.
3. The offset of inline data is written `at':Taddrtype ".const"`, which is two tokens, `i32` and `.const`. The instruction is one, `i32.const`.
4. The pages for inline data are `|b*| / 64*$Ki`, which multiplies by 1,024: one byte gives 16 pages. The document: “rounded up to page size”.
5. Inline elements are a `Telemlist_`, which has a type of its own. The type stands before the bracket already, as in the core suite's `(table $t funcref (elem (ref.func $f) …))`.
6. The locals of an exported function are not in the context of its body.
7. The export comes after its function here, and before it in the text before SpecTec. The order of exports can be seen in the module.

**A module.**

```wat
(module
  (memory (export "m") (data "a"))
  (func $f (export "f") (export "g") (param $x i32) (drop (local.get $x)))
  (table funcref (elem $f)))
```

**What the transcription does.** In the generated Lean a module is `Tdecldots_`: declarations, some of which stand for several (`corrections.txt`, `wasm-inline-declarations`). An abbreviation names what it declares by its index, which is the number of such declarations before it, and not by a fresh identifier. An export comes before what it exports, as in the text before SpecTec and in `interpreter/README.md`. Data and elements get the offset `i32.const 0` or `i64.const 0` by the type of addresses, the pages are rounded up from `|b*| / (64*$Ki)`, and elements are a list of expressions or of functions, which have the type of the table. `Wasm.Test.Corrections` proves for every declaration that it stands for those (`functions_can_be_exported` and the same for tables, memories, globals and tags, `memories_can_have_data`, `tables_can_have_elements`, `tables_can_have_functions`), and has a whole module, `modules_can_have_inline_declarations`.

**What others do.** The core suite writes most of its exports so, and has `(memory (data "\AB"))` in `data.wast` and `(table $t funcref (elem (ref.func $f) …))` in `elem.wast`. The reference interpreter of the same commit and SpiderMonkey 162.0.2 read the module above, give one page to one byte, put the exports in the order of the text, and refuse the word `func` or a type in the elements of a table.

The type of functions in a table: the source's own version has no derivation for `(table funcref (elem $f))`. The reference interpreter gives them the type of the table, and so does SpiderMonkey, as `(table (ref null $t2) (elem $f2 $f3))` of `gc/type-subtyping.wast` needs, line 381: of the type `(ref func)` they would not be valid there. They differ in a table of `funcref`, where SpiderMonkey writes the short form of the binary format, whose type is `(ref func)`. Only a `table.init` of that segment into a table of `(ref func)` can tell, and the core suite has none. The transcription has the type of the table. V8 and JavaScriptCore have no parser of the text format.

**Known elsewhere.** The source's own comment, quoted above. A question about elements in a table is open since Dec 11 2026, for the core suite's `(table $t funcref (elem (ref.func $f) …))` ([#2373](https://github.com/WebAssembly/spec/issues/2373)); a similar mistake of the text before SpecTec was corrected in 2023 ([#1656](https://github.com/WebAssembly/spec/issues/1656), [#1657](https://github.com/WebAssembly/spec/pull/1657)). To [#1417](https://github.com/WebAssembly/spec/issues/1417), which asks why the text needs a fresh identifier, the editor answered in 2022 that the only alternative is an order of the expansions that keeps track of the size of the index space, which is what the transcription does. The rest is not reported, as far as we found: we searched the issues and pull requests of WebAssembly/spec on Dec 29 2026, and the source on its main branch is the same that day.
