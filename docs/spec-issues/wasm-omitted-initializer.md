# A table without an initializer has two meanings in the text format of WebAssembly

**Clause**: the source of the WebAssembly core specification at the commit of the W3C draft of Dec 11 2026, `6.4-text.modules.spectec` lines 33 to 41, the grammar `Ttable_`; `document/core/text/modules.rst`, Tables, Abbreviations.

**What the text says.**

```
grammar Ttable_(I)/plain : (table, idctxt) =
  | "(" "table" id?:Tid? tt:Ttabletype_(I) e:Texpr_(I) ")" => (TABLE tt e, {TABLES (id?)})

grammar Ttable_(I)/abbrev : (table, idctxt) = ...
  | "(" "table" Tid? tt:Ttabletype_(I) ")" ==
    "(" "table" Tid? tt:Ttabletype_(I) "(" "ref.null" ht:Theaptype_(I) ")" ")"
    ----
    -- if tt = at lim (REF NULL? ht)
```

Of the second one the document says: “A table's initialization expression can be omitted, in which case it defaults to `REF.NULL`”.

**The problem.** An expression is a sequence of instructions, and an empty one is a sequence, too. So `(table 1 funcref)` is the table whose expression is `ref.null func`, and by the first production also one whose expression has no instructions, which is never valid. Nothing in the source says which one is meant, and the document has “at most one synthesized attribute” for each production (`text/conventions.rst`).

**A module.**

```wat
(module (table 1 funcref))
```

**What the transcription does.** The first production asks for an expression with an instruction (`corrections.txt`, `wasm-omitted-initializer`), so where nothing stands it is the abbreviation. `Wasm.Test.Corrections.every_table_has_an_initializer` says it of every table that the grammar derives.

**What others do.** The reference interpreter of the same commit and SpiderMonkey 162.0.2 write `70 00 01` for the table, the form without an expression, whose elements are null (asked on Jan 2 2027). V8 and JavaScriptCore have no parser of the text format.

**Known elsewhere.** Not searched yet.
