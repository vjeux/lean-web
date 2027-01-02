# An identifier beside the one type of several imports names all of them

**Clause**: WebAssembly's proposal for compact imports at its commit of Dec 10 2026, `specification/wasm-latest/6.4-text.modules.spectec` lines 142 to 144, the grammar `Timports_`, `abbrev-compact2`, and `document/core/text/modules.rst`, Imports.

**What the text says.**

```
grammar Timports_(I)/abbrev-compact2 : (import*, idctxt) = ...
  | "(" "import" nm_1:Tname ("(" "item" nm_2:Tname ")")* Texterntype_(I) ")" ==
    ("(" "import" nm_1:Tname nm_2:Tname Texterntype_(I) ")")*
```

**The problem.** An external type begins with an identifier where it has one, `(func $f)`. Written out, each of the imports has it, so two of them have one name, which no context allows, and with one item the identifier is a name like any other. The proposal's own tests say that neither is meant: “Shared-type form does not allow identifiers”, with `(import "test" (item "foo") (func $foo))` among the texts that are malformed (`test/core/compact-import-section/imports-compact.wast`, lines 133 and 147 to 158).

**What the transcription does.** The production asks for an external type without an identifier (`proposals.txt`, `proposal-compact-imports`). `Wasm.Test.Proposals.one_type_has_no_name` has the three texts of the tests.

**What others do.** SpiderMonkey 162.0.2, which alone has the proposal and a parser, refuses the text above with “identifier not allowed” (asked on Jan 2 2027). The reference interpreter of release 3.0 does not have it.

**Known elsewhere.** Not searched yet.
