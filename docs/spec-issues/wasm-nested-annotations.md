# Brackets in an annotation need not be nested in the text format of WebAssembly

**Clause**: the source of the WebAssembly core specification at the commit of the W3C draft of Dec 11 2026, `6.0-text.lexical.spectec`, the grammars `Tannot` and `Ttoken`.

**What the text says.**

```
grammar Tannot =
  | "(@" Tannotid (Tspace | Ttoken)* ")"
```

**The problem.** A bracket is a token: `Ttoken = … | "(" | ")" | …`. So `(@x ()` and `(@x))` are whole annotations, and where one ends is not determined. The document says that annotations “can contain other parenthesized token sequences (including nested annotations), as long as they are well-nested”.

**A module.**

```wat
(module (@x () )
```

**What the transcription does.** In the generated Lean, what is in an annotation is white space, a token that is no bracket, or a bracketed sequence of these (`corrections.txt`, `wasm-nested-annotations`). `Wasm.Test.Corrections.annotation_is_balanced` proves of every annotation without quotation marks and semicolons that as many brackets open as close, and `annotations_are_nested` that the two above are none. `annotations_can_have_brackets` has a derivation of `(@x (@) ())`.

**What others do.** `annotations.wast` of the core suite, lines 82 to 89, wants `(@x ()`, `(@x (y (z))` and `(@x))` refused as malformed. The reference interpreter of the same commit and SpiderMonkey 162.0.2 refuse all three. Both read `(@x (@))` and `(@x (@ y))`, as the suite wants it: inside of an annotation, `@` is a sign like others.

They differ in four things that the suite has no case for. The interpreter refuses `(@x (@""))`, `(@x $)` and `(@x $"")` for the empty id or identifier, and SpiderMonkey reads them. SpiderMonkey refuses `(@"x"y)`, where nothing is between the id and what follows it, and the interpreter reads it. The grammar derives all four, and so does the transcription.

These are all the kinds of differences that there are in short texts: on Dec 29 2026 both parsers and a recognizer that follows the corrected grammar read each of the 597,871 texts of at most six signs out of `(`, `)`, `;`, `@`, `$`, `a`, `"`, the space and the line end in the place of white space, and each of the 66,430 of at most five in an annotation. Only the recognizer accepts `(@a ;;)` and `(@a (;))`: for both parsers a comment starts there, which has no end, and the grammar can take the signs for reserved ones. The document says so beside the grammar, with its rule of the longest match and with “comments occurring in an annotation must also be properly nested and closed”. The relation `Wasm.Text.Tokens` has that, and the parser reads by it (`Wasm.Text.tokens_spec`): it refuses these two as well. V8 and JavaScriptCore have no parser of the text format.

**Known elsewhere.** Not reported upstream, as far as we found: we searched the issues and pull requests of WebAssembly/spec on Dec 29 2026, and the source on its main branch is the same that day.
