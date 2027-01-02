# An import cannot have two parameters of one name in the text format of WebAssembly

**Clause**: the source of the WebAssembly core specification at the commit of the W3C draft of Dec 11 2026, `6.2-text.types.spectec` lines 166 to 171, the grammar `Ttypeuse_`, and a note of `document/core/text/types.rst`, line 246.

**What the text says.** A type use with parameters makes a context of their names, which has to be well-formed:

```
  | "(" "type" x:Ttypeidx_(I) ")" (t_1,id?)*:Tparam_(I)* t_2*:Tresult_(I)* => (x, I')
    …
    -- if I' = {LOCALS (id?)*}
    -- Idctxt_ok: |- I' : OK
```

The note says what that is for: “the parameters do not contain duplicate identifiers”.

**The problem.** In an import and in a tag nothing can use these names, as nothing can use those of a function type, `(type (func (param $x i32) (param $x i32)))`, where the source takes them. Both parsers take them here, too. In a function with a body they refuse them.

**A module.**

```wat
(module (import "a" "b" (func (param $x i32) (param $x i32))))
```

**What the transcription does.** In the generated Lean the type use has no such condition (`corrections.txt`, `wasm-repeated-parameters`). A function with a body still has it: `Tfunc_` asks the same of the context of its instructions, which has the parameters and the locals. A call and a block have no names there at all. `Wasm.Test.Corrections.parameters_can_have_one_name` has both.

**What others do.** The reference interpreter of the same commit and SpiderMonkey 162.0.2 read the module above, the same with the import inside of the function, also with an index beside the parameters, and a tag with two such parameters, on Jan 2 2027. Both refuse `(func (param $x i32) (param $x i32))`, as the core suite wants it (`func.wast`, line 1028). V8 and JavaScriptCore have no parser of the text format.

**Known elsewhere.** Not searched yet.
