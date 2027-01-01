# Three cases of WebAssembly's validation algorithm that are not the typing rules

**Clause**: the WebAssembly core specification at the commit of the W3C draft of Dec 11 2026 ([`c92c47aa`](https://github.com/WebAssembly/spec/tree/c92c47aa986f7e88a1bf355a17aaeeaa401f23ca)), the appendix on the validation algorithm, `document/core/appendix/algorithm.rst`.

**What the text says.** The appendix gives “the skeleton of a sound and complete *algorithm* for effectively validating code”. Three of its cases do something else than the rules in the chapter on validation:

1. `br_on_cast`, lines 401 to 409: it pushes the target type, takes the types of the label and puts them back, then pops the target type and pushes `diff_ref_type(rt2, rt1)`. The rule `Instr_ok/br_on_cast` has `t* rt_1 -> t* (rt_1 \ rt_2)`, where the label has `t* rt` with `rt_2 <: rt`. So the difference is taken the wrong way around, and where the label's type `rt` is wider than `rt_2`, the last `pop_val(rt2)` finds `rt` and fails. The case also does not compare `rt_2` with `rt_1`.
2. `end`, lines 363 to 365: an `if` that ends without an `else` is popped like every other block, so its start types need not be its end types. The rule for `if` types both branches, and one that is left out has no instructions.
3. `try_table`, lines 443 to 467: for the clauses `catch_ref` and `catch_all_ref` it pushes `Exnref`, which is `(ref null exn)`. The rules `Catch_ok/catch_ref` and `Catch_ok/catch_all_ref` have `(REF EXN)`, which is not null. So a label that takes `(ref exn)` is refused.

It also uses `tags[x]`, which is not among its variables (lines 130 to 137).

**A module.** For 1, valid by the rules, and the last `pop_val(i31ref)` of the case fails, as `anyref` is on the stack:

```wat
(module (func (param anyref) (result anyref)
  (block $l (result anyref) (br_on_cast $l anyref i31ref (local.get 0)))))
```

For 2, not valid by the rules, as the empty branch leaves nothing, and the algorithm takes it:

```wat
(module (func (result i32) (i32.const 1) (if (result i32) (then (i32.const 1)))))
```

For 3, valid by the rules, and the algorithm finds `exnref` where the label takes `(ref exn)`:

```wat
(module (func (result (ref exn))
  (block $l (result (ref exn)) (try_table (catch_all_ref $l)) (unreachable))))
```

**What the transcription does.** `Wasm.Algorithm.validate` has every case as it is written but these three, which follow the rules. With that `Wasm.Algorithm.is_the_rules` proves that it accepts exactly what the rules derive.

**What others do.** SpiderMonkey 162.0.2 takes the first module and refuses the second, as the rules have it. The third is valid in V8 (Node 26.15.1), SpiderMonkey 162.0.2 and JavaScriptCore 331672. The core suite refuses the second, too: `$type-no-else-vs-num` in `if.wast`. The others were not asked for the first two.

**Known elsewhere.** Not searched yet.
