# An integer with a plus sign cannot use its highest bit in the text format of WebAssembly

**Clause**: the source of the WebAssembly core specification at the commit of the W3C draft of Dec 11 2026, `6.1-text.values.spectec` lines 30 to 35, the grammars `TsN` and `TiN`.

**What the text says.** The number behind `i32.const` is an unsigned integer without a sign, or a signed one:

```
grammar TsN(N) : sN(N) =
  | s:Tsign n:TuN(N) => $(s * n)  -- if $(-2^(N-1) <= s * n < 2^(N-1))

grammar TiN(N) : iN(N) =
  | n:TuN(N) => n
  | i:TsN(N) => $inv_signed_(N, i)
```

**The problem.** `4294967295` is an `i32`, and `+4294967295` is none: with a sign the number is a signed one, which ends at 2147483647. Nobody reads it so.

**A module.**

```wat
(module (func (drop (i32.const +4294967295))))
```

**What the transcription does.** In the generated Lean a plus sign can stand in front of every number that is allowed without one (`corrections.txt`, `wasm-plus-signs`). `Wasm.Test.Corrections.plus_signs_change_nothing` says so of each number, and `Wasm.Text.integer_iff` that the parser does it.

**What others do.** The reference interpreter of the same commit and SpiderMonkey 162.0.2 read the module above, on Jan 2 2027. Both also take `+18446744073709551615` for an `i64`, and `+255`, `+65535` and `+4294967295` for lanes of `v128.const`. Both refuse `+4294967296` for an `i32`, `+256` for an `i8`, and `-2147483649`, as the source does. The core suite has no such number. V8 and JavaScriptCore have no parser of the text format.

**Known elsewhere.** Not searched yet.
