# A trap that JavaScript stands between is caught by WebAssembly

**Clause**: WebAssembly JavaScript Interface (Candidate Recommendation Draft of December 11 2026) §5.6, “create a host function”, step 3.11, and §7, Error Condition Mappings to JavaScript, with the steps of the proposal for JavaScript Promise Integration that take the place of the first for an import that waits.

**What the text says.** §7 says of traps and of a stack overflow:

> WebAssembly code (currently) has no way to catch these conditions and thus an exception will necessarily propagate to the enclosing non-WebAssembly caller […] where it is handled like a normal JavaScript exception.

The steps for a function of JavaScript that a module imports and that throws _v_ are

> 2. If _v_ implements `Exception`,
>    1. Let _address_ be _v_.[[Address]].
> 3. Otherwise,
>    1. Let _type_ be the result of getting the JavaScript exception tag. […]
> 4. Return (_store_, (ref.exn _address_) (throw_ref)).

**The problem.** WebAssembly calls JavaScript, and JavaScript calls WebAssembly again, which traps. The inner call ends with a `RuntimeError`, which goes through the function of JavaScript, and by these steps it is an exception like any other for the outer WebAssembly: a `try_table` with `catch_all`, or with the tag of JavaScript's exceptions, catches it. So whether WebAssembly can catch a trap depends on whether a function of JavaScript stands in between, against §7. The notes of the proposal for exceptions say what is meant (`proposals/exception-handling/Exceptions.md`, JS API, Traps): exceptions that come from traps, from a stack overflow or from having no memory left are not caught, also when they have been through JavaScript, and an implementation marks such an error for itself, where no program sees it. No step of this text does that.

**A program.**

```js
// (module (import "m" "f" (func)) (func (export "trap") unreachable)
//   (func (export "all") (result i32) (block (try_table (catch_all 0) (call 0) (return (i32.const 0)))) (i32.const 1)))
const bytes = Uint8Array.of(0, 97, 115, 109, 1, 0, 0, 0, 1, 8, 2, 96, 0, 0, 96, 0, 1, 127, 2, 7, 1, 1, 109, 1, 102, 0, 0, 3, 3, 2, 0, 1, 7, 14, 2, 4, 116, 114, 97, 112, 0, 1, 3, 97, 108, 108, 0, 2,
  10, 24, 2, 3, 0, 0, 11, 18, 0, 2, 64, 31, 64, 1, 2, 0, 16, 0, 65, 0, 15, 11, 11, 65, 1, 11);
const { all, trap } = new WebAssembly.Instance(new WebAssembly.Module(bytes), { m: { f: () => trap() } }).exports;
console.log(all());
```

By the steps this logs `1`.

**What engines do.** In V8 (Node 26.15.1), SpiderMonkey 162.0.2 and JavaScriptCore 331672 `all()` throws the `RuntimeError` of the trap. The error itself has the mark: it is not caught either when it is kept and thrown later, frozen, given another prototype, or when a promise is rejected with it that an import waits for. A `RuntimeError` that a program makes is caught, and so is a structured clone of one. What ends a run in the same way:

| The error | V8 | SpiderMonkey | JavaScriptCore |
|---|---|---|---|
| of a trap in a function, the start function too | not caught | not caught | not caught |
| of a stack overflow, in WebAssembly or in JavaScript | not caught | not caught where it comes, caught when it is thrown again | not caught |
| of too many arguments for a call of JavaScript, of which the texts say nothing | not caught | caught | not caught |
| of an active segment that goes beyond its memory or its table | caught | caught | caught |
| of an import that waits outside of a call that returns a promise (`SuspendError`) | caught | caught | caught |

V8 does not even let WebAssembly catch such an error when WebAssembly throws it itself, with the tag of JavaScript's exceptions; the other two do. They were run on Jan 2 2027.

**An active segment.** By the notes it makes no difference where a trap comes from, and an active segment that goes beyond its memory traps (core, `memory.init`, which instantiation runs). So its error would not be caught either. All three engines let it be caught.

**What the transcription does.** The error of a trap and the one of the implementation at the limit of its calls say in [[ErrorData]] what they are; ECMA-262 uses this slot only to tell errors from other objects (§20.5.4). The error of an active segment says nothing there, as all three engines have it. So does the one for too many arguments in a call: no text says anything else, and the engines differ. A function of the host that throws one ends the run of WebAssembly with that error (`IsAnErrorThatWebAssemblyCannotCatch` in `runs.notation`, and `corrections.txt`, both in `spec-data/wasm-js-api/20261211`). [DIFFERENCES.md](../../DIFFERENCES.md) lists it, and what SpiderMonkey and V8 do otherwise is a row of the [disagreements](../disagreements.md#webassembly-javascript-interface), `wasm/errors-that-webassembly-cannot-catch`.

**Known elsewhere.** Not searched yet.
