# An error of SpiderMonkey's own, `InternalError`

**Clause**: ES2026 §20.5.5, Native Error Types Used in This Standard, and §19.3, Constructor Properties of the Global Object.

**What the text says.** “When an ECMAScript implementation detects a runtime error, it throws a new instance of one of the _NativeError_ objects defined in 20.5.5 or a new instance of the AggregateError object”. There are six native errors. The text sets no limits for calls or Strings, so it says nothing about what comes at one.

**The problem.** SpiderMonkey has one more error, and throws it at most of its limits.

**A program.**

```js
const deep = () => deep() + 1;
let long = "x";
try { deep(); } catch (e) { e.name; }
try { for (;;) long += long; } catch (e) { e.name; }
"x".repeat(2 ** 31);
```

**What engines do.** In SpiderMonkey both `catch` get an `InternalError`, and `repeat` throws a *RangeError*, as `padStart` and `padEnd` do. An `InternalError` also comes of a getter, a `toString`, a proxy or `JSON.stringify` that goes too deep, of a source text that nests too deep (1,758 parentheses in each other), and of a String that gets too long in `+`, `concat`, `join`, a template, `String.raw`, `replace`, `replaceAll`, `JSON.stringify`, `toUpperCase`, `normalize`, `escape` and `encodeURIComponent`. A BigInt that is too large, too many arguments and an Array that is too long give a *RangeError*.

Its constructor is like those of the native errors: *"length"* 1, [[Prototype]] `Error`, a `prototype` that can't be changed, with `constructor`, `name` and `message`. It works without `new`, takes a `cause`, and `Error.isError` knows its errors. The property of the global object can be written and configured, and not enumerated. `structuredClone` makes an `Error` of it. V8 and JavaScriptCore throw a *RangeError* in all of these places. Firefox 162.0.2 was asked on Jan 1 2027, and the other two are in `tests/profiles/limits-that-throw.js`.

**What the transcription does.** Nothing of it. With the profile `spidermonkey` a realm has the error, and the two limits throw it (`corrections.txt`, `internal-error`; `Profile.spidermonkey`). Where the run has no `InternalError`, as in a realm that is made by hand, it stops with the name of the limit. [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** It is not in any edition of ECMA-262, and MDN has it as non-standard.
