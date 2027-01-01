# Tests of the JavaScript API that its text does not explain

**Clause**: the files of `test/js-api/` in WebAssembly's specification at the commit of Dec 11 2026, and the one of the proposal for JavaScript Promise Integration at its commit of Jun 23 2026, which are written for `testharness.js` of web-platform-tests.

**What the text says.** The WebAssembly JavaScript Interface gives each call of these tests a result, and §8 has the limits.

**The problem.** In three files something else is at fault than an answer:

| File | What it has | What the text or the harness has |
|---|---|---|
| `table/grow-memory64`: “Basic i64”, “Reached maximum (i64)” and “Exceeded maximum (i64)” | calls `nulls(5)`, a function of `table/grow.any.js`, which it does not load | the name is not defined, so each of the three ends with a *ReferenceError* |
| `limits`, `js-promise-integration` | `assert_throws(new TypeError(), …)` and `promise_rejects(…)`, and `limits` also `assertEquals` | the harness of Dec 28 2026 has `assert_throws_js` and `promise_rejects_js` in the place of the first two, and nothing of the third name |
| `limits`: memories, and a table that is too large when it is made or grown | one memory for a module, and a *RangeError* when an instance gets a table of more than 10,000,000 entries | 100 memories (§8), and a *RuntimeError* “if one of the following limits is exceeded during runtime” |

**A program.**

```js
new WebAssembly.Table({ element: "anyfunc", address: "i64", initial: 5n }).grow(3n);
```

**What engines do.** V8 (Node 26.15.1), SpiderMonkey 162.0.2 and JavaScriptCore 331672 fail the same three tests of `table/grow-memory64`. SpiderMonkey and JavaScriptCore take modules with two memories. They were run on Jan 1 2027.

**What the transcription does.** Nothing is corrected. `tests/js-api/end.js` of the sub-project gives the harness the two functions that it had, for any file that calls them. The three tests fail here as well, and [the expectations](../../subprojects/wasm/tests/expectations/js-api/latest.txt) say so.

**Known elsewhere.** Not searched yet.
