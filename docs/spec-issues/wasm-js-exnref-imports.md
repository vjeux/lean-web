# An exception that JavaScript is to give: for a global, and for a table that grows

**Clause**: WebAssembly JavaScript Interface (Candidate Recommendation Draft of December 11 2026) §5, “read the imports”, step 6.6.2, §5.4, `Table.prototype.grow`, step 7, and §5.6, “ToWebAssemblyValue”, step 2.

**What the text says.** For an import of a global that gets no `Global` object, the steps are

> 1. If _valtype_ is i64 and _v_ is not a BigInt,
>    1. Throw a `LinkError` exception. […]
> 3. If _valtype_ is v128,
>    1. Throw a `LinkError` exception.
> 4. Let _value_ be ToWebAssemblyValue(_v_, _valtype_). If this operation throws a `TypeError`, catch it, and throw a `LinkError` exception.

and ToWebAssemblyValue begins with

> 1. Assert: _type_ is not v128.
> 2. Assert: _type_ does not match exnref.

**The problem.** Step 3 is there because of the first assertion, and nothing is there for the second one. A module that imports a global of type `exnref` or `(ref exn)` and is given a value that is no `Global` breaks the assertion. `grow` breaks it, too: `get` and `set` of a table begin with a `TypeError` for such a type, and `grow` has no such step, so `table.grow(1, null)` comes to ToWebAssemblyValue.

**A program.**

```js
// (module (import "a" "g" (global exnref)))
const bytes = Uint8Array.of(0, 97, 115, 109, 1, 0, 0, 0, 2, 8, 1, 1, 97, 1, 103, 3, 0x69, 0);
new WebAssembly.Instance(new WebAssembly.Module(bytes), { a: { g: null } });
```

**What engines do.** V8 (Node 26.15.1) and JavaScriptCore 331672 throw a `LinkError`, and SpiderMonkey 162.0.2 a `TypeError`, for *null*, *undefined*, a number and an object, and for both types. SpiderMonkey does the same where the text has the `TypeError` turned into a `LinkError` ([disagreements](../disagreements.md#webassembly-javascript-interface), `wasm/object-for-a-funcref`). They were run on Dec 31 2026.

For `grow` with *null* on a table of `exnref` V8 and SpiderMonkey throw a `TypeError`, and JavaScriptCore adds *null*; with another value all three throw a `TypeError`. Without a value V8 and JavaScriptCore add the default value of the type, *null*, as the text says, and SpiderMonkey throws (`wasm/tables-of-exceptions`, run on Jan 1 2027).

**What the transcription does.** Step 3 is for both types that JavaScript has no value for: a `LinkError`, as in V8 and JavaScriptCore (`spec-data/wasm-js-api/20261211/corrections.txt`, `wasm-js-exnref-imports`). `grow` with a value is a `TypeError` for such a table, like `set`. The constructor of `Global` (§5.5) and the calls of functions (§5.6) name the two types together already, and throw a `TypeError` for them. [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** Not searched yet.
