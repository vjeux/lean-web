# What is wrong first when a table has no such place

**Clause**: WebAssembly JavaScript Interface (Candidate Recommendation Draft of December 11 2026) §5.4, `Table.prototype.get`, steps 4 to 7, and `Table.prototype.set`, steps 4 to 9.

**What the text says.** `set` begins with

> 4. If _elementtype_ matches exnref,
>    1. Throw a `TypeError` exception.
> 5. Let _index64_ be ? AddressValueToU64(_index_, _addrtype_).
> 6. If _value_ is missing, [… the default value of the type, or a `TypeError` if it has none]
> 7. Otherwise,
>    1. Let _ref_ be ? ToWebAssemblyValue(_value_, _elementtype_).
> 8. Let _store_ be table_write(_store_, _tableaddr_, _index64_, _ref_).
> 9. If _store_ is error, throw a `RangeError` exception.

and `get` has the first two of these and then table_read.

**The problem.** When the table has no place of that index, and the value is none of its type either, the steps give a *TypeError* for the value. No engine does: each looks for the place first, and for the type of the elements, too, only after the index is a number. The specification's own tests have one thing wrong at a time.

**A program.**

```js
const table = new WebAssembly.Table({ element: "anyfunc", initial: 1 });
try { table.set(5, {}); } catch (error) { console.log(error.name); }
```

By the text this logs `TypeError`.

**What engines do.** V8 (Node 26.15.1, Chromium 159.0.8154.112), SpiderMonkey 162.0.2 and JavaScriptCore 331672 log `RangeError`. The same for `get(5)`, `set(5)` and `set(5, null)` of a table of `exnref`, and where the index throws when it is converted, its exception comes out. `grow` is as the text in all three: the value is converted before the table grows too far. They were run on Jan 1 2027.

**What the transcription does.** The index is converted first. If the table has no such place, a *RangeError* is thrown, and then come the steps as they are (`spec-data/wasm-js-api/20261211/corrections.txt`). [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** Not searched yet.
