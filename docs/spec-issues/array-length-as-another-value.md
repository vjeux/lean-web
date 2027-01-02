# The `length` of an array takes another value for the one that it has

**Clause**: ES2026 §6.1.7.3 Invariants of the Essential Internal Methods, [[DefineOwnProperty]], beside §10.4.2.4 ArraySetLength, steps 2 to 5.

**What the text says.** §6.1.7.3 asks of every object, and says that all standard exotic objects do it:

> [[DefineOwnProperty]] must return *false* if _P_ has previously been observed as a non-configurable own property of the target, unless either:
> 1. _P_ is a writable data property. …
> 2. All attributes of _Desc_ are the SameValue as _P_'s attributes.

**The problem.** ArraySetLength makes a Number of the value first, and compares that one. So the value of _Desc_ can be another one than that of the property, and the answer is *true*. Nothing changes in the array.

**A program.**

```js
const array = Object.freeze([1, 2, 3]);
Reflect.defineProperty(array, "length", { value: "3" })
```

It gives *true*, and `"3"` is not the SameValue as 3. `{ valueOf() { return 3; } }` does the same, and so do `true` for a length of 1, and `null` and *-0* for one of 0. Another number, or *"3"* together with `enumerable: true`, gives *false*. It is this property alone: a frozen `{ length: 3 }` gives *false* for *"3"*.

**What the transcription does.** The steps as they are. `Ecma.Invariants.changesNothingFixed` has the sentence with this exception: of a value that an array's `length` makes a Number of, only the other attributes of _Desc_ have to be the same (`EcmaEngine.InvariantsTest.length_is_converted`). These are the values that are no Numbers, and *-0*; with this exception arrays keep every rule in every run (`EcmaEngine.ArrayObjectTest.arrays_keep`), and without it they don't.

**What engines do.** All three do what the steps say, for each of these values: Node 26.15.1 (V8 14.6), SpiderMonkey 162.0.2 and JavaScriptCore 331672@main were run on Jan 1 2027 (`tests/profiles/length-given-as-another-value.js`). A Proxy of such an array without a trap says *true* too. One whose trap says *true* throws a *TypeError*, for IsCompatiblePropertyDescriptor (§10.1.6.2) compares the value as it is.

**Known elsewhere.** Not searched yet.
