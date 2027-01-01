# Private elements on an object that is not extensible, by engine

**Clause**: Disallow Adding New Private Fields to Non-extensible Objects, of Oct 7 2026, `sec-privatefieldadd`, step 2, and `sec-initializeinstanceelements`, step 2.b.

**What the text says.** A private field is not added to an object that is not extensible, which throws a *TypeError*. For the private methods and accessors of a class the object is asked once, before the first of them.

**The problem.** Not every engine ships the proposal, and each engine's profile has what its engine ships turned on (spec 010 FR10). ES2026 adds private elements to every object (§7.3.27, §7.3.28).

**A program.**

```js
class Give { constructor(o) { return o; } }
class Field extends Give { #a = 1; static has(o) { return #a in o; } }
const o = Object.preventExtensions({});
new Field(o);
Field.has(o);
```

**What engines do.** JavaScriptCore throws, and asks a Proxy by its trap `isExtensible`. In V8 and SpiderMonkey the object has the field. Node 26.15.1, SpiderMonkey 162.0.2 and JavaScriptCore 331672 were run on Jan 1 2027.

**What the transcription does.** The transcription has the two steps. A realm of the profiles `v8` and `spidermonkey` does without them (`corrections.txt` of `nonextensible-private`, `private-elements-of-a-fixed-object`). `test262` has them, for test262 has tests of the proposal. [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** This is no mistake of the text. The proposal is at stage 3.
