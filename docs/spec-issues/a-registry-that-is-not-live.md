# The callback of a registry that is not live

**Clause**: ES2026 §9.9.2 Liveness, beside §9.9.3 Execution, step 1.b.ii.

**What the text says.** A set _S_ of objects is live when “there exists a valid future hypothetical WeakRef-oblivious execution with respect to _S_ that observes the identity of any value in _S_”. Such an execution differs from others in what WeakRefDeref returns, and in nothing else. A collection that empties the cell of a FinalizationRegistry may also do this:

> 1. Optionally, perform HostEnqueueFinalizationRegistryCleanupJob(_fg_).

And a note: “Because calling HostEnqueueFinalizationRegistryCleanupJob is optional, registered objects in a FinalizationRegistry do not necessarily hold that FinalizationRegistry live. Implementations may omit FinalizationRegistry callbacks for any reason, e.g., if the FinalizationRegistry itself becomes dead”.

**The problem.** By the definition an object is live when the callback of a registry has it, even if the registry is held by that object alone. In the program below a collection may take `y`, leave `x`, and ask for the callback, which compares `x` with itself. That is an execution in which no WeakRef gives `x`. So the set of `x` alone is live, and could never be taken before `y`. The note says that this is not what is meant.

**A program**, where the last line runs in a later job:

```js
let rx, y = {};
{
  const x = {};
  x.registry = new FinalizationRegistry((held) => print(held === x));
  x.registry.register(y, x);
  rx = new WeakRef(x);
}
y = undefined;
```

**What engines do.** Both. A collection of all objects takes `x` and its registry, and nothing is printed. A smaller one that takes `y` alone calls back while `rx` still has `x`: in V8 and JavaScriptCore one of the young objects, when `y` is young and the rest is old, in SpiderMonkey one of the zone of `y`. Node 26.15.1, SpiderMonkey 162.0.2 and JavaScriptCore 331672 were run on Jan 1 2027, with 40 such objects each: 40 callbacks with the smaller collection, none with the other. For Node, with `--expose-gc`, and `gc()` in the place of `gc({ type: "minor" })` for a collection of all:

```js
const refs = [], N = 40;
let called = 0, same = 0, hold = [];
for (let i = 0; i < N; i++) {
  const x = { i };
  x.registry = new FinalizationRegistry(() => { called++; if (refs[i].deref() === x) same++; });
  hold.push(x);
  refs.push(new WeakRef(x));
}
const later = (f) => setTimeout(f, 0);
later(() => {
  gc(); gc();
  later(() => {
    (() => { for (let i = 0; i < N; i++) hold[i].registry.register({ y: i }, i); hold = null; })();
    later(() => { gc({ type: "minor" }); setTimeout(() => console.log(called, same), 50); });
  });
});
```

**What the transcription does.** Both, as a choice of the run. `Ecma.Machine.Garbage.together` lets a collection take `x`, since only a registry that is out of reach itself has it. A collection of `y` alone gives the registry a job (`Ecma.Machine.Garbage.collect`).

**Known elsewhere.** Not looked for yet.
