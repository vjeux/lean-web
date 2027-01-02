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

`tests/profiles/an-object-that-only-a-callback-would-have.js` has a collection of all objects, after which `x` is gone and `y` is there. What that program runs has no collection of `y` alone: `$262.gc()` is a collection of all.

**What the transcription does.** Both, as a choice of the run. `Ecma.Machine.Garbage.together` lets a collection take `x`, since only a registry that is out of reach itself has it. A collection of `y` alone gives the registry a job (`Ecma.Machine.Garbage.collect`).

Both readings are defined, and nothing is chosen between them: `Ecma.Machine.Liveness.LiveByTheLetter` has the words of §9.9.2, and `Ecma.Machine.Liveness.Live` also says which callbacks are omitted. What is proved of them (`theorem EcmaEngine.LiveCorrect.taken_was_not_live`, spec 013 FR5):

- What a collection takes is not live when the callbacks of registries that are out of reach are omitted, as the note has it.
- By the letter it is not live either, unless an execution asks for the callback of a registry that is out of reach itself. So where the two readings differ about what a collection takes, such a callback is the reason.
- They do differ: `EcmaEngine.LiveTest.the_readings_differ` has a run in which what is taken is live by the letter, and not when those callbacks are omitted.

**Known elsewhere.** We found no issue about it on Jan 1 2027, by keyword in the issues and pull requests of tc39/ecma262. The text comes from [tc39/ecma262#2089](https://github.com/tc39/ecma262/pull/2089), and the draft of Dec 23 2026 has the same definition and the same note. There the request for the job is “an implementation-defined choice of either *true* or *false*”. Mozilla's [bug 1615362](https://bugzilla.mozilla.org/show_bug.cgi?id=1615362) reads the text as the note does: “it was not intended for target objects registered with a finalization group to keep that group alive”. It still keeps a group alive whose callbacks are queued already, since to cancel them “adds complexity”.
