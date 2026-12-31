# `await` in the parameters of an async arrow function, where the cover reads it as a name

**Clause**: ECMA-262, ES2026, §15.9.1 Static Semantics: Early Errors; §15.9 Async Arrow Function Definitions, its supplemental syntax; the same in the draft of Dec 23 2026.

**What the text says.** The parameters of an async arrow function are read twice: first as the arguments of a call, |CoverCallExpressionAndAsyncArrowHead|, and then as |AsyncArrowHead|, which that has to cover. Two rules are about `await` in them:

> It is a Syntax Error if |CoverCallExpressionAndAsyncArrowHead| Contains |AwaitExpression| is *true*.

And |AsyncArrowHead| has |ArrowFormalParameters| with the parameter `Await`, so `await` is no name there.

**The problem.** The first rule asks the cover, which has the parameter `Await` of what is around the function. Outside of an async function, `await + a` is a sum there, of a variable with the name `await` and another one: the cover contains no |AwaitExpression|. In the |AsyncArrowHead| the same words are an |AwaitExpression| for the value of `+ a`, and nothing asks that. So the rule holds inside of async functions, where the cover has the parameter too, and not outside of them. It is the same for `await - a`, `await (a)`, `await [a]` and a template behind `await`, wherever they are among the parameters.

An arrow function without `async` has no such hole: |ArrowFormalParameters| has the same parameters as the cover there, those of what is around it. For `yield` there is none either, since |AsyncArrowHead| never has it as an operator and the cover is the stricter one.

Where only one of the two readings is possible, the text is refused as it should be: `await a` is nothing in the cover, and `await` alone, `await.b` or `await ? b : c` is nothing in the head.

**A program.**

```js
const f = async (a = await + 1) => a;
```

By the text this is a program. A call evaluates the parameters in FunctionDeclarationInstantiation, before AsyncFunctionStart (§15.9.3), so nothing has made the running execution context one that can wait: Await (§27.7.5.3) takes it from the stack in the middle of the call, and resumes the caller with `empty`, which has no meaning in a call. The rule is there to prevent that.

**What the transcription does.** The transcription has the rules as they are. In the generated Lean, |AsyncArrowFunction| has one more: it is a Syntax Error if the |AsyncArrowHead| that is covered contains an |AwaitExpression| (`spec-data/ecma262/es2026/corrections.txt`, `await-in-the-parameters-of-an-async-arrow-function`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it. The clause has the same rules for async functions, methods and generators, which are read once, and there they hold.

**What engines do.** All three refuse all of these texts: Node 26.15.1, SpiderMonkey 162.0.2 and JavaScriptCore 331672, run on Dec 31 2026 (`tests/profiles/await-in-the-parameters-of-an-async-arrow-function.js`). test262 asserts it for `await` alone (`language/expressions/async-arrow-function/early-errors-arrow-await-in-formals-default.js`) and, in `staging/sm/async-functions/await-in-arrow-parameters.js`, for `async(a = await/r/g) => {}`, which has no meaning in the cover.

**Found** by the comparison of texts that are only parsed, on Dec 31 2026.

**Known elsewhere.** The issues of tc39/ecma262 were not searched for it yet.
