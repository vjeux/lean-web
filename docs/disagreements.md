# Where implementations depart from their texts

What an implementation does otherwise than its text says, or than the others do where the text leaves the choice to them: the JavaScript engines, the browsers, Node, and the programs that the sub-projects compare with (spec 004 FR20, FR26). This is the only such list of the project. What the semantics itself means to do otherwise is in [DIFFERENCES.md](../DIFFERENCES.md), which also has a [section](../DIFFERENCES.md#node) for what Node does otherwise than a standard, and what a text leaves open is in [open-points.md](open-points.md).

There is a section for each text, and in it a line for each departure:

- **Case** is the file in `tests/profiles/` that shows it, without its ending: `with-asks-once` is `tests/profiles/with-asks-once.js`, and a case of another text than ECMA-262 has the name of its folder before it. The file says what each profile does there, and `cargo xtask profiles` holds the implementations and the semantics to that. A line with – is one that somebody saw and that still needs a case.
- **Not yet here** has the profiles with which the semantics does something else yet, as the file says after `not yet:`. A profile that catches up changes this mark, and the line stays.

The profile of an engine has to do what the engine does, and the `test262` profile what test262 asserts ([DIFFERENCES.md](../DIFFERENCES.md) has the rule).

## ECMA-262

Found by comparing the engines with the semantics (spec 004 FR6). The versions are those of `external.toml`: V8 in Node 26.15.1, SpiderMonkey of Firefox 162.0.2, JavaScriptCore 331672. The programs that nobody wrote avoid what they would find again and again: `crates/differential/src/grammar.txt` and `prelude.js` say where.

### More than one engine

| Case | What the standard says | What they do | Not yet here |
|---|---|---|---|
| `with-asks-once` | reading or writing `x` in `with (o)` asks `o` a second time whether it has `x` (§9.1.1.2.6, §9.1.1.2.5), and test262 asserts it | V8 never asks again; SpiderMonkey does before the read of a call and of `x += 1`, and JavaScriptCore before a write | `v8`, `spidermonkey`, `javascriptcore` |
| `array-in-itself` | the text of an array that contains itself has no end (§23.1.3.18), so it is a RangeError | V8 and SpiderMonkey take the inner one for an empty string | `v8`, `spidermonkey` |
| `function-of-a-name-around-it` | a function in a block does not become a variable when a block between has a function of its name (§10.2.11) | in V8 and SpiderMonkey it does | `v8`, `spidermonkey` |
| `for-in-over-a-proxy` | leaves the order open in which `for-in` asks a Proxy (§14.7.5.9); the semantics does as the standard's example | V8 and JavaScriptCore: the keys of the whole prototype chain first, then each property before its key. SpiderMonkey: all properties first, then the prototype | `v8`, `spidermonkey`, `javascriptcore` |
| `for-in-below-a-typed-array` | leaves open what `for-in` gives when a TypedArray is among the objects (§14.7.5.9); the semantics does as the standard's example | V8 and JavaScriptCore leave out those keys of its prototypes that are the text of a Number, `1.5` and `NaN` too, for which the TypedArray answers itself (§10.4.5.2) | `v8`, `javascriptcore` |
| `for-in-while-the-prototype-changes` | leaves open what `for-in` gives after its loop has changed the prototype or a key (§14.7.5.9), but for one that is deleted before its turn, which is ignored; the semantics does as the standard's example | V8 and JavaScriptCore take the keys at the start and leave out what is gone, JavaScriptCore also what is not enumerable any more. SpiderMonkey takes them at the start too, and leaves out only an own key that was deleted, also when it is there again: it gives one of a prototype that was deleted, against the text | `v8`, `spidermonkey`, `javascriptcore` |
| `prototype-of-the-global-object` | leaves the global object to the host (§9.3.1); in Node its prototype can be changed, and here too | in the shells of SpiderMonkey and JavaScriptCore, as in browsers, it cannot | `spidermonkey`, `javascriptcore` |
| `what-came-after-es2026` | `using` and `DisposableStack`, `Atomics.pause`, `Iterator.zip`, and `chunks`, `windows`, `includes` and `join` of iterators came into the standard after ES2026. All profiles with Annex B have them, from its draft (spec 010 FR10) | all three have `using`, what belongs to it, and `Atomics.pause`. SpiderMonkey and JavaScriptCore have the functions for iterators too, and V8 has not: so do the profiles | |
| `atomics-pause-with-an-argument` | `Atomics.pause` has no parameter (§25.4.9 of the draft after ES2026), so an argument is not looked at | all three throw a *TypeError* for one that is no integral Number, as the proposal said before it was taken into the standard | `v8`, `spidermonkey`, `javascriptcore` |
| `deferred-imports` | `import defer * as ns` and `import.defer()` are a proposal of TC39 (Deferred Imports Evaluation) | JavaScriptCore has them, and in the other two they are a *SyntaxError*: so do the profiles | |
| – | *"then"* is not among the names of a deferred namespace, and `import.defer()` of a module that has thrown gives its namespace (`sec-getmodulenamespace`, `sec-ContinueDynamicImport` of the same proposal); that of one that imports a module with `await` that has thrown is rejected | JavaScriptCore lists the name, gives the error, and is fulfilled for the third: so does its profile. A case needs several files | |
| `source-phase-imports` | `import source s` and `import.source()` are a proposal of TC39 (Source Phase Imports) | SpiderMonkey has them, and Node has; in Chromium's V8 and in JavaScriptCore they are a *SyntaxError*: so do the profiles, of which `v8` is Chromium's | `v8` |
| `buffer-boundaries` | `\A`, `\z` and `\Z` in patterns are a proposal of TC39 (RegExp Buffer Boundaries) | SpiderMonkey has them, and in the other two they are a *SyntaxError*: so do the profiles | |
| `keyed-promises` | `Promise.allKeyed` and `allSettledKeyed` are a proposal of TC39 (Await Dictionary) | SpiderMonkey has them, and the other two have not: so do the profiles | |
| `stack-of-an-error` | an error has no property that says where it was made; `Error.prototype.stack` is a proposal of TC39 (the Error Stack Accessor), whose getter returns *undefined* for what is no error, and whose setter throws for what is no String | SpiderMonkey has the accessor, with a String for everything and any value to set: so does its profile. In V8 and JavaScriptCore each error has a property of its own, an accessor and a data property | `v8`, `javascriptcore` |
| `captured-stacks` | `Error.captureStackTrace` is a proposal of TC39, which leaves it to the engine whether an accessor or a data property has the stack | all three have the function. V8 defines an accessor, whose setter keeps it; the others a data property, and JavaScriptCore also in an object that is frozen: so do the profiles. The function's *"length"* is 2 in V8 and SpiderMonkey and 0 in JavaScriptCore, where the proposal's is 1. What the String says is nobody's yet (docs/open-points.md) | |
| `iterator-after-a-failed-disposal` | a loop closes its iterator when the resource of an iteration throws as it is disposed of (§14.7.5.7 of the draft after ES2026) | does not close it | `spidermonkey` |
| `last-match` | `RegExp.$1`, `RegExp.lastMatch` and their companions are a proposal of TC39 (RegExp Legacy Features): the last match of a regular expression of this realm that is of no subclass, which only `RegExp` itself can be asked for | all three have them, and keep each match, also that of a subclass and of another realm. V8 and SpiderMonkey answer whoever is asked, and compile every regular expression. V8 has setters that do nothing for all of them. In SpiderMonkey they can't be configured, those with a word for a name are enumerable, and `lastMatch` is *undefined* at first. JavaScriptCore has `RegExp.multiline` too. So do the profiles | |
| `match-in-a-replacement` | `replace` finds all matches before it calls its function (§22.2.6.11), which finds the last one in `RegExp.$1` | SpiderMonkey and JavaScriptCore go from one match to the next, as long as the regular expression and what it asks are as they were made: so do the profiles | |
| `what-only-engines-have` | has none of the properties that this program asks for, except `Math.sumPrecise` | each engine has some of them, SpiderMonkey the most. V8 has no `Math.sumPrecise` | `v8`, `spidermonkey`, `javascriptcore` |
| `temporal-empty-parts-of-annotations` | no part of the value of an annotation is empty (`sec-temporal-iso8601grammar` of Temporal) | V8 takes a `-` at its end, at its start and two in a row; JavaScriptCore also one alone | `v8`, `javascriptcore` |
| `temporal-far-leap-years` | the year that comes with a month and a day of the ISO 8601 calendar can be any integer, and says only whether there is a February 29 (`sec-temporal-calendarmonthdaytoisoreferencedate` of Temporal) | V8 and JavaScriptCore take the nearest year that 32 bits can hold. With `reject`, V8 has no February 29 in the years behind that | `v8`, `javascriptcore` |
| `time-zone-names` | every zone of the time zone database has an available name (ECMA-402 §6.5.1), `Factory` too, which stands for a machine that nobody has set up | all three refuse `Factory` | |
| `time-zone-day-that-comes-twice` | to find the days between two times, a loop has to succeed (`sec-temporal-differencezoneddatetime` of Temporal, step 12), and the days and the time that is left have the same sign (`sec-temporal-combinedateandtimeduration`, step 3). Neither holds where clocks went back by a whole day, as in Alaska in 1867, and no answer follows from the text: with `test262` a run stops here | each engine does something else: they throw a *RangeError*, or give a difference in the wrong direction or of another number of days. V8 can also throw an *Error* | |
| `time-zone-window-of-a-day` | to round a difference to days, a time is asserted to be between two days that are not at the same instant (`sec-temporal-nudgetocalendarunit` of Temporal, steps 5.1.2, 6.1.2 and 13). That fails where clocks go back, or leave a day out, and with `test262` a run stops here | V8 throws an *Error*. SpiderMonkey and JavaScriptCore give an answer, not always the same; for a day that was left out JavaScriptCore throws a *RangeError* | |
| `time-zone-totals-of-a-day-that-comes-twice` | a total in days, weeks, months or years rests on the same assertions as a difference that is rounded to them (`sec-temporal-totalrelativeduration` of Temporal, step 1.a), and with `test262` a run stops here | V8 throws a *RangeError* or an *Error*. SpiderMonkey and JavaScriptCore give numbers, seldom the same, and JavaScriptCore also positive ones for an earlier time | |
| `time-zone-hours-of-a-day-left-out` | to round the hours of a difference, the day that they are in is asserted to go in the direction of the difference (`sec-temporal-nudgetozonedtime` of Temporal, step 8). A day that a time zone left out has no length, and with `test262` a run stops here | all three go on, with the same answer | |
| `temporal-property-order` | nothing says in which order a built-in object has its properties; here it is that of the text | each engine has an order of its own for those of Temporal | `v8`, `spidermonkey`, `javascriptcore` |
| `property-order-of-disposable-stacks` | the same is true of DisposableStack, AsyncDisposableStack and SuppressedError, which came after ES2026 | each engine has an order of its own | `v8`, `spidermonkey`, `javascriptcore` |
| `assigned-parameter-in-arguments` | leaves open what a function says that it was called with (§17.1); here it is the arguments of the call, whatever became of the parameters | all three show the value that a parameter has now, where no closure, no `arguments` and no `eval` of the function can reach it. They do not agree on `eval`, `with` and a function declaration with the name of a parameter. In SpiderMonkey the array of a rest parameter stands in the place of the first argument that it has | `v8`, `spidermonkey`, `javascriptcore` |
| `caller-in-javascriptcore` | leaves open who the caller is (§17.1); here a built-in function that is looked past when a program calls it is looked past when another built-in function does | JavaScriptCore stops at `Reflect.construct`, `apply` and `Function.prototype[Symbol.hasInstance]` there. A getter that `await` asks has the async function's caller, and the descriptor of `callee` in `f.arguments` says that it can be enumerated, where `Object.keys` leaves it out | `javascriptcore` |
| `caller-of-a-function` | `caller` and `arguments` of `Function.prototype` throw a TypeError in ES2026 (§10.2.4), and by a proposal at stage 1 (Legacy reflection features for functions) they give the function right below, and the arguments of the call, for a function that is not strict | all three say so of a function that is not strict, and null when nobody has called it; 36 tests of test262 ask for that: 23 that name it as a feature, `caller`, and 13 in the folder `staging`. All look past `call` and `apply` to who called these, and only SpiderMonkey past every function that is built in. All have setters, which the proposal has not: so do the profiles | |
| `caller-across-realms` | the same, for functions of one realm only | all three answer for a function of another realm, and give a caller of another one. JavaScriptCore makes the object of the arguments in the realm of the function, the others in that of the getter: so do the profiles | |
| `caller-through-functions` | the same | what stands between the two functions: `eval`, generators, async functions, the code of a class, and 40 built-in functions, each engine in its own way | |
| `calls-of-a-sort` | leaves open which pairs a sort asks its comparator about (§23.1.3.30.1); here they are V8's | SpiderMonkey and JavaScriptCore ask about others, as merge sorts do. The order that comes of it is the same for a consistent comparator | `spidermonkey`, `javascriptcore` |
| `digits-in-other-radixes` | a Number has as few digits as tell it from every other one, in any radix (§6.1.6.1.20, step 5) | none does so in every radix that is no power of two: SpiderMonkey and JavaScriptCore write a large integer to its last digit, and V8 writes other digits, some of them those of another Number | `v8`, `spidermonkey`, `javascriptcore` |
| `constant-before-the-value` | `a += value` and `a++` have the value before they find that `a` is a constant (§13.15.2, §13.4.2.1) | JavaScriptCore finds it first in the function that declares the constant; SpiderMonkey inside of a `with`, in an `eval`, and in a function that has one, for a constant from around it | `spidermonkey`, `javascriptcore` |
| `length-before-the-arguments-are-read` | `apply`, `Reflect.apply` and `Reflect.construct` read every element of the list before the call, however many there are (§7.3.19, §20.2.3.1) | all three look at its length first, and throw a RangeError before they read anything when it is more than they can take: V8 above 2^27, SpiderMonkey above 500,000, JavaScriptCore above what fits on the stack | `v8`, `spidermonkey`, `javascriptcore` |
| `properties-of-arguments` | an arguments object has its own properties before a program can add one, and strings come before symbols (§10.4.4.6, §10.1.11.1) | SpiderMonkey makes them when they are asked for, so one that is added comes first; JavaScriptCore has it behind the symbol, and in front of `callee` where the object is not mapped to the parameters | `spidermonkey`, `javascriptcore` |
| `text-of-a-bound-function` | leaves the text of a function that is not written in the program open (§20.2.3.5) | SpiderMonkey has no space after `function`, and JavaScriptCore has the name that the function had when it was bound | |
| `text-of-a-function-without-a-name` | leaves the text of a function that is not written in the program open (§20.2.3.5) | SpiderMonkey has no space before the parentheses for the functions that promises make for `finally` and for each element of `all`, for the one that revokes a Proxy, and for %ThrowTypeError% | |
| `text-of-an-accessor` | leaves open for each getter and setter whether its text says what it is: `function get size() {` (§10.2.9 step 6.b.ii) | SpiderMonkey never says it (185 of 185), and JavaScriptCore does for 37 of 187; V8 always, and so does `test262` | |
| `text-of-an-odd-name` | the text of a built-in function has the syntax of a |NativeFunction| and the function's name, which `$&` of `RegExp` can not both have (§20.2.3.5; [the page](spec-issues/text-of-an-odd-name.md)); test262 asks for the syntax | all three write the name | |
| `await-after-dots-in-a-static-block` | in a static block `await` is no name, also in the head of an arrow function (§15.7) | SpiderMonkey and JavaScriptCore take `(...await) => 1` there | `spidermonkey`, `javascriptcore` |
| `escaped-let-in-a-pattern-of-catch` | in sloppy code a parameter of `catch` can be called `let`, also with an escape and inside of a pattern (§14.15.1, §13.1): `catch ({ l\u0065t })` | both refuse the program, each for its own reason: V8 for the name in such a pattern (`let-in-a-pattern-of-catch`), JavaScriptCore for the escape (`escaped-word-in-a-pattern`) | `v8`, `javascriptcore` |
| `comment-behind-arguments-as-a-label` | the same with a comment between the label and its colon | all three refuse the program, each for its own reason: V8 and SpiderMonkey for the name (`arguments-as-a-label`), JavaScriptCore for the comment (`comment-behind-a-label`) | `v8`, `spidermonkey`, `javascriptcore` |
| `arguments-as-a-label` | a label can be called `arguments` in a static block and in the initializer of a field: it refers to nothing (§15.7.1). test262 has one | V8 and SpiderMonkey refuse the program | `v8`, `spidermonkey` |
| `variables-that-no-code-reads` | a value goes only when nothing can reach it (§9.9.3), and here a function keeps every variable around it | all three let a variable go when no function around has code to read it | `v8`, `spidermonkey`, `javascriptcore` |
| `value-of-a-statement-before` | the value of a script is that of its last statement that has one (§14.2.2) | V8 and JavaScriptCore let the value of one before that go at once; SpiderMonkey keeps it until then, and so do we | `v8`, `javascriptcore` |
| `object-of-a-template` | the array of a tagged template is in the [[TemplateMap]] of its realm (§13.2.8.4), and here that keeps it | all three let it go when its code is gone | `v8`, `spidermonkey`, `javascriptcore` |
| `iterator-that-is-done` | what an iterator went over can go when it is done, and the target of a proxy when that is revoked (§9.9.2) | V8 keeps an array and the function of an iterator helper; JavaScriptCore also a Map, a Set and the target | `v8`, `javascriptcore` |
| – | in a promise job the script is the active one that was active when the job was enqueued (§9.5.5), so `Promise.resolve("import('./a.js')").then(eval)` finds the file beside that script | in Node and in the shells of SpiderMonkey and JavaScriptCore no script is active there, and the import fails: it has no place to look from. In V8 it works when the same text was evaluated before. A case has to wait until the comparison runs `import()` | `v8`, `spidermonkey`, `javascriptcore` |
| `limits-that-throw` | sets no limits (spec 011 FR8), so an implementation can only say that it has one. All three throw a RangeError for a BigInt that would be too large, and for a String that `repeat`, `padStart` or `padEnd` would make too long, and so do the profiles | SpiderMonkey throws an `InternalError`, which the standard does not have, when calls are nested too deep and for every other String that would be too long; its profile stops there with a named limit | `spidermonkey` |
| `split-after-a-touch` | `split` finds the same whatever was done before, as long as the objects are the same (§22.2.6.14) | V8 and JavaScriptCore stop looking inside of surrogate pairs ([empty-match-inside-a-pair](spec-issues/empty-match-inside-a-pair.md)) once somebody has written `exec`, also with the same value, or has put something back; `replace` of JavaScriptCore ([sticky-replace-from-the-start](spec-issues/sticky-replace-from-the-start.md)) likewise | `v8`, `javascriptcore` |
| `empty-match-inside-a-pair` | with the flag `u` or `v` a match begins at a character (§22.2.7.2; [the page](spec-issues/empty-match-inside-a-pair.md)) | V8 and JavaScriptCore also try between the two halves of a surrogate pair, where a pattern that matches nothing can match | |
| `place-inside-a-pair` | the same | what the two find there: a place without a character on either side. They do not agree about back references there, and V8 also tries from the start of the pair | |
| `split-inside-a-pair` | `split` goes from character to character with the flags `u` and `v` (§22.2.6.14) | V8 and JavaScriptCore have a faster way, which finds places inside of a surrogate pair, and take it when nobody can see what it skips. V8 also goes on by code units with `v` | |
| `split-after-a-change` | `split` and `replace` find the same whatever a RegExp and what it inherits have been through, as long as they do the same | V8 has a way of its own for `split`, and JavaScriptCore for both, only while these are as they were made; what they look at is not the same | |
| `atomics-after-a-resize` | when an array follows the length of its buffer, an element that is gone after the value of `Atomics.add` has been converted is a RangeError (§25.4.3.4) | V8 and JavaScriptCore throw a TypeError. For an array of a fixed length, which is out of bounds as a whole then, all throw one, as the standard says | |
| `data-view-out-of-bounds` | after ES2026, a DataView whose buffer is detached, or too short for it, has the length 0 and starts at 0; ES2026 still has a TypeError (§25.3.4.2, §25.3.4.3) | all three do as ES2026 says | |
| `bigints-at-the-last-digit` | sets no limits (spec 011 FR8) | V8 and SpiderMonkey refuse sums, products and powers of BigInts that would fit, where the digits that they set aside before are too many ([open-points.md](open-points.md#limits) says which); JavaScriptCore refuses none of them | |

### V8

| Case | What the standard says | What V8 does | Not yet here |
|---|---|---|---|
| – | the job of a promise reaction ends with what [[Resolve]] throws, and [[Reject]] is not called (§27.2.2.1). [[Resolve]] can be a function that the constructor of a program gave | V8 calls [[Reject]] with the exception (docs/spec-issues/jobs-that-end-with-an-exception.md has the program). A case has to wait until the comparison can take an error that nothing catches: JavaScriptCore's shell ends with it | `v8` |
| `key-converted-twice` | `o[key]++` and `o[key] += 1` convert the key once and keep it (§6.2.5.5) | converts it a second time to write, so not for a `??=` that writes nothing | `v8` |
| `with-initializer-first` | in `with (o)`, `x = y` and `var x = y` resolve `x` before `y` (§13.15.2, §14.3.2.1), and `[x = y] = z` does when it needs the default (§13.15.5.5) | `y` first in V8, for the default of a pattern in JavaScriptCore, too | `v8`, `javascriptcore` |
| `class-keys-before-heritage` | `class extends parent { [key]… }` throws when `parent` is no constructor, and asks it for its `prototype`, before the key is computed (§15.7.14) | computes the keys first | `v8` |
| `literal-order-after-spread` | `{ ...o, get a() {}, b: 1 }` defines `a`, then `b` (§13.2.5.6) | `b`, then `a`, for every accessor whose key is not in brackets | `v8` |
| `literal-duplicate-after-spread` | `{ ...o, a: 1, b: 2, a: 3 }` defines `a`, then `b` (§13.2.5.6) | `b`, then `a` | `v8` |
| `from-async-closes-twice` | `Array.fromAsync` closes an iterator once when one of its values rejects, and not when its `next` fails (§27.1.5.4, §7.4.6) | twice in both cases, and once an async iterator whose `next` fails | `v8` |
| `from-async-rejects-later` | after how many jobs `Array.fromAsync` rejects when the iterator throws or a value rejects (§23.1.2.2) | one more, and two when the iterator that throws has a `return` | `v8` |
| `no-sum-precise` | `Math.sumPrecise` (§21.3.2.34) | does not have it yet | `v8` |
| `limit-of-an-iterator` | after ES2026, a limit of an iterator (`take`) that is finite and no safe integer is a RangeError; ES2026 takes it (§27.1.3.3.11) | does as ES2026 says | |
| `promise-try-without-a-wrap` | after ES2026, `Promise.try` gives a promise that the function gives as it is; ES2026 puts it into another one (§27.2.4.8) | does as ES2026 says, which takes two jobs more | |
| `async-as-a-property-before-of` | only the word `async` itself cannot stand before the `of` of a loop, not a property with this name (§14.7.5) | refuses `for (a.async of a)` too | `v8` |
| `call-as-a-target-in-strict-code` | in strict code a call is no target for an assignment (§8.6.4) | takes it wherever sloppy code can have it: `f() = 1`, `f()++`, `for (f() of a)` | `v8` |
| `field-named-get-with-an-escape` | a field can have the name `get` or `set`, also written with an escape, and a line break can end it (§15.7) | refuses the program when a name follows on the next line | `v8` |
| `new-of-an-import` | `new` cannot stand before `import(…)` (§13.3) | takes it when a property or a template follows: `new import('').a` | `v8` |
| `html-comment-in-a-module` | the comments of HTML are only for scripts (§B.1.1), so in a module `a<!--b` is `a < !(--b)` | refuses it | `v8` |
| `let-in-a-pattern-of-catch` | in sloppy code a parameter of `catch` can be called `let` (§14.15.1) | takes `catch (let)` and refuses `catch ([let])` | `v8` |
| `await-in-a-static-field` | in a script `await` is a name, except in an async function and in a static block (§13.1) | refuses it in the initializer of a static field too | `v8` |
| `subarray-of-another-content-type` | a species constructor of an array of BigInts has to give one of BigInts (§23.2.4.3) | does not look at that in `subarray` | `v8` |
| `indent-below-one` | `JSON.stringify` with a number below 1 writes all in one line (§25.5.4) | breaks the lines for a number between 0 and 1 | `v8` |
| `target-before-the-value-is-looked-at` | `({ a: f().x } = undefined)` throws before it calls `f` (§13.15.5.2) | after | `v8` |
| `name-found-again-for-the-write` | `z = value` finds where `z` is before it evaluates the value (§13.15.2), and a pattern where a name in it is before it asks for its value (§13.15.5.5) | looks for the name again when it writes, so in a `with`, and behind an `eval`, it can be another place; JavaScriptCore only for a name in a pattern | `v8`, `javascriptcore` |
| `typed-array-that-is-sealed` | a TypedArray with elements that cannot be extended is not sealed, for its elements are configurable (§7.3.16, §10.4.5.2) | `Object.isSealed` says *true* | `v8` |
| `length-of-a-frozen-array` | the length of a frozen array cannot be written (§7.3.15) | it can when the array has no elements and could not be extended before, and `Object.isFrozen` says *true* all the same | `v8` |
| `concat-closes-what-failed` | an iterator that fails by itself is not closed: its `next` throws, is none or gives no object, or `done` or `value` throws (§7.4.10, §27.1.3.2.1) | `Iterator.concat` closes it | `v8` |
| `escaped-using` | `using` has no escape where it begins a declaration, nor `await` before it (§12.7.2) | takes them with one | `v8` |
| `setter-with-a-comma` | no comma stands behind the parameter of a setter (§15.4) | takes one | `v8` |
| `private-name-after-a-question-mark` | an optional chain is no target of an assignment (§13.15.1) | takes one that ends in a private name | `v8` |
| `value-of-a-block-that-threw` | the value of a `try` whose block throws is that of its `catch`, or undefined (§14.15.3) | the last value of the block, when a declaration behind it, `var` too, threw and the `catch` has no value | `v8` |
| `with-counts-from-the-end-too-late` | `with` counts a negative index from the length that the array had at the start (§23.2.3.36) | counts from the length after the conversions | `v8` |
| `folding-in-a-class-of-strings` | with the flags `v` and `i`, a character in a class matches all that fold to the same one (§22.2.2.9) | misses U+017F and U+212A for `\p{ASCII}` and for `\q{s}` | `v8` |
| `temporal-short-annotations` | the key of an annotation after a time, and each part of its value, can have one character (`sec-temporal-iso8601grammar` of the proposal) | refuses a key of one character, a value of one, and a part of one after a `-` | `v8` |
| `temporal-duration-with-a-unit-twice` | a duration has each of its units once (`sec-temporal-iso8601grammar` of Temporal) | takes one twice, `"P1Y2Y"`, and the last one counts | `v8` |
| `temporal-durations-that-are-too-large` | all ten properties of a duration are read before anybody asks whether they fit (`sec-temporal-totemporalpartialdurationrecord` of the proposal) | stops at the first that has no place in 64 bits, but for microseconds and nanoseconds, so the error of a later one is not seen | `v8` |
| `temporal-times-that-look-like-a-day` | a time in digits alone, without `T` in front, is refused where it could be a month and a day (four digits) or a year and a month (six), and taken otherwise (the early errors of `AnnotatedTime`, `sec-temporal-iso8601grammar-static-semantics-early-errors` of Temporal) | looks only at how the text begins: also refuses six digits whose first four are a month and a day (`"061557"`, but not `"123456"`), and a time whose offset looks like a month (`"2023-0601"`); and takes 0 for a day (`"0100"`) | `v8` |
| `temporal-after-the-annotations` | behind the annotations of a date nothing can stand (`sec-temporal-iso8601grammar` of Temporal) | does not look behind those of a year and a month, or of a month and a day, alone | `v8` |
| `temporal-names-in-annotations` | which characters the key of an annotation, its value and the name of a time zone can have (the same section) | passes over one character of any kind at the end of each, and at the start of a value and of each of its parts, but not in the calendar that is asked for | `v8` |
| `temporal-missing-before-contradicting` | a field that is missing is a TypeError, also when others contradict each other, which is a RangeError (`sup-temporal-nonisoresolvefields` of the proposal "Intl era and monthCode") | looks at the era and the years first for a month and a day | `v8` |
| `temporal-weeks-near-the-last-day` | to count weeks behind years and months, these are added in the calendar of the dates (`sec-temporal-computenudgewindow` of Temporal, step 3) | adds them in the calendar of ISO 8601, and throws a *RangeError* where its longer years lead behind the last day that there is | `v8` |

### SpiderMonkey

| Case | What the standard says | What SpiderMonkey does | Not yet here |
|---|---|---|---|
| `function-properties-as-asked-for` | a function has `length`, `name` and `prototype` in this order (§10.2.10, §10.2.9, §10.2.5) | `prototype` first, or whichever is asked for first | `spidermonkey` |
| `key-before-a-base-that-is-none` | `undefined[key]++` and `undefined[key] += 1` throw before they convert the key (§6.2.5.5) | converts it first, where the property is read and then written | `spidermonkey` |
| `value-before-a-false-if` | the value of `1; if (0) 2;` is undefined, and so for a loop, a `switch`, a `try` and a `with` in which nothing has one (§14.6.2, §14.7.1.2, §14.12.4, §14.15.3, §14.11.2) | it is 1 | `spidermonkey` |
| `second-look-at-then` | each promise that is resolved with an object asks it for `then` (§27.2.1.3) | does not ask for one that `then` or `catch` has made and nothing holds | `spidermonkey` |
| `constant-that-is-not-assigned` | `a ??= 2` leaves a constant alone when there is nothing to do (§13.15.2) | throws inside of a `with`, in an `eval`, and in a function that has one | `spidermonkey` |
| `normalize-replaces-lone-surrogates` | `normalize` leaves a surrogate that stands alone as it is (§22.1.3.15) | puts U+FFFD in its place | `spidermonkey` |
| `to-source-for-a-message` | nothing of a value is asked for the message of an error | asks for `toSource` when the value is the default of a pattern, comes from `?:`, or is called by a built-in function | `spidermonkey` |
| `generator-that-is-done` | what a generator had goes when nothing leads to it (§9.9.3); one that is done still leads there | lets it go when the generator is done | `spidermonkey` |
| `pattern-after-extends` | after `extends` comes an expression, which can be a regular expression literal (§15.7) | refuses `class A extends /a/ {}` | `spidermonkey` |
| `parameter-of-a-pattern-without-a-value` | a parameter has no value before its place in the list is reached, and who asks for it earlier gets a ReferenceError (§10.2.11, §9.1.1.1.6) | a name of a pattern is `undefined`, once a function inside uses it or there is an `eval` or a `with`, and what is written to it stays until its own value comes | `spidermonkey` |
| `temporal-month-and-day-of-the-last-year` | a month and a day can come with a year, whose date has to be one that there is (`sup-temporal-nonisomonthdaytoisoreferencedate` of the proposal "Intl era and monthCode") | also asks whether the date is in the range of all dates: 3 December 275760 is not | `spidermonkey` |
| `temporal-leap-month-of-a-year` | a month and a day that come with a year are those of a date in this year, so a leap month that it does not have is the month before or behind (the same section) | keeps the leap month | `spidermonkey` |
| `temporal-first-day-behind-utc` | on the day before the first one that points in time have in UTC, which a time zone behind UTC still has, a date with an offset that has to fit is refused (`sec-temporal-interpretisodatetimeoffset` of the proposal) | takes it | `spidermonkey` |
| `let-before-instanceof-in-a-for` | in sloppy code `let` is a name, and `for (let instanceof a; ; )` begins with an expression (§14.7.4) | refuses it there, and takes `let` before every other operator | `spidermonkey` |

### JavaScriptCore

| Case | What the standard says | What JavaScriptCore does | Not yet here |
|---|---|---|---|
| `bind-asks-for-the-prototype-last` | `bind` asks a function for its prototype first (§10.4.1.3) | last | `javascriptcore` |
| `cause-of-an-aggregate-error` | the error of `Promise.any` has no `cause` (§27.2.4.3.1) | it has one, undefined, and an error that is made with it as the options takes that over | `javascriptcore` |
| `finally-takes-other-jobs` | after how many jobs the promise of `finally` is settled, and that the value is asked for `then` once more on the way (§27.2.5.3) | fewer jobs, and one question less, when the function returns | `javascriptcore` |
| `key-converted-after-the-value` | `{ [key]: value }` converts the key before it evaluates the value (§13.2.5.6) | after | `javascriptcore` |
| `key-that-replaces-the-object` | `delete object[key]` has the object before it evaluates the key (§13.3.2.1, §13.5.1.2) | looks at the variable once more behind the key, unless another function uses it | `javascriptcore` |
| `prototype-of-a-wrapped-iterator` | the prototype of what `Iterator.from` makes of an iterator has `next` and `return` and nothing else (§27.1.3.2.2.1) | has a %Symbol.toStringTag% of its own, too | `javascriptcore` |
| `delete-of-a-parameter` | `delete a` is *false* for a parameter (§9.1.1.1.7) | is *true* when the function uses `arguments` for more than its length, and no other function the parameter; the parameter stays | `javascriptcore` |
| `uninitialized-before-the-value` | `a = value` evaluates the value before it finds that `a` has no value yet (§13.15.2) | finds it first, when a function uses `a`; not in a pattern | `javascriptcore` |
| `for-of-an-uninitialized-variable` | `for (a of values)` throws when `a` has no value yet, and closes the iterator; `for (a in object)` throws, too (§14.7.5.7) | goes on in both, unless `a` stands in a pattern | `javascriptcore` |
| `super-before-super-of-a-proxy` | `super.a` in a constructor is a ReferenceError before `super()` has returned, and after it a property of the parent's prototype (§13.3.7.1, §9.1.1.3.3) | a TypeError both times, when the class extends a Proxy or inherits from one | `javascriptcore` |
| `right-side-before-a-symbol-is-refused` | `'a' + Symbol() + f()` throws before it calls `f` (§13.8.1.1, §13.15.3) | after, when the first or the second of the sum is a string literal or a `typeof` | `javascriptcore` |
| `comment-behind-a-label` | a comment can stand between a label and its colon, as between any two tokens (§14.13, §12.4) | the text is no program | `javascriptcore` |
| `instanceof-with-no-function` | an object that inherits from a function, and is none, can stand behind `instanceof`, and nothing is an instance of it (§13.10.2, §7.3.21) | throws a TypeError | `javascriptcore` |
| `index-found-below-another-one` | a property is written by what the nearest object with one of that name says, and not by what is behind it (§10.1.9.2) | for an index a setter, a Proxy or a read-only property behind a plain one still counts | `javascriptcore` |
| `index-of-a-string-below` | the characters of a String object are read-only for an object that inherits them (§10.1.9.2, §10.4.3) | writes them | `javascriptcore` |
| `delete-in-a-field` | `delete object?.[key]` deletes, also as the initializer of a field (§13.5.1.2) | reads the property there, and leaves it, when that is the whole initializer | `javascriptcore` |
| `bound-function-of-one-with-a-computed-name` | a bound function is called `bound a` when its target's name is `a` (§20.2.3.2) | `bound `, when the target has its name from a key in brackets | `javascriptcore` |
| `sloppy-eval-in-the-head-of-a-class` | what a class extends and its keys are strict mode code, and so is that of an `eval` there (§11.2.2, §19.2.1.1) | takes it for sloppy code when that is around the class | `javascriptcore` |
| `arguments-read-before-the-function-is-looked-at` | `apply` looks whether it can call its *this* value before it reads the list of arguments (§20.2.3.1) | reads the list first | `javascriptcore` |
| `iterator-left-open-by-a-default` | an iterator is closed when the default of a name in a pattern throws (§8.6.2) | leaves it open when the pattern is one of a declaration and the default is a name without a value, and nothing else | `javascriptcore` |
| `with-reads-before-it-writes` | `b = value` in `with (o)` writes `o.b` and does not read it (§13.15.2, §9.1.1.2.5) | reads it first in the code of an `eval`, when a `let`, `const`, `class` or `catch` around both declares `b` | `javascriptcore` |
| `switch-over-a-variable-that-a-case-changes` | a `switch` has its value before it looks at a case (§14.12.4) | looks at a variable again for each case, unless a function uses it | `javascriptcore` |
| `long-array-before-its-elements` | `join` converts the elements one after the other (§23.1.3.18), so the first one that cannot be a String ends it | SpiderMonkey looks at the length first, and throws an InternalError when the separators alone would make too long a String; V8 throws a TypeError for a length that no array can have | `v8`, `spidermonkey` |
| `value-before-super-without-this` | `super.a = value` asks for *this* before it evaluates the key and the value, and before `super()` has returned there is none (§13.15.2, §13.3.7.1) | evaluates both first | `javascriptcore` |
| `getter-written-twice` | `{ get a() {}, b: 1, get a() {} }` defines `a`, then `b` (§13.2.5.6, §15.4.5) | `b`, then `a`, also for setters and in a class | `javascriptcore` |
| `arguments-inside-of-a-field` | a function in the initializer of a field can use `arguments` (§15.7.1) | refuses it in the parameters of the function, and in those of a method of an object or a class there | `javascriptcore` |
| `eval-in-a-parameter` | the code of an `eval` in a parameter can declare any name, also that of the function itself (§10.2.11, §19.2.1.3) | refuses a name that a block, a loop or a `switch` around the function has, and that of a function expression itself | `javascriptcore` |
| `text-of-a-proxy` | leaves the text of a function that is a Proxy open (§20.2.3.5) | gives it a name, `ProxyObject` | |
| `accessors-of-a-tag` | the getter and the setter of `Iterator.prototype[Symbol.toStringTag]` are called `get [Symbol.toStringTag]` and `set [Symbol.toStringTag]` (§10.2.9, §18) | `get ` and `set `, and nothing in their text | `javascriptcore` |
| `name-that-nobody-asked-for` | `bind` reads the *"name"* of the function (§20.2.3.2), also of one whose name comes from a computed key | finds none, unless something has read or listed the properties of the function before; and it leaves `get` away for the getters that are built in, but for those with it in their text | `javascriptcore` |
| `attribute-that-nobody-knows` | an attribute of an import that the host does not know is an error when the module is loaded (§16.2.1.10) | an error when it is parsed | `javascriptcore` |
| `escaped-word-in-a-pattern` | `let` and `yield` are names in sloppy code, and `await` in any script, also with an escape (§13.1) | refuses them so in `{ l\u0065t }` in a pattern, and takes them everywhere else | `javascriptcore` |
| `await-as-a-name-in-a-field` | in a script, `await` is a name in the initializer of a field, whatever is around the class (§15.7, corrected) | refuses it in a static block and in the parameters of an async function, but not in a function in the initializer; in the body of an async function it refuses `(await) => 1`, `{ await }` and `class await {}` there | `javascriptcore` |
| `await-in-an-arrow-function-in-a-field` | the same, for a text that is only parsed: `await` is a name in an arrow function in the initializer of a field, and there also with an escape (§15.7, corrected) | refuses it in an async function, with an escape as every name of that initializer that is in no function | `javascriptcore` |
| `arguments-inside-of-an-arrow-function` | a static block and the initializer of a field cannot refer to `arguments` (§15.7.1) | misses it in `{ arguments }`, and in an arrow function in a static block | `javascriptcore` |
| `comment-before-a-colon` | a comment can stand between any two tokens (§5.1.2, §B.1.1) | refuses one before the colon of a label, and one that ends a line after `continue`, `break` and `return`, also where that or `throw` is the name of a property | `javascriptcore` |
| `new-of-an-await` | `await` cannot follow `new` (§13.3) or `extends` (§15.7) | takes `new await f()` and `class extends await f() {}` | `javascriptcore` |
| `yield-in-a-head-in-a-head` | in a generator the head of an arrow function cannot have `yield` in it (§15.3.1) | takes it when that function is in the head of another arrow function | `javascriptcore` |
| `shorthand-with-an-escape` | `{ a }` stands for a variable, whose name cannot be a reserved word, also with an escape (§13.1.1) | takes such a word with an escape, `({ \u0074his })`, and `yield` and `await` where they are no names | `javascriptcore` |
| `name-of-a-function-expression` | a generator in an expression cannot be called `yield`, nor an async function `await`, and in a module nothing can be called `await` (§15.5, §15.8, §13.1.1) | takes these with an escape, and in a module `(function await() {})` | `javascriptcore` |
| `await-in-a-head-in-a-static-block` | in a static block `await` is no name, also in the head of an arrow function (§15.7) | takes it there with an escape, and `(a = { await }) => 1` | `javascriptcore` |
| `escaped-let-in-a-pattern` | `let` and `const` cannot declare a variable called `let`, also with an escape (§14.3.1.1) | takes `let [l\u0065t] = a` | `javascriptcore` |
| `escaped-word-as-a-name` | any word can be the name of a property and of an export, also with an escape (§13.2.5, §16.2.3) | refuses a reserved word with an escape in an `import` or `export`, and after `get` and `set` in a class: `class A { get \u0069f() {} }` | `javascriptcore` |
| `sloppy-code-after-a-class` | all parts of a class are strict mode code (§11.2.2), and what comes after it is not | reads the token after a class as strict code: refuses `class A {} 010` and `class A {} static` | `javascriptcore` |
| `third-private-accessor` | a class has a private name once, or once for a getter and once for a setter (§15.7.1) | takes a third entry when it is an accessor again: `get #a() {} set #a(v) {} get #a() {}` | `javascriptcore` |
| `symbol-that-is-a-key` | a symbol that is the key of a property is live (§9.9.2) | lets it go: a WeakRef of it is empty, and the property is still there | `javascriptcore` |
| `general-category-of-everything` | `Any`, `ASCII` and `Assigned` are no values of General_Category (§22.2.1.1) | takes `\p{gc=Any}` and the like | `javascriptcore` |
| `bigints-that-are-gone` | `filter` keeps an element that is gone as undefined, which is a TypeError when it is stored in an array of BigInts (§23.2.3.10) | stores 0n for it | |
| `last-index-inside-a-pair` | a match that begins at a `lastIndex` between the two halves of a surrogate pair has the whole character, and its index is that of the first half (§22.2.7.2, as the standard has it after ES2026) | looks from the second half on: a pattern of characters matches later, or with `y` not at all, and one that matches nothing does so at the second half | |
| `sticky-replace-from-the-start` | with the flag `y` a match has to begin at `lastIndex`, also in `replace` (§22.2.7.2; [the page](spec-issues/sticky-replace-from-the-start.md)) | with `y` and without `g`, `replace` begins at the start of the String and leaves `lastIndex` alone, as long as nobody has changed the RegExp | |
| `split-without-a-method` | what `String.prototype` has besides is nothing to `split` and `replace` | has its own ways of the two only while `String.prototype` has most of its methods, whatever these are now | |
| `temporal-duration-with-nine-digits` | with nine digits a duration is written as it is, and only a rounding makes minutes of its seconds or days of its hours (`sec-temporal.duration.prototype.tostring` of Temporal) | makes them larger units there, too | `javascriptcore` |
| `temporal-duration-that-turns-round` | the time of a duration is less than 2<sup>53</sup> seconds (`sec-temporal-isvalidduration` of Temporal) | takes a number of nanoseconds a little below 2<sup>128</sup> for a small one with the other sign | `javascriptcore` |
| `temporal-calendar-in-json` | `toJSON` of a date with a time names its calendar when that is not the one of ISO 8601 (`sec-temporal.plaindatetime.prototype.tojson` of Temporal) | leaves it out, though `toString` has it, and `toJSON` of all others | `javascriptcore` |
| `temporal-calendars-that-nobody-asks-for` | whatever `u-ca` says is passed over behind a time or an instant, and when it is not the first one behind a date (`sec-temporal-parsetemporaltimestring` of Temporal) | refuses the text when a part of the value has fewer than three characters or more than eight, which is no name of a calendar | `javascriptcore` |
| `temporal-months-of-a-duration` | how many months or years a duration is from a day on is a number of whole ones of the calendar and the part of the next one that is left (`sec-temporal-nudgetocalendarunit` of Temporal) | another number of months where they have other lengths than those of ISO 8601: some days more or less in China's calendar, Korea's and the Islamic ones, up to a hundredth in the Hebrew one, and up to a third in the calendars whose last month has five or six days. And another number of years where many are Islamic ones, from about 38 on up to one in 18,800, or where one with leap months is nearly over: 2.06 for 1.98 | `javascriptcore` |
| `temporal-days-of-a-comparison` | two durations are compared from a date on by the date that their years, months and weeks lead to, and their days are only counted (`sec-temporal-datedurationdays` of Temporal) | adds the days as well, and refuses those that end behind the last day that there is | `javascriptcore` |
| `temporal-rounding-at-the-ends-of-time` | the difference of a point in time from itself is nothing, whatever it is rounded to (`sec-temporal-differencetemporalzoneddatetime` of Temporal) | looks for the end of the day, week, month or year first, and refuses the last ones since there is no end of them; behind UTC it refuses a day that begins with the first point in time | `javascriptcore` |
| `temporal-published-years` | the years of China's calendar from 1900 to 2100, and of Korea's to 2050, are those that were published (`sec-ecma402-calendar-types` of the proposal "Intl era and monthCode") | twelve years of China's and one of Korea's have months that begin a day earlier or later, or another leap month: 1917, 1922, 1954, 1955, 1987, 1998, 2012, 2018, 2027, 2030, 2057 and 2070, and Korea's 2017. Three more of China's, 1953, 2026 and 2029, have the same months, and the last of them a day more or less | `javascriptcore` |
| `temporal-hebrew-months-of-nineteen-years` | the months between two days are the whole months of the calendar and the days that are left (`sup-temporal-nonisodateuntil` of the proposal "Intl era and monthCode") | between some days of the Hebrew calendar that are 222 to 234 months apart, or 235 more for each nineteen years more, it counts one month too many: it refuses what is left then, or gives this month where no days are asked for; and a sum of months that ends there is a month too late | `javascriptcore` |
| `temporal-years-before-one` | the rules of the Islamic calendars and of the Hebrew one hold for all years, and a Persian year has the days that are between its first one and that of the next (the same section) | each year before 0 of the three Islamic calendars and of the Persian one is a leap year, though the next one begins where it does in the other engines, so that a day has two dates; and of the 2,501 Hebrew years from -2500 to 0, 1,337 begin a day later than by the rule and 83 a day earlier | `javascriptcore` |
| `temporal-far-hebrew-years` | the rule of the Hebrew calendar holds for all years (the same section) | of the years from 3501 to 270000 two begin on another day: 88370 a day earlier, and 193151 two days | `javascriptcore` |
| `temporal-published-years-on-the-way` | the years and months of a length lead to a day, and its weeks and days are counted from there (`sec-temporal-nonisodateadd` of the same proposal) | the same, by its own years: so a day later or earlier where the first step leads into one of `temporal-published-years`, also if neither the first nor the last day is in such a year | `javascriptcore` |
| `temporal-years-that-nobody-published` | leaves the years of China's and Korea's calendars open that were not published (the same section); here it is as in V8 and SpiderMonkey | has other new moons and leap months in them, and more than ten thousand years away the months of ISO 8601 | `javascriptcore` |

## ECMA-402

| Case | What the standard says | What they do | Not yet here |
|---|---|---|---|
| `punctuation-inside-a-letter` | with `ignorePunctuation`, strings that differ in their punctuation alone are equal (§10.3.3.2) | in all three, punctuation still parts what belongs together: `c-h` and `ch` differ in Czech, where `ch` is one letter, and so do a letter with its accent and the two with a hyphen between them. The dot in Catalan's `l·l` is part of a letter, in every locale. Here there is no `Intl.Collator` yet | `v8`, `spidermonkey`, `javascriptcore` |
| `names-of-a-time-zone` | with Temporal, a formatter keeps the name of a time zone that it was given, in the letters of the time zone database (`sec-createdatetimeformat` of the proposal); ECMA-402 §11.1.2 alone takes the primary name | V8 and SpiderMonkey take the primary one, and not the same: `Asia/Calcutta` and `Asia/Kolkata`. A Temporal.ZonedDateTime keeps its name in all three | `v8`, `spidermonkey` |
| `islamic-calendar-of-a-formatter` | the calendar `islamic` does not say which of the Hijri calendars it is, and a formatter takes `islamic-tbla` for it (`sec-createdatetimeformat` of the proposal "Intl era and monthCode") | V8 keeps `islamic`, and has `islamic-rgsa` too | `v8` |
| `eras-of-the-japanese-calendar` | leaves the eras of a calendar to the implementation (§11.5.12); here the Japanese calendar has those of the Gregorian one before its first one, as the locale data have it (UTS #35 Part 4, `#Calendar_Data`): the year 100 is `100 AD` | V8 and JavaScriptCore count the years before the first Japanese era backwards from it, `-544 Taika (645–650)`. SpiderMonkey has the Gregorian eras until 1868, in their short names also where the long ones are asked for | |
| `years-before-an-era` | leaves the eras of a calendar to the implementation (§11.5.12); here the Islamic calendar has the era before the Hijra, and the Coptic one a single era, as the locale data have them: `2 BH` and `-1 AM` ([intl-years-before-an-era](spec-issues/intl-years-before-an-era.md)) | V8 writes `-1 AH`, and `2` with an empty name for the Coptic year, for which `formatToParts` has no part. SpiderMonkey writes `-1 AH`. JavaScriptCore writes `2 Before Hijra` and `2 Anno Martyrum`, also in other languages: the Islamic year has the digits of ASCII then, `১১/১১/642 Before Hijra` in Bengali, and is `-641` where a text has no era; and the name of the Coptic era stands behind the whole text, `Epep 9, 285 , 12:00 AM Anno Martyrum` | `v8`, `javascriptcore` |
| `days-before-1582` | leaves to the implementation how a calendar counts (§11.5.12); here the Buddhist, the Japanese and the Taiwanese calendar have the months of the Gregorian one at all times, as "Intl era and monthCode" has it | SpiderMonkey does so too. In V8 and JavaScriptCore they are Julian before October 15, 1582: `10/4/2125 BE` for the day before that | |
| `names-of-scripts-and-regions` | leaves the names of Intl.DisplayNames open (§12.2.3); here a script has the name that it has when it stands alone, "Simplified Han", a currency its symbol where a short name is asked for, and a code that is not in use any more no name | V8 and JavaScriptCore write "Simplified", and SpiderMonkey does so for short names. V8 gives the whole name of a currency for its short one, "Euro". SpiderMonkey and JavaScriptCore give the code of a currency that the data have with an ordinary symbol or a name, but without what is asked for: `ISK` where there is no name. All three name some old regions by those that have taken their place, "Serbia" for `CS`; SpiderMonkey knows more of them, and numbers | |
| `names-of-old-languages` | the code of a language is put into its canonical form before its name is looked for (§12.5.1): `tw` is `ak`, "Akan" | JavaScriptCore has names for some old codes, "Twi", "Tagalog" and "Serbo-Croatian" | `javascriptcore` |
| `ranges-by-other-fields` | leaves the patterns of ranges open (§11.2.3); here a range is looked for by the fields of the pattern for one date | V8 and JavaScriptCore do so too. SpiderMonkey looks for it by the fields that a program asked for, so more of them have a pattern of their own, `сту–май 2019` in Belarusian, and the name of a time zone keeps its width | |
| `two-forms-in-a-range` | the record of a range says for each field how it is written, once for both dates (§11.2.3, table 6) | the two dates of a range can have different forms, where the locale data have them so: a month of Persian in all three, `۹ ژانویه تا ۹ مهٔ ۲۰۱۹`, and `tammi–toukokuu`, a short month and a long one of Finnish, in SpiderMonkey, which alone takes that pattern (`ranges-by-other-fields`) | `v8`, `spidermonkey`, `javascriptcore` |
| `new-moons-of-a-formatter` | leaves to the implementation how a calendar counts (§11.5.12); here a formatter has the new moons that Temporal has in the same engine | SpiderMonkey does so too. In V8 and JavaScriptCore a formatter has another day for some months, June 1811 among them, whose new moon is near midnight | `v8`, `javascriptcore` |
| `dates-of-iso-8601` | leaves the patterns of a calendar open (§11.2.3); here ISO 8601 has the dates of `root` and the times of the locale's Gregorian calendar, as the aliases of the locale data say | V8 has the letters of the locale's hours with it, `01:46:40 AM` in English, and leaves an era out, ` 2001` where it is asked for. SpiderMonkey has the times of `root`, `01:46:40`. JavaScriptCore has these, and neither eras nor names of months: `2001  9` | `v8`, `spidermonkey`, `javascriptcore` |
| `hours-of-other-calendars` | a style has the hours that the locale prefers (§11.1.2), whatever its calendar is | V8 does so too. SpiderMonkey and JavaScriptCore take the hours of the locale's parent for a calendar other than the Gregorian one, where the locale has a pattern of its own for that one alone: twelve for `en-GB`, whose own are twenty-four | `spidermonkey`, `javascriptcore` |
| `hour-cycles-by-key` | an hour cycle gives the same format from the option `hourCycle`, from `hour12` and from the key `hc` of the tag (§11.1.2) | in V8 and SpiderMonkey the key changes the letters of the locale's own pattern alone, and the option looks for another pattern: `2026年1月1日 上午1:01` and `2026/1/1 上午01:01` in Chinese. In V8 `hour12` means `h12` in Japanese, whose data prefer `h11` | `v8`, `spidermonkey` |
| `names-with-codes-inside` | a language with a region or a script that has no name has none as a whole, and the code stands for all of it (§12.3.3): `sw-CG` | V8 puts the code in the place of the part without a name, `sw (Kuŋgù)`, where the fallback is `code` | `v8` |
| `numerals-of-patterns` | every number of a date is written by a NumberFormat (§11.5.5), so by the numbering system of the format | V8 and SpiderMonkey write the numerals that a pattern of the locale data asks for, where a style is asked for: Hebrew letters in the Hebrew calendar, `初一` for a day of China's, Roman months in Hawaiian. All three have a word for the first year of a Japanese era, `令和元年` | `v8`, `spidermonkey`, `javascriptcore` |
| `widths-of-minutes` | leaves the patterns of a locale open (§11.2.3); here minutes and seconds are as wide as in the pattern that is found | V8 and JavaScriptCore do so too, but V8 has one digit for the hour with `h24` where a locale has two. In SpiderMonkey they are as wide as a program asks for: `01:01` in Bulgarian, `01.01` in Finnish, and `01` for the minute alone | `v8`, `spidermonkey` |
| `era-of-a-plain-date` | an option `era` alone does not say that a program chose the fields, so a plain date has its year, month and day with it (`sec-getdatetimeformat` of Temporal) | V8 writes the era alone | `v8` |
| `hour-cycle-of-a-plain-time` | the hour cycle that a program asks for is that of a plain time, too (the same section) | V8 takes that of the locale when no hour is asked for, and so does JavaScriptCore for a formatter, but not for `toLocaleString` | `v8`, `javascriptcore` |
| `noon-and-midnight-of-a-plain-time` | with the hour cycle `h11` the hour after noon is 0, and with `h24` midnight is 24, whatever is formatted (`sec-formatdatetimepattern` of Temporal, whose step is that of §11.5.5) | V8 writes 12 and 00 for the objects of Temporal, and what the text says for a time value | `v8` |
| `options-that-are-no-object` | options that are neither an object nor *undefined* are a TypeError for Intl.DurationFormat (§13.1.1, §9.2.8) | SpiderMonkey takes them | `spidermonkey` |
| `names-of-greenwich` | leaves the names of time zones open (§11.5.5); here `Etc/GMT` has the names that the locale data has for it, and `UTC` has its own | V8 and SpiderMonkey take `UTC` for `Etc/GMT` and `GMT`, and so its names, SpiderMonkey also for `Etc/GMT0` | `v8`, `spidermonkey` |
| `names-that-stand-alone` | leaves open whether the names of Intl.DisplayNames stand alone or in a sentence (§12.2.3); here a name is as in a sentence | JavaScriptCore gives them as they stand alone, with a capital where the locale data asks for one: "Francouzština" in Czech. It does not do so for currencies, though the data ask for it in Russian and Swedish, too | |
| `pieces-that-are-words` | leaves open where words end and which pieces are words (§19.8.1, §19.7.1); here as UAX #29 has it, a piece with a letter or a digit | V8 and JavaScriptCore have no word in `々`. SpiderMonkey has one in `_`, in a mark of Thai and in a radical such as `⺀`, and none in `〆`, and ends a word at the colon of `a:b`, but not in Swedish | `v8`, `spidermonkey`, `javascriptcore` |
| `words-by-a-dictionary` | leaves open where words end (§19.8.1); here by the rules of the locale data alone, so each letter of Thai, Lao, Khmer or Burmese with its marks is a piece, and each ideograph, but in Japanese all that stand behind each other are one | all three find words in these scripts. In the texts of the case V8 and JavaScriptCore find the same ones, and SpiderMonkey others in Thai and Lao | `v8`, `spidermonkey`, `javascriptcore` |
| `ends-of-a-range-in-parts` | leaves to the implementation what is left out of a range and which end a part belongs to (§16.5.21); here a mark of direction in front of the second number is one literal with the sign between them, for both ends | V8 and JavaScriptCore do so too; for SpiderMonkey that literal belongs to the second number | `spidermonkey` |
| `digits-of-a-currency` | leaves open how many digits an amount has where there is information about it (§16.5.1); here as Unicode's locale data say: none for the forint, the dinar of Iraq and the lira | V8 does so too. SpiderMonkey and JavaScriptCore go by ISO 4217's list of currencies in use, with 2, 3 and 2; JavaScriptCore by one of an earlier year: none for the old rouble of Belarus, and 2 for `UYW`, which has 4 | |
| `signs-inside-of-names` | each sign of a number has a part of its own (§16.5.4), and a hyphen that is not quoted in a pattern of the locale data is the minus sign, also inside of the name of a power of ten (UTS #35 Part 3, `#Special_Pattern_Characters`): `99 miliãu-ita` in Nheengatu has a part `minusSign` | V8 does so too. In SpiderMonkey and JavaScriptCore the type of that part is `plusSign` unless the number is negative, and its text is `-` all the same | |
| `separators-of-a-duration` | leaves the signs between hours, minutes and seconds to the locale data (§13.2.3); here the one that the locale has for its numbering system | SpiderMonkey does so too. V8 has the one of the locale's own system for `ur` in Persian digits, and JavaScriptCore the one of the locale's own system for all | `v8`, `javascriptcore` |
| `long-durations` | the parts of a second are added up as mathematical values (§13.5.7), and with hours and seconds alone these are two elements of a list (§13.5.12, §13.5.15) | V8 adds up nanoseconds in 64 bits, so 10,000,000,000 seconds are 9223372036.854775808, and writes `1 hr:05`; JavaScriptCore writes `1 hr, 0:05` | `v8`, `javascriptcore` |
| `moments-before-1970` | a point in time belongs to the millisecond in which it is (`sec-temporal` of the proposal: its nanoseconds are divided and rounded down) | JavaScriptCore takes the next one before 1970, and half a millisecond before midnight is midnight | `javascriptcore` |
| `two-digits-of-a-plain-time` | an hour of two digits has two, whatever is formatted (`sec-formatdatetimepattern` of Temporal, whose step is that of §11.5.5) | V8 writes `1 AM` for the objects of Temporal, and `01 AM` for a time value | `v8` |
| `twelve-hours-of-a-style` | a format has one width for its hour (§11.2.3.1), so a time style with two digits for twenty-four hours has two for twelve, unless the locale data have another width there ([intl-hour-of-a-cycle](spec-issues/intl-hour-of-a-cycle.md)): `01:00 AM` in French | SpiderMonkey writes one digit for twelve hours, `1:00 AM`, in 164 of the 169 languages with two digits for both, of 245 that were asked | |
| `plurals-of-a-text` | `select` takes a String with all its digits, and a BigInt (§17.3.3): 1.00000000000000000001 is `other` in English | V8 makes a Number of the value first: a String loses digits, and a BigInt throws a TypeError. Its `format` has all digits | `v8` |
| `ranges-of-zeros` | the ends of a range are one number when they are written the same (§16.5.19, step 4), as −0 and 0 are where no sign is shown: `~0` | JavaScriptCore writes `0–0` for the Strings "-0" and "0", and `~0` for the two Numbers | `javascriptcore` |
| `posix-as-a-locale` | no locale of a List has an extension (§9.1), so `en-US-u-va-posix` is `en-US` with a key that nothing knows | V8 has it as a locale of its own, `en_US_POSIX` of the locale data, which writes `1234567.891` without groups | `v8` |
| `cities-of-time-zones` | leaves the names of time zones open (§11.5.5); here a city has its name in the language of the locale, as the locale data say: `Mexiko-Stadt (Ortszeit)` | V8 and JavaScriptCore do so too. SpiderMonkey writes the cities in English, `Mexico City (Ortszeit)`: 210 times for 33 zones in 30 locales | `spidermonkey` |
| `spaces-in-ranges-of-dates` | leaves the patterns of ranges open (§11.2.3); here they have thin spaces, U+2009, around their sign, as the locale data have them | V8 does so too. SpiderMonkey and JavaScriptCore write ordinary spaces | |
| `long-dates-with-another-hour-cycle` | a date style beside a time style is the pattern of each, and what joins them (§11.5.1), whatever the hour cycle is | where twelve hours are asked for in a locale that has twenty-four, all three look for a format with the same fields instead, and a long date in Chinese or Japanese is `1970/1/1` then. V8 does so for `h24`, too, and for `h11` in a locale that has `h12` | `v8` |
| `euros-in-european-english` | an amount has the signs of its locale (§16.5.5), and the name of a currency stands beside a number without its symbol (UTS #35 Part 3, `#Currencies`): `€1'234.50` and `1'234.50 euros` in Switzerland | in the English of Europe, for which the locale data have a pattern of the euro's own, all three write `€1,234.50` and `€1,234.50 euros`. For Germany and Austria they do so with other currencies, too, and a franc is `CHF 1,234.5 Swiss francs0` | `v8`, `spidermonkey`, `javascriptcore` |
| `basic-format-matcher` | with `formatMatcher: "basic"` the format is one of those that the locale has, found by BasicFormatMatcher (§11.1.2, §11.5.2): a weekday and an hour alone are `Sunday, September 9, 2001 at 1:46:40 AM` | all three read the option and find the same format as without it, `Sunday 1 AM` | `v8`, `spidermonkey`, `javascriptcore` |
| `capitals-of-greek` | an implementation can have mappings for languages that Unicode's `SpecialCasing.txt` has none for (§20.1.2.1); here none has, and Greek capitals keep their accents | SpiderMonkey does so too. V8 and JavaScriptCore take the accents away | `v8`, `javascriptcore` |
| `hours-of-a-region-that-is-not-in-use` | `getHourCycles` takes the region of `-u-rg-` or `-u-sd-` by the letters at the beginning of the value, in its canonical form: that of Russia for `suzzzz` (§15.5.7, §15.5.11) | in all three a region that is not in use says nothing, and the locale has the hours of its own region | `v8`, `spidermonkey`, `javascriptcore` |

## UTS #35, Unicode's locale data

Seen in the same three engines, through `Intl`. They were asked for all of a kind at once: 33 names of languages and 20 lists in each of 255 locales, quotients of all pairs of 45 units in 20, and the preferences of all regions of two letters. What is not in this table came out the same. V8 and SpiderMonkey have the data of CLDR 48.2, and JavaScriptCore those of 48.1. What the text says is always said of the data that the engine has: one with older data does as the text says if that gives the same from them.

| Case | What the standard says | What they do | Not yet here |
|---|---|---|---|
| `brackets-inside-of-names` | brackets inside of the brackets of a language's name get the form that the locale data have for them, since CLDR 48.2 (Part 2, `#Nested_Bracket_Replacement`) | all three go by a rule of their own: brackets of the kind that the pattern around them has become square ones, and others stay. So wide ones inside of narrow ones stay in V8 and SpiderMonkey, `史瓦希里文 (剛果（金夏沙）)` in Cantonese: 34 of 1,321 and of 1,323 names of `sw` with one of eight regions, in every locale. JavaScriptCore writes "Swahili (Mianmar [Birma])" in Afrikaans, though its data have no other form yet: 1,289 of 1,323. The rule was found by trying, and not in a source | |
| `preferences-of-a-region` | the hour cycles of a region are all that are in use there, its calendars have their canonical names, a script says the direction (ECMA-402 §15.5.9 to §15.5.17), and a key that is there twice keeps its order (Part 1, Annex C) | V8 and JavaScriptCore give one hour cycle, and calendars that ECMA-402 does not have; JavaScriptCore has `rtl` for 58 tags alone, and `ltr` for Dhivehi and for Azerbaijani in Arabic letters: of the languages with two or three letters, alone and in nine scripts, V8 and SpiderMonkey have 128,050 that run from right to left; V8 sorts two values of a key of `-t-`; SpiderMonkey leaves the variant `posix` | `v8`, `javascriptcore` |
| `old-variants-of-languages` | the canonical form of `sv-aaland` is `sv-AX`, that of `no-bokmal` is `nb`, and the variant `posix` stays one (Part 1, Annex C) | JavaScriptCore keeps `sv-aaland`, `no-bokmal`, `no-nynorsk` and `aa-saaho`. It and V8 make `en-US-u-va-posix` of `en-US-posix`, so that the two are one locale | `v8`, `javascriptcore` |

## UTS #10, collation

Seen in the same three engines, through `Intl.Collator`.

| Case | What the standard says | What they do | Not yet here |
|---|---|---|---|
| `contractions-behind-blocked-marks` | a letter and a mark that are one letter of the table are found with other marks between them, also behind one that is blocked (UTS #10 §7.2, S2.1.1; [§3.5](spec-issues/contractions-behind-blocked-marks.md) says otherwise) | all three do so. Here there is no `Intl.Collator` yet | `v8`, `spidermonkey`, `javascriptcore` |

## OpenType

What the libraries that browsers draw and shape text with do otherwise than OpenType 1.9.1 says: FreeType 2.15.0, HarfBuzz 15.2.0 and skrifa 0.50.0. All seen on Dec 29 2026 by running them on a font for each line, but for version 2.0 of `CBDT`, which is in the sources of FreeType and HarfBuzz and in three fonts of HarfBuzz's tests. The fonts become cases with the comparison with these libraries (spec 064 FR2). `Fonts` does as the text says, and has no profile of a library yet. What the text leaves open is in [open-points.md](open-points.md#fonts).

| Case | What the text says | FreeType | HarfBuzz | skrifa |
|---|---|---|---|---|
| – | A table whose major version is not known is not read, and should count as missing. One with a higher minor version is read (`otff#table-version-numbers`) | reads `head`, `hhea` and `maxp` of every version. With a `fvar` or `gvar` that it does not know a font has no instance, though one without `gvar` has them. Of `fvar`, `gvar` and `avar` it does not know another minor version either | as the text says, but it does not read `maxp` 0.6 | reads every version |
| – | `CBDT` and `CBLC` have version 3.0, so 2.0 is not known (`cbdt#`, `cblc#`) | reads 2.0 | reads 2.0 | reads every version |
| – | The place on an axis is normalized in 16.16, and has to be exactly what that gives (`otvaroverview#coordinate-scales-and-normalization:8`) | as the text says | computes in single precision, so some places come out 1/16384 beside it: -2.2928572 on an axis from -10 to 0 is -3756 and not -3757. Of 200,000 places on that axis 2,538 did, and none on one from 75 to 125 | as the text says |
| – | An axis of `avar` without a record for -1, 0 or 1 is not changed (`avar#table-formats`) | uses the records that are there. From the last one on a place stays as it is | uses them too. Beyond the last one a place moves as far as that record does | the same as HarfBuzz |
| – | What `avar` gives is cut to -1 and 1 (`otvaroverview#coordinate-scales-and-normalization`) | a font has no instance where a record leads outside | has 1.5 at 0.5 when a record says so. A region that ends at 1 does not count there | the same as HarfBuzz |
| – | The deltas of `gvar` for y follow those for x in one sequence, so a run can begin with the last ones for x and end with the first ones for y (`otvarcommonformats#packed-deltas`) | cuts the run at the end of the x's, and takes its next byte for the start of another one | draws no glyph | draws the glyph without its deltas. Where they are for named points it leaves out the rest of the run, and looks for the y's behind it |
| – | A component of a glyph can be placed by a phantom point, of the glyph around it or of its own (`glyf#composite-glyph-description`) | draws no glyph, for either | takes its own. The number of one of the glyph around it counts on into the component's points, before that is moved | the same as HarfBuzz |
| – | In `CFF2` a decimal number can be a point alone, or nothing at all, and is 0 then (`cff2#binary-coded-decimal`) | as the text says | draws no glyph of a font with such a number | as the text says |
| – | Bit 7 of `fsSelection`, from version 4 of `OS/2` on, chooses whether a line has the typographic metrics or those for Windows (`os2#stypoascender`, `os2#fsselection:14`), and `MVAR` has tags for these two and none for those of `hhea` (`mvar#value-tags`) | the typographic ones with the bit, in a table of any version, else those of `hhea`; where these are 0 the typographic ones, and then those for Windows. `hasc`, `hdsc` and `hlgp` are added to whatever was taken, in 16 bits. A font with bitmaps alone has no lines | with the bit the typographic ones, else those of `hhea`, and never those for Windows (read) | as FreeType, also for bitmaps alone, but an ascender is always above the baseline and a descender below it. This is of skrifa 0.49.0, which Chromium 159 has: `Fonts.Metrics.LineChoice` has it and FreeType's, compared on Dec 31 2026 with both on 1,126 fonts, at the default and at the ends of their axes |

## OpenType, laying out text

What HarfBuzz 15.2.0 does otherwise than OpenType 1.9.1 and Microsoft's pages about scripts say. It shapes the text of Chromium, Firefox and WebKit, which have 15.1.0 and 15.2.0. All of it was seen on Dec 31 2026 by asking the program with fonts that have one rule each; `Fonts.Layout.Profile.harfBuzz` has a field for each line, and the last column names the field and a test of `fonts/shaping` or of `Fonts.Layout.HarfBuzzTest` that notices when the field is gone. What the pages leave open is in [open-points.md](open-points.md#fonts).

| Case | What the text says | What HarfBuzz does | Field, and what shows it |
|---|---|---|---|
| – | Each page of a feature says whether it is on by default, and which others it turns off | The same features are on in every font: `abvm`, `blwm`, `ccmp`, `locl`, `mark`, `mkmk`, `rand`, `rlig`, `rvrn`; in horizontal text also `calt`, `clig`, `curs`, `dist`, `kern`, `rclt` and, but for Indic scripts and Khmer, `liga`; and those that the model of a script has. None turns off another one. Vertical text has `vert`, and neither `kern` nor `vkrn` | `default?`: `in-house/arabic-stch/2` |
| – | A feature for the start of a word is for the letter that stands there, whatever a user asks (`features_fj#tag-init:4`) | What a user asks for the whole text counts for each letter: `init=1` gives every letter that form, `init=0` none. In a part of the text it counts beside the letter's place. Two can't be changed: `clig` is always on in Khmer, and `liga` always off in Indic scripts and Khmer | `usersDecide`, `fixed`: `a_form_for_every_letter`, `what_a_user_cannot_change` |
| – | `rvrn` has single substitutions, and "any other lookup types are ignored" (`features_pt#tag-rvrn:4`) | processes every type | `firstWithAllTypes`: `first_of_all_with_every_type` |
| – | `cv01` to `cv99` come before the features that the forms of a script need (`features_ae#tag-cv01--cv99:11`) | come with those that a user asks for, at the end | `hasCharactersFirst`: `characters_with_all_others` |
| – | The digits of a fraction get `numr`, `dnom` and `frac` when a user asks for them (`features_fj#tag-frac`) | The digits on both sides of `U+2044` have them without asking | `hasFractions`: `in-house/automatic-fractions/1` |
| – | A text has the features of its script (`chapter2#script-table`) | `vert` is taken from any script of the font when that of the text has none | `looksUpEverywhere`: `upright_forms_of_another_script` |
| – | Characters are mirrored by OpenType's own list, which has the 362 pairs of Unicode 5.1 and doesn't change (`ompl#`) | by the 438 pairs of Unicode 18, also in a line that goes up | `mirrorOf?`, `mirrors`: `mirrored_by_unicode`, `in-house/rotation/4` |
| – | The page of each script has the order in which its features are applied; ligatures and `calt` come together (`script-standard#shaping-engine`) | other stages for each model: in Arabic `calt` comes before the ligatures, in a font without `rclt`; `liga` comes with what a user asks for; vertical text in Arabic letters has no forms. In a sequence a lookup passes over `U+200D`, and around one over `U+200C`, but for the features of syllables | `staging?`: `in-house/arabic-feature-order/1` |
| – | A lookup sees every glyph that its flags don't leave out (`chapter2#lookup-table`) | It also passes over characters with Default_Ignorable_Code_Point, but the fillers of Hangul and the controls of shorthand are seen, and Mongolian's selectors and the tags hide in `GPOS` alone | `veils`: `in-house/indic-joiners/7` |
| – | "The use of multiple substitution for deletion of an input glyph is prohibited" (`gsub#lookup-type-2-subtable-multiple-substitution`) | A sequence of no glyphs deletes the glyph | `Manner.deletes`: `a_glyph_that_goes_away`, `in-house/use-javanese/3` |

### Characters

| Case | What the text says | What HarfBuzz does | Field, and what shows it |
|---|---|---|---|
| – | `ccmp` of the font puts characters together and takes them apart (`features_ae#tag-ccmp`) | The engine does so before the font sees them, by Unicode's canonical mappings: one character if the font has it, and else its parts, in Indic scripts always the parts. Hebrew letters with a point are made one though Unicode excludes them, and Bengali `yya`. U+0931, U+09DC, U+09DD and U+0B94 stay whole | `compositions`, `excluded`, `whole`: `in-house/arabic-normalization/10`, `in-house/hebrew-diacritics/32`, `letters_that_stay_whole` |
| – | Marks stay in the order of the text, but where a page gives another one | They are sorted by their canonical combining classes, with other numbers for 28 of the classes, those of the points and signs of seven scripts (`HarfBuzz.markOrder`); in Arabic letters by UAX #53. More than 32 in a row are left as they are | `marks?`: `in-house/arabic-mark-order/2` |
| – | Nothing of `U+034F` between marks | It hides from lookups when the marks are in their order without it | `hidesIdleJoiners`: `in-house/default-ignorables/2` |
| – | Hebrew letters with points are asked for as the text has them (`script-hebrew#`) | as one character, unless `GPOS` has `mark` for the script | `joinsUnlessMarked`: `in-house/hebrew-diacritics/44` |
| – | A character that a font lacks has glyph 0 (`cmap#`) | Fifteen spaces have the glyph of `U+0020` and a width of their own, and `U+2011` has that of `U+2010`. In vertical text a font without `vert` is asked for the character that Unicode has for the vertical form | `replacesSpaces`, `hasVerticalForms`: `in-house/spaces/10`, `in-house/rotation/3` |
| – | Sara Am of Lao is split only behind a tone mark (`script-lao#analyze-characters`), and its ring goes below tone marks | It is always split, and the ring goes below 14 marks of Thai and 14 of Lao | `splitsAllAm`, `amPasses`: `in-house/cluster/10`, `in-house/sara-am/1` |
| – | A text is laid out in the direction that it is asked for | A line that goes against its script is laid out in the direction of the script and turned, and a line that goes up as one that goes down | `turnedInto?`: `in-house/digits/3` |
| – | Letters join over the border of two texts, however far (`features_fj#tag-init:2`) | Of the characters around a text five count | `mostAround`: `five_characters_around` |

### Scripts

| Case | What the text says | What HarfBuzz does | Field, and what shows it |
|---|---|---|---|
| – | The forms of Arabic letters are in `GSUB` (`script-arabic#features`) | In a font without rules for them a letter gets the character that Unicode has for its form, if the font has that. Of the 480 characters for several letters or marks it takes 63, and `U+F201` for Lam, Lam and Heh | `hasPresentationForms`, `presentationLigatures`, `ownLigatures`: `in-house/arabic-fallback-shaping/2`, `forms_without_rules` |
| – | A letter that never joins has `isol` in a script whose letters join (`features_fj#tag-isol`) | has no form. `U+0640` and `U+200D` have the forms of a letter, and a variation selector of Mongolian has that of the letter before it | `joining`: `in-house/mongolian-variation-selector/1` |
| – | "Support for topographical features for non-joining scripts is not currently implemented" (`script-use#topographical-features-gsub`) | A cluster of any script of the Universal engine has `init`, `medi`, `fina` or `isol` by its place in the word, but for twelve scripts whose letters join. `U+200C` ends a word | `joins?`: `in-house/use-syllable/30` |
| – | The clusters of the Universal engine, of Myanmar, of Khmer and of the Indic scripts are patterns on their pages | Others, found by asking for every sequence of up to five classes: any other character carries signs in the Universal engine, digits and dashes do in Indic scripts, and Khmer takes any number of subscripts and one vowel of each kind | `clusters`, `classes`, `signs`: `in-house/indic-joiner-candrabindu/1` |
| – | A sign without a letter stands on a dotted circle of its own, and on the glyph for missing characters in a font without one (`script-use#defective-clusters`, `script-arabic#handling-invalid-combining-marks:2`) | One circle carries all signs that a letter could have. A font without a circle gets nothing, and neither do Arabic, Hebrew, Syriac, Thaana, Thai, Lao and Hangul. The fifteenth cluster behind one that got a circle gets none. At the start of a paragraph a mark of any script has one | `sharesCircles`, `needsCircle`, `hasCircles`, `circle`, `circlePeriod?`, `hasCircleAtStart`: `in-house/khmer-mark-order/10`, `in-house/use-syllable/11`, `in-house/sara-am/12`, `circles_that_are_forgotten`, `a_mark_at_the_beginning` |
| – | The list of forbidden pairs of vowels is the Universal engine's (`script-use#independent-vowel-iv-plus-dependent-vowel-constraints-dv:1`) | also for Indic scripts, with a circle before the second one | `circlesForForbidden`: `in-house/indic-vowel-letter-spoofing/1` |
| – | A script has the tags of the registry, and the model of its page | Indic scripts are also looked for under `dev3` and its like, which mean the Universal engine, and Odia under `orya`. A font with rules for the older tags has them as those were made: a virama goes behind the last consonant. One that has only `DFLT`, `dflt` or `latn` is shaped with the standard model | `newerTags`, `olderTags`, `hasOldRules`, `needsOwnTag`, `otherTags`: `in-house/use-indic3/1`, `an_old_tag_of_odia`, `in-house/indic-old-spec/2`, `a_font_without_the_script`, `in-house/emoji/2` |
| – | Several signs before a base keep their order | The last one goes to the front | `isLastVowelFirst`: `in-house/myanmar-misc/2` |
| – | Khmer: each part behind the base has the feature of its place, a subscript Ro goes to the left, and a vowel stands before it (`script-khmer#`) | Each part can have `blwf`, `abvf` and `pstf`; only the first Ro goes to the left, and only behind one other subscript at most; of what goes there the later part is first | `hasAllKhmerForms`, `hasOneRo`, `isLastKhmerFirst`: `in-house/khmer-mark-order/9`, `in-house/khmer-misc/95`, `in-house/khmer-misc/19` |
| – | Hangul: several letters can be one jamo, and a syllable without its first jamo or its vowel gets a filler (`script-hangul#analyze-the-syllables`) | Each jamo is one letter and no filler comes. Jamo have no `calt`. A tone mark goes before its syllable, or stays behind it when it has no width, and has a circle where no syllable is | `hasSingleJamo`, `offForJamo`, `hasHangulTones`: `in-house/hangul-jamo/1`, `in-house/hangul-calt/3`, `in-house/hangul-jamo/11` |
| – | The last part of a mark that is stretched over a word stands behind that (`script-syriac#stretching-glyph-decomposition`) | All parts stay in front of the word, whole units apart, also in Arabic; parts that are wider than the word stand in the middle over it | `stretchesInFront`: `in-house/arabic-stch/1` |

### Indic scripts

`HarfBuzz.indic` has these, for all nine scripts but where one is named.

| Case | What the text says | What HarfBuzz does | Field, and what shows it |
|---|---|---|---|
| – | The basic features that the page of the script lists | the same eleven for each of the nine scripts | `basic?`: `choices_for_devanagari` |
| – | A reph is a Ra and a virama at the start of a syllable with a letter; it goes behind the base, or to its place behind signs | It needs a letter that is no space or dash. It stops at a virama that is still seen, and goes before signs behind the base. Telugu's is asked for with `U+200D`, and Malayalam's only by U+0D4E | `rephNeedsLetter`, `rephStopsAtVirama`, `rephBeforeSigns`, `rephBy`: `choices_for_devanagari`, `a_reph_that_is_asked_for` |
| – | A half form can begin a syllable that ends in a reph | It has none then | `hasRephOnHalf`: `choices_for_devanagari` |
| – | A Ra with `pref` is passed over in the search for the base, wherever it stands (`script-malayalam#identify-key-positions-inside-syllable`) | It ends the search | `stopsAtPrebase`: `choices_for_other_scripts` |
| – | A nukta and a joiner stay with what is before them | They go with the consonant that a virama joins; a joiner goes before the signs of its letter, and in Kannada before the virama of a Ra | `isNuktaWithNext`, `joinersBeforeSigns`, `hasJoinerBeforeVirama`, `passesJoiners`: `in-house/indic-joiners/4`, `in-house/indic-special-cases/3` |
| – | Whether a consonant has a form below or behind is asked with the virama before it | is asked in both orders | `asksBothOrders`: `in-house/indic-old-spec/2` |
| – | `init` is Bengali's (`script-bengali#initial-form:1`) | is there for all nine, for a sign that stands first in its syllable | `hasInit`, `initNeedsFront`: `in-house/indic-init/3` |
| – | The places of signs are tables | Another place for 23 signs of Devanagari, Bengali, Gurmukhi, Telugu and Malayalam; the reph of Gurmukhi and Gujarati goes behind signs | `moved`, `movedReph?`, `keepsLastVirama`: `choices_for_other_scripts` |

### Places

| Case | What the text says | What HarfBuzz does | Field, and what shows it |
|---|---|---|---|
| – | "Layout cancels the width of a mark" with the feature `dist` or before `GPOS` (`script-use#positional-feature-application-gpos:7`) | A mark loses its width behind `GPOS`, with whatever was added to it, but in the Universal engine and Myanmar before. In a font without `GPOS` it goes back by its width. Without `GDEF` only characters of the category `Mn` are marks | `marksLoseWidthsLate`, `marksGoBack`, `isMark`: `widths_of_marks_last`, `in-house/use-syllable/14`, `in-house/glyph-props-no-gdef/1` |
| – | A mark that no lookup places stays where it is | In a font without `GPOS` it is put above or below its letter by the boxes of the two and by its class, a sixteenth of an em away | `placesMarks`: `in-house/fallback-positioning/2` |
| – | A mark is put on an anchor of its base, wherever that is in the end (`gpos#lookup-type-4-subtable-mark-to-base-attachment-positioning`) | It follows its base along the line. Across the line it goes with what the base had been moved by when the mark was attached, but for a base that `curs` moved | `attachesAtOnce`: `in-house/khmer-misc/46` |
| – | Two joined glyphs stand with their points on each other (`gpos#lookup-type-3-subtable-cursive-attachment-positioning`) | Both also end at the joint, so that the line gets shorter. One that a second lookup joins again turns its chain round | `cutsAtJoints`: `in-house/cursive-positioning/1` |
| – | Glyphs that came of one glyph are glyphs like others | A mark hangs on any of them that the lookup covers, the last one first, and marks on two components of a ligature neither become one nor stand on each other | `positioningManner`: `in-house/ligature-id/37` |
| – | `kern` counts in every font whose `GPOS` has no kerning (`recom#kern-table:2`), and changes the space behind the first glyph | only in the standard model, Arabic, Syriac, Hebrew, Thaana and Hangul, half on each of the two glyphs. In a vertical line its values count upwards, so one below 0 moves two glyphs apart, and one above 0 closer together (`kern#format-0` has it the other way round) | `usesKern`, `apple.kern.isSplit`, `apple.kern.isUpwards`: `in-house/per-script-kern-fallback/14`, `in-house/fallback-positioning/4`, `kerning_of_a_vertical_line` |
| – | A vertical line has the advances of `vmtx`, and the glyphs their places by `VORG` or their top side bearings (`vorg#`) | A glyph stands half of its width to the left. In a font without `vmtx` each has the height from the ascender to the descender, and stands in the middle of it | `hasVerticalOrigins`: `in-house/kern-vertical/1` |

## Apple's TrueType manual

What HarfBuzz 15.2.0 does otherwise with `morx`, `mort`, `kerx`, `ankr`, the older `kern`, `trak`, `feat` and `ltag` than Apple's pages about them say. `apple/<page>#<number>` is a heading of a page, counted from 1 behind its title, and `F` is the manual's appendix F. Each choice is a field of `Fonts.Apple.Manner`, and `HarfBuzz.apple` in `Fonts.Layout.HarfBuzz` has them all. They come from its source, from its tests, and from asking the program with fonts that nobody made. Of 6,000 others for each table, which nothing was repaired with, none differs for `kern` in either version, 4 for `trak`, 21 for `kerx`, 32 for `mort`, 52 for `morx` and 82 where a font has several of these tables, and those are still to be looked at; 37, 41 and 34 more of these last three were not compared, since the library stopped at its limit of work or, for two of them, HarfBuzz's answer was too long. Six choices are shown by HarfBuzz's own tests only, and two, `lacksTuples` and `mostRearranged?`, by nothing yet: they were read in its source. A case has such a font in hexadecimal digits, with what comes of it for the manual (`standard`) and for HarfBuzz, and `fonts/shaping` holds the library to both.

| Case | What the manual says | What HarfBuzz does | Not yet here |
|---|---|---|---|
| `apple-truetype/a-value-of-zero` | A value of 0 in a lookup table leaves the glyph as it is (`apple/morx#14`) | puts glyph 0 there (`putsZero`) | |
| `apple-truetype/a-substitution-at-the-end` | – | Behind the last glyph an entry for the current one changes the last one again, if some glyph is marked, and does nothing if none is (`changesLastAtEnd`) | |
| `apple-truetype/a-ligature-at-the-end` | Actions are done wherever an entry has them (`apple/morx#10`) | makes no ligature behind the last glyph (`needsNextForLigature`) | |
| `apple-truetype/two-ligatures-in-a-list` | Each action that stores makes a ligature of what was popped since the last one (`apple/mort#8`) | adds up over the whole list, and a second ligature takes the first one in (`hasOneLigature`) | |
| `apple-truetype/seventeen-components` | The stack has 16 places (`apple/mort#8`) | has 64 places (`mostComponents`) | |
| `apple-truetype/a-rule-for-no-marked-glyph` | – | An entry for the marked glyph is for the first one when none was marked (`marksFirst`) | |
| `apple-truetype/a-mark-that-moves` | – | Glyphs that are inserted at the marked one do not move the mark that the same entry sets (`forgetsMoved`) | |
| `apple-truetype/a-lookup-table-of-format-10` | A lookup table of format 10 is one like the others (`apple/Tables#9`) | reads none of that format in `morx` (`morph.lacksFormat10`) | |
| `apple-truetype/classes-in-a-lookup-table-of-format-10` | A lookup table of format 10 is one like the others (`apple/Tables#9`) | takes class 0 for each glyph that one of format 10 has, in format 2 of `kerx` (`kern.lacksFormat10`) | |
| `apple-truetype/bits-for-glyphs` | A subtable none of whose bits is among those of the glyphs can be left out (`apple/morx#6`, `apple/kerx#8`) | is never left out for that (`morph.ignoresCoverage`, and `kern.ignoresCoverage`, which `apple-truetype/values-for-a-ring-of-glyphs` shows) | |
| – | – | No more than 64 glyphs change their order together (`mostRearranged?`; read in its source, and no test shows it yet) | |
| `apple-truetype/a-machine-that-looks-idle` | A machine goes over every line, and does something for glyphs without a class, too, which are out of bounds (`apple/Tables#10`) | is not started when no glyph has a class in the font that leads out of the first state or does something there, or none for which something is done in any state (`morph.skipsIdle`) | |
| `apple-truetype/a-machine-of-kerning-that-looks-idle` | A machine goes over every line, and does something for glyphs without a class, too, which are out of bounds (`apple/Tables#10`) | does not start one of `kern` and `kerx` either when it looks idle for the glyphs of the line (`kern.skipsIdle`) | |
| `apple-truetype/the-class-of-an-inserted-glyph` | – | A glyph before which others are inserted has the class of `GDEF` of the last one of these from then on, and is deleted with one of them (`givesClassOn`) | |
| `apple-truetype/a-deleted-glyph-with-a-new-number` | The deleted glyph is taken away in the end (`apple/morx#10`) | takes away every glyph that was deleted once, though a later subtable gives it another number (`staysDeleted`) | |
| `apple-truetype/the-glyphs-of-an-old-insertion` | An entry of `mort` has an offset to the glyphs that it inserts, and 0 for none (`apple/mort#10`) | reads a table of them, as `morx` has it, whose place is behind the header, and 0xFFFF for none (`hasInsertionTable`) | |
| `apple-truetype/a-machine-that-stays-behind-an-insertion` | It goes on with the first glyph that was inserted behind the current one (`apple/morx#12`) | looks at the current one again (`staysBeforeInserted`) | |
| `apple-truetype/the-halves-of-a-pair` | The value of a pair is for the space behind the first glyph (`apple/kern#1`) | One half of it, rounded down, goes behind the first glyph, and the other half before the second one (`isSplit`) | |
| – | A value above 0 moves the glyphs of a vertical line apart (`apple/kern#1`) | moves them closer together (`isUpwards`; its own test `in-house/kern-vertical/3`) | |
| `apple-truetype/a-least-value` | A subtable of `kern` can set the least value of a pair, or take the place of what others gave (`kern#:1`) | adds all of them (`addsAll`) | |
| `apple-truetype/two-values-across-the-line` | Values of pairs across the line add up (`apple/kern#1`) | A later one takes the place of an earlier one; and a glyph that was put on the line again stays there, whatever a state table says of it later (`replacesAcross`) | |
| `apple-truetype/values-for-a-ring-of-glyphs` | Each value of `kerx` takes a glyph from the stack, and a flag clears it (`apple/kerx#4`) | takes none away and does not look at the flag: the values go round over the last eight glyphs as long as there are some (`keepsStack`) | |
| – | An action can put points of two outlines on each other (`apple/kerx#6`) | does nothing with points of outlines, for its program has none at this place (`lacksOutlines`; its own test `in-house/aat-kerx/247`) | |
| `apple-truetype/a-column-with-values-across-it` | – | In a vertical line with values across it half of all widths so far add up, and a glyph that is on the line again stands beside it (`addsOrigins`) | |
| `apple-truetype/an-odd-offset-of-a-value` | – | An odd offset into the values of format 2 of `kerx` counts as the even one before it (`halvesOffsets`) | |
| `apple-truetype/a-point-and-a-value-across` | A glyph is put where two points meet (`apple/kerx#6`) | The next subtable with values across the line lets every glyph hang on the one before it, also one on a point (`chainsAll`) | |
| `apple-truetype/a-point-of-a-glyph-that-moves-later` | The two points are on each other (`apple/kerx#6`) | A glyph on a point is as far across the line as the other one was when it was put there, and one on a point of its own twice as far (`putsAtOnce`) | |
| `apple-truetype/nine-glyphs-on-the-stack` | The stack has eight places (`apple/kern#4`) | A ninth glyph clears it in `kern` (`clearsWhenFull`) | |
| `apple-truetype/the-place-behind-the-last-glyph` | – | An entry for the end pushes that place, too, and the next value is for no glyph (`pushesEnd`) | |
| `apple-truetype/a-line-that-begins-with-a-mark` | A pair is two letters (`docs/open-points.md`) | A mark at the start of a line makes a pair with the letter behind it (`pairsFirstMark`) | |
| `apple-truetype/classes-from-the-start-of-a-subtable` | The classes of both glyphs are added to the address of the array (`kern#format-2`) | That of the glyph on the left counts from the start of the subtable, as Apple's `kern` has it (`countsFromSubtable`) | |
| `apple-truetype/pairs-in-the-other-direction` | The flag for the direction counts only for state tables (`apple/kerx#1`) | A subtable of pairs with this flag is left out (`skipsBackwardPairs`) | |
| – | A value can be one for the default and one for each global tuple (`apple/kerx#9`) | takes the one for the default only (`lacksTuples`; read in its source, and no test shows it yet) | |
| `apple-truetype/an-anchor-that-is-missing` | – | An anchor that `ankr` doesn't have is at the origin of its glyph (`hasOriginForNone`) | |
| `apple-truetype/a-glyph-without-a-class` | A glyph that a table of classes doesn't have is of class 0, whose values are 0 in a font as it should be (`apple/kern#5`, `apple/kerx#5`) | It makes no pair, whatever class 0 has (`needsClasses`) | |
| – | – | A glyph on a point of one more than 32,767 places away hangs on none (`mostApart?`; its own test `in-house/aat-kerx/109`) | |
| `apple-truetype/tags-of-opentype` | `ss01` to `ss20` are the settings of one type (`apple/F#37`), and no other tag of OpenType is named | 79 tags stand for settings, `smcp` for two; all 243 tags that OpenType registers were asked for, and 235 others, with a rule for each of 2,116 settings (`meanings`) | |
| – | – | The value of `aalt` is a setting of type 17 (`hasAlternatives`; its own test `in-house/aat-morx/33`) | |
| – | A tag of `ltag` is one of a language (`apple/ltag#1`) | is read up to its first character that is no letter, digit, `-` or `_`, and no further than 63 characters (`readsLooseTags`; its own test `in-house/aat-morx/15`) | |
| `apple-truetype/a-column-in-a-font-with-both` | – | Vertical text has the rules of `GSUB` in a font that has these and `morx` (`prefersGsubInColumns`) | |
| `apple-truetype/tracking-without-stat` | `trak` is for every font that has it (`apple/trak#1`) | counts only in a font that has `STAT` (`tracksModernFonts`) | |
| `apple-truetype/tracking-of-marks` | Every glyph gets what the table says (`apple/trak#1`) | only the first glyph of what a reader sees as one character gets it (`tracksGraphemes`) | |
| `apple-truetype/a-size-beyond-the-table` | Below the first size and above the last one the line through the nearest two goes on (`apple/trak#1`) | the value of the nearest size counts, in whole units and with the roundings of 32 bits on the way (`holdsTracks`) | |
| – | – | A character that nobody sees stays unseen when a rule has changed its glyph (`hidesChanged`; its own test `in-house/aat-kerx/109`) | |
| `apple-truetype/a-state-table-beside-gpos` | – | Beside `GPOS` only pairs along the line are kerned (`isSimpleBesideGpos`) | |
| `apple-truetype/the-width-of-a-mark` | Nothing is said of the widths of marks, which the font has in its own hands | They lose them in a font with `morx` and without `kerx`, in scripts without a model of their own (`cancelsWidths`) | |
| `apple-truetype/the-width-of-a-mark-beside-a-state-table` | The same | They keep them in a font whose `kern` has a state table (`keepsWidthsForMachines`) | |

## WOFF 1.0 and 2.0

What the W3C's own test suites ask for otherwise than the two texts say, of 1,101 files (`fonts/woff`, `fonts/woff2`).

| Case | What the text says | What the suites say | Not yet here |
|---|---|---|---|
| `woff/item-without-a-name` | An item of an extension without a name or without a value "is invalid and SHOULD be ignored" (WOFF 1.0 §7, WOFF 2.0 §6), so what else the metadata says stays | All of the metadata is invalid, and nothing of it is shown: `metadata-schema-extension-028` and `-029` of `Format`, in both versions, and `metadatadisplay-schema-extension-028` and `-029` of `UserAgent` | |
| `woff/zeros-behind-the-metadata` | "There SHOULD be no additional padding after the end" of metadata that ends a file (WOFF 1.0 §7, WOFF 2.0 §6), and up to three null bytes are no reason to refuse one | The file isn't valid: `blocks-metadata-padding-001` of `Format`, in both versions. The suites are for tools here: `UserAgent`, the one for browsers, has no such case | |
| `woff2/loca-before-glyf` | "The loca table MUST follow the glyf table in the table directory" (WOFF 2.0 §5.5) | `directory-table-order-002` is called "An invalid WOFF2 font with loca before glyf in the table directory", and its line says that it is valid. The same file is `validation-off-012` of `Decoder`, among those whose font has to be a good one | |

And what the decoder of the browsers does, Google's `woff2`, which Chromium, Firefox and WebKit have:

| Case | What the text says | Google's `woff2` 116d85ce | Not yet here |
|---|---|---|---|
| `woff2/a-byte-behind-the-last-block` | Up to three null bytes fill up a block, and with any others behind it a file MUST be rejected (WOFF 2.0 §3, §4.1) | counts these bytes and doesn't look at them (`ReadWOFF2Header` of `src/woff2_dec.cc`), so it takes both incremental fonts of fontations' tests, which end with another byte. `Woff.Two.unpack` does so with `takesAnyPadding` | |

## Incremental Font Transfer

What the client of Chromium 159 does otherwise than the W3C's Candidate Recommendation Draft of October 13 2026 says: fontations' `incremental-font-transfer` 0.10.0 with a loop around it, behind the flag `IncrementalFontTransfer`. Each is a field of
`Fonts.Incremental.Client`, and `chromium` has them all; with them it and Chromium end alike on every font that `cargo xtask differential fonts/ift` makes. Nobody has looked yet whether Firefox and WebKit have a client.

| Case | What the text says | Chromium | Not yet here |
|---|---|---|---|
| `ift/half-of-a-number-below-0` | An identifier grows by 1 + floor(`entryIdDelta` / 2) (§5.3, §5.3.1, step 8) | takes the next number towards 0 for one below 0 (`halvesTowardsZero`), and so does the working group's own encoder at 46bc01c4 when it writes one ([spec-issues](spec-issues/incremental-fonts-half-of-a-delta.md)) | |
| `ift/only-the-second-map` | A font without `IFT ` "is not an incremental font and cannot be extended" (§4.3, step 2) | extends one that has only `IFTX` (`takesSecondAlone`) | |
| `ift/two-maps-with-one-identifier` | Two maps with the same identifier are an error, before the entries are looked at (§4.3, step 3) | only when an entry is of use (`comparesLate`) | |
| `ift/an-address-that-was-applied` | An entry whose patch was applied before is taken out of the list (§4.3, step 5) | leaves it there; if it is the one to be selected of those that invalidate others, none of these is applied any more, and only its other addresses are asked for (`keepsApplied`) | |
| `ift/an-entry-that-is-within-another` | The entry that is selected has an intersection that is no strict subset of another one's (§4.4, step 4) | compares how many characters and features and how long the parts of each axis are together, the axes by their names, which can find one that is a strict subset (`takesLargest`) | |
| `ift/two-patches-for-a-glyph` | Patches that invalidate nothing are applied one after the other in the order of the maps (§4.3, steps 8 and 10), so the last one's data stay | applies all in one pass, in which the first one's data stay (`appliesAtOnce`) | |
| `ift/a-patch-without-variations` | – | the same pass fails if no glyph has any data in `gvar` after it, from a patch that has places for it | |
| `ift/the-sum-in-head` | A client needs new sums in the font's directory only (§6.2.1, step 4; §6.3.1, step 7) | writes the whole font anew after each patch, with the sum of all in `head`, and its tables in the order of OpenType's `recom` (`writesAnew`) | |

## CFF and Type 2 charstrings

What the same three do otherwise than Adobe's Technical Notes #5176 and #5177 say, seen in the same way.

| Case | What the text says | FreeType | HarfBuzz | skrifa |
|---|---|---|---|---|
| – | A flex that is less deep than fd/100 pixels is a line (#5177 §4.1) | always two curves | always two curves | always two curves |
| – | A charstring can compute, with 20 operators from `and` to `roll`, and one of them, `random`, gives it a number (#5177 §4.4 to §4.6) | as the text says | knows none of them, and leaves them out with the numbers before them | does not know `random` |
| – | A FontMatrix leads from the units of charstrings to the em, so it can slant a glyph (#5176 Table 9) | as the text says | reads no FontMatrix, and draws no slant | as the text says |

## ECMA-404, JSON

What three libraries of JSON do otherwise than ECMA-404 says, by the tests that come with them (Jansson and yajl at their newest commits of Dec 31 2026, and simdjson's of the same day). The suite `json` runs these tests, and holds the cases to what the text says. The three engines take all of these texts.

| Case | What the text says | What they do | Not yet here |
|---|---|---|---|
| `json/number-without-a-limit` | A number has as many digits as somebody writes, and any exponent (§8) | all three refuse a text with a number that no type of theirs holds: beyond 64 bits, or beyond the greatest binary64 | |
| `json/half-of-a-pair` | “Any code point may be represented as a hexadecimal escape sequence” (§9), and four hexadecimal digits behind `\u` are all that the production asks for | Jansson refuses half of a surrogate pair by itself | |
| `json/zero-in-a-string` | The same, for U+0000 | Jansson refuses it unless an option is on | |
| `json/value-by-itself` | A text is any value, `null` too (§4) | Jansson takes only an object or an array, unless an option is on | |

## RFC 1951, DEFLATE

What decoders of the compressed formats do otherwise than the RFCs, or than each other: Node, whose zlib, Brotli and Zstandard are the reference decoders, and `DecompressionStream`, responses with a content coding and images in the browsers. Seen with the zlib 1.4, the Brotli 1.2.1 and the Zstandard 1.6.0 in Node 26.15.1, and in Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413, on Dec 29 2026. WebKit's build for Linux decodes no Zstandard. In a case, `standard` is the text, with its corrections ([DIFFERENCES.md](../DIFFERENCES.md#compression-formats)).

| Case | What the text says | What they do | Not yet here |
|---|---|---|---|
| `rfc1951/distance-codes-31` | a header has 1 to 32 distance codes, and a decompressor “must accept the full range of possible values” (§3.2.7, §3.3) | all four refuse more than 30 | |
| `rfc1951/distance-codes-32` | the same | the same | |

## SEC 1, points of elliptic curves

What Node does otherwise than SEC 1, version 2.0, on the examples of `subprojects/crypto/spec-data/sec1/v2.0/examples.txt`, whose names stand here; the suite `crypto/examples` has them, with the text's answer. Seen in Node 26.15.1 (OpenSSL 3.5.10) on Dec 31 2026.

| Case | What the text says | What they do | Not yet here |
|---|---|---|---|
| – | nothing but 04 comes before two coordinates (§2.3.4, step 3.2; `sec1/2.3.4/33/4`), and RFC 5480 §2.2 says so of keys | `ECDH` reads X9.62's hybrid form too, 06 or 07 by the bit of y, and writes it when asked. Here `Crypto.Ec.Domain.decode` does with `allowHybrid` | |

## RFC 5246, TLS 1.2, with RFC 8017 and RFC 4055

What verifiers of RSASSA-PKCS1-v1_5 do with a DigestInfo that the texts allow and nobody writes. Seen in Node 22.23.4 and 26.15.1 (OpenSSL 3.5), in `crypto.verify` and in Web Crypto, and by Web Crypto in Chromium 159.0.8154.112 (BoringSSL) and Firefox 162.0.2 (NSS), on Dec 31 2026. Nobody has looked at what their TLS does.

| Case | What the text says | What they do | Not yet here |
|---|---|---|---|
| – | “implementations MUST accept both without parameters and with NULL parameters” (RFC 5246 §4.7; RFC 8017 §B.1 and RFC 4055 §2.1 say the same of the SHA functions). The steps of RFC 8017 §8.2.2, which Web Crypto refers to, compare with the encoding that has NULL | all refuse a signature whose DigestInfo has no parameters, as those steps do. Here `Crypto.Rsa.pkcs1Verify` has both rules, `takesAbsent` | |

## RFC 7932, Brotli

The reference decoder does not look whether what a header announces is there, and Node and all three browsers have it.

| Case | What the text says | What they do | Not yet here |
|---|---|---|---|
| `rfc7932/unused-block-type` | NBLTYPES “must equal to the largest block type plus one in that block category” (§6) | all four take a header that announces a type which no block has | |
| `rfc7932/same-block-type` | “The subsequent blocks within each block category must have different block types” (§2) | all four take a switch to the same type | |
| `rfc7932/unused-tree` | NTREES “must equal the number of different values in the context map” (§7.3) | all four take a prefix code that no context uses | |

## RFC 8878, Zstandard

The reference decoder takes frames that the text does not allow, and Node, Chromium and Firefox have it. The profiles of the two browsers do as they do (`Zstd.Rules.reference`, and `Zstd.Rules.before16` for Chromium, which has the rules of versions before 1.6). Node is in [DIFFERENCES.md](../DIFFERENCES.md#node), and what only Node does has no line here.

| Case | What the text says | What they do | Not yet here |
|---|---|---|---|
| `rfc8878/distribution-of-1-symbol` | “Note that there must be two or more symbols with nonzero probability” (§4.1.1) | all three take a table with one | |
| `rfc8878/13-symbols-of-weights` | a table has no more symbols than expected (§4.1.1), and weights are from 0 to 11 | all three take more. When the accuracy log is 5, up to 92 | |
| `rfc8878/trees-of-12-bits` | “This specification limits the maximum code length to 11 bits” (§4.2.1) | all three take codes of 12 bits; one of the dictionaries in Zstandard's own tests has such codes | |
| `rfc8878/table-after-its-block` | nothing of a table whose description needs more bits than its block has | all three go on with the last four bytes of the block again, and take what they find (`Zstd.wrappedDistribution`) | |
| `rfc8878/literals-left-over` | “If a bitstream is not entirely and exactly consumed […] the decoding process is considered faulty” (§4.2.2) | all three take some of these: where they decode two literals at once, and in four streams of eight bytes and more each on 64-bit processors, on x86 only on those with BMI2 (`Compression/Zstd/Loose.lean`). So the same body can be taken on one machine and refused on another: which one it is is a free choice of the profile, `Coding.Rules.isFast`. This case is taken on both | |
| `rfc8878/offset-beyond-the-window` | an offset is not larger than Window_Size (§3.1.1.4, [corrected](spec-issues/zstandard-offsets-of-the-window.md)) | all three do not look, and go back as far as the buffer has data into which they decode (`Zstd.History`). That depends on the pieces in which a Raw_Block comes over the network, which is a free choice of the profile, `Zstd.Rules.rawPiece`; this case and the next one have none | |
| `rfc8878/offset-of-almost-two-windows` | the same | when that buffer begins again, Chromium reaches all that was in it before, and Firefox and Node only as much as makes a window | |
| `rfc8878/window-above-128-MB` | windows have up to 3.75 TB, and a decoder may refuse what is too large for it (§3.1.1.1.2) | Node takes 2²⁷ bytes unless it is told otherwise. When all of a frame is there at the first call and the frame says its size, the reference decoder does not look, and so all three take it | |

## RFC 9659, the content coding zstd

| Case | What the text says | What they do | Not yet here |
|---|---|---|---|
| `rfc9659/window-above-8-MB` | a decoder has to take windows of up to 8 MB, and an encoder must not ask for more (§3) | Chromium and Firefox refuse more. Node knows no coding, and has the limit of its Zstandard | |

## RFC 9110, the content codings of HTTP

What the browsers make of the body of a response that is not what its codings say, as a page sees it with `fetch`. RFC 9110 leaves that to the recipient, and the library has a rule for each browser (`Compression.Coding`, spec 062 FR16), which `compare chromium`, `compare firefox` and `compare webkit` hold to these cases before they compare. A body is undone as a whole, so a page sees all of the output or a failure. WebKit's build for Linux undoes the codings with libsoup.

| Case | What the text says | What they do | Not yet here |
|---|---|---|---|
| `rfc9110/gzip-with-another-crc32` | a gzip member whose CRC32 is not that of the data is wrong (RFC 1952 §2.3.1) | Chromium and Firefox don't look at it. WebKit gives a body that it can't undo before 8,192 bytes of output as it came | |
| `rfc9110/gzip-with-another-crc16` | the same of the CRC16 of a header (RFC 1952 §2.3.1) | the same | |
| `rfc9110/gzip-with-a-reserved-bit` | a decompressor has to give an error for a reserved bit of FLG that is set (RFC 1952 §2.3.1.2) | Firefox does. Chromium doesn't look, and WebKit gives the body as it came | |
| `rfc9110/gzip-with-two-members` | a file of members is decompressed member after member (RFC 1952 §2.2) | all three give only the first | |
| `rfc9110/gzip-with-bytes-behind-it` | nothing of bytes behind a member that are no member | all three don't look at them | |
| `rfc9110/gzip-that-ends-in-its-trailer` | nothing of a body that ends before its stream | all three take what there is for the whole body, without a sign that something is missing | |
| `rfc9110/gzip-that-ends-in-its-data` | the same | the same | |
| `rfc9110/gzip-of-nothing` | the same of a body without a byte | the same | |
| `rfc9110/gzip-that-is-a-text` | the same of a body that is no gzip member | Chromium and Firefox fail, and WebKit gives it as it came | |
| `rfc9110/gzip-in-capitals` | “All content codings are case-insensitive” (§8.4.1) | WebKit knows `gzip`, `x-gzip`, `deflate` and `br` only in small letters, and gives a body with another name as it came | |
| `rfc9110/gzip-that-is-a-gzip-file` | the media type is that of a body without its codings (§8.3, §8.4) | WebKit gives a body as it came whose only coding is `gzip` or `x-gzip` and whose media type is `application/gzip` or `application/x-gzip`, with any parameters and in any letters. Chromium and Firefox undo it | |
| `rfc9110/deflate-without-its-wrapper` | `deflate` is a zlib stream, and a note says that some send a stream of DEFLATE without that wrapper (§8.4.1.2) | all three take a stream of DEFLATE without it | |
| `rfc9110/deflate-without-its-wrapper-and-more` | the same, with bytes behind it | all three take it, and don't look at them | |
| `rfc9110/deflate-with-another-adler32` | a zlib stream whose ADLER32 is not that of the data is wrong (RFC 1950 §2.2) | Chromium and Firefox fail, and WebKit gives the body as it came | |
| `rfc9110/deflate-that-asks-for-a-dictionary` | `deflate` is a zlib stream (RFC 9110 §8.4.1.2), and one that asks for a dictionary can't be read without it | Chromium and WebKit read it without a wrapper when that gives a stream; Firefox does so only where zlib finds wrong data, and fails | |
| `rfc9110/deflate-read-again-under-gzip` | a stream without its wrapper is no zlib stream | Firefox reads it again as below; what comes out of `gzip` before comes in pieces of three times the first piece of the body, without the header of its member | |
| `rfc9110/deflate-read-again-twice` | the same | Firefox reads it again as often as it fails in a piece behind the one that it was last read from, so it gives the three blocks of a stream whose first one is damaged | |
| `rfc9110/deflate-that-fails-again` | the same | Firefox reads it again from the beginning of its first piece, where the zlib header is no stored block, and fails; WebKit gives it back | |
| `rfc9110/deflate-that-fails-after-8-KB` | the same | WebKit has given out more than 8,192 bytes when the ADLER32 is wrong, gives nothing back and fails; Firefox reads it again from its last piece | |
| `rfc9110/deflate-with-bytes-behind-it` | nothing of bytes behind a zlib stream | all three don't look at them | |
| `rfc9110/deflate-read-again-from-a-piece` | a zlib stream whose ADLER32 is wrong is wrong (RFC 1950 §2.2), and RFC 9110 §8.4.1.2 knows `deflate` without a wrapper | Firefox's converters give their output to the next coding in buffers of three times their first piece of input (and again three times a larger one, when the buffer is less than twice that), and Firefox reads a stream that fails as zlib again without its wrapper from the beginning of the piece of input in which it failed, keeping what it gave out before; the bytes in its buffer then are lost (`Rules.hasBuffers`) | |
| `rfc9110/br-with-bytes-behind-it` | nothing of bytes behind a stream of Brotli | all three don't look at them | |
| `rfc9110/br-that-ends-in-its-data` | nothing of a body that ends before its stream | all three take what there is | |
| `rfc9110/br-that-is-cut-behind-8-KB` | the same | Chromium and Firefox give all that there is. libsoup calls Brotli's decoder with room for 8,192 bytes, for each piece of the body once, and again for the same piece only when the decoder's window is full of what it could not give, so WebKit loses what the decoder still has at the end. The first piece of a body has what the head of the response leaves of 8,192 bytes, a free choice of the profile, `Coding.Rules.comesFirst` | |
| `rfc9110/coding-that-nobody-knows` | a recipient that doesn't know a coding may answer 415 (§15.5.16), and `identity`, which has a role of its own in Accept-Encoding, “SHOULD NOT be included” (§8.4) | Chromium and WebKit give a body with a name that they don't know as it came. Firefox passes over such a name and undoes the rest | |
| `rfc9110/ten-codings` | nothing of how many codings a body may have | all three undo ten | |
| `rfc9110/gzip-as-the-sixteenth-coding` | the same | Firefox looks at the first sixteen names only. It gives a body whose seventeenth coding is `gzip` as it came, and so do the others, since they don't know the names before it | |

## RFC 9659 and RFC 9842 in the browsers

| Case | What the text says | What they do | Not yet here |
|---|---|---|---|
| `rfc9659/empty-compressed-block` | a Compressed_Block has a section of literals and one of sequences (RFC 8878 §3.1.1.3), so it is not empty | Chromium has the rules of Zstandard before 1.6 and takes it; Firefox has 1.6. WebKit's build for Linux knows no `zstd`, and gives any body in it as it came | |
| `rfc9659/zstd-with-bytes-behind-it` | nothing but frames | Chromium and Firefox fail | |
| `rfc9659/block-that-decodes-to-more` | neither what a block decodes to nor its own size is larger than Block_Maximum_Size (RFC 8878 §3.1.1.2.4) | Chromium decodes a frame that says its size at once, by the rules of Zstandard before 1.6, which hold what the sequences of a block add only to 128 KB; Firefox refuses it | |
| `rfc9659/raw-block-above-the-window` | the same of a Raw_Block | the same | |
| `rfc9842/dcb-for-another-dictionary` | the header of `dcb` names the dictionary by its hash, and a client has to have it (§4) | Firefox doesn't look at the hash. WebKit knows no dictionaries, and gives the body as it came | |
| `rfc9842/dcz-for-another-dictionary` | the same of `dcz` (§5) | the same: for Firefox the header is a skippable frame like others | |
| `rfc9842/dcz-without-its-header` | a body in `dcz` begins with its header (§5) | Firefox takes frames without it | |
| `rfc9842/dcz-with-its-header` | as the text says | Chromium and Firefox do so | |
| `rfc9842/dcz-dictionary-after-the-window` | the dictionary is out of reach after Window_Size bytes of the frame (RFC 8878 §5) | Chromium and Firefox decode a frame that says its size at once, and keep the dictionary in reach then | |
| `rfc9842/dcz-dictionary-after-the-window-in-pieces` | the dictionary is in reach as long as no more than Window_Size bytes of the frame are decoded (RFC 8878 §5) | Zstandard since 1.6 looks only at the beginning of a block, and Firefox refuses a copy from it in the next one; Chromium, by the rules of Zstandard before 1.6, keeps it in every frame | |
| `rfc9842/dcb-that-ends-in-its-header` | nothing of a body that ends before its stream | Chromium fails when it ends within the header, Firefox takes it for an empty one | |
| `rfc9842/dcz-that-ends-in-its-header` | the same | the same | |

## RFC 9841, shared Brotli

| Case | What the text says | What they do | Not yet here |
|---|---|---|---|
| `rfc9841/empty-word-near-the-output` | nothing of a word that its transformation leaves empty | the reference decoder refuses one at a distance of 120 or less, since a stream could have any number of them without a bit for each. mbrotli does the same | |
| `rfc9841/length-of-a-dictionary-in-six-bytes` | a varint has nine bytes at most (§4) | the reference decoder takes five for the length of an LZ77 dictionary. mbrotli takes nine | |
| `rfc9841/bytes-behind-a-dictionary` | nothing of bytes behind the stream of a dictionary (§5) | the reference decoder and mbrotli don't look at them | |
| `rfc9841/chunks-in-another-order` | repeated metadata chunks “must appear in the same order as the chunks appear in the container” (§8.4.9), and nothing of what stands between them or behind them | mbrotli takes them only in one piece right before the central directory or the final footer, and nothing but the final footer behind a central directory. `compare mbrotli` counts such files as known | |
| `rfc9841/dictionary-of-a-gigabyte` | an LZ77 dictionary can have as many bytes as the largest window (§5) | the reference decoder takes fewer than 2³⁰ | |

## GIF89a, LZW

What browsers make of an image whose codes GIF89a does not describe (its appendix F and its cover sheet). Seen in Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413 on Dec 29 2026, with images whose rows are one pixel each. A case has the values of each image up to where the browser stops.

| Case | What the text says | What they do | Not yet here |
|---|---|---|---|
| `gif89a/code-above-the-table` | nothing of a code above the next one that the table will have | Chromium ends the image there. Firefox and WebKit take it for that next one | |
| `gif89a/first-code-that-is-no-value` | nothing of a first code after a Clear code that is no value | Chromium ends the image there. In Firefox and WebKit it stands for the last value of the entry that it had before | |
| `gif89a/table-of-the-image-before` | nothing of what a table has when an image begins, but that it is empty | in Firefox the entries are what the images before in the same file left, and in WebKit they are zeros. What comes before the last value of such an entry is what WebKit's memory had, and no case can say that | |
| `gif89a/code-size-of-1` | the minimum code size is 2 at least | all three take 1 and 0 too, and in Chromium the codes get longer one code sooner than in the others | |
| `gif89a/code-size-of-9` | an image has at most 8 bits for a value | Firefox takes sizes up to 12 and WebKit up to 11, where values lose their upper bits. Chromium shows nothing of the image | |
| `gif89a/code-size-of-12` | the same | only Firefox takes 12 | |

## PNG 3, the third edition

What browsers do otherwise than the text (June 24 2025). Seen in Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413 on Dec 30 2026. There are no cases yet: the suites of images come when the formats are complete (spec 066).

| Case | What the text says | What they do | Not yet here |
|---|---|---|---|
| – | An index that the palette has no color for is a pixel in opaque black, which is “now required by this specification” (§13.1) | Chromium shows the last color of the palette, in an image and in a frame of an animation. Firefox and WebKit do as the text says | |

## Microsoft's pages on bitmaps, icons and cursors

What browsers do otherwise than the pages on `wingdi.h` and on resource files. Seen in Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413 on Dec 31 2026 with the 398 files of the suite `images/bmp`, and read in their sources; `Images.Bmp.Browser` has all rules of the three. What the pages leave open is in [open points](open-points.md#image-formats).

| Case | What the text says | What they do | Not yet here |
|---|---|---|---|
| – | the pixels can be a JPEG or a PNG file (*BITMAPINFOHEADER*, `BI_JPEG` and `BI_PNG`) | none of the three shows such a bitmap. With 24 bits Chromium and WebKit take the number of `BI_JPEG` for runs of whole colors, which OS/2 had; Chromium only with a header of OS/2 | |
| – | a bitmap whose first row is the topmost one can't be compressed (*BITMAPINFOHEADER*) | Chromium and Firefox show it, and WebKit does not | |
| – | a pixel has 0, 1, 4, 8, 16, 24 or 32 bits (*BITMAPINFOHEADER*) | Chromium also shows bitmaps with 2 | |
| – | there are six numbers for a compression (*BITMAPINFOHEADER*) | Chromium also knows 6, with which four masks stand behind the header, the last one for alpha | |
| – | coordinates of three colors and three exponents, or a profile, say what the numbers mean (*BITMAPV4HEADER*, *BITMAPV5HEADER*) | Firefox goes by both, Chromium by a profile, and in an icon by both, and WebKit by neither. Chromium shows no bitmap whose profile is not in the file. None of them looks for one in another file | all three: no profile gives colors yet (spec 065 FR14), so a picture has the numbers of the file |
| – | an entry of an icon says how many bytes its picture has (*RESDIR*) | Chromium and WebKit don't look at that, and read on up to the end of the file | |

## AVIF, with HEIF and MIAF

What browsers do otherwise than AVIF 1.2, ISO/IEC 23008-12 (HEIF) and ISO/IEC 23000-22 (MIAF), and than ISO/IEC 14496-12, whose boxes they have. Seen in Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413 on Dec 30 and 31 2026. A program of ours wrote 426 files, each with one feature; `tests/profiles/heif/features.txt` says what each asks, and the file of a browser beside it what an image element showed, with the frames of `ImageDecoder` for sequences. A case is the first file that shows it, and other numbers are other files. Half of them, 213, are in all three what they are here. `Heif.Profile.text` does what the texts say, and a profile of a browser is still to be written. What a text leaves open is among the [open points](open-points.md#image-formats).

| Case | What the text says | What they do | Not yet here |
|---|---|---|---|
| – | an item can have its data in another item (ISO/IEC 14496-12 §8.11.3) (file 009) | all three refuse the file | |
| – | a reference says whether the data are in this file or in another one (ISO/IEC 14496-12 §8.7.2) (file 010) | Firefox refuses every file with such a list, also where it names this file. Chromium and WebKit don't look at it, and take the bytes at that place of this file, also where it names another one (011, 269) | |
| – | an item can be protected, and says so (ISO/IEC 14496-12 §8.11.5) (file 012) | Chromium and WebKit show it as if it were not | |
| – | pictures are turned and mirrored (HEIF §6.5.10, §6.5.12) (file 021) | WebKit does neither, and refuses no file for it (to 026, 074, 084, 368, 369) | |
| – | the changes of a picture are done in the order in which the item has them (HEIF §6.3) (file 027) | Chromium always cuts first, then turns, then mirrors (036, too). Firefox refuses a file that mirrors before it turns | |
| – | an item has at most one of a kind (HEIF §6.5) (file 028) | Chromium turns once, and WebKit not at all. Firefox refuses it, as here | |
| – | a property that changes the picture is marked as one that a reader has to know (HEIF §6.5.1) (file 029) | Chromium refuses a file without the mark. Firefox and WebKit don't mind | |
| – | a part of the picture is shown, anywhere in it (HEIF §6.5.9) (file 031) | Chromium cuts only a part that begins in the corner (030, 035), and shows everything otherwise. Firefox refuses all such files, and WebKit shows everything | |
| – | that part lies in the picture, and has whole samples of chroma (HEIF §6.5.9, MIAF §7.3.6.7) (file 033) | Chromium shows everything where it doesn't, or where its size is a fraction or nothing (032, 034, 270). The two others refuse it, as here | |
| – | pixels can be wider than high (HEIF §6.5.4) (file 039) | all three show square ones, in a sequence as well (040, 231) | |
| – | an item says its size, which is that of the picture in it (HEIF §6.5.3, AVIF §2.1) (file 051) | Chromium and WebKit scale the picture to what the item says. In Firefox it has that size and only clear pixels (052, too) | |
| – | an item says how many bits its samples have (HEIF §6.5.6) (file 053) | Chromium and WebKit refuse a file whose picture has others (264, 265). Firefox shows it | |
| – | with flags the same box also says how chroma is sampled (Amendment 2 of HEIF, §6.5.6) (file 261) | Firefox refuses it with any flag (263), and Chromium and Firefox where the picture is sampled in another way (262) | |
| – | numbers say of which light the samples are (HEIF §6.5.5, ITU-T H.273 §8.1 and §8.2) (file 059) | WebKit takes all pictures for sRGB. Chromium and Firefox convert primaries (376 to 386) and some functions (387 to 403): a gray of 128 becomes 105 by the number 5 and 187 by 8 in both; 140 by 7, 117 by 17 and 99 by 18 in Chromium, and 89 by 9, 67 by 10 and 81 by 18 in Firefox. Chromium refuses 9 to 12. With the primaries 23, and with 19, which is no function, Firefox shows clear pixels (386, 403) | |
| – | the number 16 is a function for light up to 10,000 cd/m² (ITU-T H.273 §8.2) (file 183) | on a display without headroom Chromium makes colors darker as a whole, Firefox component by component with a darker result, and WebKit takes the samples for sRGB (to 188, 283 to 285, 400) | |
| – | another number says how luma and chroma were made (ITU-T H.273 §8.3); by 2 that isn't said (file 406) | by 2 Chromium and WebKit take 6, and Firefox 1. Chromium and WebKit have 0, 1, 4 to 9 and 12. 16 is only in Chromium, and only with more than 8 bits (424). Firefox takes 10 for 9, 13 for 1, and all others that it doesn't have for 6, 7 and 8 among them. With one that they don't have Chromium and WebKit show clear pixels, but for 15 and 18, by which Chromium takes 6 (407 to 425) | |
| – | without a matrix the three planes are green, blue and red (ITU-T H.273 §8.3) (file 060) | where chroma has fewer samples all three show clear pixels | |
| – | transparency has two names, one of them from HEVC (HEIF §6.5.8, B.2.4) (file 066) | Firefox knows only the other one, and shows the picture without it | |
| – | a smaller picture of the transparency is made as large as the other one (HEIF §6.9.1) (file 069) | Chromium and Firefox show clear pixels, and WebKit refuses the file | |
| – | the picture of the transparency has changes of its own (HEIF §6.3, §6.9.1) (file 073) | Chromium refuses it where they aren't those of the colors. Firefox and WebKit don't look at them | |
| – | a picture can be another one with more changes (HEIF §6.6.2.1), pictures laid on each other (§6.6.2.2), or the result of a calculation (AVIF §4.2.3) (file 079) | only Chromium has them (091, 095); the two others refuse such a file. The middle of two pictures by a calculation is clear in Chromium (094) | |
| – | a picture can be a grid of others (HEIF §6.6.2.3) (file 080) | Firefox refuses it (to 090) | |
| – | the pictures of a grid have changes of their own (HEIF §6.3) (file 085) | Chromium and WebKit don't look at them | |
| – | the pictures of a grid can be grids (HEIF §6.6.1) (file 088) | all three refuse it | |
| – | of a group of alternatives the first one is shown that a reader can show (HEIF §6.8, MIAF §6.6) (file 098) | only Chromium looks at groups. The two others take the primary item (093, 099), and refuse the file where they don't know it | |
| – | a file with one picture has a short form (Amendment 2 of HEIF, annex O) (file 120) | only Chromium has it (121, 122) | |
| – | an item can ask for one layer of its stream, and for one of its operating points (HEIF §6.5.11, AVIF §2.3.2) (file 124) | Firefox refuses files that ask for either (125, 127, 128) | |
| – | any property that a reader knows can be marked as one that it has to know (HEIF §6.5.1) (file 180) | Firefox refuses the light level with this mark | |
| – | a file says with brands what it has, and a reader goes by those that it knows (MIAF §10) (file 219) | Firefox refuses a still picture whose file also has the brand of sequences of any codec, and all three one with that of AVIF's sequences and no sequence (220) | |
| – | a box of a version that a reader doesn't know is passed over (ISO/IEC 14496-12 §4.2.2) (file 322) | all three refuse the file for a property (322), for one of two handlers (323) and for an edit list (318); Chromium and WebKit for the list of samples where decoding can begin (316); Firefox for a list of offsets in time (317) and for references of items (319). Chromium reads a group of alternatives as if it had the version that it knows (320) | |
| – | a second picture says how much brighter each place is for a display with more headroom (Amendment 1 of HEIF, §6.6.2.4; ISO 21496-1) (file 328) | only Chromium has it (to 374). The two others show the first picture alone, and refuse a file in which nothing else is to be shown (330) | |
| – | the brand for it says what a file has (file 331) | Chromium applies such a picture only where the file has the brand | |
| – | whoever can't read these numbers shows the first picture (ISO 21496-1, C.2.3) (file 345) | Chromium refuses the file, also where they are cut off or have more behind them (346 to 348, 352, 353), where such an item has one picture or three (354, 355), and where its size is another one or isn't said (356, 357) | |
| – | other pictures can be made of such a one, and it can be turned and have transparency like others (HEIF §6.3, §6.9.1) (file 366) | Chromium refuses the first (367) and one that is turned (370), and passes over its transparency (373). Where only the first picture is turned it shows that without the second (368) | |
| – | a sequence is played as long as its edit list says, and once without one (HEIF §7.3) (file 221) | without a list all three play it for ever. With one Chromium and Firefox do as it says, with a part of a repetition as a whole one (235), and 477,218,592 repetitions for one without an end (236). WebKit always plays for ever | |
| – | a file of the brand `avis` needs no still picture (AVIF §6.3) (file 223) | Firefox refuses it | |
| – | a track says with a matrix how its pictures lie (HEIF §7.2.1), and so does the movie (310) (file 228) | none of the three looks at it (229). Chromium turns by a box of still pictures, `irot`, which nothing provides for tracks (232) | |
| – | a track can show a part of its pictures (MIAF §7.4.4.1) (file 230) | only Chromium cuts, by the same rule as for a still picture | |
| – | an edit list plays parts, backwards, more slowly and after a pause (ISO/IEC 14496-12 §8.6.6, MIAF §8.6) (file 237) | none of the three does. They show all pictures from the first to the last with the durations of the samples (239 to 241, 313), and take only the repetitions from the list. Chromium and WebKit refuse one that plays forwards and backwards for ever (238), and one that repeats a part without a duration (315) | |
| – | a list that stays with one picture says that the pictures have no times, and all are shown side by side (HEIF §7.3) (file 271) | all three play them as a sequence (426) | |
| – | samples can be hidden, and shown in another order than they are decoded in (ISO/IEC 14496-12 §8.6.1) (file 298) | all three show every sample in the order of the file (242, 299) | |
| – | a track with a map of depth is no transparency (HEIF §7.5.3) (file 244) | Firefox and WebKit take it for that | |
| – | colors are multiplied by the transparency only where the file says so (HEIF §6.9.1) (file 243) | the frames that `ImageDecoder` gives in WebKit are multiplied, of sequences and of still pictures (245, 372, 374); an image element shows the right colors | |
| – | the transparency of a sequence has its own times (HEIF §7.5.3) (file 246) | Chromium refuses a file in which it has another number of pictures, and `ImageDecoder` of the two others fails | |
| – | a track that is off, that is not for the movie, or that is a small picture of another one is not what a file shows (ISO/IEC 14496-12 §8.3.2, HEIF §7.5.2), and of a group of alternatives the first one is (MIAF §6.6) (file 248) | all three take the first track of pictures (250, 254, 293, 294). Firefox and WebKit also take one with notes about others (255) | |
| – | a track says how large its pictures are shown, or, with a flag, only how wide they are for their height (ISO/IEC 14496-12 §8.3.2) (file 295) | Firefox doesn't look at it. Chromium has that size with clear pixels, and WebKit scales to it, both also where it is only a ratio (296) | |
| – | a movie can go on in fragments (ISO/IEC 14496-12 §8.8, MIAF §7.2.2.3) (file 259) | all three show only the pictures in front of them | the text: here it is the same yet |
| – | sizes of samples can have 4, 8 or 16 bits (ISO/IEC 14496-12 §8.7.3), and data can stand in a box with a number (§8.1.4) (file 301) | all three refuse the first. By the second Chromium and Firefox show clear pixels, and WebKit refuses it (302) | |
| – | pictures of a track can have different depths and sizes, each with its own description (ISO/IEC 14496-12 §8.5.2) (file 304) | Chromium fails at a picture with another depth, and Chromium and Firefox at one with another size (326) | |
| – | a track can be encrypted, and says so (ISO/IEC 14496-12 §8.12) (file 305) | Firefox shows the bytes as if they weren't | |

## AV1 in a media type

What browsers do otherwise than section 5 of AV1's binding to the ISO base media file format (Dec 11 2023), which says what stands behind `codecs=`. Seen in Chromium 159.0.8154.112 and Firefox 162.0.2 on Dec 31 2026 with 100 strings: what `MediaSource.isTypeSupported`, `canPlayType` and `VideoDecoder.isConfigSupported` say. The pinned WebKit has AV1 only in pictures, and says no to all of them. `Codecs.Av1.Parameter.read` does what the text says.

| Case | What the text says | What they do | Not yet here |
|---|---|---|---|
| – | the string ends for a reader at the first character that is none of its own | Chromium refuses all of it: `av01.0.01M.08x`. Firefox does as the text says, and takes that as 8 bits | |
| – | the fields behind the depth are there all together or not at all | Chromium takes a part of them, as `av01.0.01M.08.0.110` | |
| – | each field has all of its digits | Chromium takes `av01.0.+1M.08` as the level 1 | |
| – | a level is one that AV1 has, and only the levels from 8 on have the higher tier | Chromium takes every number up to 31, and `H` with each. Firefox takes 24 to 30 not, nor `H` below 8 | |
| – | the digits for chroma are 0 or 1, 0 or 1, and the place of the samples, of which AV1 has 0 to 2; the last one is 0 where a direction isn't halved | Chromium takes 113, too, and of the first two digits also 0 with 1, which AV1 has in no profile but 2 | |
| – | each field has its own range, and nothing is said of what goes together | Firefox refuses what no stream of the profile can have: 12 bits outside of the profile 2, another chroma than 4:2:0 in the profile 0 and than 4:4:4 in 1, and one component with other digits than 110. Chromium refuses only one component in the profile 1 | |
| – | the numbers for colors are those of ITU-T H.273, and what a reader does with others isn't said | Both refuse the primaries and transfer functions that H.273 doesn't have. Of its matrices Chromium takes 0 to 9 without 3, and 11. Firefox takes 1 to 14, with 3 that is reserved, and 0 only with 4:4:4 and the full range | |

## AV1

What the two decoders of AV1 that browsers have, dav1d and libaom, do otherwise than its specification, last modified on 2023-06-12. Seen on Dec 30 2026 by running libdav1d and libaom as ffmpeg has them, and in their sources. In a case, `standard` is the text, with its corrections ([DIFFERENCES.md](../DIFFERENCES.md#av1)).

| Case | What the text says | What they do | Not yet here |
|---|---|---|---|
| `av1-spec/narrow-superresolution` | the width that a frame with superresolution is coded with has no lower limit (§5.9.8), though no level allows one below 16 (§A.3; [the page](spec-issues/av1-narrow-frames.md)) | both leave at least 16 samples, or all of a frame that is narrower, and scale nothing where the width stays the same | |

## VP9

What libvpx does otherwise than VP9's specification, version 0.7 of 22 February 2017. Chromium has libvpx in it, and Firefox gave the same in all three. Seen on Dec 30 2026 by running libvpx 1.17.0, FFmpeg 7.1.5 with its own decoder, Chromium 159.0.8154.112 and Firefox 162.0.2, the browsers through WebCodecs. In a case, `standard` is the text, with its corrections ([DIFFERENCES.md](../DIFFERENCES.md#vp9)). FFmpeg does as the text in all three.

| Case | What the text says | What they do | Not yet here |
|---|---|---|---|
| `vp9-bitstream/two-shown-frames` | each frame of a chunk is decoded in turn, and one that is to be shown is given out (§B.4, §8.9) | libvpx gives only the last frame of a chunk, and so do both browsers | `libvpx` |
| `vp9-bitstream/last-byte-of-an-index` | a chunk whose last byte is that of an index of frames, and whose index would not begin with the same byte, is one frame (§B.4) | libvpx refuses the chunk, and so do both browsers | `libvpx` |
| `vp9-bitstream/frame-that-is-cut` | behind the end of a frame its decoder reads zeros, and streams never need them (§9.2.2) | libvpx refuses the frame, and so do both browsers | `libvpx` |

## ITU-T H.264

What FFmpeg does otherwise than the text, edition of June 2026, in the headers of streams and in pictures. Seen on Dec 31 2026 by running FFmpeg 9.1 on the examples of `subprojects/codecs/spec-data/h264/202606/examples.txt`, whose names stand here; the suite `codecs/examples` has them, with the text's answer. Chromium decodes H.264 with FFmpeg.

| Case | What the text says | What they do | Not yet here |
|---|---|---|---|
| – | a unit directly behind a prefix of type 14 that is no slice is passed over with it (§7.4.1, unit 27; `h264/7.4.1/27/2`) | FFmpeg reads it as any other | |
| – | a stream for fields infers motion for whole blocks of 8×8 samples (§7.4.2.1.1, unit 123; `h264/7.4.2.1.1/123/2`), and three types of slice groups are for two groups (§7.4.2.2, unit 18; `h264/7.4.2.2/18/2`) | FFmpeg's reader of headers takes others without a word | |
| – | without room for reference frames there is no slice that looks at one (§7.4.3, unit 15; `h264/7.4.3/15/1`), and none that is kept as one (§7.4.3.3, unit 17; `h264/7.4.3.3/17/2`) | FFmpeg's reader of headers takes both without a word | |
| – | a low delay goes with one buffer and no fixed rate (§E.2.1, unit 253; `h264/E.2.1/253/2`; §E.2.2, unit 6; `h264/E.2.2/6/2`), and a buffer of frames has room for all that are kept or wait (§E.2.1, units 291 and 297; `h264/E.2.1/291/2`, `h264/E.2.1/297/2`) | FFmpeg's reader of headers takes others without a word | |
| – | the quantization parameter of a macroblock changes by no more than half of its range (§7.4.5, unit 103; `h264/7.4.5/103/2`, `h264/7.4.5/103/4`) | both show a picture, with different samples: FFmpeg 9.1 goes around the range of the parameter, and the JM reference software 19.1 reports the value and takes the nearest one that is allowed | |
| – | without transforms a sample is the sum of its prediction and its residual, and a stream may not have one that is outside of the range (§8.5.1, unit 15; `h264/8.5.1/15/2`; §8.5.2, unit 26; `h264/8.5.2/26/2`; §8.5.3, unit 15; `h264/8.5.3/15/2`; §8.5.4, unit 37; `h264/8.5.4/37/2`) | FFmpeg shows a picture whose sample has gone around the range. The JM reference software 19.1 shows one, too: the same as FFmpeg's, but for chroma, where it is another | |
| – | without transforms the levels of chroma are the residual, whatever the offset between the parameters of luma and chroma is (§8.5.12, units 19 and 20; `h264/8.5.12/19/3`, `h264/8.5.12/20/3`) | with an offset of 5 FFmpeg scales them, and gives other samples than the text and the JM reference software 19.1 | |
| – | samples have 8 to 14 bits in the profile High 4:4:4 Predictive (`h264/8.5.12/4/4` and `h264/8.5.12/5/4` with 11 bits, `h264/8.5.12/4/5` and `h264/8.5.12/5/5` with 13) | FFmpeg gives no picture for 11 and 13 bits. The JM reference software 19.1 gives the text's | |
| – | two IDR pictures behind one another have two numbers (§7.4.3, unit 75; `h264/7.4.3/75/2`), so that a slice with the number of the picture before it is one of that picture | FFmpeg begins a new picture where a slice begins with the first macroblock, and shows two | |
| – | the end of a sequence stands behind a picture (§7.4.1.2.3, unit 24; `h264/7.4.1.2.3/24/2`) | FFmpeg and the JM reference software 19.1 go on with the picture behind it | |
| – | a parameter set can stand between two slices of a picture when it says what the one in effect says (§7.4.1.2.1, unit 10; `h264/7.4.1.2.1/10/1`) | FFmpeg ends the picture there and gives none. The JM reference software 19.1 gives the text's | |
| – | beside a macroblock of raw samples the deblocking filter takes 0 for its quantization parameter (§8.7.2, unit 10; `h264/8.7.2/10/4`) | with more than 8 bits FFmpeg gives other samples. With 8 bits it gives the text's, as the JM reference software 19.1 does with any number of bits | |
| – | an operation 5 takes the counts of its picture back to 0 when that is decoded, and pictures behind it come out by their counts from there on (§8.2.1, unit 9; §8.2.1.1, units 7 and 8; §8.2.1.2, units 6 to 8; `h264/8.2.1/4/4`, `h264/8.2.1/9/1`, `h264/8.2.1/30/2`, `h264/8.2.1/31/2`, `h264/8.2.1.1/7/1`, `h264/8.2.1.1/8/1`, `h264/8.2.1.2/6/1`, `h264/8.2.1.2/7/1`, `h264/8.2.1.2/8/2`, `h264/8.2.1/11/2`) | FFmpeg shows the same pictures, but gives those behind such a picture another order. The JM reference software 19.1 gives the text's | |
| – | a frame that stands in for a number that was left out is a picture before the next one, so where the numbers go around at such a frame, the counts of types 1 and 2 go up by a whole round (§8.2.1.2, unit 8; §8.2.1.3, unit 6; `h264/8.2.1.2/8/3`, `h264/8.2.1.3/6/3`, `h264/7.4.3/39/1`, `h264/7.4.3/47/1`, `h264/7.4.3/48/1`, `h264/7.4.3/49/1`) | FFmpeg shows the same pictures, but the ones behind the gap among the first. Where the numbers go around at the picture behind the gap, it gives the text's order. The JM reference software 19.1 gives that in both cases | |
| – | the second parameter of a slice stays between 0 and 51 (§7.4.3, unit 143; `h264/7.4.3/143/2`, `h264/7.4.3/143/4`) | FFmpeg's reader of headers takes others without a word, and its decoder has no such slices | |
| – | a redundant picture stands behind the one that it is for, and a decoder may leave it out (§7.4.3, units 92 to 109; `h264/7.4.3/92/1`, `h264/7.4.3/92/2`, `h264/7.4.3/96/1`, `h264/7.4.3/97/1`, `h264/7.4.3/98/1`, `h264/7.4.3/103/1`, `h264/7.4.3/104/1`, `h264/7.4.3/105/1`, `h264/7.4.3/106/1`, `h264/7.4.3/109/1`, `h264/7.4.3/109/2`, `h264/7.4.3/109/3`, `h264/7.4.3/113/1`, `h264/7.4.3/113/2`) | FFmpeg's library reports an error for a unit that has nothing else, and ours ends there; its program goes on, and gives the text's pictures for all seven that are allowed. The JM reference software 19.1 gives them for three, and leaves pictures out in the other four. When a slice comes twice without saying that it is redundant, FFmpeg shows two pictures | |
| – | in the Baseline and the Extended profile the slices of a picture can come in any order (§7.4.3, units 3 and 4; `h264/7.4.3/3/1`, `h264/7.4.3/3/6`, `h264/7.4.3/4/1`, `h264/7.4.3/4/6`) | FFmpeg shows no picture. The JM reference software 19.1 gives the text's | |
| – | parameter sets and pictures that begin a sequence are kept, and a unit that only accompanies pictures isn't (§7.4.1, units 14, 16 and 17; `h264/7.4.1/14/2`, `h264/7.4.1/14/3`, `h264/7.4.1/16/2`, `h264/7.4.1/17/2`, `h264/7.4.1/17/4`, `h264/7.4.1/17/6`, `h264/7.4.1/17/8`, `h264/7.4.1/17/10`) | FFmpeg and the JM reference software 19.1 don't look at that, and show every picture of these streams | |
| – | the slices of a picture say the same of its references and have one number (§7.4.3.3, unit 6; §7.4.3, unit 74; `h264/7.4.3/74/2`, `h264/7.4.3.3/6/2`, `h264/7.4.3.3/6/3`, `h264/7.4.3.3/6/4`, `h264/7.4.3.3/6/5`, `h264/7.4.3.3/6/6`, `h264/7.4.3.3/6/7`, `h264/7.4.3.3/6/9`) | FFmpeg shows every picture of these streams. So does the JM reference software 19.1, but for the one whose two slices have different numbers, of which it shows nothing | |
| – | a count can be as large as 2^31 − 1 (§8.2.1, unit 29; `h264/8.2.1/29/1`) | FFmpeg refuses the slice whose bottom field is that far behind its top field. The JM reference software 19.1 gives the text's pictures | |
| – | no two fields have one count, nothing stands between the two counts of a frame, a picture that begins a sequence has 0, and one with an operation 5 is the last by its count (§8.2.1, units 12 to 28 and 37; §7.4.3, unit 82; `h264/8.2.1.1/15/3`, `h264/8.2.1.1/16/3`, `h264/8.2.1.2/19/3`, `h264/7.4.3/82/2`, `h264/7.4.3/88/2`, `h264/8.2.1/12/2`, `h264/8.2.1/12/4`, `h264/8.2.1/13/2`, `h264/8.2.1/13/4`, `h264/8.2.1/15/2`, `h264/8.2.1/16/2`, `h264/8.2.1/17/2`, `h264/8.2.1/18/2`, `h264/8.2.1/20/2`, `h264/8.2.1/21/2`, `h264/8.2.1/22/2`, `h264/8.2.1/22/3`, `h264/8.2.1/23/2`, `h264/8.2.1/24/2`, `h264/8.2.1/25/2`, `h264/8.2.1/26/2`, `h264/8.2.1/27/2`, `h264/8.2.1/27/3`, `h264/8.2.1/28/2`, `h264/8.2.1/37/2`) | FFmpeg and the JM reference software 19.1 show every picture of these streams | |
| – | the numbers of frames go up by one behind a reference, unless the sequence allows gaps, and then no picture in between has a number that isn't between the two (§7.4.3, units 25, 29 and 39 to 49; `h264/7.4.3/25/2`, `h264/7.4.3/29/3`, `h264/7.4.3/39/2`, `h264/7.4.3/42/2`, `h264/7.4.3/44/2`, `h264/7.4.3/44/3`, `h264/7.4.3/45/2`, `h264/7.4.3/45/3`, `h264/7.4.3/46/2`, `h264/7.4.3/46/3`, `h264/7.4.3/47/2`, `h264/7.4.3/48/2`, `h264/7.4.3/49/2`) | FFmpeg shows every picture of these streams. The JM reference software 19.1 does so for five of them and stops before the last picture of the other two, where a number comes twice behind a gap, or one is left out although the sequence has no gaps | |
| – | some operations don't go together in one header: two of the types 4, 5 or 6, one of the types 1 to 3 beside a 5, a 5 behind a 6, and one that takes away what a 6 has made (§7.4.3.3, units 31 to 36; `h264/7.4.3.3/31/1`, `h264/7.4.3.3/32/1`, `h264/7.4.3.3/34/1`, `h264/7.4.3.3/34/2`, `h264/7.4.3.3/34/3`, `h264/7.4.3.3/35/1`, `h264/7.4.3.3/36/1`, `h264/7.4.3.3/36/3`, `h264/7.4.3.3/36/5`) | FFmpeg and the JM reference software 19.1 show every picture of these streams | |
| – | a picture that begins a sequence can say that earlier ones, which nobody has seen yet, are not to be shown (§C.4.4, unit 25; §7.4.3.3, unit 13; `h264/C.4.4/18/3`, `h264/C.4.4/20/3`, `h264/C.4.4/25/1`, `h264/C.4.4/25/4`, `h264/C.4.4/27/3`, `h264/C.4.4/29/2`, `h264/C.4.4/31/4`, `h264/7.4.3.3/6/8`, `h264/7.4.3.3/13/2`, `h264/7.4.3.3/15/2`) | FFmpeg shows them all the same. The JM reference software 19.1 doesn't, and gives the text's pictures, for the second stream with `DPBPLUS0` at 0; where the new sequence has another size, it writes too few samples of them | |
| – | level 1b is `level_idc` 11 with `constraint_set3_flag`, or 9 in the High profiles, and has fewer places than level 1.1 (§A.3.1, unit 46; §A.3.2, unit 35; `h264/A.3.1/46/1`, `h264/A.3.1/47/1`, `h264/A.3.2/35/1`, `h264/A.3.2/36/1`) | FFmpeg gives the order that the same pictures have at level 1.1. The JM reference software 19.1 gives the text's with `DPBPLUS0` at 0 | |
| – | the buffer has as many places for frames as Table A-1 gives for the level and the size of a picture, and one comes out when none is free (§A.3.1, unit 48; §C.4.2, §C.4.5; `h264/C.4.2/8/2`, `h264/C.4.2/8/3`, `h264/C.4.2/9/2`, `h264/C.4.2/9/3`, `h264/C.4.2/11/1`, `h264/C.4.2/11/2`, `h264/C.4.2/12/1`, `h264/C.4.4/26/2`, `h264/C.4.5/9/1`, `h264/C.4.5/9/2`, `h264/C.4.5/10/1`, `h264/C.4.5/10/2`, `h264/C.4.5.1/5/1`, `h264/C.4.5.1/7/1`, `h264/C.4.5.1/9/3`, `h264/C.4.5.1/10/3`, `h264/C.4.5.2/16/2`, `h264/C.4.5.2/16/3`, `h264/C.4.5.2/16/4`, `h264/C.4.5.2/17/2`, `h264/C.4.5.2/17/3`, `h264/C.4.5.2/17/4`, `h264/C.4.5.2/18/2`, `h264/C.4.5.2/18/3`, `h264/C.4.5.2/18/4`, `h264/C.4.5.2/19/2`, `h264/C.4.5.2/19/3`, `h264/C.4.5.2/19/4`, `h264/C.4.5.2/20/2`, `h264/C.4.5.2/20/3`, `h264/C.4.5.2/20/4`, `h264/C.4.5.3/18/1`, `h264/C.4.5.3/18/2`, `h264/C.4.5.3/19/1`, `h264/C.4.5.3/19/2`, `h264/C.4.5.3/20/1`, `h264/C.4.5.3/20/2`, `h264/C.4.5.3/24/1`, `h264/C.4.5.3/27/1`, `h264/C.4.5.3/32/1`, `h264/C.4.5.3/34/1`, `h264/C.4.5.3/37/1`, `h264/A.3.1/48/1`) | FFmpeg shows the pictures in another order, in six of these nine streams in that of a buffer with one place more, and in one it leaves out a picture that comes late. The JM reference software 19.1 has one place more by itself, as its source says, and gives the text's order with its setting `DPBPLUS0` at 0 | |
| – | an operation on references names one that is there, and an index that the sequence allows (§7.4.3.3, units 27 to 30, 52, 59 and 66; `h264/8.2.4.1/8/2`, `h264/8.2.4.1/16/2`, `h264/8.2.4.1/17/2`, `h264/8.2.5.1/9/2`, `h264/8.2.5.1/10/3`, `h264/8.2.5.1/10/4`, `h264/8.2.5.2/13/3`, `h264/8.2.5.2/19/1`, `h264/8.2.5.4/2/3`, `h264/8.2.5.4/3/3`, `h264/8.2.5.4.2/3/2`, `h264/8.2.5.4.3/2/2`, `h264/8.2.5.4.3/3/1`, `h264/8.2.5.4.4/2/1`, `h264/8.2.5.4.4/4/1`, `h264/8.2.5.4.4/4/2`, `h264/8.2.5.4.4/5/1`, `h264/8.2.5.4.4/5/3`, `h264/8.2.5.4.5/3/3`, `h264/8.2.5.4.5/3/4`, `h264/8.2.5.4.6/2/1`, `h264/8.2.5.4.6/4/2`, `h264/7.4.3.3/21/4`, `h264/7.4.3.3/23/2`, `h264/7.4.3.3/28/2`, `h264/7.4.3.3/28/3`, `h264/7.4.3.3/29/3`, `h264/7.4.3.3/30/1`, `h264/7.4.3.3/30/2`, `h264/7.4.3.3/40/4`, `h264/7.4.3.3/52/3`, `h264/7.4.3.3/58/2`, `h264/7.4.3.3/59/2`, `h264/7.4.3.3/61/2`, `h264/7.4.3.3/65/2`, `h264/7.4.3.3/66/2`, `h264/7.4.3.3/66/3`, `h264/7.4.3.3/67/2`) | FFmpeg shows every picture of these streams and reports no error. The JM reference software 19.1 shows them all, too | |

## RFC 6386, VP8

What the two decoders of VP8 that browsers have, libvpx and FFmpeg's own, do otherwise than the program of the RFC, which defines the format (§1). Seen on Dec 30 2026 by running libvpx 1.14.1 and FFmpeg 7.1.5, both without instructions for vectors, on streams of random bools and on such that were cut. In a case, `standard` is the program with its corrections ([DIFFERENCES.md](../DIFFERENCES.md#vp8)); where both libraries agree against the program, it is one of these. The cases have the MD5 of every frame.

| Case | What the text says | What they do | Not yet here |
|---|---|---|---|
| `rfc6386/quantizer-of-a-segment` | the index of a segment's quantizer gets its deltas first, and is brought into the range from 0 to 127 then (§20.4) | libvpx brings the index into the range before, too | `libvpx` |
| `rfc6386/filter-level-of-a-segment` | the level of a segment's loop filter is brought into the range from 0 to 63 before it gets its deltas, and after it once more (§20.6) | FFmpeg does it once, at the end | `ffmpeg` |
| `rfc6386/golden-and-altref-swap` | when each of the golden and the altref frame becomes the other one, the altref frame is copied first, and both are the golden one then (§20.4) | FFmpeg swaps them | `ffmpeg` |
| `rfc6386/segments-of-a-key-frame` | a key frame with segments that does not say which macroblock is in which has all of them in the first one (§20.11) | in FFmpeg each stays in the segment that it had | `ffmpeg` |
| `rfc6386/segments-behind-a-frame-without` | behind a frame without segments, a macroblock is still in the segment that it had before that (§20.11) | in FFmpeg the frame without segments has a map of its own, in which nothing is written, and all were in the first segment in these runs | `ffmpeg` |
| `rfc6386/chroma-far-outside` | a vector that goes far beyond the edge takes the samples of the edge, for chroma as for luma (§20.14) | libvpx makes no chroma of a frame of version 3 there, and leaves what its memory had | `libvpx` |
| `rfc6386/copy-flag-3` | nothing of the flag 3 for a copy to the golden or the altref frame (§9.7), and the program copies nothing then (§20.4) | libvpx refuses the frame | `libvpx` |
| `rfc6386/version-4` | the versions 4 to 7 are “Reserved for future use” (§9.1), and the program refuses them (§20.4) | libvpx decodes them like version 0, and FFmpeg like 1 and 2 | `ffmpeg`, `libvpx` |
| `rfc6386/coefficients-behind-the-end` | behind the end of a partition the program reads zeros (§20.2) | libvpx leaves out all coefficients of a macroblock during which its partition ends | `libvpx` |
| `rfc6386/key-frame-that-is-cut` | the same | libvpx shows nothing before a key frame came that is whole | `libvpx` |

## ITU-T T.88, JBIG2

What PDFium's decoder does otherwise than T.88 (08/2018). Chromium has it in its viewer of PDFs, and Firefox as a module of WebAssembly beside pdf.js, whose bytes were run here: those of Firefox 162.0.2, on Dec 31 2026. `cargo xtask differential pdf/jbig2` compares with it, on regions of every kind but those that have words of tables, or symbols made of others. In a run of 60 seconds 1,047,070 such streams were the same pixel by pixel, a quarter of them pages that do not say how high they are, without those in which one of these two stands in the way. The cases have the pixels themselves. What it does with streams that T.88 doesn't allow is in [open-points.md](open-points.md#pdf).

| Case | What the text says | What they do | Not yet here |
|---|---|---|---|
| `t88/edge-of-a-refined-part` | a refinement of the page refines the part that its region covers, and every pixel outside of that part is 0 (7.4.7.4, 6.3.5.2) | the pixels of the page to the right of the part count up to the end of a byte. In regions whose width is a multiple of 8, and that don't go beyond the right edge of the page, nothing differs | `pdfium` |
| `t88/symbol-moved-by-its-height` | a symbol can lie anywhere below what refines it, and every pixel outside of the symbol is 0 (6.4.11, 6.3.5.2) | other pixels come out, or none at all, where it is moved up or down by its whole height or more, not moved to a side, what refines it is as wide, and the adaptive pixels are at their nominal places or not there | `pdfium` |

## Web IDL, DOM, URL, Fetch and HTML's events

What the browsers do otherwise than the standards of `external.toml`, or than each other where these leave it open. Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2 ran pages with these questions on Dec 30 and 31 2026. No profile of a browser is there yet, so the cases are still to be written, and “here” is what the texts say.

| Case | What the text says | Chromium | Firefox | WebKit | Not yet here |
|---|---|---|---|---|---|
| `webidl/new-target-without-a-prototype` | A constructor asks _newTarget_ for its prototype, and takes that of the function's realm when it is no object (Web IDL §3.8): `Reflect.construct(URL, ["a:b"], f)` with a function `f` whose prototype is *null* is a `URL` like any other | its prototype is another object than `URL.prototype` | as the text says | as the text says | `chromium` |
| `webidl/keys-of-an-iterator-result` | An iterator's result has `value` before `done` (Web IDL §3.7.9.2 with ECMA-262 §7.4.16) | `done` first | `done` first | as the text says | `chromium`, `firefox` |
| `webidl/null-for-a-buffer` | `null` is no buffer source, so `new TextDecoder().decode(null)` is a *TypeError* (Encoding §7.2 with Web IDL §3.2.25) | as the text says | as the text says | the empty String | `webkit` |
| `webidl/quota-exceeded-error` | `QuotaExceededError` is an interface that inherits from `DOMException` (Web IDL §4.4) | as the text says | has no such interface, only a `DOMException` with this name | as the text says | `firefox` |
| `webidl/members-that-no-browser-has` | `MessagePort` has `onclose` (HTML §9.4.4), `HTMLImageElement` has `controls` (HTML §4.8.3), the root of a `use` element's shadow tree is an `SVGUseElementShadowRoot` (SVG 2 §5.13.10), and `SVGSVGElement` has the event handlers of a window, such as `onafterprint` (SVG 2 §5.13.2) | has none of these | the same | the same | `chromium`, `firefox`, `webkit` |
| `webidl/members-of-the-first-svg` | `getPathSegAtLength` takes a distance, so its `length` is 1 (SVG 1.1 §8.5.23), and an `SVGViewSpec` has `viewTarget` and `viewTargetString` (SVG 1.1 §4.5.30). SVG 2 has neither the method nor the interface | has neither | has neither | the method with a `length` of 0, and the interface without these two members | `chromium`, `firefox`, `webkit` |
| `webidl/iterators-that-are-inherited` | An interface has `@@iterator` of its own when it declares an indexed getter (Web IDL §3.7.9, define the iteration methods), so of these three only `HTMLCollection` has it, and `HTMLOptionsCollection` and `HTMLFormControlsCollection` inherit it, as `RadioNodeList` inherits that of `NodeList` | all have their own | the same | only `HTMLCollection` and `HTMLOptionsCollection` | `chromium`, `firefox`, `webkit` |
| `webidl/cross-origin-of-an-fe-image` | `crossOrigin` of `SVGFEImageElement` is a read-only `SVGAnimatedString` (Filter Effects 1, appendix B) | is not there | a string or *null*, which can be set | is not there | `chromium`, `firefox`, `webkit` |
| `webidl/length-of-an-optional-argument-before-another` | `GPUPipelineError.length` is 2: its constructor has an optional argument and one behind it that has to be there (WebGPU §10), and no argument list of the effective overload set leaves out the first one alone (Web IDL §2.5.8, §3.7.1) | 1: the arguments that are not optional | as the text says | was not asked: the build for Linux has no WebGPU | `chromium` |
| `webidl/names-of-attributes-in-a-processing-instruction` | `setAttribute` of a processing instruction refuses a name that doesn't match XML's `Name`, and a value with a character that is no `Char`, as web-platform-tests asserts (DOM §4.13; [the correction](spec-issues/names-of-processing-instruction-attributes.md)) | takes both, as DOM's Review Draft of December 2026 says | has no such method | the same | `chromium`, `firefox`, `webkit` |
| `webidl/window-of-a-request` | `window` of a `RequestInit` can only be *null*, and another value is a *TypeError* (Fetch §5.4, step 10 of the constructor), as web-platform-tests asserts | doesn't look at it | the same | as the text says | `chromium`, `firefox` |
| `webidl/duplex-that-is-not-half` | `duplex` of a `RequestInit` is *"half"*, and another string is a *TypeError* (Fetch §5.4, Web IDL §3.2.18) | as the text says | doesn't look at it | as the text says | `firefox` |
| `webidl/keepalive-of-a-request-from-another` | A request that is made from another one has its keepalive (Fetch §5.4, step 12 of the constructor) | as the text says | has none, with an init and without, and `clone()` keeps it | as the text says | `firefox` |
| `webidl/signal-that-is-none` | `signal` of a `RequestInit` is an `AbortSignal` or *null*, and what is neither is a *TypeError* (Fetch §5.4, Web IDL §3.2.12) | as the text says | as the text says | takes any object, a number and a string too | `webkit` |
| – | Nothing says in which order an interface has its members; here it is that of the text's steps, and behind these the class string, the stringifier and what a maplike or setlike declaration brings (`Reflect.ownKeys` of the prototypes of `Headers`, `URLSearchParams`, `URL`, `Text`, `DOMMatrixReadOnly`, `FontFaceSet`, `CustomStateSet`, `DOMRectList`, `DOMTokenList`) | attributes, operations, `constructor`, `@@toStringTag`, `@@iterator`; what an iterable or setlike declaration brings stands among the operations | operations, attributes, `constructor`, and then the symbols | `constructor`, attributes, operations, `@@iterator`, `@@toStringTag` | |
| – | `Reflect.preventExtensions(document.adoptedStyleSheets)` is *false* (Web IDL §3.10.7) | as the text says | as the text says | *true*, and `Reflect.isExtensible` says *false* afterwards | |
| – | A `DOMException` has a [[Stack]] (Web IDL §3.14.1, §4.4; what the text says of its slots is in [slots-of-a-domexception](spec-issues/slots-of-a-domexception.md)), and where a program can read it is open | no `stack` | a getter of the prototype | own properties, `stack` among them | |
| – | A listener's error is reported for the global object of the listener's realm (DOM §2.9, inner invoke), which is “for now, underspecified” for a bound function (Web IDL §3.1) | the realm of the function that was bound | the realm of the `bind` that made it | as Firefox | |
| – | A `handleEvent` that is no function is a *TypeError* (Web IDL §3.11) that is reported (DOM §2.9) | no `error` event | an `error` event | an `error` event | |
| – | Setting an array index of a `window`, or defining one, is refused (HTML §7.2.3.6, §7.2.3.8) | says *true*, and nothing happens | as the text says | as the text says | |
| – | `Object.preventExtensions(document)` is a *TypeError* (Web IDL §3.9.5) | works | as the text says | works | |
| – | Setting a supported index or name of an `HTMLCollection`, which has no setter, is refused (Web IDL §3.9.2, §3.9.3) | `Reflect.set` says *true*, and nothing happens; strict code throws | as the text says | as the text says | |
| – | The same through an object that inherits from the collection: an index that it has is refused, and a name or another index becomes a property of that object | index 0 *true*, `out` *false*, index 7 *true* | as the text says | *true* for all three | |
| – | A rejection that nobody handles is told in a task (HTML §8.1.4.7), and nothing says whether that comes before the page has loaded. In all three it comes before when the page goes on for a while | after `load` for a page in one piece, and before `DOMContentLoaded` behind an external script | between `DOMContentLoaded` and `load` | after `load` | |
| – | The response to a `HEAD`, and one with the status 204, 205 or 304, has a null body (Fetch §4.1), as WPT asserts | `body` is a stream | *null* after `HEAD`, else a stream | `body` is a stream | |
| – | A namespace is looked up from an element itself on (DOM §4.4, locate a namespace, and locate a namespace prefix): for `a` in `urn:y` with the prefix `p` and no attribute that says so, in an element of `urn:x`, `lookupPrefix("urn:y")` is `p`, `lookupNamespaceURI("p")` is `urn:y`, and `isDefaultNamespace("urn:x")` is *true* | as the text says | *null*, *null* and *false*, also with the element in a document | as the text says | |
| – | `moveBefore` moves a node without taking it out of its tree (DOM §4.2.6) | as the text says | as the text says | has no such method | |
| – | A processing instruction has attributes, read from its data (DOM §4.13, `getAttribute` and its companions) | as the text says | has none of these methods | has none of these methods | |
| – | The target of a processing instruction matches XML's `Name` (DOM §4.5, `createProcessingInstruction`; XML 1.0 §2.3): `𐀀` does, `⁰` (U+2070) and `a‿` don't | as the text says | refuses `𐀀` | takes `⁰` and `a‿` | |
| – | `search` gives `searchParams` what was given, with its tabs and newlines (URL §6.1, step 6); [corrected](spec-issues/search-setter-parses-the-input.md) | as the text says | without them | without them | |
| – | The origin of a `file:` URL is left “as an exercise to the reader”, and that of a `blob:` URL is that of the URL in it only for http, https and file (URL §4.7); here the origin of a file is opaque | `file://` for a file, and for a `blob:` of `file:`, `ftp:` and `ws:` the origin of these | *null* for all of them | `file://` for a file and a `blob:` of one, else *null* | |
| – | The numbers of timers are integers greater than zero that are in use by no other timer (HTML §8.7) | never the same one twice | the same | the same | |
| – | The keys of a storage are in an order that is implementation-defined (HTML §12.2.1): after `b`, `a`, `c`, `10`, `9` | `a,10,c,9,b` | `a,9,10,c,b` | `a,10,9,c,b` | |
| – | A host is brought into ASCII by the version of Unicode that is pinned here, 18.0.0 (URL §3.3, domain parser ToASCII; UTS #46 §4.1, criterion 7): 12,919 characters are valid there and not in 17.0.0, such as U+05C8, U+0B53 and U+1ADE | refuses these three, and takes U+20C1 and U+323B0 of 17.0.0 | the same | refuses them too, and U+105C0, U+1C89 and U+11B60 of 16.0.0; it takes U+2EBF0 of 15.1.0 | |
| – | A domain in ASCII is only written in small letters, whatever ToASCII says of it (URL §3.3, domain parser, step 5): `xn--0`, `xn--a-`, `xn--u-ccb` and `0a.xn--4db` are hosts | as the text says | refuses all four | as the text says | |
| – | A label or a domain can be as long as it wants to be, for a host is parsed without VerifyDnsLength (URL §3.3, domain parser ToASCII) | 500 times `a` and an `ä` is a host, and 1,000 times is none; 500 labels `ä` are one, and 1,000 are none. In ASCII alone 30,000 letters or labels are one | the first as Chromium; 10,000 labels `ä` are a host | the first as Chromium; 250 labels `ä` are a host, and 500 are none | |

## ITU-T T.800, JPEG 2000

What OpenJPEG does otherwise than T.800 (06/2019). Firefox has it as a module of WebAssembly beside pdf.js, whose bytes were run here: those of Firefox 162.0.2, on Dec 31 2026. Chromium's viewer of PDFs has a copy of its own, which was not run. `cargo xtask differential pdf/jpx` compares with it, on codestreams of everything that our encoder can write: tiles, components of other sizes and depths, all orders of packets and their changes, layers, precincts, regions, all styles of code-blocks, and both filters. In 40 seconds 228,658 of them were the same: every sample on the reversible path, and on the other one every sample within one step, for there each decoder's arithmetic is its own (E.1.1.2, F.3.8.2). The streams in which one of the following stands in the way are in none of these counts. What it does with streams that T.800 doesn't allow, or leaves open, is in [open-points.md](open-points.md#pdf).

| Case | What the text says | What they do | Not yet here |
|---|---|---|---|
| `t800/component-without-samples` | a component whose samples stand so far apart that the image has none of them is empty (B.2), and has no packets (B.6) | the stream is refused. Where a component is empty in some tiles only, some streams are refused and most are not | `openjpeg` |
| `t800/raw-passes-of-a-region` | with selective bypass the raw passes begin with the fifth bit-plane of a block that isn't left out by its packet, with those that a region adds (D.6, table D.9; H.1) | the bit-planes of the region don't count, so that another pass is the first raw one, and other samples come out | `openjpeg` |
| `t800/transform-behind-another-order` | orders can follow each other, and packets that one has named already are left out by the next one (A.6.6, B.12.3) | where three components of one sample are transformed together, and an order names an empty resolution of one of them first, the stream is refused | `openjpeg` |
| `t800/headers-apart-without-data` | the headers of a tile's packets can stand in the header of its tile-part or in the main one (A.7.4, A.7.5), and packets without data have nothing behind them | a tile of which only empty packets are there is refused | `openjpeg` |
| `t800/many-bit-planes` | a block has as many bit-planes as the exponent and the guard bits say, up to 37 (equation E-2, tables A.28 and A.29), and those that a region adds, up to 255 (A.6.3) | more than 30 in one block are refused | `openjpeg` |
| `t800/headers-in-each-part` | the segments with the headers of a tile-part's packets are numbered from 0 on in each tile-part (A.7.5) | a second 0 in the tile is refused | `openjpeg` |
| `t800/headers-of-mixed-parts` | the main header has the headers of all packets, tile-part by tile-part as these stand in the stream (A.7.4) | they are taken tile by tile, so that tiles whose parts stand between each other get other headers and other samples, or are refused | `openjpeg` |

## HTML's canvas

What the browsers do otherwise than HTML's Review Draft of July 2026 with a canvas. Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2 ran one page with all questions on Dec 30 2026, without a graphics card. No profile has a canvas yet, so the cases are still to be written.

| Case | What the text says | Chromium | Firefox | WebKit | Not yet here |
|---|---|---|---|---|---|
| – | With `alpha: false` “its alpha component must be fixed to 1.0 (fully opaque) for all pixels, and attempts to change the alpha component of any pixel must be silently ignored” (§4.12.5.1.2) | 0 on a new canvas and after `putImageData`, where a pixel (200, 0, 0, 128) stays as it is, and 255 after a drawing, `clearRect` and a resize | 255 everywhere, as the text says, but the red of a pixel (200, 0, 0, 128) that `putImageData` sets becomes 100 | 0 on a new canvas and after `putImageData`, `clearRect`, a resize and with operators such as `destination-out`: it ignores `alpha: false` | |
| – | An arc whose end is behind its start goes on to the point there (§4.12.5.1.6). Where the engines agree that it is a whole circle or nothing, that is [corrected](spec-issues/canvas-arc-behind-its-start.md). From 3π to −π clockwise, and from −π to π anticlockwise, the doubles of `Math.PI` give an angle of 10⁻¹⁶, and single precision a whole circle | nothing, and nothing from −1 to 2·10⁻⁷ ahead of it anticlockwise | the circle for all three | nothing for all three, and nothing from −1 to 10⁻⁶ behind it clockwise | |
| – | `clearRect` clears the pixels that are in the rectangle (§4.12.5.1.11), and says nothing of those that its edge crosses ([open points](open-points.md)) | the covered part, with less accuracy: 191 of 255 are left where a clip and an edge both cover a half; whole pixels, rounded, once a page has read many canvases back or with `willReadFrequently` | the covered part: 223 are left there | as Firefox | |
| – | “Prune all zero-length line segments” is for straight and curved ones (§4.12.5.1.4), so a line, a curve or an arc without a length has no caps | as the text says | draws round and square caps for a line, a quadratic and a cubic curve, an arc without an angle and `arcTo` | as the text says | |
| – | `roundRect` ends with a new subpath whose only point is (_x_, _y_), so the next line begins there (§4.12.5.1.6) | begins at the top left corner of the rectangle, which is another one when a side is negative | begins at none of the four corners, unless a side is 0 | as Chromium | |
| – | An `OffscreenCanvas` that was sent has no bitmap (§4.12.5.3), so its size is 0 by 0, and nothing is said against setting its `width` | takes a new `width` | throws an InvalidStateError | leaves it 0 | |
| – | “The width and height of the bitmap are equal to the values of the `width` and `height` attributes of the `OffscreenCanvas` object” (§4.12.5.3), so with a context for `ImageBitmap`s its size is that of the image it was given | the size stays, and `transferToImageBitmap` throws an UnknownError before there is an image | as the text says | as the text says | |
| – | `drawFocusIfNeeded(path, element)` draws a ring around the path (§4.12.5.1.14) | as the text says, under the current matrix | has only the form without a path | as Chromium, a pixel narrower on each side | |
| – | The path is in the coordinates of the bitmap, so `clip()` clips by it also under a matrix without an inverse (§4.12.5.1.13) | clips nothing | clips everything | clips nothing | |
| – | `width` and `height` of a `canvas` element reflect its attributes, also when its context for `ImageBitmap`s was given an image of another size (§4.12.5) | as the text says | they are those of the image | not asked | |
| – | `getContextAttributes()` has a member `colorType` (§4.12.5.1.2) | as the text says | has none | not asked | |
| – | The members of what it returns are those of the dictionary (§4.12.5.1.2; `operations/canvas`, without alpha) | has a `toneMapping` too | has no such method for an `OffscreenCanvas` | has no `alpha` and no `colorType` | |
| – | `filter`, `reset()` and `isContextLost()` (§4.12.5.1; the state, save and restore, filter invert(1)) | as the text says | as the text says | has no `filter`, and no `isContextLost` for an `OffscreenCanvas` | |
| – | `imageSmoothingQuality` (§4.12.5.1.15; the state) | as the text says | has none | as the text says | |
| – | An `ImageData` has a `pixelFormat` (§8.11.1; getImageData) | as the text says | has none | has none | |
| – | An `ImageData` has a `colorSpace` (§8.11.1) | as the text says | has none | not asked | |
| – | “Composite _B_ within the clipping region” (§4.12.5.1.22), and nothing is said of a pixel that the edge of a clip crosses ([open points](open-points.md)). `clips`, 14 clips on four kinds of canvases | the covered part, for a rectangle and an image in sixteenths: 96 of 255 for 0.4. A second clip by the same path changes nothing, 128 stays 128. With `willReadFrequently` a `canvas` does as the others, and an `OffscreenCanvas` draws whole pixels for every clip | the covered part, 102 for 0.4, and the product of both for a second clip, 64 for two halves | as Firefox | |
| – | “When the filtering algorithm requires a pixel value from outside the source rectangle but inside the original image data, then the value from the original image data must be used” (§4.12.5.1.15; `drawn`, a part, larger, smooth) | as the text says | takes the nearest pixel inside the source rectangle | as Firefox | |
| – | An image whose edge goes through pixels, drawn with `imageSmoothingEnabled` false: the text has the filter for its points and says nothing of the edge (§4.12.5.1.15; `drawn`, half pixels) | whole pixels | whole pixels | the covered part, 128 at both edges for a half | |
| – | A canvas can have the color space `"display-p3"` (§4.12.5.1.2; `drawn`, P3 canvas) | as the text says: rgb(200 100 50) is 187, 105, 62 there | keeps the numbers of sRGB, 200, 100, 50 | as the text says | |

## Geometry Interfaces 1

What the browsers do otherwise than the Candidate Recommendation Draft of Dec 4 2025. The same three ran one page with all questions on Dec 30 2026.

| Case | What the text says | Chromium | Firefox | WebKit | Not yet here |
|---|---|---|---|---|---|
| – | A product of matrices has the sums of its formula, so an element that is infinite or NaN makes others NaN (§6.6; where all three agree it is [corrected](spec-issues/dommatrix-that-is-not-finite.md)) | computes only the six elements of 2D matrices in `multiply`, keeps more of the others in `rotate` and the skews, and `translate(0, 0)` changes nothing | computes only the six elements of 2D matrices, and `translate(0, 0)` and the product with the identity change nothing | computes all sixteen in `multiply` and `rotate`, and the last column in `translate(0, 0)` | |
| – | `flipX()` multiplies by a matrix with −1, by the formula, so no element is −0 that was 0 | −0 for `b` of the identity | as the text says | −0 for `b` of the identity | |
| – | “If the current matrix is not invertible set all attributes to NaN” (§6.6, `invertSelf`), and a determinant that is infinite or NaN is taken for that here | the same, but for a 3D matrix with an infinite `e`, which gets an inverse | the same, but for a 2D matrix with an infinite or NaN `a` or `b`, where some elements become NaN only | as Chromium, and an infinite `e` of the identity gives −0 for `f`, where the products give NaN | |
| – | A string with an angle is turned by its cosine and sine (§6.2) | `rotate(1turn)` gives exactly 0 and 1 | `b` is −2.4492937051703357e-16 | as Chromium | |
| – | A percentage in `calc()` of a length is an error, like one alone ([the page](spec-issues/dommatrix-percentages.md)) | a SyntaxError for `translate(calc(1px + 1%))` | the same | takes it as 1px | |
| – | An infinite length in `calc()` is clamped to the range of the implementation (CSS Values 4 §10.10) | 33554428 for `translate(calc(infinity * 1px))` | 3.4028234663852886e+38 for `e` and for `f` | 3.4028234663852886e+38 | |

## Scalable Vector Graphics (SVG) 2

What the browsers do otherwise than the text of Oct 6 2026. Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2 ran the pages of `tests/profiles/svg/` on Dec 30 and 31 2026, and the scripts of `tests/operations/` on Dec 31, without a graphics card; in brackets is the page or the script and the name of its question. Where all three agree against the text there is a page, and an entry in [DIFFERENCES.md](../DIFFERENCES.md#pictures-and-geometry). No profile draws SVG yet, so the cases are still to be written.

| Case | What the text says | Chromium | Firefox | WebKit | Not yet here |
|---|---|---|---|---|---|
| – | `getBBox({ stroke: true })` has the stroke in the box, and `fill: false` leaves the fill out (§8.10; `svg2-behavior`, fill, stroke, markers, clipped) | the box of the fill for both | as the text says | the box of the fill for both | |
| – | An `image` that can't be read has the box of its attributes (§8.10; imageNo) | as the text says | 0, 0, 0, 0 | 0, 0, 0, 0 | |
| – | `getTotalLength` is there for each basic shape (§4.4.3; `rect{"width":10,"height":5}` and four more). For an element in no document that can't be computed it may throw | an InvalidStateError for an element in no document | as the text says | an InvalidStateError for an element in no document | |
| – | Points on the path itself are inside of it (§4.4.3; 0,0) | `isPointInFill` says no for an element in no document | as the text says | no for an element in no document | |
| – | `context-stroke` in a marker is the stroke of the element that has the marker (§13.2; context-fill of a marker) | as the text says | as the text says | black | |
| – | `context-fill` in a `use` is the fill of the `use` (§13.2; context-fill of a use) | as the text says | black | as the text says | |
| – | A gradient in `objectBoundingBox` units isn't rendered on a line, and the color behind `url()` counts (§8.11; gradient on a box without height) | as the text says | paints the gradient | as the text says | |
| – | A marker can be used whether an ancestor has `display: none` or not (§13.7.4; marker display none) | as the text says | isn't drawn | as the text says | |
| – | `#xywh=0,0,10,10` in the address of an `image` shows that part of the picture (§16.3.1; media fragment) | as the text says | shows the whole picture | as the text says | |
| – | The first color of a radial gradient is at the edge of the circle that `fr` gives (§14.2.3.1; radial fr) | as the text says | another color in the middle | as the text says | |
| – | A negative `r` is an error (§14.2.3.1; radial r < 0) | the last color everywhere | as if `r` wasn't given | the last color everywhere | |
| – | Style rules match the original where it stands, and not the `use` (§5.5.3; style of a use) | as the text says | as the text says | a rule for the ancestors of the original matches in the copy only | |
| – | `transform` applies to `svg` and `symbol` (§8.5; svg transform, symbol transform) | as the text says | as the text says | does nothing for either | |
| – | A `use` with `width="0"` draws nothing, and a negative width is ignored (§5.5; use without size) | draws neither | as the text says | draws both | |
| – | `getStartPositionOfChar` gives a character inside of a ligature the place of the glyph (§11.13.1; liga) | spreads the characters over the glyph | as the text says | spreads the characters over the glyph | |
| – | `white-space: pre` keeps line breaks, and `line-height` says how far apart the lines are (§11.6.1; `svg2-text`, white-space: pre, line-height) | shows a space for a break | as the text says | shows a space for a break | |
| – | `textPath` can name a basic shape (§11.8; `svg2-behavior`, shape) | places nothing | as the text says | as the text says | |
| – | `currentTranslate` of an `svg` that isn't the outermost one is read only (§5.13.2; `svg2-checks`, inner currentTranslate.x) | takes a new `x` | as the text says | takes a new `x` | |
| – | `SVGAElement` has `ping` and the members of an address (§16.4.1; SVGAElement.ping, SVGAElement.hash) | has `ping`, and no `hash`, `host`, `origin`, `pathname`, `protocol`, `search`, `username` | as the text says | has the members of an address, and no `ping` | |
| – | `checkIntersection`, `checkEnclosure`, `getIntersectionList` and `getEnclosureList` (§5.13.2) | has them | has none | has them | |
| – | `orient` of an `SVGMarkerElement` is a string (§13.12.1; SVGMarkerElement.orient) | has none | has none | has it | |
| – | `crossOrigin` of an `SVGScriptElement` (§15.10.1) | has none | has it | has it | |
| – | A box is in the coordinates of its element, and can be asked of a `rect` in a `pattern` (§8.10; `systems`, in a pattern) | as the text says | 0, 0, 0, 0 | as the text says | |
| – | `getCTM` goes from the coordinates of an element to those of the nearest viewport around it (§4.4.2; an svg inside: `x="5"`, and a `viewBox` that doubles) | 2, 0, 0, 2, 5, 0 for the inner `svg` itself | 1, 0, 0, 1, 0, 0 | as Chromium | |
| – | A closed subpath without a length has its caps with dashes too (§13.5.4, §13.5.6; `operations/strokes`, a closed point, dashed) | nothing is drawn | as the text says | as the text says | |
| – | A subpath without a length whose point is in a gap of the dashes has no dash and no caps (§13.5.6; a point in a gap) | has caps | as the text says | has caps | |
| – | With `pathLength="0"` “a value of zero scaled infinitely must remain zero”, so a dash of 0 stays a point (§9.6.1; pathLength of 0 and a dash of 0) | as the text says | the whole line is drawn | the whole line is drawn | |
| – | One dash over all of a closed subpath has caps and no join (§13.5.7, [point 7](spec-issues/svg-stroke-shape.md); a closed line with one dash, a dash over all of a closed line) | as the text says | has a join | as the text says | |
| – | Two dashes that meet where a subpath is closed keep their caps (§13.5.7, [point 7](spec-issues/svg-stroke-shape.md); wide dashes that meet at the start of a closed line, square) | have only a join there | as the text says | have only a join there | |
| – | A line without a length behind a `closepath` has caps (§13.5.4; closed, and a line without a length) | as the text says | has none | as the text says | |
| – | A stroke wider than its circle covers the middle (§13.5.7; a circle whose stroke is wider than it) | as the text says | leaves it open | as the text says | |
| – | `isPointInStroke` with a `stroke-width` of 0: there is no stroke (§4.4.3, §13.5.7; points on a stroke without a width) | *true* on the line, but not at its ends | as the text says | as Chromium | |
| – | Numbers of any size are numbers: a `rect` with `width="1e400"` fills everything to its right (§4.2.1; a number that is too large, in a rect) | as the text says | draws nothing | draws nothing | |
| – | The box of a path has every point that the path goes to, also a last `moveto` that draws nothing: `M7 8zM1 1` (§8.10; `operations/boxes`, the box of "M7 8zM1 1"). Here only what is drawn counts | 1, 1, 6, 7 | 1, 1, 6, 7 | 7, 8, 0, 0, as here | |
| – | A segment without a length counts for the box: `M7 8h0M1 1z`, `M1 1H5M8 8M20 20h0` (§8.10) | as the text says | only the lines with a length: 1, 1, 0, 0 and 1, 1, 4, 0 | as the text says | |
| – | “A `rect` element with a zero width or height still has a bounding box, with a positive value for the positive dimension” (§8.10; the box and the length of a rect with x="5" y="6" width="3", and of an ellipse and a circle) | as the text says | 0, 0, 0, 0 | 0, 0, 0, 0 | |
| – | `getBBox({ clipped: true })` cuts the box off at the clip (§8.10; a box clipped by a circle and four more) | the box of the fill | as the text says, but for the row below | the box of the fill | |
| – | What is left is the box of “the intersection of _box_ and the clipping path” (§8.10; a box clipped by a triangle): 4, 4, 2, 2 of a square of 6 at (4, 4) and a triangle that covers its corner | 4, 4, 6, 6 | 4, 4, 6, 6, with the triangle's box | 4, 4, 6, 6 | |
| – | An `overflow` that isn't `visible` cuts it off too (§8.10; a box of overflow that is hidden) | 1, 1, 9, 9 of a viewport of 3 by 3 | the same | the same | |
| – | `getBBox({ markers: true })` has the markers (§8.10; a box with its markers) | the box of the fill | as the text says | the box of the fill | |
| – | The boxes of `defs`, a hidden group and a `symbol`, by the example of §8.10 ([the page](spec-issues/box-of-a-hidden-container.md)) | that of the children for each | 0, 0, 0, 0 for each, and for a `rect` in a hidden group | 0, 0, 0, 0 for each | |
| – | `getPointAtLength(10)` of `M0 0H10M20 20V30` is the end of the first line (§4.4.3) | as the text says | 20, 20 | as the text says | |
| – | A `rect` or a `circle` without a size has a point at 0, where its path begins (§4.4.3; the point at 0 of \<circle cx="3" cy="4"/> and three more) | an InvalidStateError, unless one side has a length | an InvalidStateError | 0, 0 | |
| – | `getTotalLength` of an ellipse with radii of 3 and 2 is 15.8654 (§4.4.3) | 15.4627 | 15.8660 | 15.8678 | |
| – | `isPointInFill` says nothing of `display: none` (§4.4.3; a path without data, with data, hidden) | *false* | *true* | *false* | |
| – | A subpath that goes on behind a `closepath` has no vertex of its own at its start, so one marker stands there, turned half way between the line that closes and the one that goes on (§13.7.4; `operations/markers`, turned markers on "M3 3H7V7zV10" and "M3 6H9zH1") | turned half way between the line that closes and the closed subpath's first one | as the text says | as the text says | |
| – | A second `closepath` is a vertex, and so has a marker, also when a line follows (§13.7.4; turned markers on "M3 3H7V7zzV10") | as the text says | as the text says | the picture is that of one `closepath` | |
| – | Where a subpath is closed and a moveto follows, the marker is turned half way between the line that closes and the subpath's first one (§13.7.4; turned markers on "M3 3H7V7zM3 3V10") | as the text says | as the text says | in the direction of the line that closes | |
| – | A marker where the path turns back ([open points](open-points.md); a marker where "M2 6H8H2" turns back) | to the right of the way there, as here | the same | to its left | |
| – | “If there is no context element and these keywords are used, then no paint is applied” (§13.2; `operations/paints`, fill="context-fill") | as the text says | black | black | |
| – | `orientAngle` of a marker is the value of `orient` with its unit (§13.12.1; `operations/reflecting`, marker orient=".25turn") | 0 | as the text says | as the text says | |
| – | `orientType` of `orient="auto-start-reverse"` is 3 (§13.12.1) | 0 | as the text says | as the text says | |
| – | `setMatrix`, `createSVGTransformFromMatrix` and the methods of a list of transforms take what a matrix can be made from (§8.14; transforms that are set, a list of transforms that is changed) | a TypeError for a dictionary | as the text says | as the text says | |
| – | A point is written with a comma between its numbers (§4.3.5; points of a polygon) | `1 9` | as the text says: `1,9` | `1 9` | |
| – | A transform is written as CSS writes it, `translate(5, 6)`, and “omitting components when possible” (§4.3.5, CSS Transforms 1 §9; transforms that are set, a point and a transform of 0.3333333333333333) | `translate(5 6)`, `translate(0.333333 0)` | as the text says | as Chromium | |
| – | `consolidate()` leaves one `matrix` in the attribute (§8.14.2; a list of transforms that is changed) | the attribute stays as it was | as the text says | as the text says | |
| – | `convertToSpecifiedUnits` keeps the length (§4.5.2; a length that is set) | as the text says | 3e-22px of 0.36px | as the text says | |
| – | `ex` is the x-height of the font (CSS Values 4 §6.1.1; units of lengths). Here no element has a font yet, and it is half of the size | 8.576px of 16 | 9px | 9px | |
| – | `getIntersectionList` and `checkIntersection` have an element of which a part is in the rectangle (§5.13.2; `operations/pointers`, what a rectangle 2,2,1,1 meets) | as the text says | has neither | no, where the rectangle is inside of the element | |
| – | `getEnclosureList` and `checkEnclosure` have the elements that lie in the rectangle, a `use` where it is shown (§5.13.2; what a rectangle 0,0,5,5 has inside) | also a `use` that is shown outside of it | has neither | none | |
| – | `pointer-events` has the value `bounding-box` (§15.6; pointer-events: bounding-box, not filled) | as the text says | has it not | as the text says | |
| – | A `foreignObject` can be the target of a pointer (§15.5.1; a foreignObject) | as the text says | as the text says | the `svg` around it is | |

## CSS Masking 1

What the browsers do otherwise than the Candidate Recommendation Draft of Aug 5 2021. The same three ran `tests/profiles/svg/masks`, `masks-2` and `masks-3` on Dec 31 2026.

| Case | What the text says | Chromium | Firefox | WebKit | Not yet here |
|---|---|---|---|---|---|
| – | An image that can't be read is a layer of transparent black (§7.1; `masks-3`, wrong image, on a box of CSS) | such a layer is no mask | as the text says | as the text says | |
| – | A reference to no `mask` is a layer of transparent black (§7.1), so that a second layer masks alone; for a single one see [the page](spec-issues/mask-reference-to-nothing.md) (a mask and a wrong one) | as the text says | nothing masks | as the text says | |
| – | The same with the wrong layer first (a wrong one and a mask) | as the text says | nothing masks | nothing masks | |
| – | `mask-image` can be a CSS image on an element of SVG (§7.1; gradient) | as the text says | as the text says | draws the element without a mask | |
| – | `mask-clip` and `mask-origin` take `fill-box`, `stroke-box` and `view-box` (§7.5, §7.6; `newer-texts`) | as the text says | as the text says | takes `mask-clip: fill-box`, `mask-clip: view-box` and `mask-origin: stroke-box` for wrong | |
| – | With `mask-clip: no-clip` the painted content isn't clipped (§7.5; `masks-2`, no-clip) | keeps the outline | keeps the outline | cuts the outline off | |
| – | `mask-repeat`, `mask-position`, `mask-clip`, `mask-origin` and `mask-size` have no effect with a `mask` element (§7.9; mask element, position and size) | as the text says | as the text says | the box isn't drawn | |
| – | `mask-border` and its longhands (§8; `newer-texts`) | only as `-webkit-mask-box-image` | has none | has them, and `-webkit-mask-box-image` too | |
| – | A `clipPath` can be used also when an ancestor has `display: none` (§6.1; `masks`, in a hidden group) | clips | doesn't clip | clips | |
| – | `clip` “applies to elements which establish a new viewport” (appendix A; `operations/masks`, clip) | does nothing for an inner `svg` | as the text says | does nothing for an inner `svg` | |
| – | A basic shape as the `clip-path` of a `clipPath` is in the box of the element that is clipped, and cuts off (§5.1, §6.1; a clipPath that is clipped by a circle, by an inset, by a polygon) | as the text says | is in another box, and cuts off less | as Firefox | |
| – | `mask-mode: alpha` counts for a `mask` element too (§7.2; a mask by its alpha, as the element says) | as the text says | as the text says | nothing is drawn | |
| – | Two `mask` elements are two layers, put together by `mask-composite` (§7.8; `operations/effects`, masks by mask-image: url(#a), url(#b)) | as the text says | as the text says | only the first one masks | |
| – | A `use` of a group in a `clipPath`, beside a `rect` ([the page](spec-issues/clip-path-of-an-indirect-use.md); a clip by \<use href="#g"/>) | the `rect` clips, as here | nothing is drawn | the `rect` clips | |

## Filter Effects 1

What the browsers do otherwise than the Working Draft of Dec 18 2018. The same three ran `tests/profiles/svg/filters`, `filters-2` and `newer-texts` on Dec 30 and 31 2026.

| Case | What the text says | Chromium | Firefox | WebKit | Not yet here |
|---|---|---|---|---|---|
| – | A list with a reference to a filter that isn't there is ignored whole (§5; `filters`, url(#no) opacity(.5)) | applies the other functions | as the text says | the row below | |
| – | `filter` with functions applies to elements of SVG (§5; opacity(.4) and 22 more, in a picture) | as the text says | as the text says | leaves the element as it was | |
| – | `edgeMode` of `feGaussianBlur` (§9.14; `newer-texts`, feGaussianBlur) | has none | has none | has it | |
| – | `crossOrigin` of an `SVGFEImageElement` (appendix B; feImage) | has none | has it | has none | |
| – | A negative `stdDeviation` has no effect: the result is the input (§9.14; `filters`, blur -1) | as the text says | as the text says | shows nothing | |
| – | With `edgeMode="none"` the pixels behind the edge of the input are transparent (§9.9; convolve edge none) | they have the color of the picture | as the text says | as the text says | |
| – | An `order` that isn't an integer is truncated (§9.9; `order="1.9"`) | as the text says | transparent | as the text says | |
| – | A kernel of the wrong length lets the picture through (§9.9; `order="3" kernelMatrix="1 2"`) | transparent | transparent | as the text says | |
| – | No light goes outside of the cone of a `feSpotLight` (§11.4; `filters-2`, cone of 0) | an angle of 0 is none | as the text says | an angle of 0 is none | |
| – | `lighter` of `feComposite` is the sum of both pictures (§9.8; `filters`, composite lighter) | as the text says: 175, 125, 138, 255 | 125, 100, 124, 191, and nothing where one of the two is alone | as the text says | |
| – | `StrokePaint` is the paint of the stroke, and an element without a stroke has none (§9.2; `newer-texts`, StrokePaint) | gives the element's own picture | as the text says | gives the element's own picture | |
| – | `FillPaint` is the paint of the fill without an end (§9.2; `operations/filters`, the paint of the fill) | gives the element's own picture | as the text says | gives the element's own picture | |
| – | `feOffset` by half a pixel gives each pixel a half of two others (§9.18; feOffset by a half) | the same, without the last column | moves by a whole pixel | the same | |
| – | `edgeMode="wrap"` takes the pixels from the other side (§9.9; feConvolveMatrix wrap) | as the text says | takes transparent black | as the text says | |
| – | `edgeMode` of a blur (§9.14; feGaussianBlur duplicate, wrap) | blurs as without it | blurs as without it | doesn't blur | |
| – | `kernelUnitLength` is the distance of two values of the kernel (§9.9, §9.10; feConvolveMatrix with units, feDiffuseLighting with units) | does nothing | works on a smaller picture and draws that larger, pixel by pixel, where the text recommends to interpolate | does nothing | |
| – | `feColorMatrix` with a wrong number of values “acts as a pass through filter” (§9.6; feColorMatrix with too few values) | as the text says | as the text says | transparent black | |
| – | “References to non-existent results will be treated as if no result was specified” (§9.2; an input that is not there) | as the text says | as the text says | transparent black | |
| – | An `in2=""` names no result either, so the one before counts (§9.2; feDisplacementMap) | as the text says | as the text says | another map | |
| – | `feMorphology` finds the edge of a flood at the edge of its region (§9.13, §9.17; feMorphology of a flood) | as the text says | as the text says | finds none | |
| – | The subregion of a primitive cuts its result off, and the filter region its input (§9.4), so it sees what lies beside its subregion (`operations/effects`, a tile of a dilated paint, of an eroded paint) | as the text says | as the text says | sees only what lies in its subregion | |
| – | The rectangle of `feMorphology` is twice the radius wide (§9.17), and a pixel is in it or not (`operations/effects`, feMorphology dilate 0.4, 0.6, 1.4 and 1.5) | the radius is 0, 1, 1 and 2, as here | 1, 1, 2 and 2 | 0, 0, 1 and 1 | |
| – | `specularExponent` of `feSpecularLighting` is any number (§9.19; feSpecularLighting with 0, 0.5 and 200) | 1 for the first two, and lighter than the formula for the last one | no light for any of them | as Chromium | |
| – | `specularExponent` of a spot light is any number (§9.10; feSpotLight with 0.5) | 1 | as the text says | 1 | |
| – | A light at the corner of the picture has the table's normal for corners (§9.10; feDiffuseLighting, none, and the three lights) | another one | another one | as the text says | |
| – | `feTurbulence` calls the noise at “the point” of a pixel ([open points](open-points.md); feTurbulence) | at its middle | at its corner, as here | at its middle | |
| – | `feImage` of an element of the document shows it as a `use` would (§9.15, [the page](spec-issues/feimage-of-an-element.md); `operations/effects`, a filter by an element of the document) | as the text says | nothing, unless the element is rendered itself | the same, without the element's `transform` | |
| – | A filter whose region has no width is for nothing, and the element isn't drawn (§8; a region without a width) | as here | paints the first column of each row | as here | |
| – | A filter in units of the box “will be ignored” for a line without a height (SVG 2 §8.11; a filter on a line, in units of its box) | the line isn't drawn | as the text says | the line isn't drawn | |
| – | `setStdDeviation` of an `SVGFEDropShadowElement` sets the attribute (interface SVGFEDropShadowElement; SVGFEDropShadowElement.setStdDeviation) | does nothing | as the text says | does nothing | |
| – | `filter()` is an image (§12) | has none | has none | has it | |
| – | Two filters are added by putting one list behind the other (§14.2; `filters-2`, blur(1px) with url(#a)) | only the second one stays when one has a `url()` | as the text says | as the text says | |

## Filter Effects 2

`tests/profiles/svg/backdrop` asks for `backdrop-filter` inside of a picture only, on Dec 30 2026. There the three engines filter nothing in nearly all of its cases, for boxes of HTML too, so it says nothing of a page. What it does show: WebKit has the property as `-webkit-backdrop-filter` too, and the other two don't.

## Compositing and Blending 1

What the browsers do otherwise than the Candidate Recommendation Draft of March 21 2024. The same three ran `tests/profiles/svg/blending` on Dec 31 2026.

| Case | What the text says | Chromium | Firefox | WebKit | Not yet here |
|---|---|---|---|---|---|
| – | A canvas has the blend modes and the operators of §9.1, without `plus-lighter` and `plus-darker` (§4; canvas plus-lighter, canvas plus-darker) | as the text says | as the text says | takes both | |
| – | `mix-blend-mode` has the blend modes (§3.4.1). `plus-lighter`, which is of Compositing 2, all three take; `plus-darker` is of no text | as the text says | as the text says | takes `plus-darker` | |
| – | `background-blend-mode` has the same ones (§3.4.3; `newer-texts`) | refuses `plus-lighter` | takes `plus-lighter` | refuses `plus-lighter` | |
| – | In SVG a 3D transform isolates a group (§3.3; 3d transform) | doesn't | as the text says | doesn't | |
| – | In SVG a 2D transform must not (§3.3; transform) | as the text says | isolates | as the text says | |
| – | In SVG a filter isolates a group (§3.3; filter) | as the text says | as the text says | doesn't | |
| – | In SVG masking isolates a group (§3.3; mask, a gradient as the `mask-image` of a `g`) | as the text says | draws nothing of the group | as the text says | |
| – | `plus-lighter` adds both, each with its opacity (Compositing 2, “Plus-lighter”; `operations/blending`, plus-lighter) | as the text says | as the text says | white, where the text has 0, 136, 255 | |

## CSS Color 4

What the browsers do otherwise than the Candidate Recommendation Draft of Dec 17 2026. The same three ran `tests/profiles/svg/colors` and `colors-2` on Dec 31 2026.

| Case | What the text says | Chromium | Firefox | WebKit | Not yet here |
|---|---|---|---|---|---|
| – | `rgb(none 50% 0)` is written as `color(srgb none 0.5 0)`, so that the missing component stays (§16.2.2; `colors-2`) | as the text says | `rgb(0, 128, 0)` | as the text says | |
| – | HTML's own form is for colors of sRGB, and `fillStyle` gives any other one as CSS writes it (§16.2.1; `colors`, on a canvas) | as the text says | `#893bc6` for `color(display-p3 .5 .25 .75)` | as the text says | |
| – | An `hsl()` and an `rgb()` of one color are equivalent (§12; equivalent, hsl and rgb). The page asks by a style query, and whether that has to compare by §12 nobody has looked up | a style query says no | says yes | says yes | |
| – | Colors of two spaces are equivalent when their Oklab is (§12; lab and lch, p3 and srgb), asked in the same way | says no | says yes | says no | |
| – | A color that was written with `none` isn't interpolated in sRGB (§13.3; animated, hsl(none 100% 50%) to blue) | as the text says | in sRGB | in sRGB | |
| – | A missing chroma is carried over from `lab(50 none none)` to `lch`, as a and b are an analogous set of it (§13.4; color-mix, in lch: lab(50 none none), lch(50 30 90)) | as the text says | carries over the hue only | as the text says | |
| – | The same for two polar spaces: an `oklch()` keeps its own chroma (§13.4; in lch: oklch(.5 .1 none), lch(70 40 90)) | as the text says | as the text says | takes 12 for the chroma and not 35 | |
| – | A hue of `calc(infinity * 1deg)` is 0 when it is computed (§4.3; `oklch(.5 .1 calc(infinity * 1deg))`) | as the text says | `calc(NaN)` | as the text says | |
| – | `calc()` stays in a declared `lab()` or `color()`, since only colors of sRGB give it up (§16; `colors-2`, `lab(calc(20 + 30) 0 0)`) | as the text says | computes it | as the text says | |
| – | `hsl(none 150% 50%)` keeps its saturation, which only the lower end clamps (§7; `colors-2`) | as the text says | 100% | as the text says | |
| – | A saturation is clamped at 0% only, so `hsl(700 200% 50%)` is `rgb(255, 0, 43)` (§7, §7.1; `colors`) | `rgb(255, 0, 85)`, as with 100% | `rgb(255, 0, 85)` | as the text says | |
| – | `color(rec2020 …)` has a gamma of 2.4 (§10.8), which makes 139, 30, 196 of `color(rec2020 .5 .25 .75)` (on a canvas) | 158, 64, 206 | 158, 64, 206 | as the text says | |
| – | `AccentColor` takes its value from `accent-color` (§6.2; `colors-2`, accent-color) | as the text says | stays the same | as the text says | |
| – | An opacity below 1 makes an `rgba()` (§16.2.2; `operations/colors`, rgb with spaces: `rgb(1.5 2.5 3.5 / 0.999)`) | `rgb(2, 3, 4)` | as the text says, with the opacity as 1 | `rgb(2, 3, 4)` | |
| – | Red and blue have no green in `a98-rgb` (§10.6; red and blue in a98-rgb) | −0.00755 | −0.000185 | −0.000185 | |
| – | Three missing components of `rgb()` are “carried forward” to `oklab`, as all of a set is missing, and take the values of the other color (§13.4; rgb(none none none / 50%) and oklab(.5 .1 .1) in oklab) | as the text says | two thirds of them, as from black | as the text says | |

## SVG 1.1

What the browsers still have of what SVG 2 left out. The same three ran `tests/profiles/svg/svg-1.1`, `svg-fonts`, `svg-fonts-2` and the four pages `old-…` on Dec 30 and 31 2026.

| Case | What the text says | Chromium | Firefox | WebKit | Not yet here |
|---|---|---|---|---|---|
| – | Fonts made of `font` and `glyph` (§20) | has none | has none | has them, with the rows below | |
| – | The first `glyph` that fits is taken (§20; `svg-fonts`, a before ab: ab, a, aab) | – | – | a longer one wins over an earlier one | |
| – | `lang` and `orientation` of a `glyph` choose it (§20; lang de, orientation v and h) | – | – | neither is looked at | |
| – | An advance is any number (§20; advances) | – | – | a fraction is cut off, and a negative one is 0 | |
| – | The children of a `glyph` are drawn (§20; children) | – | – | only its `d` is | |
| – | `vkern`, `vert-adv-y`, `unicode-range` and `font-size` (§20) | – | – | do nothing | |
| – | `tref` shows the text that it names (§10.6) | shows nothing | shows nothing | as the text says | |
| – | `glyph-orientation-vertical` (§10.7.3) | has none | has none | has it | |
| – | `currentView` of an `svg` (§5.11.2) | has none | has none | has it | |
| – | `color-rendering` (§11.7.2) | has it | has none | has none | |
| – | The address of a picture can end in `#svgView(viewBox(0,0,2,2);transform(translate(9)))`, and both count (§17.3.2; `old-files`) | as the text says | leaves out the `transform` | not asked | |
| – | `#svgView(viewTarget(r);viewBox(0,0,2,2))` shows the part (§17.3.2; `old-files-again`) | as the text says | takes the whole for wrong | as the text says | |
| – | `zoomAndPan` of an `svg` can't be set to 0 (§4.5.29; `svg-fonts`, set to 0) | takes 0, and writes `disable` | a RangeError | a NoModificationAllowedError, also for 1 and 2 | |

## SVG Animations 2, SMIL Animation

What the browsers do otherwise than the text of Dec 14 2026 and the Recommendation of Sep 4 2001, whose sections are given with “SMIL”. The same three ran `tests/profiles/svg/animations` and `paced` on Dec 31 2026.

| Case | What the text says | Chromium | Firefox | WebKit | Not yet here |
|---|---|---|---|---|---|
| – | `1.s` and `1e0s` are no clock values, so the animation never begins (SMIL §3.2.1; clock) | takes both | as the text says | takes both | |
| – | White space can stand around the sign: `+ 1s`, `-  1s` (SMIL §3.2.1; clock) | takes neither | as the text says | takes neither | |
| – | A click while the animation runs begins it again (SMIL §3.6.4; begin twice) | as the text says | goes on as begun by the first | as the text says | |
| – | With `restart="never"` it doesn't (SMIL §3.3.7; begin twice, never) | as the text says | as the text says | begins again | |
| – | With `begin="click" end="click" restart="whenNotActive"` a second click ends it (SMIL §3.6.4; begin and end click, which goes back to the first click then) | begins at the second click | goes on after the second click | isn't there any more | |
| – | `restart` counts for a list of times too (SMIL §3.3.7; restart never, restart whenNotActive) | as the text says | as the text says | begins again with every time | |
| – | `min="3s"` with `dur="2s"` leaves the frozen value or none after the duration (SMIL §3.3.3; min 3s) | goes back to 0 for one second | as the text says | goes back to 0 for one second | |
| – | `repeatDur="5s"` without `dur` ends the animation after 5 seconds (SMIL §3.3.1; repeatDur without dur) | goes on for ever | as the text says | goes on for ever | |
| – | `getStartTime()` behind the only interval throws (interface `SVGAnimationElement`; getStartTime after) | as the text says | as the text says | 0 | |
| – | `beginElementAt(-1)` begins one second ago (the same interface) | nothing is animated then | as the text says | nothing is animated then | |
| – | `beginEvent`, `endEvent` and `repeatEvent` are `TimeEvent`s (interface `TimeEvent`; events) | they are `Event`s | as the text says | they are `Event`s | |
| – | A script that writes the base value below an animation with `by` changes the value at once (SVG, `DOMAnimationExample`; base changed) | the sum with the value before | as the text says | the new base value alone | |
| – | A paced motion doesn't look at `keyTimes` (motion keyPoints paced) | moves by `keyTimes` and `keyPoints` | as the text says | moves by `keyTimes` and `keyPoints` | |
| – | With `calcMode="linear"` each part of a motion's path between two vertices has the same share of the time (SMIL §3.2.3; motion path linear) | goes at one speed over the whole path | as the text says | goes at one speed over the whole path | |
| – | With `calcMode="discrete"` a motion is at one vertex after the other (SMIL §3.2.3; motion path discrete) | as the text says | as the text says | goes at one speed over the whole path | |
| – | A wrong `calcMode` is as if it wasn't given (SVG 2 §4.2; calcMode wrong) | as the text says | turns the animation off | as the text says | |
| – | `calcMode="spline"` without `keySplines` has an error, and does nothing (SMIL §3.2.3; spline without) | as the text says | goes on in a straight line | as the text says | |
| – | `mpath` overrides the attribute `path`, and what one to nothing does isn't said (motion mpath nowhere) | the attribute counts | nothing moves | the attribute counts | |
| – | Whether an element with `display: none` is animated for scripts isn't said (display none) | it is | it keeps its base value | it is | |

## SVG Paths

What the browsers do otherwise than the Working Draft of July 9 2015: `getPathData`, `setPathData` and `getPathSegmentAtLength` (§7) are in Firefox 162.0.2 only. Its segments are objects of an interface and not dictionaries. Seen on Dec 30 and 31 2026 with `tests/profiles/svg/path-data` and `newer-texts`.

## WebAssembly, its text format

What its two parsers do otherwise than the core specification, or than each other: the reference interpreter at the commit of the W3C draft of Dec 11 2026, and the shell of SpiderMonkey 162.0.2. V8 and JavaScriptCore have no such parser. The specification is meant with its corrections ([DIFFERENCES.md](../DIFFERENCES.md#webassembly)), and the generated Lean does as it says. All seen on Dec 29 2026; the programs come with the runner of the core suite (spec 016 FR8).

| What | What the specification says | Reference interpreter | SpiderMonkey |
|---|---|---|---|
| A plus sign before an integer that needs its highest bit: `(i32.const +4294967295)` | refuses it: a number with a sign is below 2^31 | reads it | reads it |
| Two parameters of one name where there is no body: `(tag (param $x i32) (param $x i32))`, or the same in an import | refuses it: “the parameters do not contain duplicate identifiers” | reads it | reads it |
| A local with a name in a function whose type is not there, or is no function type: `(func (type 4) (local $x i32))` | refuses it: nothing says which index the local has | refuses it | reads it, and it is not valid |
| An operand that is not folded: `(drop i32.const 0)` | the grammar derives it, and the prose has only “nested folded instructions” | refuses it | reads it |
| A segment of functions inside of a table: `(table funcref (elem $f))` | its type is `(ref func)` | that of the table | `(ref func)` |
| An annotation in which another one has an empty id, `(@x (@""))`, or in which a dollar sign has no name after it, `(@x $)` and `(@x $"")` | reads them | refuses them | reads them |
| An annotation with an id in quotation marks and no space after it: `(@"x"y)` | reads it | reads it | refuses it |
| A text with nothing in it | a module without anything | the same | refuses it |

## WebAssembly, its binary format

What the engines do otherwise than the core specification at the commit of the W3C draft of Dec 11 2026: V8 in Node 26.15.1, SpiderMonkey 162.0.2 and JavaScriptCore 331672, all seen on Dec 30 2026. The first three rows are all that 1,100,000 modules showed that an engine takes and the grammar doesn't, but for shared memories, which are a proposal: 840,000 made by chance, and 260,000 valid ones with one change. No profile reads modules yet.

| Case | What the specification says | What they do | Not yet here |
|---|---|---|---|
| `wasm/attribute-in-two-bytes` | the attribute of a tag is the byte `0x00` (`Btagtype`) | V8 and SpiderMonkey read a number there, so they take `80 00` too | `v8`, `spidermonkey`, `javascriptcore` |
| `wasm/heap-type-in-two-bytes` | an abstract heap type is one byte (`Babsheaptype`) | V8 and JavaScriptCore read a number with a sign in `ref.null` and take `f0 7f` for `70`. In the type of a global all three refuse it | `v8`, `spidermonkey`, `javascriptcore` |
| `wasm/elements-that-are-numbers` | the elements of a segment have a reference type (`Belem`) | V8 takes a passive or declarative segment of type `i32`, also with elements in it | `v8`, `spidermonkey`, `javascriptcore` |
| `wasm/bodies-checked-at-the-call` | “compile a WebAssembly module” decodes and validates the whole module, and `new WebAssembly.Module` throws a CompileError if that fails (JS API). The appendix of the core specification lets an implementation validate a function at its first call, which then is a trap; it says nothing like that of decoding | JavaScriptCore's constructor takes a module with a body that is no code or not valid, and each call throws a CompileError. Its `validate` answers at once | `v8`, `spidermonkey`, `javascriptcore` |
| `wasm/legacy-exceptions-beside-others` | a module with a legacy exception instruction has nothing in its bytes that came after release 3.0 (the document on legacy exceptions, `binary.rst`, Modules), and is not valid with `try_table`, `throw_ref` or a reference to an exception (`valid.rst`, Modules) | all three take an atomic instruction and a shared memory beside `try`; SpiderMonkey takes `try_table` too. Seen on Dec 31 2026 | `v8`, `spidermonkey`, `javascriptcore` |
| `wasm/br-on-non-null-without-a-reference` | `br_on_non_null` is valid for a label whose last type is a reference, also in code that is never reached (`Instr_ok/br_on_non_null`) | V8 and JavaScriptCore take one whose label has no types at all, and its branch leaves the reference behind. In code that is never reached and has no operand for it all three take a label with a number, too. Seen on Dec 31 2026 | `v8`, `spidermonkey`, `javascriptcore` |
| `wasm/br-on-cast-without-a-reference` | `br_on_cast` and `br_on_cast_fail` are valid for a label whose last type is a reference that what they hand on fits (`Instr_ok/br_on_cast`, `Instr_ok/br_on_cast_fail`) | JavaScriptCore takes both for a label that has no types at all. V8 and SpiderMonkey refuse them. Seen on Dec 31 2026 | `v8`, `spidermonkey`, `javascriptcore` |
| `wasm/unreachable-code-that-is-not-valid` | code behind `unreachable`, a branch or `return` is checked like any other, with operands of every type where the stack is empty (“Validation Algorithm”, and the core suite's `unreached-invalid.wast`); a block behind it begins with an empty stack of its own. In a block that is no `if` there is no `else`, and no `catch` in one that is no `try` (`Binstr`) | JavaScriptCore's `validate` and constructor take `i64.const 0`, `i32.add` there, and `br_on_cast` to a label with a number. They look at no types at all in a block that is never reached, and take an `else`, a `catch`, a `catch_all` and a `delegate` in one that has no place for them. V8 and SpiderMonkey refuse all of this. Seen on Dec 31 2026 | `v8`, `spidermonkey`, `javascriptcore` |
| `wasm/labels-of-legacy-exceptions` | `delegate` can have any label, and `rethrow` any label of a catch, wherever they stand (the document on legacy exceptions, `valid.rst`); the core suite's `try_delegate.wast` has a `delegate` to a block and one to a catch | JavaScriptCore refuses a `delegate` that is reached and has the label of a block, a loop, an `if` or a catch, and one that is never reached, if none of the blocks around it is. It refuses a `rethrow` in a block that is never reached, unless the block of that number among the reached ones is a catch: it does not count the others. V8 and SpiderMonkey take all of them. Seen on Dec 31 2026 | `v8`, `spidermonkey`, `javascriptcore` |
| `wasm/operands-that-are-cut-off` | `WebAssembly.validate` returns *false* for bytes that are no module (JavaScript Interface, WebAssembly Namespace, `validate`), and the constructor of `Module` throws a CompileError | SpiderMonkey's `validate` throws the String `out of memory`, which is no Error, where the second operand of `memory.init`, `memory.copy`, `table.init`, `table.copy` or `array.new_fixed`, or the first one of the two copies, is cut off or has too many bytes. Its constructor throws an InternalError with these words. Seen on Dec 31 2026 | `v8`, `spidermonkey`, `javascriptcore` |

## WebAssembly, its relaxed vector operations

What the engines do otherwise than the core specification at the commit of the W3C draft of Dec 11 2026: V8 in Node 26.15.1, SpiderMonkey 162.0.2 and JavaScriptCore 331672. All was seen on x86-64 only, on Dec 29 2026. What the specification leaves open, and what each engine does there, is in [open-points.md](open-points.md#webassembly). Nothing here runs WebAssembly yet, so no profile does any of this (spec 016 FR3).

| Case | What the specification says | What they do | Not yet here |
|---|---|---|---|
| `wasm/relaxed-laneselect` | either each bit of the mask chooses for its bit, or the highest bit of a lane's mask for the whole lane (`irelaxed_laneselect`, in the prose, the formula and the source) | in lanes of 16 bits all three let the highest bit of each byte choose for that byte. The core suite allows this there, with the words “special case for i16x8 to allow pblendvb”. In lanes of 32 and 64 bits SpiderMonkey and JavaScriptCore do the same, and V8 takes the highest bit of the lane; the suite has no mask that would show it | `v8`, `spidermonkey`, `javascriptcore` |
| `wasm/relaxed-trunc-later` | for a NaN and a number out of range, what `trunc_sat` gives or any number; whether two calls can give two is open: by the notes of the text they can, by an editor's answer in [#2269](https://github.com/WebAssembly/spec/issues/2269) they can't ([wasm-relaxed-truncation](spec-issues/wasm-relaxed-truncation.md)). So this departs by the second reading only | JavaScriptCore gives what `trunc_sat` gives once it has compiled the function, and another number before | `v8`, `spidermonkey`, `javascriptcore` |
| `wasm/relaxed-laneselect-later` | “parameters are constant during the execution of any given program” | JavaScriptCore chooses by the bytes of the mask at first, and bit by bit once it has compiled the function: after 7 calls in one module of the comparison, and after 42 to 1,273 where one function alone is called | `v8`, `spidermonkey`, `javascriptcore` |

## WebAssembly JavaScript Interface

What the engines do otherwise than the JavaScript Interface of the W3C draft of Dec 11 2026: V8 in Node 26.15.1, SpiderMonkey 162.0.2 and JavaScriptCore 331672, seen on Dec 30 2026 where a row has no other day. No profile runs WebAssembly from a program yet.

| Case | What the specification says | What they do | Not yet here |
|---|---|---|---|
| `wasm/names-of-functions` | the name of an Exported Function is its index; for a function of the host, how many functions were imported before it (§5.6). A builtin has no index in the text ([wasm-js-index-of-a-builtin](spec-issues/wasm-js-index-of-a-builtin.md)), and here it is the place in its set | V8 gives a builtin its place among the imports of the module. JavaScriptCore has the empty String for functions of the host and for builtins | `v8`, `spidermonkey`, `javascriptcore` |
| `wasm/names-of-builtin-sets` | the set of the String builtins is called `js/string`, and `js-string` “for backwards compatibility” (§6.1); a name that is there twice makes a module invalid | all three know `js-string` only. With a name twice V8 takes a module that is valid otherwise, and SpiderMonkey throws a TypeError, also from `validate` | `v8`, `spidermonkey`, `javascriptcore` |
| `wasm/strings-without-an-import-object` | a TypeError for a module with imports and no import object, whatever the imports are (§5, “read the imports”, step 1) | V8 does not ask for one when all imports are strings | `v8`, `spidermonkey`, `javascriptcore` |
| `wasm/large-tables` | a module with a table of more than 10,000,000 entries is rejected with a CompileError (§8). The constructor of `Table` throws a RangeError when the allocation fails (§5.4), and §8 has a RuntimeError for the same limit “during runtime”; the suite wants the RangeError | SpiderMonkey and JavaScriptCore take the module, and the instance is a RuntimeError in one and a LinkError in the other. SpiderMonkey's constructor of `Table` throws a RuntimeError | `v8`, `spidermonkey`, `javascriptcore` |
| `wasm/large-memories` | a module may declare a 64-bit memory of up to 2^37 - 1 pages, and one of more than 262,144 “during runtime” is a RuntimeError (§8). The constructor of `Memory` and `grow` throw a RangeError when the allocation fails (§5.3) | V8 refuses a module with a memory of 262,145 pages: `validate` says *false*, and the constructor of `Module` throws a CompileError. SpiderMonkey and JavaScriptCore take the module, and the instance is a RuntimeError in one and a RangeError in the other. SpiderMonkey's constructor of `Memory` throws a RuntimeError. Seen on Dec 31 2026 | `v8`, `spidermonkey`, `javascriptcore` |
| `wasm/object-for-a-funcref` | “If this operation throws a `TypeError`, catch it, and throw a `LinkError` exception” when a value is made of an import for a global (§5) | SpiderMonkey throws the TypeError | `v8`, `spidermonkey`, `javascriptcore` |
| `wasm/globals-without-a-javascript-value` | a value that is no `Global` is a LinkError for a global of type `v128` (§5, “read the imports”, step 6.6.2.3). For `exnref` and `(ref exn)` the text stops at an assertion, and here it is a LinkError too ([wasm-js-exnref-imports](spec-issues/wasm-js-exnref-imports.md)) | SpiderMonkey throws a TypeError for all three, except for `v128` from *null*. Seen on Dec 31 2026 | `v8`, `spidermonkey`, `javascriptcore` |
| `wasm/lengths-of-functions` | the `length` of a function is how many arguments it needs (Web IDL §3.7.1, §3.7.7): 2 for `Exception`, 1 for `Table.prototype.set` | SpiderMonkey has 1 and 2 | `v8`, `spidermonkey`, `javascriptcore` |
| `wasm/order-of-the-namespace` | the properties of `WebAssembly` come in the order that Web IDL §3.13 makes them: operations, `JSTag`, the interfaces and the error objects | each engine has an order of its own, and SpiderMonkey a function `toSource` | `v8`, `spidermonkey`, `javascriptcore` |
| `wasm/buffers-of-shared-memories` | the buffer of a shared memory is frozen, growing by no page makes another one of fixed length, and `toFixedLengthBuffer` gives back one that is as long as the memory (the threads proposal, JavaScript API, Memories, 3, 6, 8 and 12) | SpiderMonkey freezes none. SpiderMonkey and JavaScriptCore keep the object when no page is added. JavaScriptCore's `toFixedLengthBuffer` gives back one that is too short after the memory grew through a buffer that it had before. Seen on Dec 31 2026 | `v8`, `spidermonkey`, `javascriptcore` |
| `wasm/promising-and-suspending` | `WebAssembly.promising` makes a built-in function with the length 1 and no name, of any function that a module exports (WebAssembly's proposal for JavaScript Promise Integration, `document/js-api/index.bs`, JavaScript Promise Integration, 15). `Suspending` takes any function (18), and its object has the prototype of the new target and the class string `WebAssembly.Suspending` (Web IDL §3.7.1, §3.7.3) | V8 gives the function the length and the name of what it calls, makes one of a function that `promising` has made, and refuses an exported function for `Suspending`. SpiderMonkey's function has the length 0. JavaScriptCore's is called `WebAssembly.promising`, `Suspending` is called `WebAssembly.Suspending` there, and `promising` itself has the length 0. In V8 and JavaScriptCore an instance of a class that extends `Suspending` lacks the prototype of that class, and only V8 has the class string. Seen on Dec 31 2026 | `v8`, `spidermonkey`, `javascriptcore` |
| `wasm/waiting-for-a-promise` | an argument that cannot be converted rejects the promise, and a result that is a promise is waited for (the same, 17). Any suspending function can wait in a call that `promising` has begun, and without one a `SuspendError` comes before anything else. A promise that is waited for is asked twice for its `constructor`, by PromiseResolve and by Await (19) | V8 throws what the conversion of an argument throws, and fulfills the promise with a promise. V8 and SpiderMonkey ask once for `constructor`, and JavaScriptCore not at all. JavaScriptCore does not wait where `promising` was given the import itself, and calls the function before its `SuspendError` where JavaScript stands in between. For a `v128`, V8 and JavaScriptCore throw the TypeError before the `SuspendError`, and SpiderMonkey calls the function first when it is a result. Seen on Dec 31 2026 | `v8`, `spidermonkey`, `javascriptcore` |
| – | the arguments of a call are converted before its steps (Web IDL §3.7.1, §3.7.7), so `new WebAssembly.Module()` is a TypeError, whatever a page's policy says about WebAssembly | where the policy lets nothing be compiled, Chromium, Firefox and WebKit throw its CompileError first, for `Module`, `compile` and `compileStreaming` without an argument. For a second argument that is no object, `instantiate` is a TypeError in Chromium and Firefox, and `instantiateStreaming` in Chromium. Seen on Dec 31 2026 in the three browsers. A case needs a page with a policy | `v8`, `spidermonkey`, `javascriptcore` |
| – | each policy that does not let WebAssembly be compiled is reported, with `wasm-eval` as its `blockedURI`, whether it blocks or only reports (Content Security Policy Level 3, §4.5.1, step 3.3) | WebKit reports none. Chromium and Firefox report one for each call. Seen on Dec 31 2026 in the three browsers. A case needs a page with a policy | `javascriptcore` |

## WebAssembly modules as ECMAScript modules

What Node 26.15.1 and JavaScriptCore 331672 do otherwise than WebAssembly's proposal for ECMAScript modules at its commit of Dec 16 2026 (`document/js-api/index.bs`, Integration with ECMAScript modules; the steps are those of ExecuteModule where no other algorithm is named). Both load such modules without a flag. The shell of SpiderMonkey 162.0.2 reads their bytes as JavaScript, also with its flag, and Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413 load none. All seen on Dec 31 2026. No profile loads one yet, and a case needs several files.

| Case | What the specification says | What they do | Not yet here |
|---|---|---|---|
| – | the binding of an exported mutable global always has the value that the global has now (step 14.3.6.2) | Node keeps the one that it had when the module had run | `v8`, `javascriptcore` |
| – | the binding of an exported global of type `v128` stays uninitialized, so reading it is a ReferenceError (step 14.3.5) | Node gives `undefined` | `v8`, `javascriptcore` |
| – | a name that the other module does not have, or has twice, is a SyntaxError when the modules are linked (InitializeEnvironment, step 2.3) | Node links them and takes `undefined` for the value: a LinkError for a function, and no error for a global of type `externref` | `v8`, `javascriptcore` |
| – | an import from a WebAssembly module that has not run yet is a LinkError (step 9.8.1) | a ReferenceError in Node | `v8`, `javascriptcore` |
| – | with `export { g } from './a.wasm'` between two WebAssembly modules, the second gets the global itself (steps 9.3 to 9.8) | Node gives it the value, so that a mutable one is a LinkError | `v8`, `javascriptcore` |
| – | each import is read and checked before the next one, and a binding of JavaScript without a value yet is a ReferenceError (steps 9 and 9.9.2) | Node reads all values first, so its ReferenceError comes before the LinkError of an import in front of it. In JavaScriptCore the binding without a value is a LinkError | `v8`, `javascriptcore` |
| – | an import whose name stands for a namespace, `export * as ns from …`, gets the namespace object (step 9.7) | `undefined` in JavaScriptCore | `v8`, `javascriptcore` |
| – | `import(source)` with a `Module` object loads the module that it is the source of (HostGetModuleSourceModuleRecord) | Node looks for a package with the name `[object WebAssembly.Module]`. JavaScriptCore has no source phase | `v8`, `javascriptcore` |
| – | `WebAssembly.namespaceInstance` gives the instance behind a namespace (The WebAssembly Namespace) | neither has it | `v8`, `javascriptcore` |

## Khronos Data Format Specification

How the browsers round what a shader reads from a compressed texture. The text defines every number (its sources at commit abe23d00 of Dec 29 2026 are read), and in some places several ([open points](open-points.md#khronos-data-format-specification)); these are others. Chromium 159.0.8154.112 and Firefox 162.0.2 were run with WebGPU on SwiftShader, which decodes the blocks for both, on Dec 31 2026: neither has a GPU here, and with one it is the GPU that rounds. WebKit's build for Linux has no WebGPU. `cargo xtask differential shaders/blocks` counts a number as known only if it is a whole number of the steps that a row names, and near enough to the text's.

| Case | What the text says | What both do | Not yet here |
|---|---|---|---|
| `khronos/bits-of-bc1-to-bc5` | the 5 or 6 bits of an endpoint are a number of 31 or 63, a signed byte one of 127 with -1 for -128, and what is between two endpoints is worked out with these numbers (§18.1, §19.1, §19.2) | the endpoints are 8 bits first, -128 stays -128, and what is between them is cut to 8 bits: up to 1.4 steps of 255 away, or 1.72 of 127 | `chromium`, `firefox` |
| `khronos/division-by-255` | 8 bits are a number “by multiplying by 1/255” (§20.1): the nearest number of `f32` | the number is multiplied with the nearest `f32` to 1/255, so that some are one unit in the last place away. BC7, ETC2, and the alpha of both with sRGB | `chromium`, `firefox` |
| `khronos/bits-of-eac` | 11 bits are a number of 2047, or 1023 with a sign, and more bits repeat them (§22.5, §22.7) | five zeros behind them, in 16 bits; a signed number is 4 of 1023 greater, as only one without a sign is by the text | `chromium`, `firefox` |
| `khronos/bits-of-astc` | the 16 bits of a result are divided by 65536 and cut to a half, or “the top 8 bits” are the result (§23.18.2) | they are rounded to the nearest 8 bits, and with sRGB to others than the top ones, one step away at most | `chromium`, `firefox` |
| `khronos/colors-of-srgb` | the linear number for a color of sRGB is that of the formula with the power 2.4 (§13.3.1) | it is worked out with less accuracy than `f32` has: 24 units in the last place in the case | `chromium`, `firefox` |

## WGSL

What the browsers do otherwise than WGSL's Candidate Recommendation Draft of Nov 28 2026. Chromium 159.0.8154.112 and Firefox 162.0.2 were run with WebGPU on SwiftShader, from Dec 30 2026 to Jan 1 2027, and said what they find wrong (`getCompilationInfo()`). WebKit's build for Linux has no WebGPU and was not run: what stands here of it is read in its source at 89ba57fa. The suite `shaders/profiles` holds the profiles to the cases, and `Shaders.Test.Wgsl.Parse.profiles_do_as_browsers` has more modules about the grammar. `cargo xtask differential shaders/chromium` and `shaders/firefox` ask both for modules by chance, and first for each case whether they still do what it says.

| Case | What the text says | Chromium | Firefox | WebKit, by its source | Not yet here |
|---|---|---|---|---|---|
| `wgsl/comment-in-its-own-end` | `/*/*/` is a whole comment, and `/*/*/ const a = 1;` a module (§3.3; [the page](spec-issues/wgsl-nested-comments.md)) | refuses it: every `/*` begins a comment | the same | the same, `Lexer.cpp` 592 | |
| `wgsl/comment-without-an-end` | What begins like a comment and has no end is none, so `6/*p` divides, and in `/* // /*` with a `*/` on the next line the first `/*` has one when the comment behind it is gone (§3.1, §3.3) | refuses it | the same | the same, `Lexer.cpp` 610 | |
| `wgsl/list-behind-an-assignment` | `let x=1u<c>>1u;` is no module, and with a space behind `=` it is one (§3.9; [the page](spec-issues/wgsl-assignment-in-template-lists.md)) | takes both | the same | the same, `Parser.cpp` 494 | |
| `wgsl/rule-with-two-underscores` | The name of a rule for diagnostics may start with two underscores: `diagnostic(off, __foo);` (§3.7, §3.8.3; [the page](spec-issues/wgsl-names-of-diagnostics.md)) | refuses it | the same | the same, `Lexer.cpp` 541 | |
| `wgsl/rule-with-a-reserved-word` | That name must not be a keyword or a reserved word: `diagnostic(off, final);` (§3.8) | as the text says | takes it | as the text says, `Lexer.cpp` 537 | |
| `wgsl/two-minus-signs` | `1--2` has two minus signs, and `a--2` too, as the conformance suite says (§3.1; [the page](spec-issues/wgsl-two-minus-signs.md)) | takes both | refuses both: `--` is one token | as Chromium, `Parser.cpp` 150 | |
| `wgsl/name-in-a-continuing-block` | `loop { var a = 1; continuing { var a = 2; break if a == 2; } }` is a module: the scope of the second `a` ends with the continuing block, and that of the first with the body (§9.1, §9.4.3) | as the text says | refuses it, as declared twice | not looked at | `firefox` |
| `wgsl/semicolon-behind-break-if` | Nothing follows a `break if` in a continuing block, no `;` either, so `continuing { break if a;; }` is none (§9.4.9). The conformance suite says nothing of it | takes it | as the text says | as the text says, `Parser.cpp` 1526 | |
| `wgsl/unused-aliases` | `fn put(to: ptr<function, i32>, unused: ptr<function, i32>) { *to = 1; } fn call() { var x = 0; put(&x, &x); }` is an error, for one of the two is written (§11.4.1.2: “Two arguments of pointer type have the same root identifier and either corresponding parameter is in the written parameter set.”). The conformance suite takes it ([the page](spec-issues/wgsl-unused-aliases.md)) | takes it: the other one has to be read or written | takes it, and never looks for aliases | not looked at | `chromium`, `firefox` |
| `wgsl/ldexp-of-an-abstract-number` | `const power = ldexp(1.0, 1023i);` is an error, for beside an `i32` the first argument becomes an `f32` (§17.5.37: “T can only be abstract if I is also abstract and vice versa”). The conformance suite takes it ([the page](spec-issues/wgsl-ldexp-of-abstract-numbers.md)) | takes it, and computes with an abstract number | refuses it, and `ldexp` in every const-expression | not looked at | `chromium` |
| `wgsl/power-of-zero` | `const one = pow(0.0, 0.0);` is a module, and the number is 1: the pair is none of those that the domain of §17.5.46 leaves out. The conformance suite expects an error ([the page](spec-issues/wgsl-power-of-zero.md)) | refuses it | refuses it | not looked at | `chromium`, `firefox` |
| `wgsl/functions-that-only-run` | `const bits = bitcast<u32>(1.5f);` is a module: `bitcast` is a const-function (§17.2.1) | as the text says | refuses it, as not implemented. So do `determinant`, `frexp`, `ldexp`, `mix`, `modf`, `quantizeToF16`, `smoothstep`, `transpose` and all that pack or unpack (§17.9, §17.10), 25 functions, in every place that has to have a const-expression; elsewhere a call of one is worked out while the shader runs, and refused for nothing | not looked at | |
| `wgsl/decided-operators` | `1 / i32(false && v)` with a parameter `v` is in a module: a name that stands for nothing constant makes no const-expression (§8.1.1), so nobody has to know that it divides by 0 | refuses it: what the left side decides is a constant | as the text says | not looked at | |
| `wgsl/decided-constants` | `const c = false && v;` with a parameter `v` is an error (§7.2.1, §8.1.1) | takes it | takes it | not looked at | |
| `wgsl/nothing-behind-a-decided-operator` | `const c = true \|\| nothing;` is an error: nothing has that name (§5) | as the text says | takes it, and whatever else stands on the right where a const-expression has to be | not looked at | |
| `wgsl/ends-of-a-clamp` | `clamp(x, 2u, 1u)` is an error for its ends alone (§17.5.10) | as the text says | takes it, if `x` is no const-expression | not looked at | |
| `wgsl/far-shifts` | `-16 >> 64u` is -1 (§8.10) | as the text says | 0, for 64 and more | not looked at | |
| `wgsl/zero-shifted-far` | `0 << 64u` is 0 (§8.10) | as the text says | an error, for 64 and more | not looked at | |
| `wgsl/halves-of-bytes` | the byte of `pack4x8snorm` for -0.5 is -63, ⌊0.5 - 63.5⌋, and that of `pack2x16snorm` -16383 (§17.9.1, §17.9.7) | -64 and -16384 while a shader runs, and in a const-expression what the text says | -64 and -16384 | not looked at | |
| `wgsl/small-hexadecimal-numbers` | `0x1p-1126f` is an error, for no `f32` is that number (§3.5.2) | takes it: bits that an `f64` doesn't have are left out first. One with more than 64 bits behind its first 1 is an error | as the text says | not looked at | |
| `wgsl/long-hexadecimal-numbers` | `0x1.00000000000001p0` is an abstract number near it (§3.5.2) | as the text says | refuses it, as no `f64` is that number | not looked at | |
| `wgsl/constants-behind-names` | `let zero = 0i; return x / zero;` is in a module, for `zero` is no const-expression (§8.1.1, §8.8) | as the text says | refuses it. It sees constants behind the names of a `let` and beside others in a vector, for `/`, `%`, `<<`, `>>` and an index | not looked at | |
| `wgsl/bits-of-a-negative-number` | `bitcast<u32>(-1)` is an error, for no `u32` is -1 (§17.2.1) | takes it, as the bits of an `i32` | as the text says, and also in a `let`, where it is no const-expression there | not looked at | |
| `wgsl/distances-of-great-numbers` | `distance(1e200, 1.0)` is an abstract number (§17.5.19) | as the text says | refuses it: the arguments become `f32`, and so do those of `faceForward`, `reflect` and `refract` | not looked at | |
| `wgsl/large-workgroups` | `@workgroup_size(16385)` is in a module (§12.15). A device has its limits where a pipeline is made | as the text says | refuses it, as out of range | not looked at | |
| `wgsl/parentheses-behind-const-assert` | `const_assert (1 + 1) == 2;` is a module (§10.1) | as the text says | wants a `;` behind the parenthesis | not looked at | |
| `wgsl/root-of-nothing` | `const infinite = inverseSqrt(0.0);` is an error (§15.7.2) | as the text says | takes it, and goes on with an infinite abstract number: `max(infinite, 1.0)` is none, and `infinite * 2.0` is an error | not looked at | `firefox` |
| `wgsl/zero-of-a-vector` | `x / vec2<i32>()` is an error, as `x / vec2(0i)` is (§8.8, §17.1.1) | as the text says | takes the first one, and refuses the second | not looked at | `firefox` |
| `wgsl/vectors-inside-of-a-matrix` | `mat2x4f(vec4f(1, 2, 3, 4), vec4f(vec3f(1, 2, 3), 1)) * vec2f(1, 2)` is a const-expression (§8.8, §17.1.2) | as the text says | refuses it: “Constructor expects 4 components, found 6” | not looked at | `firefox` |
| `wgsl/vectors-inside-of-a-select` | `select(vec3(1i, 2i, 3i), vec3(4i, vec2(5i, 6i)), vec3(false, true, false))` is 1, 5, 3 (§17.3.3) | as the text says | 1, 5, 6 as a const-expression. With `vec3(vec2(true), true)` for the condition its process ends | not looked at | `firefox` |
| `wgsl/clamped-signed-bytes` | the bytes of `pack4xI8Clamp(vec4(5i, 2i, x, y))` begin with 5 and 2 (§17.9.5) | as the text says | 127 for both. Where only the run knows a component it is right | not looked at | `firefox` |
| `wgsl/shifts-by-32-and-more` | `5u << known` is 10, if `known` is a variable that is 33 (§8.10) | as the text says | 0, if the variable begins with the constant 33 and has nothing else; 10, if the 33 comes out of a buffer | not looked at | `firefox` |
| `wgsl/zeros-in-a-vector` | `(vec2(zero, 3u) \| vec2(5u, 6u)).x` is 5, if `zero` is a variable that is 0 (§8.10) | 0 on SwiftShader, if the variable is 0 from its declaration on; 5, if the 0 or one of the other numbers comes out of a buffer | the same | not looked at | `chromium`, `firefox` |

## Modules of ASN.1

| Where | What the text says | What the module does |
|---|---|---|
| X.680, C.3.3 and 25.12 | A reference is a value of a type with a class or objects in it only where both have the same name of the type | Three modules of RFC 5911 and 5912 have defaults of such types in eight assignments (`PBKDF2-params`, `GLKeyAttributes`, `RSASSA-PSS-params` and others), and every reader takes them. So can ours: `areObjectsAlike` (open-points.md) |
