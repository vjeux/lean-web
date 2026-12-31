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
| `with-asks-once` | reading `x` in `with (o)` asks `o` a second time whether it has `x` (§9.1.1.2.6), and test262 asserts it | all three ask once | `v8`, `spidermonkey`, `javascriptcore` |
| `array-in-itself` | the text of an array that contains itself has no end (§23.1.3.18), so it is a RangeError | V8 and SpiderMonkey take the inner one for an empty string | `v8`, `spidermonkey` |
| `function-of-a-name-around-it` | a function in a block does not become a variable when a block between has a function of its name (§10.2.11) | in V8 and SpiderMonkey it does | `v8`, `spidermonkey` |
| `for-in-over-a-proxy` | leaves the order open in which `for-in` asks a Proxy (§14.7.5.9); the semantics does as the standard's example | V8 and JavaScriptCore: the keys of the whole prototype chain first, then each property before its key. SpiderMonkey: all properties first, then the prototype | `v8`, `spidermonkey`, `javascriptcore` |
| `for-in-below-a-typed-array` | leaves open what `for-in` gives when a TypedArray is among the objects (§14.7.5.9); the semantics does as the standard's example | V8 and JavaScriptCore leave out those keys of its prototypes that are the text of a Number, `1.5` and `NaN` too, for which the TypedArray answers itself (§10.4.5.2) | `v8`, `javascriptcore` |
| `for-in-while-the-prototype-changes` | leaves open what `for-in` gives after its loop has changed the prototype or taken a property away (§14.7.5.9); the semantics does as the standard's example | V8 and JavaScriptCore take the keys at the start and leave out what is gone. SpiderMonkey takes them at the start too, and leaves out only an own key that is gone | `v8`, `spidermonkey`, `javascriptcore` |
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
| `constant-before-the-value` | `a += value` and `a++` have the value before they find that `a` is a constant (§13.15.2, §13.4.2.1) | JavaScriptCore finds it first in the function that declares the constant; SpiderMonkey inside of a `with`, in an `eval`, and in a function that has one | `spidermonkey`, `javascriptcore` |
| `length-before-the-arguments-are-read` | `apply`, `Reflect.apply` and `Reflect.construct` read every element of the list before the call, however many there are (§7.3.19, §20.2.3.1) | all three look at its length first, and throw a RangeError before they read anything when it is more than they can take: V8 above 2^27, SpiderMonkey above 500,000, JavaScriptCore above what fits on the stack | `v8`, `spidermonkey`, `javascriptcore` |
| `properties-of-arguments` | an arguments object has its own properties before a program can add one, and strings come before symbols (§10.4.4.6, §10.1.11.1) | SpiderMonkey makes them when they are asked for, so one that is added comes first; JavaScriptCore has it behind the symbol, and in strict code in front of `callee` | `spidermonkey`, `javascriptcore` |
| `text-of-a-bound-function` | leaves the text of a function that is not written in the program open (§20.2.3.5) | SpiderMonkey has no space after `function`, and JavaScriptCore has the name that the function had when it was bound | |
| `text-of-a-function-without-a-name` | leaves the text of a function that is not written in the program open (§20.2.3.5) | SpiderMonkey has no space before the parentheses for the functions that promises make for `finally` and for each element of `all`, for the one that revokes a Proxy, and for %ThrowTypeError% | |
| `text-of-an-accessor` | leaves open for each getter and setter whether its text says what it is: `function get size() {` (§10.2.9 step 6.b.ii) | SpiderMonkey never says it (185 of 185), and JavaScriptCore does for 37 of 187; V8 always, and so does `test262` | |
| `text-of-an-odd-name` | the text of a built-in function has the syntax of a |NativeFunction| and the function's name, which `$&` of `RegExp` can not both have (§20.2.3.5; [the page](spec-issues/text-of-an-odd-name.md)); test262 asks for the syntax | all three write the name | |
| `await-after-dots-in-a-static-block` | in a static block `await` is no name, also in the head of an arrow function (§15.7) | SpiderMonkey and JavaScriptCore take `(...await) => 1` there | `spidermonkey`, `javascriptcore` |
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
| `key-converted-twice` | `o[key]++` and `o[key] += 1` convert the key once and keep it (§6.2.5.5) | converts it twice | `v8` |
| `with-initializer-first` | in `with (o) { var x = y; }`, `x` is resolved before `y` (§14.3.2.1) | `y` first | `v8` |
| `class-keys-before-heritage` | `class extends 0 { [key]… }` throws before the key is computed (§15.7.14) | computes the key first | `v8` |
| `literal-order-after-spread` | `{ ...o, set a(v) {}, b: 1 }` defines `a`, then `b` (§13.2.5.6) | `b`, then `a` | `v8` |
| `literal-duplicate-after-spread` | `{ ...o, a: 1, b: 2, a: 3 }` defines `a`, then `b` (§13.2.5.6) | `b`, then `a` | `v8` |
| `from-async-closes-twice` | `Array.fromAsync` closes an iterator once when one of its values rejects (§27.1.5.4) | twice | `v8` |
| `from-async-rejects-later` | after how many jobs `Array.fromAsync` rejects when the iterator throws (§23.1.2.2) | one more | `v8` |
| `no-sum-precise` | `Math.sumPrecise` (§21.3.2.34) | does not have it yet | `v8` |
| `limit-of-an-iterator` | after ES2026, a limit of an iterator (`take`) that is finite and no safe integer is a RangeError; ES2026 takes it (§27.1.3.3.11) | does as ES2026 says | |
| `promise-try-without-a-wrap` | after ES2026, `Promise.try` gives a promise that the function gives as it is; ES2026 puts it into another one (§27.2.4.8) | does as ES2026 says, which takes two jobs more | |
| `call-as-a-target-in-strict-code` | in strict code a call is no target for an assignment (§8.6.4) | takes it wherever sloppy code can have it: `f() = 1`, `f()++`, `for (f() of a)` | `v8` |
| `field-named-get-with-an-escape` | a field can have the name `get` or `set`, also written with an escape, and a line break can end it (§15.7) | refuses the program when a name follows on the next line | `v8` |
| `new-of-an-import` | `new` cannot stand before `import(…)` (§13.3) | takes it when a property or a template follows: `new import('').a` | `v8` |
| `html-comment-in-a-module` | the comments of HTML are only for scripts (§B.1.1), so in a module `a<!--b` is `a < !(--b)` | refuses it | `v8` |
| `let-in-a-pattern-of-catch` | in sloppy code a parameter of `catch` can be called `let` (§14.15.1) | takes `catch (let)` and refuses `catch ([let])` | `v8` |
| `await-in-a-static-field` | in a script `await` is a name, except in an async function and in a static block (§13.1) | refuses it in the initializer of a static field too | `v8` |
| `subarray-of-another-content-type` | a species constructor of an array of BigInts has to give one of BigInts (§23.2.4.3) | does not look at that in `subarray` | `v8` |
| `indent-below-one` | `JSON.stringify` with a number below 1 writes all in one line (§25.5.4) | breaks the lines for a number between 0 and 1 | `v8` |
| `target-before-the-value-is-looked-at` | `({ a: f().x } = undefined)` throws before it calls `f` (§13.15.5.2) | after | `v8` |
| `name-found-again-for-the-write` | `z = value` finds where `z` is before it evaluates the value (§13.15.2) | looks for the name again when it writes, so in a `with`, and behind an `eval`, it can be another place | `v8` |
| `length-of-a-frozen-array` | the length of a frozen array cannot be written (§7.3.15) | it can when the array has no elements and could not be extended before, and `Object.isFrozen` says *true* all the same | `v8` |
| `concat-closes-what-failed` | an iterator whose `next` throws, or that has none, is not closed (§7.4.10, §27.1.3.2.1) | `Iterator.concat` closes it | `v8` |
| `escaped-using` | `using` has no escape where it begins a declaration, nor `await` before it (§12.7.2) | takes them with one | `v8` |
| `setter-with-a-comma` | no comma stands behind the parameter of a setter (§15.4) | takes one | `v8` |
| `private-name-after-a-question-mark` | an optional chain is no target of an assignment (§13.15.1) | takes one that ends in a private name | `v8` |
| `value-of-a-block-that-threw` | the value of a `try` whose block throws is that of its `catch`, or undefined (§14.15.3) | the last value of the block, when a declaration behind it threw and the `catch` has no value | `v8` |
| `with-counts-from-the-end-too-late` | `with` counts a negative index from the length that the array had at the start (§23.2.3.36) | counts from the length after the conversions | `v8` |
| `folding-in-a-class-of-strings` | with the flags `v` and `i`, a character in a class matches all that fold to the same one (§22.2.2.9) | misses U+017F and U+212A for `\p{ASCII}` and for `\q{s}` | `v8` |
| `temporal-short-annotations` | the key of an annotation after a time, and each part of its value, can have one character (`sec-temporal-iso8601grammar` of the proposal) | refuses a key of one character, a value of one, and a part of one after a `-` | `v8` |
| `temporal-duration-with-a-unit-twice` | a duration has each of its units once (`sec-temporal-iso8601grammar` of Temporal) | takes one twice, `"P1Y2Y"`, and the last one counts | `v8` |
| `temporal-durations-that-are-too-large` | all ten properties of a duration are read before anybody asks whether they fit (`sec-temporal-totemporalpartialdurationrecord` of the proposal) | stops at the first that has no place in 64 bits, but for microseconds and nanoseconds, so the error of a later one is not seen | `v8` |
| `temporal-times-that-look-like-a-day` | a time in digits alone, without `T` in front, is refused where it could be a month and a day (four digits) or a year and a month (six), and taken otherwise (the early errors of `AnnotatedTime`, `sec-temporal-iso8601grammar-static-semantics-early-errors` of Temporal) | looks only at how the text begins: also refuses six digits whose first four are a month and a day (`"061557"`, but not `"123456"`), and a time whose offset looks like a month (`"2023-0601"`); and takes 0 for a day (`"0100"`) | `v8` |
| `temporal-after-the-annotations` | behind the annotations of a date nothing can stand (`sec-temporal-iso8601grammar` of Temporal) | does not look behind those of a year and a month, or of a month and a day, alone | `v8` |
| `temporal-names-in-annotations` | which characters the key of an annotation, its value and the name of a time zone can have (the same section) | passes over one character of any kind at the end of each, and at the start of a value, but not in the calendar that is asked for | `v8` |
| `temporal-missing-before-contradicting` | a field that is missing is a TypeError, also when others contradict each other, which is a RangeError (`sup-temporal-nonisoresolvefields` of the proposal "Intl era and monthCode") | looks at the era and the years first for a month and a day | `v8` |
| `temporal-weeks-near-the-last-day` | to count weeks behind years and months, these are added in the calendar of the dates (`sec-temporal-computenudgewindow` of Temporal, step 3) | adds them in the calendar of ISO 8601, and throws a *RangeError* where its longer years lead behind the last day that there is | `v8` |

### SpiderMonkey

| Case | What the standard says | What SpiderMonkey does | Not yet here |
|---|---|---|---|
| `function-properties-as-asked-for` | a function has `length`, `name` and `prototype` in this order (§10.2.10, §10.2.9, §10.2.5) | `prototype` first, or whichever is asked for first | `spidermonkey` |
| `key-before-a-base-that-is-none` | `undefined[key]++` throws before it converts the key (§6.2.5.5) | converts it first | `spidermonkey` |
| `value-before-a-false-if` | the value of `1; if (0) break l;` is undefined (§14.6.2) | it is 1 | `spidermonkey` |
| `second-look-at-then` | each promise that is resolved with an object asks it for `then` (§27.2.1.3) | does not ask for one that nothing holds, such as the result of a `catch` that is let go | `spidermonkey` |
| `constant-that-is-not-assigned` | `a ??= 2` leaves a constant alone when there is nothing to do (§13.15.2) | throws inside of a `with`, in an `eval`, and in a function that has one | `spidermonkey` |
| `normalize-replaces-lone-surrogates` | `normalize` leaves a surrogate that stands alone as it is (§22.1.3.15) | puts U+FFFD in its place | `spidermonkey` |
| `to-source-for-a-message` | nothing of a value is asked for the message of an error | asks for `toSource` | `spidermonkey` |
| `generator-that-is-done` | what a generator had goes when nothing leads to it (§9.9.3); one that is done still leads there | lets it go when the generator is done | `spidermonkey` |
| `pattern-after-extends` | after `extends` comes an expression, which can be a regular expression literal (§15.7) | refuses `class A extends /a/ {}` | `spidermonkey` |
| `parameter-of-a-pattern-without-a-value` | a parameter has no value before its place in the list is reached, and who asks for it earlier gets a ReferenceError (§10.2.11, §9.1.1.1.6) | a name of a pattern is `undefined` when a function asks, and what a function writes to it is lost | `spidermonkey` |
| `temporal-month-and-day-of-the-last-year` | a month and a day can come with a year, whose date has to be one that there is (`sup-temporal-nonisomonthdaytoisoreferencedate` of the proposal "Intl era and monthCode") | also asks whether the date is in the range of all dates: 3 December 275760 is not | `spidermonkey` |
| `temporal-leap-month-of-a-year` | a month and a day that come with a year are those of a date in this year, so a leap month that it does not have is the month before or behind (the same section) | keeps the leap month | `spidermonkey` |
| `temporal-first-day-behind-utc` | on the day before the first one that points in time have in UTC, which a time zone behind UTC still has, a date with an offset that has to fit is refused (`sec-temporal-interpretisodatetimeoffset` of the proposal) | takes it | `spidermonkey` |

### JavaScriptCore

| Case | What the standard says | What JavaScriptCore does | Not yet here |
|---|---|---|---|
| `bind-asks-for-the-prototype-last` | `bind` asks a function for its prototype first (§10.4.1.3) | last | `javascriptcore` |
| `cause-of-an-aggregate-error` | the error of `Promise.any` has no `cause` (§27.2.4.3.1) | it has one, undefined | `javascriptcore` |
| `finally-takes-other-jobs` | after how many jobs the promise of `finally` is settled (§27.2.5.3) | another number | `javascriptcore` |
| `key-converted-after-the-value` | `{ [key]: value }` converts the key before it evaluates the value (§13.2.5.6) | after | `javascriptcore` |
| `key-that-replaces-the-object` | `delete object[key]` has the object before it evaluates the key (§13.3.2.1, §13.5.1.2) | looks at the variable once more behind the key, unless another function uses it | `javascriptcore` |
| `prototype-of-a-wrapped-iterator` | the prototype of what `Iterator.from` makes of an iterator has `next` and `return` and nothing else (§27.1.3.2.2.1) | has a %Symbol.toStringTag% of its own, too | `javascriptcore` |
| `delete-of-a-parameter` | `delete a` leaves a parameter alone (§9.1.1.1.7) | deletes it, once `arguments` is kept somewhere | `javascriptcore` |
| `uninitialized-before-the-value` | `a = value` evaluates the value before it finds that `a` has no value yet (§13.15.2) | finds it first, when a function uses `a` | `javascriptcore` |
| `for-of-an-uninitialized-variable` | `for (a of values)` throws when `a` has no value yet, and closes the iterator (§14.7.5.7) | goes on | `javascriptcore` |
| `super-before-super-of-a-proxy` | `super.a` before `super()` has returned is a ReferenceError (§13.3.7.1, §9.1.1.3.3) | a TypeError, when the class extends a Proxy | `javascriptcore` |
| `right-side-before-a-symbol-is-refused` | `'a' + Symbol() + f()` throws before it calls `f` (§13.8.1.1, §13.15.3) | after, when the sum begins with a string literal | `javascriptcore` |
| `comment-behind-a-label` | a comment can stand between a label and its colon, as between any two tokens (§14.13, §12.4) | the text is no program | `javascriptcore` |
| `instanceof-with-no-function` | an object that inherits from a function, and is none, can stand behind `instanceof`, and nothing is an instance of it (§13.10.2, §7.3.21) | throws a TypeError | `javascriptcore` |
| `index-found-below-another-one` | a property is written by what the nearest object with one of that name says, and not by what is behind it (§10.1.9.2) | for an index a setter, a Proxy or a read-only property behind a plain one still counts | `javascriptcore` |
| `index-of-a-string-below` | the characters of a String object are read-only for an object that inherits them (§10.1.9.2, §10.4.3) | writes them | `javascriptcore` |
| `delete-in-a-field` | `delete object?.[key]` deletes, also in the initializer of a field (§13.5.1.2) | reads the property there | `javascriptcore` |
| `getter-written-twice` | `{ get a() {}, b: 1, get a() {} }` defines `a`, then `b` (§13.2.5.6) | `b`, then `a` | `javascriptcore` |
| `arguments-inside-of-a-field` | a function in the initializer of a field can use `arguments` (§15.7.1) | refuses it in the parameters of the function | `javascriptcore` |
| `eval-in-a-parameter` | the code of an `eval` in a parameter can declare any name, also that of the function itself (§10.2.11, §19.2.1.3) | refuses a name that a block, a loop or a `switch` around the function has | `javascriptcore` |
| `text-of-a-proxy` | leaves the text of a function that is a Proxy open (§20.2.3.5) | gives it a name, `ProxyObject` | |
| `accessors-of-a-tag` | the getter and the setter of `Iterator.prototype[Symbol.toStringTag]` are called `get [Symbol.toStringTag]` and `set [Symbol.toStringTag]` (§10.2.9, §18) | `get ` and `set `, and nothing in their text | `javascriptcore` |
| `name-that-nobody-asked-for` | `bind` reads the *"name"* of the function (§20.2.3.2), also of one whose name comes from a computed key | finds none, unless something has read or listed the properties of the function before; and it leaves `get` away for the getters that are built in, but for those with it in their text | `javascriptcore` |
| `attribute-that-nobody-knows` | an attribute of an import that the host does not know is an error when the module is loaded (§16.2.1.10) | an error when it is parsed | `javascriptcore` |
| `escaped-word-in-a-pattern` | `let` and `yield` are names in sloppy code, and `await` in any script, also with an escape (§13.1) | refuses them so in `{ l\u0065t }` in a pattern, and takes them everywhere else | `javascriptcore` |
| `await-as-a-name-in-a-field` | in a script, `await` is a name in the initializer of a field, whatever is around the class (§15.7, corrected) | refuses it in a static block and in the parameters of an async function, but not in a function in the initializer; in the body of an async function it refuses `(await) => 1`, `{ await }` and `class await {}` there | `javascriptcore` |
| `await-in-an-arrow-function-in-a-field` | the same, for a text that is only parsed: `await` is a name in an arrow function in the initializer of a field (§15.7, corrected) | refuses it in an async function | `javascriptcore` |
| `arguments-inside-of-an-arrow-function` | a static block and the initializer of a field cannot refer to `arguments` (§15.7.1) | misses it in `{ arguments }`, and in an arrow function in a static block | `javascriptcore` |
| `comment-before-a-colon` | a comment can stand between any two tokens (§5.1.2, §B.1.1) | refuses one before the colon of a label, and one that ends a line after `continue`, `break` and `return`, also where that is the name of a property | `javascriptcore` |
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
| `temporal-months-of-a-duration` | how many months a duration is from a day on is a number of whole months of the calendar and the part of the next one that is left (`sec-temporal-nudgetocalendarunit` of Temporal) | another number where the months have other lengths than those of ISO 8601: some days more or less in China's calendar, Korea's and the Islamic ones, up to a hundredth in the Hebrew one, and up to a third in the calendars whose last month has five or six days | `javascriptcore` |
| `temporal-days-of-a-comparison` | two durations are compared from a date on by the date that their years, months and weeks lead to, and their days are only counted (`sec-temporal-datedurationdays` of Temporal) | adds the days as well, and refuses those that end behind the last day that there is | `javascriptcore` |
| `temporal-rounding-at-the-ends-of-time` | the difference of a point in time from itself is nothing, whatever it is rounded to (`sec-temporal-differencetemporalzoneddatetime` of Temporal) | looks for the end of the day, week, month or year first, and refuses the last ones since there is no end of them; behind UTC it refuses a day that begins with the first point in time | `javascriptcore` |
| `temporal-published-years` | the years of China's calendar from 1900 to 2100, and of Korea's to 2050, are those that were published (`sec-ecma402-calendar-types` of the proposal "Intl era and monthCode") | twelve years of China's and one of Korea's have months that begin a day earlier or later, or another leap month: 1917, 1922, 1954, 1955, 1987, 1998, 2012, 2018, 2027, 2030, 2057 and 2070, and Korea's 2017. Three more of China's, 1953, 2026 and 2029, have the same months, and the last of them a day more or less | `javascriptcore` |
| `temporal-hebrew-months-of-nineteen-years` | the months between two days are the whole months of the calendar and the days that are left (`sup-temporal-nonisodateuntil` of the proposal "Intl era and monthCode") | between some days of the Hebrew calendar that are 222 to 234 months apart it counts one month too many: it refuses what is left then, or gives this month where no days are asked for | `javascriptcore` |
| `temporal-years-before-one` | the rules of the Islamic calendars and of the Hebrew one hold for all years, and a Persian year has the days that are between its first one and that of the next (the same section) | each year before 0 of the three Islamic calendars and of the Persian one is a leap year, though the next one begins where it does in the other engines, so that a day has two dates; and of the 2,501 Hebrew years from -2500 to 0, 1,337 begin a day later than by the rule and 83 a day earlier | `javascriptcore` |
| `temporal-far-hebrew-years` | the rule of the Hebrew calendar holds for all years (the same section) | of the years from 3501 to 270000 two begin on another day: 88370 a day earlier, and 193151 two days | `javascriptcore` |
| `temporal-years-that-nobody-published` | leaves the years of China's and Korea's calendars open that were not published (the same section); here it is as in V8 and SpiderMonkey | has other new moons and leap months in them, and more than ten thousand years away the months of ISO 8601 | `javascriptcore` |

## ECMA-402

| Case | What the standard says | What they do | Not yet here |
|---|---|---|---|
| `punctuation-inside-a-letter` | with `ignorePunctuation`, strings that differ in their punctuation alone are equal (§10.3.3.2) | in all three, punctuation still parts what belongs together: `c-h` and `ch` differ in Czech, where `ch` is one letter, and so do a letter with its accent and the two with a hyphen between them. The dot in Catalan's `l·l` is part of a letter, in every locale. Here there is no `Intl.Collator` yet | `v8`, `spidermonkey`, `javascriptcore` |
| `names-of-a-time-zone` | with Temporal, a formatter keeps the name of a time zone that it was given, in the letters of the time zone database (`sec-createdatetimeformat` of the proposal); ECMA-402 §11.1.2 alone takes the primary name | V8 and SpiderMonkey take the primary one, and not the same: `Asia/Calcutta` and `Asia/Kolkata`. A Temporal.ZonedDateTime keeps its name in all three | `v8`, `spidermonkey` |
| `islamic-calendar-of-a-formatter` | the calendar `islamic` does not say which of the Hijri calendars it is, and a formatter takes `islamic-tbla` for it (`sec-createdatetimeformat` of the proposal "Intl era and monthCode") | V8 keeps `islamic`, and has `islamic-rgsa` too | `v8` |
| `eras-of-the-japanese-calendar` | leaves the eras of a calendar to the implementation (§11.5.12); here the Japanese calendar has those of the Gregorian one before its first one, as the locale data have it (UTS #35 Part 4, `#Calendar_Data`): the year 100 is `100 AD` | V8 and JavaScriptCore count the years before the first Japanese era backwards from it, `-544 Taika (645–650)`. SpiderMonkey has the Gregorian eras until 1868 | `v8`, `spidermonkey`, `javascriptcore` |
| `era-of-a-plain-date` | an option `era` alone does not say that a program chose the fields, so a plain date has its year, month and day with it (`sec-getdatetimeformat` of Temporal) | V8 writes the era alone | `v8` |
| `hour-cycle-of-a-plain-time` | the hour cycle that a program asks for is that of a plain time, too (the same section) | V8 takes that of the locale when no hour is asked for, and so does JavaScriptCore for a formatter, but not for `toLocaleString` | `v8`, `javascriptcore` |
| `noon-and-midnight-of-a-plain-time` | with the hour cycle `h11` the hour after noon is 0, and with `h24` midnight is 24, whatever is formatted (`sec-formatdatetimepattern` of Temporal, whose step is that of §11.5.5) | V8 writes 12 and 00 for the objects of Temporal, and what the text says for a time value | `v8` |
| `options-that-are-no-object` | options that are neither an object nor *undefined* are a TypeError for Intl.DurationFormat (§13.1.1, §9.2.8) | SpiderMonkey takes them | `spidermonkey` |
| `names-of-greenwich` | leaves the names of time zones open (§11.5.5); here `Etc/GMT` has the names that the locale data has for it, and `UTC` has its own | V8 and SpiderMonkey take `UTC` for `Etc/GMT` and `GMT`, and so its names, SpiderMonkey also for `Etc/GMT0` | `v8`, `spidermonkey` |
| `names-that-stand-alone` | leaves open whether the names of Intl.DisplayNames stand alone or in a sentence (§12.2.3); here a name is as in a sentence | JavaScriptCore gives them as they stand alone, with a capital where the locale data asks for one: "Francouzština" in Czech | |
| `pieces-that-are-words` | leaves open where words end and which pieces are words (§19.8.1, §19.7.1); here as UAX #29 has it, a piece with a letter or a digit | V8 and JavaScriptCore have no word in `々`. SpiderMonkey has one in `_`, in a mark of Thai and in a radical such as `⺀`, and none in `〆`, and ends a word at the colon of `a:b`, but not in Swedish | `v8`, `spidermonkey`, `javascriptcore` |
| `words-by-a-dictionary` | leaves open where words end (§19.8.1); here by the rules of the locale data alone, so each letter of Thai, Lao, Khmer or Burmese with its marks is a piece, and each ideograph, but in Japanese all that stand behind each other are one | all three find words in these scripts. In the texts of the case V8 and JavaScriptCore find the same ones, and SpiderMonkey others in Thai and Lao | `v8`, `spidermonkey`, `javascriptcore` |
| `ends-of-a-range-in-parts` | leaves to the implementation what is left out of a range and which end a part belongs to (§16.5.21); here a mark of direction in front of the second number is one literal with the sign between them, for both ends | V8 and JavaScriptCore do so too; for SpiderMonkey that literal belongs to the second number | `spidermonkey` |
| `digits-of-a-currency` | leaves open how many digits an amount has where there is information about it (§16.5.1); here as Unicode's locale data say: none for the forint, the dinar of Iraq and the lira | V8 does so too. SpiderMonkey and JavaScriptCore go by ISO 4217, with 2, 3 and 2 | `spidermonkey`, `javascriptcore` |
| `separators-of-a-duration` | leaves the signs between hours, minutes and seconds to the locale data (§13.2.3); here the one that the locale has for its numbering system | SpiderMonkey does so too. V8 has the one of the locale's own system for `ur` in Persian digits, and JavaScriptCore the one of the locale's own system for all | `v8`, `javascriptcore` |
| `long-durations` | the parts of a second are added up as mathematical values (§13.5.7), and with hours and seconds alone these are two elements of a list (§13.5.12, §13.5.15) | V8 adds up nanoseconds in 64 bits, so 10,000,000,000 seconds are 9223372036.854775808, and writes `1 hr:05`; JavaScriptCore writes `1 hr, 0:05` | `v8`, `javascriptcore` |
| `moments-before-1970` | a point in time belongs to the millisecond in which it is (`sec-temporal` of the proposal: its nanoseconds are divided and rounded down) | JavaScriptCore takes the next one before 1970, and half a millisecond before midnight is midnight | `javascriptcore` |
| `two-digits-of-a-plain-time` | an hour of two digits has two, whatever is formatted (`sec-formatdatetimepattern` of Temporal, whose step is that of §11.5.5) | V8 writes `1 AM` for the objects of Temporal, and `01 AM` for a time value | `v8` |
| `twelve-hours-of-a-style` | a format has one width for its hour (§11.2.3.1), so a time style with two digits for twenty-four hours has two for twelve, unless the locale data have another width there ([intl-hour-of-a-cycle](spec-issues/intl-hour-of-a-cycle.md)): `01:00 AM` in French | SpiderMonkey writes one digit for twelve hours, `1:00 AM`, in 164 of the 169 languages with two digits for both, of 245 that were asked | `spidermonkey` |
| `plurals-of-a-text` | `select` takes a String with all its digits, and a BigInt (§17.3.3): 1.00000000000000000001 is `other` in English | V8 makes a Number of the value first: a String loses digits, and a BigInt throws a TypeError. Its `format` has all digits | `v8` |
| `ranges-of-zeros` | the ends of a range are one number when they are written the same (§16.5.19, step 4), as −0 and 0 are where no sign is shown: `~0` | JavaScriptCore writes `0–0` for the Strings "-0" and "0", and `~0` for the two Numbers | `javascriptcore` |
| `posix-as-a-locale` | no locale of a List has an extension (§9.1), so `en-US-u-va-posix` is `en-US` with a key that nothing knows | V8 has it as a locale of its own, `en_US_POSIX` of the locale data, which writes `1234567.891` without groups | `v8` |
| `cities-of-time-zones` | leaves the names of time zones open (§11.5.5); here a city has its name in the language of the locale, as the locale data say: `Mexiko-Stadt (Ortszeit)` | V8 and JavaScriptCore do so too. SpiderMonkey writes the cities in English, `Mexico City (Ortszeit)`: 210 times for 33 zones in 30 locales | `spidermonkey` |
| `spaces-in-ranges-of-dates` | leaves the patterns of ranges open (§11.2.3); here they have thin spaces, U+2009, around their sign, as the locale data have them | V8 does so too. SpiderMonkey and JavaScriptCore write ordinary spaces | `spidermonkey`, `javascriptcore` |
| `halves-of-the-day` | leaves the words for the two halves of the day open (§11.5.5); here those of the locale data | V8 and SpiderMonkey have them too. JavaScriptCore has `AM` and `PM` in Korean and Pashto | `javascriptcore` |
| `long-dates-with-another-hour-cycle` | a date style beside a time style is the pattern of each, and what joins them (§11.5.1), whatever the hour cycle is | where twelve hours are asked for in a locale that has twenty-four, all three look for a format with the same fields instead, and a long date in Chinese or Japanese is `1970/1/1` then. V8 does so for `h24`, too | `v8`, `spidermonkey`, `javascriptcore` |
| `euros-in-european-english` | an amount has the signs of its locale (§16.5.5), and the name of a currency stands beside a number without its symbol (UTS #35 Part 3, `#Currencies`): `€1'234.50` and `1'234.50 euros` in Switzerland | in the English of Europe, for which the locale data have a pattern of the euro's own, all three write `€1,234.50` and `€1,234.50 euros`. For Germany and Austria they do so with other currencies, too, and a franc is `CHF 1,234.5 Swiss francs0` | `v8`, `spidermonkey`, `javascriptcore` |
| `basic-format-matcher` | with `formatMatcher: "basic"` the format is one of those that the locale has, found by BasicFormatMatcher (§11.1.2, §11.5.2): a weekday and an hour alone are `Sunday, September 9, 2001 at 1:46:40 AM` | all three read the option and find the same format as without it, `Sunday 1 AM` | `v8`, `spidermonkey`, `javascriptcore` |
| `capitals-of-greek` | an implementation can have mappings for languages that Unicode's `SpecialCasing.txt` has none for (§20.1.2.1); here none has, and Greek capitals keep their accents | SpiderMonkey does so too. V8 and JavaScriptCore take the accents away | `v8`, `javascriptcore` |
| `groups-of-swiss-french` | leaves the sign between groups to the locale data (§16.5.5): `'` in the French of Switzerland | JavaScriptCore has a narrow space there, as in France | `javascriptcore` |
| `hours-of-a-region-that-is-not-in-use` | `getHourCycles` takes the region of `-u-rg-` or `-u-sd-` by the letters at the beginning of the value, in its canonical form: that of Russia for `suzzzz` (§15.5.7, §15.5.11) | in all three a region that is not in use says nothing, and the locale has the hours of its own region | `v8`, `spidermonkey`, `javascriptcore` |

## UTS #35, Unicode's locale data

Seen in the same three engines, through `Intl`, and all with the data of CLDR 48.2. They were asked for all of a kind at once: 33 names of languages and 20 lists in each of 255 locales, quotients of all pairs of 45 units in 20, and the preferences of all regions of two letters. What is not in this table came out the same.

| Case | What the standard says | What they do | Not yet here |
|---|---|---|---|
| `names-of-longest-parts` | the longest part of an identifier that has a name gives it, and `und` has one (Part 2, `#locale_display_name_algorithm`): "Traditional Chinese (Hong Kong SAR China)", "Montenegrin (Latin)", "Unknown language (Latin)" | all three name the language with only one more part, and have no name for `und`. In Cantonese brackets of one kind stand inside of each other, `（剛果（金夏沙））` | `v8`, `spidermonkey`, `javascriptcore` |
| `preferences-of-a-region` | the hour cycles of a region are all that are in use there, its calendars have their canonical names, a script says the direction (ECMA-402 §15.5.9 to §15.5.17), and a key that is there twice keeps its order (Part 1, Annex C) | V8 and JavaScriptCore give one hour cycle, and calendars that ECMA-402 does not have; JavaScriptCore has `ltr` for Azerbaijani in Arabic letters; V8 sorts two values of a key of `-t-`; SpiderMonkey leaves the variant `posix` | `v8`, `javascriptcore` |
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
| `webidl/iterators-that-are-inherited` | An interface has `@@iterator` of its own when it declares an indexed getter (Web IDL §3.7.9, define the iteration methods), so of these three only `HTMLCollection` has it, and `HTMLOptionsCollection` and `HTMLFormControlsCollection` inherit it, as `RadioNodeList` inherits that of `NodeList` | all have their own | the same | only `HTMLCollection` and `HTMLOptionsCollection` | `chromium`, `firefox`, `webkit` |
| `webidl/cross-origin-of-an-fe-image` | `crossOrigin` of `SVGFEImageElement` is a read-only `SVGAnimatedString` (Filter Effects 1, appendix B) | is not there | a string or *null*, which can be set | is not there | `chromium`, `firefox`, `webkit` |
| `webidl/interfaces-with-the-names-of-svg` | `SVGPoint`, `SVGRect` and `SVGMatrix` are other names of `DOMPoint`, `DOMRect` and `DOMMatrix` (Geometry 1 §2, §3 and §6, `[LegacyWindowAlias]`), as web-platform-tests asserts, and in SVG 2's changes (K.2.5) interfaces of their own | three interfaces of their own | the same | the same | `chromium`, `firefox`, `webkit` |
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
| – | An `ImageData` has a `colorSpace` (§8.11.1) | as the text says | has none | not asked | |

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

## WGSL

What the browsers do otherwise than WGSL's Candidate Recommendation Draft of Nov 28 2026. Chromium 159.0.8154.112 and Firefox 162.0.2 were run with WebGPU on SwiftShader, on Dec 30 2026, and said what they find wrong (`getCompilationInfo()`). WebKit's build for Linux has no WebGPU and was not run: what stands here of it is read in its source at 89ba57fa. The suite `shaders/profiles` holds the profiles to the cases, and `Shaders.Test.Wgsl.Parse.profiles_do_as_browsers` has more modules about the grammar.

| Case | What the text says | Chromium | Firefox | WebKit, by its source | Not yet here |
|---|---|---|---|---|---|
| `wgsl/comment-in-its-own-end` | `/*/*/` is a whole comment, and `/*/*/ const a = 1;` a module (§3.3; [the page](spec-issues/wgsl-nested-comments.md)) | refuses it: every `/*` begins a comment | the same | the same, `Lexer.cpp` 592 | |
| `wgsl/comment-without-an-end` | What begins like a comment and has no end is none, so `6/*p` divides, and in `/* // /*` with a `*/` on the next line the first `/*` has one when the comment behind it is gone (§3.1, §3.3) | refuses it | the same | the same, `Lexer.cpp` 610 | |
| `wgsl/list-behind-an-assignment` | `let x=1u<c>>1u;` is no module, and with a space behind `=` it is one (§3.9; [the page](spec-issues/wgsl-assignment-in-template-lists.md)) | takes both | the same | the same, `Parser.cpp` 494 | |
| `wgsl/rule-with-two-underscores` | The name of a rule for diagnostics may start with two underscores: `diagnostic(off, __foo);` (§3.7, §3.8.3; [the page](spec-issues/wgsl-names-of-diagnostics.md)) | refuses it | the same | the same, `Lexer.cpp` 541 | |
| `wgsl/rule-with-a-reserved-word` | That name must not be a keyword or a reserved word: `diagnostic(off, final);` (§3.8) | as the text says | takes it | as the text says, `Lexer.cpp` 537 | |
| `wgsl/two-minus-signs` | `1--2` has two minus signs, and `a--2` too, as the conformance suite says (§3.1; [the page](spec-issues/wgsl-two-minus-signs.md)) | takes both | refuses both: `--` is one token | as Chromium, `Parser.cpp` 150 | |
| `wgsl/semicolon-behind-break-if` | Nothing follows a `break if` in a continuing block, no `;` either, so `continuing { break if a;; }` is none (§9.4.9). The conformance suite says nothing of it | takes it | as the text says | as the text says, `Parser.cpp` 1526 | |
| `wgsl/unused-aliases` | `fn set(to: ptr<function, i32>, unused: ptr<function, i32>) { *to = 1; } fn call() { var x = 0; set(&x, &x); }` is an error, for one of the two is written (§11.4.1.2: “Two arguments of pointer type have the same root identifier and either corresponding parameter is in the written parameter set.”). The conformance suite takes it ([the page](spec-issues/wgsl-unused-aliases.md)) | takes it: the other one has to be read or written | takes it, and never looks for aliases | not looked at | `chromium`, `firefox` |
| `wgsl/ldexp-of-an-abstract-number` | `const power = ldexp(1.0, 1023i);` is an error, for beside an `i32` the first argument becomes an `f32` (§17.5.37: “T can only be abstract if I is also abstract and vice versa”). The conformance suite takes it ([the page](spec-issues/wgsl-ldexp-of-abstract-numbers.md)) | takes it, and computes with an abstract number | refuses it, and `ldexp` in every const-expression | not looked at | `chromium` |
| `wgsl/power-of-zero` | `const one = pow(0.0, 0.0);` is a module, and the number is 1: the pair is none of those that the domain of §17.5.46 leaves out. The conformance suite expects an error ([the page](spec-issues/wgsl-power-of-zero.md)) | refuses it | refuses it | not looked at | `chromium`, `firefox` |

## Modules of ASN.1

| Where | What the text says | What the module does |
|---|---|---|
| X.680, C.3.3 and 25.12 | A reference is a value of a type with a class or objects in it only where both have the same name of the type | Three modules of RFC 5911 and 5912 have defaults of such types in eight assignments (`PBKDF2-params`, `GLKeyAttributes`, `RSASSA-PSS-params` and others), and every reader takes them. So can ours: `areObjectsAlike` (open-points.md) |
