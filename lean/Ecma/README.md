# Ecma

The L0 language: the notation's Lean types, ECMA-262 generated from its transcription (`Gen/`), the abstract model and its laws, and the machine. Specs [010](../../specs/010-ecma262-as-data/spec.md) and [011](../../specs/011-machine-and-model/spec.md).

## Use it from Lean

How to add lean-web to your project is in the [main README](../../README.md#use-it-from-lean); to run JavaScript, `lake build Run`.

**The shortest way to run a script** is the command line:

```
echo 'print([3, 1, 2].sort().join("-"))' > script.js
lake exe lean-web-run --host test262 script.js
```

It answers with a line of JSON, which has `"printed":["1-2-3"]`. The first time it compiles the runner, which takes a few minutes; after that a script takes about half a second.

`--module main.js` runs a module, with what it imports from the files beside it, and `--profile v8` does as V8 does.

**Run a script in Lean.** The runner is in `Run.Test262`. This function gives what a script prints, and how it ended if it did not end normally:

```lean
import Run.Test262

open Run Run.Test262 EcmaEngine

/-- What a script prints, and how it ended if not normally. -/
def js (source : String) (p : Profile := .test262) (steps : Nat := 100000000) : IO (List String) := do
  let .ok program := program? p | return []
  let limits : Limits (M p) := { budget := steps, dropping := {} }
  let ran : Run.Test262.Run (Live (M p) program) := do
    let (context, start) ← newRealm program limits
    runScript program { limits with held := [context] } context "script.js" (unitsOf source) start
  match ← ran.run with
  | .ok run => return Host.Test.printed run.state.ledger
  | .error stop => return stop.printed ++ [stop.completion] ++ (stop.error.elim [] fun (name, message) => [name, message])

#eval js "print([1, 2, 3].map(x => x * x).join())"
-- ["1,4,9"]
#eval js "print(0.1 + 0.2); print([10, 9, 1].sort())"
-- ["0.30000000000000004", "1,10,9"]

-- an exception, a syntax error, and a script that doesn't end
#eval js "print('before'); null.x"
-- ["before", "throw", "TypeError", ""]
#eval js "let x = ;"
-- ["parse-error", "SyntaxError", ""]
#eval js "while (true) {}" (steps := 100000)
-- ["out-of-steps", "out-of-steps", ""]

-- something that is not there yet
#eval js "print((1234.5).toLocaleString('de'))"
-- ["unsupported", "unsupported", "locales"]

-- as V8 does it, where the standard leaves the choice to engines
#eval js "print(new Date(0))" (p := .v8)
-- ["Thu Jan 01 1970 00:00:00 GMT+0000 (Coordinated Universal Time)"]
#eval js "print(new Date(0))"
-- ["Thu Jan 01 1970 00:00:00 GMT+0000"]
```

`print` is how a script says something. It prints its first argument only; there is no `console` and no page. The profiles are `.v8`, `.spidermonkey`, `.javascriptcore`, `.strictSpec`, which is the standard without its Annex B, and `.test262`, which does what the standard's test suite expects. The first `#eval` takes about four seconds and each later one about a second.

**Read an algorithm of the standard.** What runs is the standard's own text. Each algorithm of ECMA-262 is in `spec-data/ecma262/es2026/`, under the name that the standard gives it:

```
$ grep -rh -A 5 'operation ToBoolean(' spec-data/ecma262/es2026
  operation ToBoolean(argument: language value): Boolean
    if argument is a Boolean then return argument
    if argument is one of (undefined, null, +0𝔽, -0𝔽, NaN𝔽, 0ℤ, "") then return false
    [step-to-boolean-web-compat-insertion-point] if #hostSupports(~sec-IsHTMLDDA-internal-slot~) then
      if argument is an Object and argument has slot [[IsHTMLDDA]] then return false
    return true
```

A function such as `Array.prototype.map` is under `function Array.prototype.map(`. In Lean the same steps are data, made from that text, and the machine runs them one by one:

```lean
import Ecma.Gen.Es2026.Program

open Ecma

#eval (Gen.Es2026.program.algs.find? n%"ToBoolean").isSome
-- true
#eval Gen.Es2026.program.algs.toList.length
-- 1201
```

These are the algorithms that are called by name. The rules for each piece of syntax, such as Evaluation, are in `program.sdos`. `#print Ecma.Gen.Es2026.ToBoolean` shows the steps as data, in which a name is a number: `Name.toString 7021788523068223092` is `"argument"`.

**Prove something.** The arithmetic that scripts run on is defined in Lean, so you can prove what it does:

```lean
import EcmaEngine.Binary64.Ops

open EcmaEngine

/-- In JavaScript, 0.1 + 0.2 is not 0.3. -/
example : Binary64.add (.ofRat (1/10)) (.ofRat (2/10)) ≠ .ofRat (3/10) := by decide +kernel
```

A larger one is in `lean/EcmaEngine/KernelTest.lean`: Lean's kernel runs the standard's steps that create all of JavaScript's built-in objects.

**Not there yet:**

- `Intl` and `Temporal`, and what needs a language: `toLocaleString('de')`, or `localeCompare` with letters beyond ASCII.
- With `.spidermonkey` and `.javascriptcore`: `Math.sin` and the functions like it, and dates in other forms than ISO's. `.v8` and `.test262` have both.
- Another time zone than UTC.
- A script that throws loses the promise jobs that it left, which engines still run.
