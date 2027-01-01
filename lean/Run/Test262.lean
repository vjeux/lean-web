import EcmaEngine.Model
import EcmaEngine.Profile
import EcmaParse.Es2026.AnnexB.Parser
import Ecma.Lower.Program
import Host.Test.Program
import Intl.Zones.Profiles
import Protocol.Batch
import Run.Turns

/-!
# What `lean-web-run` does: one test262 test at a time

Runs a script with the test host and answers in JSON (spec 004 FR18):

* `lean-web-run --host test262 [--profile <name>] --batch` answers one request for each line of standard input:
  `{"test": …, "mode": "strict" | "non-strict" | "module", "preludes": […], "steps": …}`, and `"canBlock": false` for an
  agent that cannot block, or `"parse": true` to be told only whether the test is a program.
* `lean-web-run --host test262 [--profile <name>] [--strict | --module] [--prelude <file>]… [--steps <n>] [--cannot-block]
  [--parse] <test>` answers one request.

`--profile` says whose answers a run gives where the standard leaves the choice to engines (spec 012 FR8): those of an
engine, or what test262 asserts, which is what a run without it gives (spec 002 FR1).

With `--drop-every <n>`, in both forms, the runner lets go of what a run can't reach after every `n` steps (`Run.Live.drop`). No answer depends
on it but its `recomputed`, which says how often something was needed after all. With `--drop-all` it lets go of everything, so that a test sees
the same answers come from states that were computed again.

The configuration after the preludes is kept for the next request with the same ones: a configuration is a
value, so every request starts from the same one. `Run.takeTurns` makes the choices of a run, and the same files give the
same run.
-/

namespace Run.Test262

open Ecma Ecma.Machine Host Protocol
open EcmaEngine (Profile)

/-! ## The machine -/

/-- The model: ECMA-262's data, with the answers of a profile (spec 012 FR8). -/
abbrev M (p : Profile) : Model := EcmaEngine.withAnswers p (Intl.Zones.answers p)

/-- What a text gives where the implementation has more time zones than UTC, or that one alone: with more it answers itself where the text has the steps for UTC. -/
def inZones (zones : EcmaEngine.TimeZones) (es : Notation.Program) : Notation.Program :=
  match zones with
  | .utc => es
  | _ => Intl.Zones.withZones es

/-- A program of the language and the test host's algorithms, ready to run with its parser. -/
def withHost (es : Notation.Program) (parser : ParserOps) (host := Host.Test.program) : Except String Machine.Program :=
  match Notation.Program.link [es, host] with
  | .ok p => .ok (lower p parser)
  | .error (.definedTwice n) => .error s!"{Name.toString n} is defined twice"
  | .error (.notDeclared n) => .error s!"{Name.toString n} is not declared"

/-- ES2026, ready to run. A profile says whether Annex B is on, as engines have it (spec 012 FR9): then the program and its parser are the
ones with the annex. The texts that came after ES2026 are not in it: `Run.Later.program?` has them. -/
def program? (p : Profile) : Except String Machine.Program :=
  match p.annexB with
  | true => withHost (inZones p.timeZones Ecma.Gen.Es2026.AnnexB.program) EcmaParse.Es2026.AnnexB.edition.ops
  | false => withHost (inZones p.timeZones Ecma.Gen.Es2026.program) EcmaParse.Es2026.edition.ops

/-! ## Answers -/

-- What follows is for any model: a text after ECMA-262 can leave more to the implementation than a profile answers (`Run.Later`).
variable {M : Model}

/-- An answer of the protocol. -/
structure Answer where
  completion : String
  /-- The prelude that the completion comes from. -/
  inFile : Option String := none
  error : Option (String × String) := none
  printed : List String := []
  steps : Nat
  /-- How often the runner needed something again that it had let go of (`Run.Live.drop`). It should never. -/
  recomputed : Nat := 0

/-- What an asynchronous test said it did: `$DONE` prints one of two texts (test262's
`harness/doneprintHandle.js`). -/
def async (printed : List String) : Json :=
  if printed.any (·.startsWith "Test262:AsyncTestFailure:") then .str "failed"
  else if printed.contains "Test262:AsyncTestComplete" then .str "done"
  else .null

def Answer.toJson (a : Answer) : Json :=
  .obj [("completion", .str a.completion), ("in", a.inFile.elim .null .str),
    ("error", a.error.elim .null fun (name, message) =>
      .obj [("name", .str name), ("message", .str message)]),
    ("printed", .arr (a.printed.map .str)), ("async", async a.printed), ("steps", .num a.steps),
    ("recomputed", .num a.recomputed)]

/-- The step of an algorithm, as the standard numbers it. -/
def showStep (step : Nat) : String :=
  let rec digits : Nat → Nat → List Nat → List Nat
    | 0, _, acc => acc
    | _, 0, acc => acc
    | f + 1, n, acc => digits f (n / 256) (n % 256 :: acc)
  ".".intercalate ((digits 16 step []).map toString)

/-- How a run that did not finish is reported: `completion` and an error that says why. -/
def stopped : Stop → String × String × String
  | .assertionFailed alg step => ("assert-failed", "Assert", s!"{Name.toString alg}, step {showStep step}")
  | .limit which => ("limit", "limit", Name.toString which)
  | .invalidChoice => ("limit", "limit", "choice")
  | .unsupported what => ("unsupported", "unsupported", Name.toString what)
  -- the transcription or the machine has no meaning for this step yet, so it is no answer
  | .stuck alg step why =>
    ("unsupported", "stuck", s!"{Name.toString alg}, step {showStep step}: {Name.toString why}")

/-! ## Running -/

/-- What a request does: it may read files, and it stops with an answer when a part of it does not end
normally. -/
abbrev Run := ExceptT Answer IO

/-- A result that ends a request. -/
def fail {α : Type} (c : Conf M) (completion name message : String) : Run α :=
  throw { completion, error := some (name, message), printed := Host.Test.printed c.ledger,
          steps := c.steps }

/-- The answer of a run that threw. -/
def thrown {α : Type} (completion : String) (v : Value M) (c : Conf M) : Run α :=
  let (name, message) := Host.Test.describe c.store v
  fail c completion name message

/-- Run an algorithm of the host in the first agent to its end, within a budget of steps for the whole request. -/
def runAlg (P : Machine.Program) (l : Limits M) (alg : AlgId) (args : List (Value M)) (r : Live M P) :
    Run (Value M × Live M P) := do
  let halt (why : Stop) (c : Conf M) : Run (Value M × Live M P) :=
    let (completion, name, message) := stopped why
    fail c completion name message
  match r.run (call P alg args) with
  | (some why, r) => halt why r.state
  | (none, r) => match ← takeTurns P l r 0 0 none with
    | (.done v, r) => return (v, r)
    | (.stop why, r) => halt why r.state
    | (.outOfSteps, r) => fail r.state "out-of-steps" "out-of-steps" ""
    | (.allWait, r) =>
      if isIdle P r.state then return (unused, r)
      match r.state.ledger.errors.getLast? with
      | some e => fail r.state "throw" e.name e.message
      | none => fail r.state "out-of-steps" "out-of-steps" "every agent waits for another one"

/-- UTF-16 code units of a text. -/
def unitsOf (s : String) : List Nat := Utf16.unitsOfString s

/-- A text as a String of the machine. -/
def strOf (s : String) : Value M := .str (M.strOfUnits (unitsOf s))

/-- The answer for a source text with errors: are they the grammar's doing, or early errors? -/
def refused {α : Type} (P : Machine.Program) (goal : Name) (source : List Nat) (errors : Ref) (c : Conf M) :
    Run α :=
  let completion := match P.parser.parse goal 0 false source with
    | .ok _ => "early-error"
    | .error _ => "parse-error"
  thrown completion ((M.elems c.store errors).headD .undefined) c

/-- Run the jobs that are waiting, and those that others start, to the end. An error that one of them did not catch is in the ledger: “Once evaluation
of a Job starts, it must run to completion before evaluation of any other Job starts” (§9.5), and the others run all the same. -/
def runTasks (P : Machine.Program) (l : Limits M) (r : Live M P) : Run (Live M P) := do
  let (_, r) ← runAlg P l n%"TestHost.RunTasks" [] r
  return r

/-- `runTasks`, after which an error that nothing caught ends the request. -/
def runJobs (P : Machine.Program) (l : Limits M) (r : Live M P) : Run (Live M P) := do
  let r ← runTasks P l r
  match r.state.ledger.errors.getLast? with
  | some e => fail r.state "throw" e.name e.message
  | none => return r

/-- Run a script in the realm of `context`, then the jobs that are waiting: those of a script that throws, too, as in the shells of SpiderMonkey and
JavaScriptCore. What the error says is what it said before they ran. -/
def runScript (P : Machine.Program) (l : Limits M) (context : Value M) (path : String) (source : List Nat)
    (r : Live M P) : Run (Live M P) := do
  let (v, r) ← runAlg P l n%"TestHost.RunScript"
    [context, .text (M.strOfUnits source), strOf path] r
  match v with
  | .list errors => refused P n%"Script" source errors r.state
  | .completion t v _ => match Nat.beq t n%"normal" with
    | true => runJobs P l r
    | false =>
      let (name, message) := Host.Test.describe r.state.store v
      let r ← runTasks P l r
      fail r.state "throw" name message
  | _ => runJobs P l r

/-- Say whether a source text is a program, and run nothing (spec 015 FR7). -/
def parseOnly (P : Machine.Program) (l : Limits M) (context : Value M) (goal : Name) (source : List Nat)
    (r : Live M P) : Run (Live M P) := do
  let (v, r) ← runAlg P l n%"TestHost.Parse" [context, .text (M.strOfUnits source), .enum goal] r
  match v with
  | .list errors => refused P goal source errors r.state
  | _ => return r

/-- What a promise was rejected with; `none` when it was not. -/
def rejection (c : Conf M) : Value M → Option (Value M)
  | .obj o => match M.field c.store o n%"PromiseState" with
    | .enum state =>
      if Nat.beq state n%"rejected" then some (M.field c.store o n%"PromiseResult") else none
    | _ => none
  | _ => none

/-- Run a module in the realm of `context`: load the modules it imports, link it, evaluate it, and run the
jobs that are waiting. An error before the evaluation is one of the resolution (test262's phases). -/
def runModule (P : Machine.Program) (l : Limits M) (context : Value M) (path : String) (source : List Nat)
    (r : Live M P) : Run (Live M P) := do
  let (v, r) ← runAlg P l n%"TestHost.LoadMain"
    [context, .text (M.strOfUnits source), strOf path] r
  let main ← match v with
    | .record main => pure main
    | .list errors => refused P n%"Module" source errors r.state
    | _ => fail r.state "unsupported" "stuck" "TestHost.LoadMain"
  let module := M.field r.state.store main n%"Module"
  let loading := M.field r.state.store main n%"Promise"
  let l := { l with held := module :: loading :: l.held }
  let r ← runJobs P l r
  if let some error := rejection r.state loading then thrown "resolution-error" error r.state
  let (v, r) ← runAlg P l n%"TestHost.LinkMain" [context, module] r
  if let .completion t v _ := v then
    unless Nat.beq t n%"normal" do thrown "resolution-error" v r.state
  let (evaluation, r) ← runAlg P l n%"TestHost.EvaluateMain" [context, module] r
  let r ← runJobs P { l with held := evaluation :: l.held } r
  if let some error := rejection r.state evaluation then thrown "throw" error r.state
  return r

/-- The configuration with a new realm, and the realm's execution context. -/
def newRealm (P : Machine.Program) (l : Limits M) : Run (Value M × Live M P) := do
  let c ← match Machine.start P (TestHost M) n%"TestHost.NewRealm" [] {} with
    | .ok c => pure ⟨.ofConfig c, 0⟩
    | .error why =>
      let (completion, name, message) := stopped why
      throw { completion, error := some (name, message), steps := 0 }
  let (v, r) ← runAlg P l n%"TestHost.NewRealm" [] { conf := .of c }
  match v with
  | .completion _ v _ => return (v, r)
  | v => return (v, r)

/-! ## Requests -/

structure Request where
  test : String
  mode : String := "non-strict"
  preludes : List String := []
  steps : Nat := 100000000
  /-- The [[CanBlock]] field of the agent that runs the test (§9.6). -/
  canBlock : Bool := true
  /-- Only say whether the test is a program. Nothing runs, the preludes included. -/
  parse : Bool := false

/-- The preludes that run before the test. -/
def Request.before (r : Request) : List String := if r.parse then [] else r.preludes

/-- Everything a request starts from: the configuration after the preludes, or the answer of the prelude
that failed. -/
structure Prepared (M : Model) (P : Machine.Program) where
  /-- Each file with what stood in it, the last one first. -/
  preludes : List (String × String)
  budget : Nat
  state : Except Answer (Value M × Live M P)

/-- The first agent cannot block. -/
def cannotBlock (c : Conf M) : Conf M :=
  let set (σ : M.Store) (a : Agent M) := M.setField σ a.record n%"CanBlock" (.bool false)
  { c with cluster := { c.cluster with store := (c.cluster.agents.take 1).foldl set c.cluster.store } }

/-- How many prepared configurations are kept, those that were used last: requests with the same preludes, or the same first
ones, come one after the other. -/
def kept : Nat := 16

/-- What a request starts from, among the configurations that are kept or new. After fewer of the preludes it is one that other
requests may start from, so that is kept too. -/
def prepared (P : Machine.Program) (budget : Nat) (dropping : Dropping) :
    (preludes : List (String × String)) → (cache : List (Prepared M P)) → IO (Prepared M P × List (Prepared M P))
  | preludes, cache => do
    if let some i := cache.findIdx? fun x => x.preludes == preludes && x.budget == budget then
      if let some x := cache[i]? then return (x, x :: cache.eraseIdx i)
    let l : Limits M := { budget, dropping }
    let (state, cache) ← match preludes with
      | [] => pure (← (newRealm (M := M) P l).run, cache)
      | (file, source) :: before =>
        let (x, cache) ← prepared P budget dropping before cache
        let state ← match x.state with
          | .ok (context, r) =>
            match ← (runScript P { l with held := [context] } context file (unitsOf source) { conf := .of r.state }).run with
            | .ok r => pure (.ok (context, r))
            | .error a => pure (.error { a with inFile := some file })
          | .error a => pure (.error a)
        pure (state, cache)
    -- It is kept for other requests, so what no run can reach goes at once.
    let state := state.map fun (context, r) => (context, r.drop { every := some 0 } [context])
    let x : Prepared M P := { preludes, budget, state }
    return (x, (x :: cache).take kept)

/-- The preludes of a request as they are now, the last one first. -/
def Request.sources (r : Request) : IO (List (String × String)) :=
  r.before.reverse.mapM fun (file : String) => do return (file, ← IO.FS.readFile file)

/-- Answer a request. -/
def answer (P : Machine.Program) (dropping : Dropping) (prepared : Prepared M P) (r : Request) : IO Answer := do
  match prepared.state with
  | .error a => return a
  | .ok (context, start) =>
    let start : Live M P := { conf := .of (if r.canBlock then start.state else cannotBlock start.state) }
    let l : Limits M := { budget := r.steps, dropping, held := [context] }
    let source ← IO.FS.readFile r.test
    let isModule := r.mode == "module"
    let source := unitsOf (if r.mode == "strict" then "\"use strict\";\n" ++ source else source)
    let ran := if r.parse then parseOnly P l context (if isModule then n%"Module" else n%"Script") source start
      else if isModule then runModule P l context r.test source start
      else runScript P l context r.test source start
    match ← ran.run with
    | .ok r => return { completion := "normal", printed := Host.Test.printed r.state.ledger, steps := r.state.steps }
    | .error a => return a

/-- Prepare for a request and answer it. The answer says how often the runner had to compute a state again. -/
def answerFrom (P : Machine.Program) (dropping : Dropping) (cache : List (Prepared M P)) (r : Request) : IO (Answer × List (Prepared M P)) := do
  let before ← recomputations.get
  let (start, cache) ← prepared P r.steps dropping (← r.sources) cache
  let a ← answer P dropping start r
  return ({ a with recomputed := (← recomputations.get) - before }, cache)

/-! ## The command line -/

/-- How much stack a run needs, in KiB: what the runner does to a parse tree is as deep as the tree, about a kilobyte for each
level, and a text of a few million statements fills the stack that a thread has by default. Lean's runtime reads
`LEAN_STACK_SIZE_KB` while it starts and gives the thread that runs `main` a stack of that size; what is really taken is what the
run touches, so a stack that is never used costs nothing but addresses. Whoever starts a runner sets it (spec 004 FR18); on the
command line it is for the person to set, and `usage` says so. -/
def stackRoom : Nat := 64 * 1024 * 1024

/-- The ways to run a test. -/
def modes : List String := ["strict", "non-strict", "module"]

/-- The request that a JSON value asks. One that says something that this runner does not know is refused: it would do something
else than it was asked. -/
def readRequest (j : Json) : Except String Request := do
  j.only ["test", "mode", "preludes", "steps", "canBlock", "parse"]
  let strings (j : Json) := j.arr?.bind (·.mapM Json.str?)
  let mode (j : Json) := j.str?.filter fun mode => modes.any (· = mode)
  return { test := ← j.get "test" Json.str?, mode := ← j.get "mode" mode,
           preludes := ← j.get "preludes" strings, steps := ← j.get "steps" Json.nat?,
           canBlock := ← j.getD "canBlock" Json.bool? true, parse := ← j.getD "parse" Json.bool? false }

/-- Answer one request of a batch, with the configurations that are kept. -/
def respond (P : Machine.Program) (dropping : Dropping) (cache : List (Prepared M P)) (j : Json) :
    Except String (IO (Json × List (Prepared M P))) := do
  let r ← readRequest j
  return do
    let (a, cache) ← answerFrom P dropping cache r
    return (a.toJson, cache)

def usage : String :=
  "usage: lean-web-run --host test262 [--profile <name>] --batch\n" ++
  "       lean-web-run --host test262 [--profile <name>] [--strict | --module] [--prelude <file>]... " ++
    "[--steps <n>] [--cannot-block] [--parse] <test>\n" ++
  "       --locales <file>, in both forms: Unicode's locale data, which `cldr data` writes; with them there is Intl\n" ++
  "       --drop-every <n>, in both forms: let go of what a run can't reach after every n steps\n" ++
  "       --drop-all, in both forms: let go of everything then, and compute it again\n" ++
  s!"       a text of millions of nested nodes needs a stack: LEAN_STACK_SIZE_KB={stackRoom} in the environment\n" ++
  s!"profiles: {", ".intercalate (Profile.all.map (·.1))}"

/-- Take `--profile <name>` out of the arguments. A run that names none answers as test262 asserts (spec 002 FR1). -/
def takeProfile : List String → Except String (Profile × List String)
  | "--profile" :: name :: as => match Profile.named? name with
    | some p => .ok (p, as)
    | none => .error s!"no profile is called `{name}`"
  | a :: as => do
    let (p, as) ← takeProfile as
    return (p, a :: as)
  | [] => .ok (.test262, [])

/-- Take `--locales <file>` out of the arguments. -/
def takeLocales : List String → Option String × List String
  | "--locales" :: file :: as => (some file, as)
  | a :: as => let (file, as) := takeLocales as; (file, a :: as)
  | [] => (none, [])

/-- Take `--drop-every <n>` and `--drop-all` out of the arguments: when the runner lets go of values, and of which. -/
def takeDropping : List String → Except String (Dropping × List String)
  | "--drop-every" :: n :: as => match Json.read n with
    | .ok (.num (.ofNat n)) => do
      let (d, as) ← takeDropping as
      return ({ d with every := some n }, as)
    | _ => .error s!"`{n}` is not a number of steps"
  | "--drop-all" :: as => do
    let (d, as) ← takeDropping as
    return ({ d with all := true }, as)
  | a :: as => do
    let (d, as) ← takeDropping as
    return (d, a :: as)
  | [] => .ok ({}, [])

/-- The arguments after `--host test262`, in the one-shot form. -/
def readArgs : List String → Request → Except String Request
  | [], r => if r.test.isEmpty then .error "no test" else .ok r
  | "--strict" :: as, r => readArgs as { r with mode := "strict" }
  | "--module" :: as, r => readArgs as { r with mode := "module" }
  | "--cannot-block" :: as, r => readArgs as { r with canBlock := false }
  | "--parse" :: as, r => readArgs as { r with parse := true }
  | "--prelude" :: f :: as, r => readArgs as { r with preludes := r.preludes ++ [f] }
  | "--steps" :: n :: as, r => match Json.read n with
    | .ok (.num (.ofNat n)) => readArgs as { r with steps := n }
    | _ => .error s!"`{n}` is not a number of steps"
  | a :: as, r =>
    if a.startsWith "--" || !r.test.isEmpty then .error s!"unexpected `{a}`"
    else readArgs as { r with test := a }

/-- What the runner is asked for, whatever thread it runs on. `read` gives what a run needs of the locale data, and `what` a model and a program for a profile and these data. `watch` is told the
program, and gives what is to be done before each answer. -/
def answerAll {Data : Type} (read : Option String → IO (Except String Data)) (what : Profile → Data → Except String ((_ : Model) × Machine.Program)) (args : List String)
    (watch : Machine.Program → IO (IO Unit) := fun _ => return pure ()) : IO UInt32 := do
  let fail (why : String) : IO UInt32 := do
    IO.eprintln s!"lean-web-run: {why}\n{usage}"
    return 2
  match args with
  | "--host" :: "test262" :: args =>
    let (p, args) ← match takeProfile args with
      | .ok x => pure x
      | .error why => return ← fail why
    let (dropping, args) ← match takeDropping args with
      | .ok x => pure x
      | .error why => return ← fail why
    let (locales, args) := takeLocales args
    -- A file that a request names has to be there.
    try
      let data ← match ← read locales with
        | .ok data => pure data
        | .error why => return ← fail why
      match what p data with
      | .error why => fail why
      | .ok ⟨M, P⟩ =>
       let before ← watch P
       match args with
        | ["--batch"] => Protocol.serveFrom [] fun cache j => (respond (M := M) P dropping cache j).map fun ask => do
          let answer ← ask
          before
          return answer
        | args => match readArgs args { test := "" } with
          | .error why => fail why
          | .ok r =>
            let (a, _) ← answerFrom (M := M) P dropping [] r
            before
            IO.println (toString a.toJson)
            return 0
    catch why =>
      IO.eprintln s!"lean-web-run: {(toString why).replace "\n" ""}"
      return 2
  | _ => fail "no host"

end Run.Test262
