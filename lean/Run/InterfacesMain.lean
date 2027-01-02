import Protocol.Batch
import Run.ClicksTest
import Run.FetchTest
import Run.FocusTest
import Run.HandlersTest
import Run.MessagesTest
import Run.ParserTest
import Run.InterfacesTest
import Run.ReflectingTest
import Run.StreamsTest
import Run.StructuredTest
import Run.TimeTest
import Run.TimersTest
import Run.WindowTest

/-!
# `lean-web-idl`

`lean-web-idl <global> <script>…` runs scripts in a realm with the interfaces of the web, whose global object is a `Window`, a `DedicatedWorkerGlobalScope`, or, for `shell`, of an interface of our own.
What a script prints goes to the output, and so does the error that ends it. Behind each script the event loop turns until nothing waits any more, so what its timers print is there before the next script runs.

Without arguments it answers the suite `idl`, a line of JSON for a line of JSON (spec 004 FR18). A request is `{"global", "script", "expression", "name"}`: the expression is evaluated in a realm where the script
of that file has run, in its first state each time. The answer has what it `gives`, and with a name also what the texts declare under it, `declares`: a list of names, or null when they declare nothing.

A test that somebody else wrote is a request `{"global", "features", "begin", "scripts", "expression", "steps"}`: the files of `scripts` run one after the other in a realm where those of `begin` have run, which are the same for many tests, then
the event loop turns until nothing waits any more, and what the expression gives then is the answer. A program that is in no file stands in `texts`, in the place of `scripts`. No script may take more than so many steps, and WebAssembly has the proposals that `features` names, by their words (`Wasm.Features.ofWords?`).
-/

open Run Run.Interfaces
open Protocol (Json)

structure Request where
  global : String
  features : Wasm.Features := {}
  /-- the scripts that other requests begin with, too -/
  begin : List String
  scripts : List String := []
  /-- the same, for scripts that are in the request itself -/
  texts : List String := []
  expression : String
  name : Option String := none
  steps : Nat := budget

/-- A list of files. -/
def files? (j : Json) : Option (List String) := do (← j.arr?).mapM Json.str?

def readRequest (j : Json) : Except String Request := do
  let global ← j.get "global" Json.str?
  let expression ← j.get "expression" Json.str?
  if (j.field? "scripts").isSome || (j.field? "texts").isSome then
    j.only ["global", "features", "begin", if (j.field? "texts").isSome then "texts" else "scripts", "expression", "steps"]
    let words ← j.get "features" Json.str?
    let some features := Wasm.Features.ofWords? words | throw s!"`{words}` names something that is no proposal of WebAssembly"
    let all ← j.get (if (j.field? "texts").isSome then "texts" else "scripts") files?
    let (scripts, texts) := if (j.field? "texts").isSome then ([], all) else (all, [])
    return { global, features, begin := ← j.get "begin" files?, scripts, texts, expression, steps := ← j.get "steps" Json.nat? }
  j.only ["global", "script", "expression", "name"]
  let name ← match j.field? "name" with
    | none | some .null => .ok none
    | some _ => some <$> j.get "name" Json.str?
  return { global, begin := [← j.get "script" Json.str?], expression, name }

/-- The realms after some scripts, by the global object, the proposals and the scripts' files. -/
abbrev Kept := List ((String × Wasm.Features × List String) × Except Over Live)

/-- What a run says that ended before it was over: what it needs and nobody has written, a limit, or a mistake of ours. -/
def Run.Interfaces.Over.json (over : Over) : Json := match over.stop with
  | some (.unsupported what) => Protocol.unsupported (Ecma.Name.toString what)
  | some (.limit which) => Protocol.limit (Ecma.Name.toString which)
  | _ => .obj [("stopped", .str over.why)]

def shownText (t : Web.Idl.Text) : String := String.ofList (t.map Char.ofNat)

/-- Runs scripts one after the other. -/
def Run.Interfaces.Live.runAll (R : Ready) (r : Live) (steps : Nat) (sources : List String) : Except Over Live := sources.foldlM (init := r) fun r source => do
  match ← r.run R source (steps := steps) with
  | (t, v, r) => if Nat.beq t n%"normal" then .ok r else .error { why := s!"a script throws {(Host.Test.describe r.store v).1}: {(Host.Test.describe r.store v).2}" }

def answer (R : Ready) (request : Request) (kept : Kept) : IO (Json × Kept) := do
  let name := request.name.map textOfString
  if let some up := name.bind lacks then return (Protocol.unsupported s!"{shownText up}, which it inherits from", kept)
  let key := (request.global, request.features, request.begin)
  let (begun, kept) ← match kept.lookup key with
    | some begun => pure (begun, kept)
    | none => do
      let sources ← request.begin.mapM fun (file : String) => IO.FS.readFile file
      let begun := do (← Live.new R request.global request.features).runAll R budget sources
      pure (begun, (key, begun) :: kept)
  let sources := request.texts ++ (← request.scripts.mapM fun (file : String) => IO.FS.readFile file)
  let begun := if sources.isEmpty then begun else do (← (← begun).runAll R request.steps sources).goOn R (turns := turns) (steps := request.steps)
  let declares := match name with
    | none => []
    | some name => [("declares", match namesUnder R.source.declared.all name with | some names => Json.arr (names.map (.str ∘ shownText)) | none => .null)]
  match begun >>= (·.gives R request.expression) with
  | .error over => return (over.json, kept)
  | .ok gives => return (.obj (("gives", .str gives) :: declares), kept)

/-- A request `{"held"}` names something of `Run.InterfacesTest`, `Run.FetchTest`, `Run.ReflectingTest`, `Run.StreamsTest`, `Run.StructuredTest`, `Run.HandlersTest`, `Run.WindowTest`, `Run.TimersTest`, `Run.MessagesTest`, `Run.ClicksTest`, `Run.FocusTest`, `Run.TimeTest` or `Run.ParserTest`, and the answer is whether it `holds`. -/
def held? (R : Ready) (j : Json) : Except String (Option Json) := do
  if (j.field? "held").isNone then return none
  j.only ["held"]
  let name ← j.get "held" Json.str?
  let some holds := (InterfacesTest.all ++ FetchTest.all ++ ReflectingTest.all ++ StreamsTest.all ++ StructuredTest.all ++ HandlersTest.all ++ WindowTest.all ++ TimersTest.all ++ MessagesTest.all ++ ClicksTest.all ++ FocusTest.all ++ TimeTest.all ++ ParserTest.all).lookup name | throw s!"nothing is held under the name `{name}`"
  return some (.obj [("holds", .bool (holds R))])

def main (args : List String) : IO UInt32 := do
  match args, ready () with
  | _, .error why => IO.eprintln why; return 2
  | [], .ok R => Protocol.serveFrom ([] : Kept) fun kept j => do
    if let some said := ← held? R j then return pure (said, kept)
    let request ← readRequest j
    return answer R request kept
  | global :: files, .ok R =>
    let sources ← files.mapM fun (file : String) => IO.FS.readFile file
    let (printed, why) := runScripts R (if global = "shell" then "ShellGlobalScope" else global) sources
    printed.forM fun line => IO.println line
    match why with
    | some why => IO.eprintln why; return 1
    | none => return 0
