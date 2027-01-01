import Protocol.Batch
import Run.ClicksTest
import Run.FetchTest
import Run.HandlersTest
import Run.MessagesTest
import Run.InterfacesTest
import Run.ReflectingTest
import Run.StreamsTest
import Run.StructuredTest
import Run.TimersTest
import Run.WindowTest

/-!
# `lean-web-idl`

`lean-web-idl <global> <script>…` runs scripts in a realm with the interfaces of the web, whose global object is a `Window`, a `DedicatedWorkerGlobalScope`, or, for `shell`, of an interface of our own.
What a script prints goes to the output, and so does the error that ends it. Behind each script the event loop turns until nothing waits any more, so what its timers print is there before the next script runs.

Without arguments it answers the suite `idl`, a line of JSON for a line of JSON (spec 004 FR18). A request is `{"global", "script", "expression", "name"}`: the expression is evaluated in a realm where the script
of that file has run, in its first state each time. The answer has what it `gives`, and with a name also what the texts declare under it, `declares`: a list of names, or null when they declare nothing.
-/

open Run Run.Interfaces
open Protocol (Json)

structure Request where
  global : String
  script : String
  expression : String
  name : Option String

def readRequest (j : Json) : Except String Request := do
  j.only ["global", "script", "expression", "name"]
  let name ← match j.field? "name" with
    | none | some .null => .ok none
    | some _ => some <$> j.get "name" Json.str?
  return { global := ← j.get "global" Json.str?, script := ← j.get "script" Json.str?, expression := ← j.get "expression" Json.str?, name }

/-- The realms after a script, by the global object and the script's file. -/
abbrev Kept := List ((String × String) × Except Over Live)

/-- What a run says that ended before it was over: what it needs and nobody has written, a limit, or a mistake of ours. -/
def Run.Interfaces.Over.json (over : Over) : Json := match over.stop with
  | some (.unsupported what) => Protocol.unsupported (Ecma.Name.toString what)
  | some (.limit which) => Protocol.limit (Ecma.Name.toString which)
  | _ => .obj [("stopped", .str over.why)]

def shownText (t : Web.Idl.Text) : String := String.ofList (t.map Char.ofNat)

def answer (R : Ready) (request : Request) (kept : Kept) : IO (Json × Kept) := do
  let name := request.name.map textOfString
  if let some up := name.bind lacks then return (Protocol.unsupported s!"{shownText up}, which it inherits from", kept)
  let key := (request.global, request.script)
  let (begun, kept) ← match kept.lookup key with
    | some begun => pure (begun, kept)
    | none => do
      let script ← IO.FS.readFile request.script
      let begun := do
        match ← (← Live.new R request.global).run R script with
        | (t, v, r) => if Nat.beq t n%"normal" then .ok r else .error { why := s!"the script throws {(Host.Test.describe r.store v).1}" }
      pure (begun, (key, begun) :: kept)
  let declares := match name with
    | none => []
    | some name => [("declares", match namesUnder R.source.declared.all name with | some names => Json.arr (names.map (.str ∘ shownText)) | none => .null)]
  match begun >>= (·.gives R request.expression) with
  | .error over => return (over.json, kept)
  | .ok gives => return (.obj (("gives", .str gives) :: declares), kept)

/-- A request `{"held"}` names something of `Run.InterfacesTest`, `Run.FetchTest`, `Run.ReflectingTest`, `Run.StreamsTest`, `Run.StructuredTest`, `Run.HandlersTest`, `Run.WindowTest`, `Run.TimersTest`, `Run.MessagesTest` or `Run.ClicksTest`, and the answer is whether it `holds`. -/
def held? (R : Ready) (j : Json) : Except String (Option Json) := do
  if (j.field? "held").isNone then return none
  j.only ["held"]
  let name ← j.get "held" Json.str?
  let some holds := (InterfacesTest.all ++ FetchTest.all ++ ReflectingTest.all ++ StreamsTest.all ++ StructuredTest.all ++ HandlersTest.all ++ WindowTest.all ++ TimersTest.all ++ MessagesTest.all ++ ClicksTest.all).lookup name | throw s!"nothing is held under the name `{name}`"
  return some (.obj [("holds", .bool (holds R))])

def main (args : List String) : IO UInt32 := do
  match args, ready with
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
