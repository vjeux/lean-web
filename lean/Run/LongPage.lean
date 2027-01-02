import Run.Page
import Run.Turns

/-!
# A page that runs for long

`Run.Page` has the program of a page: the texts of the web with HTML's own event loop and its loader of modules, and files for the network. It keeps every value that the page ever made. Here a page runs for 10⁹ steps and
more, so the runner lets go from time to time of all that the page can't reach any more (`letGoInTime`), as that of ECMA-262's suite does (`Run.Turns`).

The page's server shows a folder: a file is read when the page asks for it. Scripts run one after the other in the page's window, each in a task of its own (`Idl.RunScript`), and the event loop turns behind each until
nothing waits any more. What goes next is `Run.Interfaces.theNext`, and a frame comes when somebody waits for it and nothing else is to be done.

A program that runs more than this has its own operations on the store (`Ready.onTheStore`).
-/

namespace Run.LongPage

open Ecma Ecma.Notation
open Host.Test (var unused operation)
open Machine (Again)
open Interfaces (M)
open Page (source steps)

/-! ## What a page has beside the texts -/

def globalOf (context : Expr) : Expr := .field (.prim .component [context, .lit (.enum n%"Realm")]) n%"GlobalObject"

/-- Whether somebody waits for the next frame: a worker has no document, and nothing is drawn there. -/
def awaitsAFrame : Alg := operation n%"Page.AwaitsAFrame" [n%"context"] [
  .let_ 1 n%"global" (globalOf (var n%"context")),
  .if_ 2 (.not (.hasSlot (var n%"global") n%"Window")) [.return_ 0x0201 Page.no] [],
  .return_ 3 (.call n%"MightHavePendingRenderingUpdates" [var n%"global"])]

/-- “Queue a global task on the rendering task source given _navigable_'s active window to update the rendering” (HTML §8.1.7.3), as far as there is something to see of it: “run the animation frame callbacks for
_doc_”, and behind it WebGPU §21.4, “When updating the rendering of a WebGPU canvas”, for each canvas of the document that has one. -/
def queueAFrame : Alg := operation n%"Page.QueueAFrame" [n%"context"] [
  .let_ 1 n%"global" (globalOf (var n%"context")),
  .let_ 2 n%"document" (.field (var n%"global") n%"associated Document"),
  .perform 3 (.call n%"QueueAGlobalTask" [source n%"rendering task source", var n%"global", steps [] [n%"document"] [
    .perform 0x01 (.call n%"RunTheAnimationFrameCallbacks" [var n%"document", .prim .toNumber [.call n%"UnsafeSharedCurrentTime" []]]),
    .forEach 0x02 n%"node" (.call n%"InclusiveDescendants" [var n%"document"]) [
      .if_ 0x0201 (.and [.hasSlot (var n%"node") n%"canvas context mode", .is (.field (var n%"node") n%"canvas context mode") (.lit (.enum n%"webgpu"))])
        [.perform 0x020101 (.call n%"UpdatingTheRenderingOfAWebGPUCanvas" [.field (var n%"node") n%"rendering context"])] []],
    .return_ 0x03 unused]]),
  .return_ 4 unused]

/-- The shell of a page with what this one has besides, or the name of a stand-in that two of them have. -/
def shell : Except String Program := do
  let page ← Page.shell
  return { page with algs := ← Interfaces.withoutTwice (page.algs.toList ++ [awaitsAFrame, queueAFrame].map fun a => (a.id, a)) }

/-! ## Running -/

/-- Everything a run starts from. -/
structure Ready where
  program : Machine.Program
  source : Web.Bindings.Source
  onTheStore : Web.StoreOps M := fun _ _ => none
  /-- The interface of the global object. -/
  global : String := "Window"
  /-- The folder that the page's server shows. -/
  folder : String := ""
  /-- An algorithm whose calls are printed. -/
  watch : Option Name := none
  /-- Where it is counted how many steps each algorithm takes itself and for how many nanoseconds, if somebody asks for that. -/
  profile : Option (IO.Ref (Std.HashMap Name (Nat × Nat))) := none
  /-- What a program prints that watches in its own way: of the activations before and after each step. -/
  asked : Machine.Program → (before after : List (Ecma.Frame M.toSorts)) → Option (IO Unit) := fun _ _ _ => none

def ready (onTheStore : Web.StoreOps M := fun _ _ => none) : Except String Ready := do
  match Program.link (Page.language :: (← shell) :: Page.webs) with
  | .error (.definedTwice n) => .error s!"{Name.toString n} is defined twice"
  | .error (.notDeclared n) => .error s!"{Name.toString n} is not declared"
  | .ok p => return { program := lower p EcmaParse.Es2026.AnnexB.Next.Later.edition.ops, source := ← Interfaces.sourceOf p.algs, onTheStore }

abbrev hostOf (R : Ready) (agent : Ref) : HostOps M := Interfaces.host R.source agent R.onTheStore

abbrev Conf (R : Ready) (agent : Ref) := Machine.Config M (hostOf R agent)

/-- The state of a run with any host, and what it takes to compute it again (`Run.Live`, for a host with one agent). -/
structure Going (H : HostOps M) where
  conf : Again (Machine.Config M H)
  /-- After how many steps the run last let go of what it couldn't reach. -/
  dropped : Nat := conf.state.steps
  /-- How much there was to look at then. -/
  stayed : Nat := 0

namespace Going
variable {H : HostOps M}

abbrev state (r : Going H) : Machine.Config M H := r.conf.state

/-- One change of the state. -/
def run {β : Type} (r : Going H) (f : Machine.Config M H → β × Machine.Config M H) : β × Going H := match r with
  | { conf, dropped, stayed } => match conf.run f with
    | (b, conf) => (b, { conf, dropped, stayed })

/-- When the run lets go of values the next time: the search for what it can reach takes about a step's time for each thing that it looks at. -/
def dropsAt (r : Going H) : Nat := r.dropped + max 1000000 (8 * r.stayed)

def withStore (c : Machine.Config M H) (σ : M.Store) : Machine.Config M H := { c with store := σ }

theorem withStore_store (c : Machine.Config M H) : withStore c c.store = c := rfl

/-- The addresses that a run can go on from. `held` are the values that the runner and the host have. -/
def rootsOf (held : List (Value M)) (c : Machine.Config M H) : Been × List Ref := match held.foldl (Val.addRefsBy look) ({}, []) with
  | (been, refs) => c.frames.foldl (Frame.addRefsBy look) (been, c.agent :: c.context ++ refs)

/-- Let go of what the run can't reach. -/
def dropNow (held : List (Value M)) (r : Going H) : Going H :=
  let steps := r.state.steps
  let activations := r.state.frames.length
  let (been, roots) := rootsOf held r.state
  match r with
  | { conf, .. } => match conf.forget (·.store) withStore withStore_store counted (fun _ => rfl) look been roots with
    | ((been, stayed), conf) => { conf, dropped := steps, stayed := activations + been.size + stayed }

/-- spec 011 FR15, spec 002 FR3: letting go of values changes no state. -/
theorem state_dropNow (held : List (Value M)) (r : Going H) : (r.dropNow held).state = r.state := by
  obtain ⟨conf, dropped, stayed⟩ := r
  exact Again.forget_state (x := conf) (withStore := withStore) (h := withStore_store) (hw := fun _ => rfl)

end Going

/-- The state of a run of a page. -/
abbrev Live (R : Ready) (agent : Ref) := Going (hostOf R agent)

/-- Let go of what neither the page nor the runner can reach. `held` are the values that the runner itself has. -/
def letGo {R : Ready} {agent : Ref} (held : List (Value M)) (r : Live R agent) : Live R agent := r.dropNow (held ++ r.state.host.page.values)

/-- `letGo`, if it is time for that. -/
def letGoInTime {R : Ready} {agent : Ref} (held : List (Value M)) (r : Live R agent) : Live R agent := if r.state.steps < r.dropsAt then r else letGo held r

/-- How a run that stops is reported. -/
structure Over where
  why : String
  printed : List String := []
  steps : Nat := 0

abbrev Run := ExceptT Over IO

/-- What the page printed so far. -/
def printedOf {R : Ready} {agent : Ref} (c : Conf R agent) : List String := c.host.printed.reverse

/-- What nobody caught so far (HTML §8.1.4.6, §8.1.4.7), in the order in which it was reported. -/
def errorsOf {R : Ready} {agent : Ref} (c : Conf R agent) : List String :=
  c.host.page.ledger.errors.reverse.map fun one => if one.name.isEmpty then one.message else s!"{one.name}: {one.message}"

def over {α : Type} {R : Ready} {agent : Ref} (why : String) (c : Conf R agent) : Run α := throw { why, printed := printedOf c, steps := c.steps }

/-- How a piece of a run ended: the next step may need a choice. -/
inductive Paused where
  | done (v : Value M)
  | stop (why : Stop)
  | outOfSteps
  | needs (what : Web.Need)

/-- What the next step needs. -/
def needOf {R : Ready} {agent : Ref} (c : Conf R agent) : Web.Need := match Machine.nextCall R.program c with
  | some (alg, args) => Web.need alg args c.store
  | none => .work

/-- Goes on until the run has taken `last` steps or needs something. -/
def piece {R : Ready} {agent : Ref} (last : Nat) (choices : List Host.Choice) (c : Conf R agent) : Paused × Conf R agent :=
  match Machine.run (last - c.steps) R.program (hostOf R agent) c choices with
  | .done v c _ => (.done v, c)
  | .stop why c _ => (.stop why, c)
  | .outOfSteps c _ => (.outOfSteps, c)
  | .needsChoice c => (.needs (needOf c), c)

/-- How many steps a run may take, and the values that the runner has. -/
structure Limits where
  budget : Nat := 1000000000000
  held : List (Value M) := []

/-- What is chosen, at some number of steps (`Run.Page.first`). -/
def choiceFor {R : Ready} {agent : Ref} (c : Conf R agent) (need : Web.Need) : Option Host.Choice := Page.first c.host.page c.steps need

/-- Runs an algorithm to its end. -/
partial def go {R : Ready} {agent : Ref} (l : Limits) (r : Live R agent) (choices : List Host.Choice) : Run (Value M × Live R agent) := do
  let r := letGoInTime l.held r
  let (paused, r) := r.run (piece (min l.budget r.dropsAt) choices)
  match paused with
  | .done v => return (v, r)
  | .stop why => over (Interfaces.shown why ++ Interfaces.whereItWas r.state.frames) r.state
  | .outOfSteps => if r.state.steps ≥ l.budget then over s!"out of steps{Interfaces.whereItWas r.state.frames}" r.state else go l r []
  | .needs need => match choiceFor r.state need with
    | some choice => go l r [choice]
    | none => over s!"it waits for nothing{Interfaces.whereItWas r.state.frames}" r.state

/-- A value in a few characters. -/
def brief (σ : M.Store) : (fuel : Nat) → Value M → String
  | 0, _ => "…"
  | fuel + 1, v => match v with
    | .str s => (Host.Test.textOf s).quote
    | .math (.int i) => toString i
    | .num x => match Machine.Prim.intOfNum x with | some i => s!"{i}𝔽" | none => "a Number"
    | .bool b => toString b
    | .enum x => s!"~{Name.toString x}~"
    | .null => "null"
    | .undefined => "undefined"
    | .list r => s!"« {", ".intercalate (((M.elems σ r).take 8).map (brief σ fuel))} »"
    | .record r => s!"{((M.kind σ r).map Name.toString).getD "Record"} \{…}"
    | .completion t v _ => s!"{Name.toString t}({brief σ fuel v})"
    | .obj _ => "an Object"
    | _ => "…"

/-- Runs an algorithm to its end and prints what `from_` calls, whenever it does, with the values that come back, and what the program itself asks for (`Ready.asked`): for whoever looks for the place of a mistake. -/
partial def watched {R : Ready} {agent : Ref} (l : Limits) (from_ : Name) (c : Conf R agent) (choices : List Host.Choice) (inside : Option Nat) : Run (Value M × Live R agent) := do
  let depth := c.frames.length
  match Machine.step R.program (hostOf R agent) c with
  | .next c' =>
    let now := c'.frames.length
    if let some act := R.asked R.program c.frames c'.frames then act
    let name := match c'.frames.head? with | some (.alg id ..) => id | _ => 0
    let inside := match inside with
      | some d => if now < d then none else some d
      | none => if now > depth && Nat.beq name from_ then some now else none
    if let some d := inside then
      if now > depth then IO.eprintln s!"{String.ofList (List.replicate (now - d) ' ')}{Name.toString name}"
      if now < depth then if let some (.alg _ at_ locals _) := c'.frames.head? then
        IO.eprintln s!"{String.ofList (List.replicate (now - d) ' ')}back in {Name.toString name}:{at_}: {", ".intercalate (locals.toList.map (brief c'.store 2))}"
    watched l from_ c' choices inside
  | .needs c _ => match choices.head? <|> choiceFor c (needOf c) with
    | some choice => match piece (c.steps + 1) [choice] c with
      | (.outOfSteps, c) => watched l from_ c choices.tail inside
      | (_, c) => go l { conf := .of c } []
    | none => over "it waits for nothing" c
  | _ => go l { conf := .of c } choices

/-- Runs an algorithm to its end and counts how many steps each algorithm takes itself, and how many nanoseconds they take: for whoever looks for what takes long. -/
partial def countedSteps (l : Limits) (counts : Std.HashMap Name (Nat × Nat)) {R : Ready} {agent : Ref} (c : Conf R agent) (choices : List Host.Choice) (began : Nat) : Run (Value M × Live R agent × Std.HashMap Name (Nat × Nat)) := do
  let name := match c.frames.head? with | some (.alg id ..) => id | _ => 0
  match Machine.step R.program (hostOf R agent) c with
  | .next c =>
    let now ← IO.monoNanosNow
    countedSteps l (counts.alter name fun n => let (steps, time) := n.getD (0, 0); some (steps + 1, time + (now - began))) c choices now
  | .needs c _ => match choices.head? <|> choiceFor c (needOf c) with
    | some choice => match piece (c.steps + 1) [choice] c with
      | (.outOfSteps, c) | (.needs _, c) => countedSteps l counts c choices.tail (← IO.monoNanosNow)
      | (_, c) => return (← go l { conf := .of c } []) |> fun (v, r) => (v, r, counts)
    | none => over "it waits for nothing" c
  | _ => match (← go l { conf := .of c } choices) with
    | (v, r) => return (v, r, counts)

/-- Calls an algorithm, when the one before it has returned. The choices are the first ones that it takes. -/
def call {R : Ready} {agent : Ref} (l : Limits) (alg : AlgId) (args : List (Value M)) (r : Live R agent) (choices : List Host.Choice := []) : Run (Value M × Live R agent) := do
  let (why, r) := r.run fun c => match c with
    | { frames, context, agent, store, host, steps } => match Machine.activate R.program alg args store with
      | .ok (frame, store) => (none, { frames := [frame], context, agent, store, host, steps })
      | .error why => (some why, { frames, context, agent, store := M.empty, host, steps })
  match why, R.profile, R.watch with
  | some why, _, _ => throw { why := Interfaces.shown why }
  | none, some profile, _ =>
    let (v, r, counts) ← countedSteps l (← profile.get) r.state choices (← IO.monoNanosNow)
    profile.set counts
    return (v, r)
  | none, none, some name => watched l name r.state choices none
  | none, none, none => go l r choices

/-! ## The page -/

/-- The type of a file by the end of its name, as a server says it (RFC 9110, §8.3). -/
def typeOf (path : System.FilePath) : String := match path.extension with
  | some "html" => "text/html; charset=utf-8"
  | some "js" | some "mjs" => "text/javascript; charset=utf-8"
  | some "json" => "application/json"
  | some "wasm" => "application/wasm"
  | _ => "application/octet-stream"

/-- Where the page's server is. -/
def server : String := "http://localhost/"

/-- What the server has for an address: the file of its path in the folder, without the query. -/
def answerOf (folder : String) (url : Utf16) : IO Host.ResponseSpec := do
  let address := Host.Test.textOf (M.strLit url)
  unless address.startsWith server do return Page.notFound
  let path : System.FilePath := folder ++ "/" ++ ((address.drop server.length).toString.takeWhile fun c => c ≠ '?' && c ≠ '#').toString
  try return .response { status := 200, statusText := "OK".toUTF8, headers := [("Content-Type".toUTF8, (typeOf path).toUTF8)], body := ← IO.FS.readBinFile path }
  catch _ => return Page.notFound

/-- The server gets the files that requests wait for. -/
def withFiles {R : Ready} {agent : Ref} (r : Live R agent) : IO (Live R agent) := do
  let s := r.state.host.page
  let routes ← (Page.missingRoutes s).mapM fun route => do return { route with responses := [← answerOf R.folder route.url] }
  if routes.isEmpty then return r
  return (r.run fun c => ((), { c with host := { c.host with page := { c.host.page with server := c.host.page.server ++ routes } } })).2

/-- The event loop turns until nothing waits any more. -/
partial def goOn {R : Ready} {agent : Ref} (l : Limits) (context : Value M) (r : Live R agent) : Run (Live R agent) := do
  let r ← withFiles r
  match Interfaces.theNext r.state.host.page with
  | some choice =>
    let (_, r) ← call l n%"Idl.GoOnOnce" [] r [choice]
    goOn l context r
  | none =>
    let (isAwaited, r) ← call l n%"Page.AwaitsAFrame" [context] r
    match isAwaited with
    | .bool true =>
      let (_, r) ← call l n%"Page.QueueAFrame" [context] r
      goOn l context r
    | _ => return r

def sourceText (s : String) : Value M := .text (M.strOfUnits (Utf16.unitsOfString s))

/-- Runs a script in the page's window, and everything that comes of it. What nobody catches stops the run. -/
def runScript {R : Ready} {agent : Ref} (l : Limits) (context : Value M) (script : String) (r : Live R agent) : Run (Live R agent) := do
  let l := { l with held := context :: l.held }
  let (v, r) ← call l n%"Idl.RunScript" [context, sourceText script] r
  let thrown (what : String) (v : Value M) : Run Unit := let (name, message) := Host.Test.describe r.state.store v; over s!"{what} {name}: {message}" r.state
  match v with
  | .list errors => thrown "a syntax error:" ((M.elems r.state.store errors).headD .undefined)
  | .completion t v _ => unless Nat.beq t n%"normal" do thrown "throws" v
  | _ => pure ()
  let already := (errorsOf r.state).length
  let r ← goOn l context r
  match (errorsOf r.state).drop already with
  | [] => return r
  | error :: _ => over s!"nothing catches {error}" r.state

/-- The script that loads a module of the folder. -/
def importing (path : String) : String := s!"import({("/" ++ path).quote});"

/-- The first state of all runs: an agent that has done nothing. -/
def first (R : Ready) : (agent : Ref) × Live R agent := match Machine.createAgent R.program M 0 none M.empty with
  | (agent, σ) => ⟨agent, { conf := .of ⟨[], [], agent, σ, { global := .ofString R.global, page := { page := {}, events := [], server := [] } }, 0⟩ }⟩

/-- A new realm with the page's window: its execution context, and the state. The agent has before that what the texts give it from the start (`Interfaces.ofAnAgent`). -/
def newRealm {R : Ready} {agent : Ref} (l : Limits) (r : Live R agent) : Run (Value M × Live R agent) := do
  let r ← Interfaces.ofAnAgent.foldlM (init := r) fun r first => (·.2) <$> call l first [.record agent] r
  let (v, r) ← call l n%"Idl.NewRealm" [] r
  match v with
  | .completion t v _ => if Nat.beq t n%"normal" then return (v, r) else over "no realm" r.state
  | v => return (v, r)

/-- Runs files one after the other in a new page, and gives what they print, and why the last one stopped. -/
def runFiles (R : Ready) (files : List String) : IO (List String × Option String) := do
  let ⟨_, r⟩ := first R
  let all : Run (List String) := do
    let (context, r) ← newRealm {} r
    let mut r := r
    for file in files do
      -- A profile is that of the last file, so that what it loads can stand in one before it.
      if let some profile := R.profile then profile.set {}
      let script ← if file.endsWith ".mjs" then pure (importing file) else IO.FS.readFile file
      r ← runScript {} context script r
    return printedOf r.state
  match ← all.run with
  | .ok printed => return (printed, none)
  | .error o => return (o.printed, some s!"{o.why}, after {o.steps} steps")

end Run.LongPage
