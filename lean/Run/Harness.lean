import Run.Page

/-!
# Pages with a test harness

A page of web-platform-tests runs here with the `testharness.js` that the suite ships, and what it says of each subtest goes to the runner through `tests/wpt/report.js`.

A step that nobody has written yet ends the work that came to it, and not the page. The state of a run is a value, so the runner keeps where that work began: a *mark*, at each step of a subtest, each script, listener, microtask and
task, and each tag that the parser takes. When the run stops, it goes back to the last mark whose work isn't over, and there the page hears why it stopped in the place of that work. `report.js` says then of the subtest whose work it
was that it stops, by the name of what is missing, and the others go on. Whose work it was follows from its causes (spec 014 FR4): each step of a subtest is one, and what it sets up runs because of it.

A subtest that never stopped, on a page of which nothing stopped, gives what it gives by the texts: until a run stops, a mark changes nothing of it (`orItsStop`, `host`).

What the page asks the network for comes from whoever runs it: the run waits (`Next.wants`), and goes on with the answers.
-/

namespace Run.Harness

open Ecma Ecma.Notation
open Ecma.Machine (activate createAgent Trees Again)
open Host (CauseId)
open Host.Test (var unused running realm operation atomic agentRecord)
open Run.Interfaces hiding ready shell webs defineGlobalProperties host call Live
open Run.Page (steps openAPage)

/-! ## The program -/

abbrev undef : Expr := .lit .undefined

/-- What the page's script has given to hear of work that stopped: a field of the agent, which no program sees. -/
def listener : Name := n%"who hears of what stops"

/-- `begins(test)`: a step of the subtest with this number begins. It gives nothing, or why that step stopped when the run has come back to here. -/
def begins : Alg := Host.Test.function n%"Wpt.begins" [n%"test"] [.return_ 1 (.call n%"HostWorkBegins" [var n%"test"])]

/-- `ends()`: the step that began last is over. -/
def ends : Alg := Host.Test.function n%"Wpt.ends" [] [.perform 1 (.call n%"HostWorkEnds" []), .return_ 2 undef]

/-- `tells(f)`: `f` hears of what stops outside of the steps of subtests. -/
def tells : Alg := Host.Test.function n%"Wpt.tells" [n%"f"] [.set 1 (.field agentRecord listener) (var n%"f"), .return_ 2 undef]

/-- `says(text)`: a line for the runner, which it keeps also when the run goes back behind it. -/
def says : Alg := Host.Test.function n%"Wpt.says" [n%"text"] [.perform 1 (.call n%"HostPrint" [.returnIfAbrupt (.call n%"ToString" [var n%"text"])]), .return_ 2 undef]

/-- `closes()`: every subtest has its result, and nobody needs the page any more. -/
def closes : Alg := Host.Test.function n%"Wpt.closes" [] [.perform 1 (.call n%"HostIsOver" []), .return_ 2 undef]

/-- `stops(what)`: something that the page asks of whoever runs it, such as a click of a user, isn't there yet. -/
def stops : Alg := Host.Test.function n%"Wpt.stops" [n%"what"] [.perform 1 (.call n%"HostStops" [.returnIfAbrupt (.call n%"ToString" [var n%"what"])]), .return_ 2 undef]

/-- The page hears that some work of it stopped, and of which subtests it was, from a function that is called as a job calls one (HTML §8.1.6.6.4). -/
def tell : Alg := operation n%"Wpt.Tell" [n%"why", n%"tests"] [
  .if_ 1 (.hasField agentRecord listener) [
    .let_ 0x0101 n%"settings" (.field (.field (.field agentRecord listener) n%"Realm") n%"HostDefined"),
    .perform 0x0102 (.call n%"PrepareToRunScript" [var n%"settings"]),
    .perform 0x0103 (.call n%"Completion" [.call n%"Call" [.field agentRecord listener, undef, .list [var n%"why", var n%"tests"]]]),
    .perform 0x0104 (.call n%"CleanUpAfterRunningScript" [var n%"settings"])] [],
  .return_ 2 unused]

/-- The same where no work of the page runs, for several that stopped, each in a task of its own: a List of their reasons and subtests in turn. -/
def tellInTasks : Alg := operation n%"Wpt.TellInTasks" [n%"news"] [
  .let_ 1 n%"why" (.lit .null),
  .forEach 2 n%"one" (var n%"news") [
    .if_ 0x0201 (.is (var n%"why") (.lit .null)) [.set 0x020101 (var n%"why") (var n%"one")] [
      .set 0x020102 runningTask newTask,
      .perform 0x020103 (.call n%"Wpt.Tell" [var n%"why", var n%"one"]),
      .set 0x020104 runningTask (.lit .null),
      .set 0x020105 (var n%"why") (.lit .null)]],
  .return_ 3 unused]

/-! ### Operations of the texts with a mark -/

/-- Steps with a mark: `f`, or the news that they stopped and then `instead`. -/
def withAMark (at_ : StepPath) (f : Expr) (instead : Expr) : List Step := [
  .let_ (at_ + 1) n%"stopped" (.call n%"HostWorkBegins" [text u%""]),
  .if_ (at_ + 2) (.is (var n%"stopped") undef) [] [.perform (0x100 * (at_ + 2) + 1) (.call n%"Wpt.Tell" [var n%"stopped", .call n%"HostWhoseWorkItWas" []]), .return_ (0x100 * (at_ + 2) + 2) instead],
  .let_ (at_ + 3) n%"result" f,
  .perform (at_ + 4) (.call n%"HostWorkEnds" []),
  .return_ (at_ + 5) (var n%"result")]

/-- What an operation of the texts is called that has a mark here: `Wpt.` and its name, whose bytes stand behind these four. -/
def itself (id : Name) : Name := Nat.shiftLeft n%"Wpt." (8 * (Nat.log2 id / 8 + 1)) + id

def whole (id : Name) (params : List Name) : Expr := .call (itself id) (params.map var)

/-- A callback whose result nobody needs: a listener, and what a timer calls. -/
def ofACallback (id first : Name) (params : List Name) : Alg :=
  let kind := .field (.field (.field (var first) n%"type") n%"return type") n%"kind"
  let given (ps : List Name) : Expr := .call n%"Completion" [whole id ps]
  let here := params.dropLast
  let last := params.getLastD n%""
  { operation id params ([.if_ 1 (.or [.is kind (.lit (.enum n%"undefined")), .is kind (.lit (.enum n%"any"))]) []
        [.if_ 0x0101 (.isPresent (var last)) [.return_ 0x010101 (given params)] [], .return_ 0x0102 (given here)],
      .if_ 2 (.isPresent (var last)) [] [.set 0x0201 (var last) undef]] ++ withAMark 2 (given params) undef) (completion := true) with
    params := (here.map fun x => { name := x }) ++ [{ name := last, mode := .optional }] }

/-- The operations of the texts that get a mark, each with what stands in its place. -/
def marked : List Alg := [
  operation n%"ScriptEvaluation" [n%"scriptRecord"] (withAMark 0 (.call n%"Completion" [whole n%"ScriptEvaluation" [n%"scriptRecord"]]) undef) (completion := true),
  ofACallback n%"InvokeACallbackFunction" n%"callable" [n%"callable", n%"args", n%"exceptionBehavior", n%"thisArg"],
  ofACallback n%"CallAUserObjectsOperation" n%"value" [n%"value", n%"opName", n%"args", n%"thisArg"],
  -- Of each character it would be a mark for nothing.
  operation n%"TreeConstructionDispatcher" [] (
    [.let_ 1 n%"token" (.field (.call n%"TheParser" []) n%"token"),
     .if_ 2 (.or [.is (.call n%"IsAStartTag" [var n%"token"]) Page.yes, .is (.call n%"IsAnEndTag" [var n%"token"]) Page.yes]) [] [.return_ 0x0201 (whole n%"TreeConstructionDispatcher" [])]] ++
    withAMark 2 (whole n%"TreeConstructionDispatcher" []) unused)]

/-- A program of the texts in which these operations have other names. -/
def renamed (p : Notation.Program) : Notation.Program :=
  let isMarked (id : Name) : Bool := marked.any (·.id == id)
  if p.algs.toList.any fun (id, _) => isMarked id then
    { p with algs := .ofEntries (p.algs.toList.map fun (id, a) => if isMarked id then (itself id, { a with id := itself id }) else (id, a)) }
  else p

/-- `report.js` takes these and deletes them again, so that no test finds them. -/
def defineGlobalProperties : Alg := operation n%"HostDefineGlobalProperties" [n%"global"] [
  Host.Test.defineGlobal 1 u%"wptBegins" (Host.Test.newFunction begins u%"wptBegins"),
  Host.Test.defineGlobal 2 u%"wptEnds" (Host.Test.newFunction ends u%"wptEnds"),
  Host.Test.defineGlobal 3 u%"wptTells" (Host.Test.newFunction tells u%"wptTells"),
  Host.Test.defineGlobal 4 u%"wptSays" (Host.Test.newFunction says u%"wptSays"),
  Host.Test.defineGlobal 5 u%"wptCloses" (Host.Test.newFunction closes u%"wptCloses"),
  Host.Test.defineGlobal 6 u%"wptStops" (Host.Test.newFunction stops u%"wptStops"),
  .perform 7 (.call n%"Idl.GiveADocument" [var n%"global"]),
  .return_ 8 unused]

/-- Secure Contexts §3.2 as far as the addresses of the suite's server need it: “If _url_'s scheme is "https"…”, and the hosts that `http` has there are no `localhost`. -/
def trustworthy : Alg := operation n%"IsUrlPotentiallyTrustworthy" [n%"url"] [
  .if_ 1 (.is (.field (var n%"url") n%"scheme") (text u%"https")) [.return_ 0x0101 (text u%"Potentially Trustworthy")] [],
  .return_ 2 (text u%"Not Trustworthy")]

/-- “autodetect the character encoding”, which nobody does here, and “an implementation-defined or user-specified default character encoding”, for which HTML's table suggests `windows-1252` in all locales that it does not name
(§13.2.3.2, steps 8 and 9). -/
def ofTheSniffing : List Alg := [operation n%"AutodetectTheEncoding" [n%"stream"] [.return_ 1 (.lit .null)], operation n%"TheDefaultEncoding" [] [.return_ 1 (.lit (.enum n%"windows-1252"))]]

/-- A page opens in a window that was made for its origin: the environment of the window gets the page's address (HTML §8.1.3.1). The bytes of the page become text by the encoding that its type says, or that is found in them
(HTML §13.2.3.2). -/
def openInItsWindow : Alg := operation n%"Wpt.Open" [n%"context", n%"address", n%"type", n%"bytes"] [
  .act 1 .pushContext [var n%"context"],
  .let_ 2 n%"settings" (.field realm n%"HostDefined"),
  .set 3 (.field (var n%"settings") n%"creation URL") (.call n%"URLParser" [var n%"address"]),
  .set 4 (.field (var n%"settings") n%"top-level creation URL") (.field (var n%"settings") n%"creation URL"),
  .let_ 5 n%"document" (.field (.field realm n%"GlobalObject") n%"associated Document"),
  .let_ 6 n%"mimeType" (.call n%"ParseAMIMEType" [var n%"type"]),
  .let_ 7 n%"transport" (.lit .null),
  .if_ 8 (.is (var n%"mimeType") (.lit (.enum n%"failure"))) [] [
    .let_ 0x0801 n%"parameters" (.field (var n%"mimeType") n%"parameters"),
    .if_ 0x0802 (.is (.call n%"MapHas" [var n%"parameters", text u%"charset"]) Page.yes) [
      .let_ 0x080201 n%"named" (.call n%"GetAnEncoding" [.call n%"MapGet" [var n%"parameters", text u%"charset"]]),
      .if_ 0x080202 (.is (var n%"named") (.lit (.enum n%"failure"))) [] [.set 0x08020201 (var n%"transport") (var n%"named")]] []],
  .let_ 9 n%"found" (.call n%"EncodingSniffingAlgorithm" [.call n%"AsAnIOQueue" [var n%"bytes"], var n%"transport", var n%"document"]),
  .set 10 (.field (var n%"document") n%"encoding") (.field (var n%"found") n%"encoding"),
  .let_ 11 n%"html" (.call n%"DecodeInEncoding" [var n%"bytes", .field (var n%"found") n%"encoding"]),
  .act 12 .removeContext [var n%"context"],
  .perform 13 (.call n%"Page.Open" [var n%"context", var n%"address", var n%"html"]),
  .return_ 14 unused]

/-- What the page's program has in the place of the shell's. -/
def own : List Alg := [begins, ends, tells, says, closes, stops, tell, tellInTasks, trustworthy, openInItsWindow,
  atomic n%"Idl.TheAddress" [], atomic n%"HostWorkBegins" [n%"test"], atomic n%"HostWorkEnds" [], atomic n%"HostStops" [n%"what"], atomic n%"HostWhoseWorkItWas" [], atomic n%"HostIsOver" []] ++ marked ++ ofTheSniffing

def shell : Except String Notation.Program := do
  let of ← Page.shell
  return { of with
    algs := ← withoutTwice ((of.algs.toList.filter fun (id, _) => !own.any (·.id == id)) ++ own.map fun a => (a.id, a))
    fills := of.fills.filter (·.id != defineGlobalProperties.id) ++ [defineGlobalProperties] }

def ready : Except String Ready := do
  match Notation.Program.link (renamed Page.language :: (← shell) :: Page.webs.map renamed) with
  | .error (.definedTwice n) => .error s!"{Name.toString n} is defined twice"
  | .error (.notDeclared n) => .error s!"{Name.toString n} is not declared"
  | .ok p => .ok { program := lower p EcmaParse.Es2026.AnnexB.Next.Later.edition.ops, source := ← sourceOf p.algs }

/-! ## The host -/

def string (s : String) : Value M := .str (M.strLit (.ofString s))

/-- The choice with which marked work goes on, and the one that says why it stopped and of which subtests it was. -/
def goesOn : Host.Choice := .io 0 (.ok .empty)
def stopped (why : String) : Host.Choice := .io 0 (.error why)

/-- What the host of a harness keeps besides the page: of which subtests the work was that stopped last, and whether the harness is over. -/
structure State where
  page : Interfaces.State
  whose : String := ""
  isOver : Bool := false

/-- Work that comes to its turn, or the news that it stopped in its place. -/
def orItsStop (whose : String) (answer : HostAnswer M State Host.Choice) : HostAnswer M State Host.Choice := match answer with
  | .value (.record task) σ s => .choose fun
    | .io _ (.ok _) => some (.record task, σ, s)
    | .io _ (.error why) => some (.record task, M.setField σ task n%"steps" (.closure n%"Wpt.Tell" [string why, string whose]), s)
    | _ => none
  | other => other

/-- An answer of a page's host, as one of the harness's. -/
def asOne (s : State) : HostAnswer M Interfaces.State Host.Choice → HostAnswer M State Host.Choice
  | .value v σ page => .value v σ { s with page }
  | .call alg args σ page => .call alg args σ { s with page }
  | .choose answer => .choose fun x => (answer x).map fun (v, σ, page) => (v, σ, { s with page })
  | .stop why => .stop why

/-- Work begins, as a cause of its own, and is over again. -/
def State.begin (s : State) : State :=
  let page := s.page.page
  { s with page := { s.page with page := { page with returning := page.ledger.current :: page.returning, ledger := page.ledger.begin .task [page.ledger.current] } } }

def State.end (s : State) : State :=
  let page := s.page.page
  match page.returning with
  | c :: returning => { s with page := { s.page with page := { page with returning, ledger := page.ledger.enter c } } }
  | [] => s

/-- The host of a page, which asks for a choice at each place where a mark is made or comes to its end. -/
def host (address : String) (S : Web.Bindings.Source) (agent : Ref) : HostOps M where
  State := State
  Choice := Host.Choice
  op alg args step σ s := match alg, args with
    | n%"Idl.TheAddress", [] => .value (string address) σ s
    | n%"HostWorkBegins", [_] => .choose fun
      | .io _ (.ok _) => some (.undefined, σ, s.begin)
      | .io _ (.error why) => some (string why, σ, s)
      | _ => none
    | n%"HostWorkEnds", [] => .choose fun _ => some (.enum n%"unused", σ, s.end)
    | n%"HostStops", [.str what] => .stop (.unsupported ((M.strUnits what).foldl (fun name unit => name * 256 + unit % 256) 0))
    | n%"HostWhoseWorkItWas", [] => .value (string s.whose) σ s
    | n%"HostIsOver", [] => .value (.enum n%"unused") σ { s with isOver := true }
    | n%"DequeueAMicrotask", args | n%"TakeTheFirstRunnableTask", args => orItsStop s.whose (asOne s ((Interfaces.host S agent).op alg args step σ s.page))
    | n%"HasAMicrotask", args => match asOne s ((Interfaces.host S agent).op alg args step σ s.page) with
      | .value v σ s => .choose fun _ => some (v, σ, s)
      | other => other
    | alg, args => asOne s ((Interfaces.host S agent).op alg args step σ s.page)

/-! ## Running -/

/-- What the pages of one origin run with. -/
structure Setting (R : Ready) where
  /-- An address of the origin. -/
  address : String
  agent : Ref
  /-- The execution context of the realm. -/
  context : Value M
  /-- The walks of the program (`Machine.walksOf`), which every piece of a run asks for. -/
  walks : List (AlgId × Machine.Walk) := Machine.walksOf R.program
  /-- The operations of the host. -/
  op : AlgId → List (Value M) → Nat → M.Store → State → HostAnswer M State Host.Choice := (Harness.host address R.source agent).op

abbrev Setting.host {R : Ready} (S : Setting R) : HostOps M := { State, Choice := Host.Choice, op := S.op }

variable {R : Ready}

/-- Where some work began. -/
structure Mark (S : Setting R) where
  config : Machine.Config M S.host
  /-- Work that says itself when it is over. The other kind is a job, which is at work as long as what called it isn't back. -/
  saysItsEnd : Bool

def Mark.depth {S : Setting R} (m : Mark S) : Nat := m.config.frames.length

/-- A page on its way. -/
structure Live (S : Setting R) where
  config : Machine.Config M S.host
  /-- What the next step gets that asks for a choice. -/
  choices : List Host.Choice := []
  /-- The texts that were parsed, each with its tree. -/
  trees : Trees M R.program.parser
  /-- The last one first. -/
  marks : List (Mark S) := []
  /-- The causes that are steps of subtests, each with the subtest. -/
  steps : List (CauseId × String) := []
  /-- What stopped, the last one first, and of which subtests it was. -/
  stops : List (String × String) := []
  /-- How many steps it may take in all. -/
  budget : Nat
  /-- How often it may still go back. -/
  returns : Nat := 5000
  drawn : Nat := 1

/-- What becomes of a page after a piece of its run. -/
inductive Next where
  | goesOn
  /-- Its results are there, or nothing waits any more, or it can't go on: `why`. -/
  | over (why : Option String)
  /-- It waits for the answers to these requests, by method and address. -/
  | wants (requests : List (Utf16 × Utf16))

/-- The requests that wait and have no answer yet. -/
def unanswered (s : Web.State M) : List (Utf16 × Utf16) := s.parallel.filterMap fun one => match one.waiting with
  | .request method url => if s.server.any fun route => decide (route.method = method ∧ route.url = url) then none else some (method, url)
  | _ => none

/-- Go on with an algorithm of the host, when the one before it is over. -/
def callIn {S : Setting R} (live : Live S) (alg : AlgId) (args : List (Value M)) : Next × Live S :=
  match activate R.program alg args live.config.store with
  | .ok (frame, store) => (.goesOn, { live with choices := [], marks := [], config := { live.config with frames := [frame], context := [], store } })
  | .error why => (.over (some (shown why)), live)

/-- Do something else first, where the next step is a call of the host's: what it gives goes where the result of that call will go, which is not there yet. -/
def doFirst {S : Setting R} (live : Live S) (alg : AlgId) (args : List (Value M)) (store : M.Store) : Next × Live S :=
  let frames := live.config.frames
  let to := match frames with
    | .alg id pc .. :: _ => match Machine.fetch R.program id pc with
      | some ⟨_, .call to _ _⟩ => some to
      | _ => none
    | _ => none
  match to, activate R.program alg args store with
  | some to, .ok (.alg id pc locals _, store) => (.goesOn, { live with choices := [], config := { live.config with frames := .alg id pc locals to :: frames, store } })
  | _, .error why => (.over (some (shown why)), live)
  | _, _ => (.over (some "nobody hears of what stopped"), live)

/-- The marks whose work still goes on where so many algorithms run. -/
def atWork {S : Setting R} (depth : Nat) (marks : List (Mark S)) : List (Mark S) := marks.filter fun m => m.saysItsEnd || m.depth < depth

/-- The subtests that work of this cause is of, their numbers with spaces between them. -/
def whose {S : Setting R} (live : Live S) : String :=
  let ledger := live.config.host.page.page.ledger
  " ".intercalate (live.steps.filterMap fun (step, test) => if ledger.causes.isCausedBy ledger.current step then some test else none).eraseDups

/-- The work stopped: back to where it began, where the page hears why. The steps count on, so that a page that stops again and again ends, and what it has said stays said. -/
def goesBack {S : Setting R} (live : Live S) (why : String) : Next × Live S :=
  let whose := whose live
  let stops := (why, whose) :: live.stops
  match live.returns, atWork live.config.frames.length live.marks with
  | returns + 1, mark :: marks =>
    let host := mark.config.host
    let config := { mark.config with steps := live.config.steps, host := { host with whose, page := { host.page with printed := live.config.host.page.printed } } }
    -- The numbers of the causes behind the mark are given anew.
    let steps := live.steps.filter fun (step, _) => step < host.page.page.ledger.causes.next
    (.goesOn, { live with config, marks, steps, stops, returns, choices := [stopped why] })
  | _, _ => (.over (some why), { live with stops })

/-- Run a page for at most so many steps, and then what its host does next. -/
def turn (S : Setting R) (size : Nat) (live : Live S) : Next × Live S :=
  let P := R.program
  let most := min size (live.budget - live.config.steps)
  match Machine.runWith S.walks P S.host most most 0 live.trees (Machine.keep S.walks P 0) live.config live.choices with
  | (.outOfSteps config left, trees, _) =>
    let live := { live with config, trees, choices := left }
    if config.steps < live.budget then (.goesOn, live) else (.over (some "limit: steps"), live)
  | (.done _ config _, trees, _) =>
    let live := { live with config, trees }
    let page := config.host.page.page
    if config.host.isOver || (page.offers.isEmpty && (unanswered page).isEmpty) then (.over none, live) else callIn live n%"Idl.GoOnOnce" []
  | (.stop why config _, trees, _) => goesBack { live with config, trees } (shown why ++ if why matches .unsupported _ | .limit _ then "" else whereItWas config.frames)
  | (.needsChoice config, trees, _) =>
    let live := { live with config, trees, marks := atWork config.frames.length live.marks }
    let marked (saysItsEnd : Bool) : Live S := { live with marks := { config, saysItsEnd } :: live.marks, choices := [goesOn] }
    let page := config.host.page.page
    match Machine.nextCall P config with
    | some (n%"HostWorkBegins", args) =>
      let steps := match args.map textOf with
        | [""] => live.steps
        | test :: _ => (page.ledger.causes.next, test) :: live.steps
        | [] => live.steps
      (.goesOn, { marked true with steps })
    | some (n%"HostWorkEnds", _) => (.goesOn, { live with marks := (live.marks.dropWhile (!·.saysItsEnd)).drop 1, choices := [goesOn] })
    | some (n%"DequeueAMicrotask", _) | some (n%"TakeTheFirstRunnableTask", _) => (.goesOn, marked false)
    | some (n%"HasAMicrotask", _) => (.goesOn, { live with choices := [goesOn] })
    | some (alg, args) => match unanswered page, Web.need alg args config.store with
      -- Between two turns of the event loop, and not in the middle of a script that asks for the time.
      | wanted@(_ :: _), .work => (.wants wanted.eraseDups, live)
      | _, need => match Page.first page live.drawn need, need with
        | some choice, _ => (.goesOn, { live with drawn := live.drawn + 1, choices := [choice] })
        -- Steps that spin the event loop, such as the parser at its end, wait for what would have come of work that stopped: the last of it says why.
        | none, .work => (.over (some (match live.stops with | (why, _) :: _ => why | [] => "the event loop spins, and nothing will come")), live)
        | none, _ => (.over (some "a choice that nobody makes"), live)
    | none => (.over (some "a choice that nobody makes"), live)

/-- Let go of what the page can't reach any more (`Run.LettingGo`), and how much there was to look at. The marks have states of their own. -/
def letGo {S : Setting R} (x : Again (Live S)) : Nat × Again (Live S) :=
  let c := x.state.config
  let (been, roots) := LettingGo.rootsOfRun (fun s : State => Web.State.values s.page.page) [S.context] c
  match x.forget (·.config.store) (fun live store => { live with config := { live.config with store } }) (fun _ => rfl) counted (fun _ => rfl) look been roots with
  | ((_, stayed), x) => (c.frames.length + stayed, x)

/-- How a page comes to rest. -/
inductive Came (S : Setting R) where
  | over (live : Live S) (why : Option String)
  | wants (requests : List (Utf16 × Utf16)) (live : Again (Live S))

instance (S : Setting R) : Inhabited (Came S) := ⟨.over { config := ⟨[], [], S.agent, M.empty, { page := { global := .ofString "", page := {} } }, 0⟩, trees := [], budget := 0 } none⟩

/-- Run a page until it comes to rest. It lets go of things when it has taken `next` steps. -/
partial def goOn {S : Setting R} (x : Again (Live S)) (next : Nat := LettingGo.leastPiece) : Came S :=
  match x.run (turn S LettingGo.leastPiece) with
  | (.over why, x) => .over x.state why
  | (.wants requests, x) => .wants requests x
  | (.goesOn, x) => if x.state.config.steps < next then goOn x next else
    match letGo x with
    | (much, x) => goOn x (x.state.config.steps + max LettingGo.leastPiece (8 * much))

/-- A window for the pages of an origin, before any of them is there. Pages begin with the same one, since none changes it: each makes another state of it. -/
structure Window (R : Ready) where
  setting : Setting R
  store : M.Store
  state : Interfaces.State

def Window.new (R : Ready) (address : String) (budget : Nat) : Except String (Window R) := do
  let (agent, σ) := createAgent R.program M 0 none M.empty
  let start : State := { page := { global := .ofString "Window", page := { page := {}, events := [], server := [] } } }
  let H := host address R.source agent
  let call (alg : AlgId) (args : List (Value M)) (σ : M.Store) (s : State) : Except String (Value M × M.Store × State) :=
    match activate R.program alg args σ with
    | .error why => .error (shown why)
    | .ok (frame, σ) => match runAnswering budget R.program H (·.page.page) id still [] budget ⟨[frame], [], agent, σ, s, 0⟩ [] with
      | .done v c _ => .ok (v, c.store, c.host)
      | .stop why c _ => .error (shown why ++ whereItWas c.frames)
      | _ => .error "no realm"
  let (σ, state) ← ofAnAgent.foldlM (fun (σ, state) first => (fun (_, σ, state) => (σ, state)) <$> call first [.record agent] σ state) (σ, start)
  let (context, σ, state) ← call n%"Idl.NewRealm" [] σ state
  let context ← match context with
    | .completion t context _ => if Nat.beq t n%"normal" then .ok context else .error "no realm: an error"
    | context => .ok context
  return { setting := { address, agent, context }, store := σ, state := { state.page with page := { state.page.page with clock := state.page.page.clock + beforeTheFirstScript } } }

/-- Open a page with its address, the type that its server says and its bytes in a window of its origin. -/
def openIn (W : Window R) (trees : Trees M R.program.parser) (address type : String) (bytes : ByteArray) (budget : Nat) : Came W.setting :=
  let live : Live W.setting := { config := ⟨[], [], W.setting.agent, W.store, { page := W.state }, 0⟩, trees, budget }
  match callIn live n%"Wpt.Open" [W.setting.context, string address, string type, Web.bytes bytes] with
  | (.over why, live) => .over live why
  | (_, live) => goOn (.of live)

/-- What a page still waits for when nothing of it goes on any more, by the name of what nobody has written yet: whoever asked for an animation frame is called when the rendering is updated (HTML §8.1.7.3). -/
def waitsFor {S : Setting R} (live : Live S) : List String :=
  let σ := live.config.store
  let field (v : Value M) (name : Name) : Value M := match v with
    | .record r | .obj r => M.field σ r name
    | _ => .absent
  let document := field (field (field S.context n%"Realm") n%"GlobalObject") n%"associated Document"
  match field (field document n%"map of animation frame callbacks") n%"entries" with
  | .list entries => if (M.elems σ entries).isEmpty then [] else ["UpdateTheRendering"]
  | _ => []

/-- An address that nobody has: its route says a network error. -/
def nowhere : Web.Route := { method := u%"GET", url := u%"about:nowhere", responses := [.networkError] }

/-- The answers have come: routes for the requests, and for those that the suite's server would have run a program for, why there is none. The page hears of such a request as of other work that stopped, and then the request has a
network error for its answer: what waits for it, such as the parser behind a script, goes on. Only this request has it: the next one for the same address asks again. -/
def brought {S : Setting R} (routes : List Web.Route) (without : List (Utf16 × Utf16 × String)) (live : Live S) : Next × Live S :=
  let isOf (one : Web.Parallel M) : Utf16 × Utf16 × String → Bool := fun (m, u, _) => match one.waiting with
    | .request method url => decide (m = method ∧ u = url)
    | _ => false
  let isWithout (one : Web.Parallel M) : Bool := without.any (isOf one)
  let page := live.config.host.page.page
  -- Of which subtests each request was.
  let testsOf (missing : Utf16 × Utf16 × String) : String :=
    let causes := page.parallel.filterMap fun one => if isOf one missing then some one.cause else none
    " ".intercalate (live.steps.filterMap fun (step, test) => if causes.any fun c => page.ledger.causes.isCausedBy c step then some test else none).eraseDups
  let news := without.map fun missing => (missing.2.2, testsOf missing)
  let page := { page with
    server := page.server ++ routes ++ (if without.isEmpty || page.server.contains nowhere then [] else [nowhere])
    parallel := page.parallel.map fun one => if isWithout one then { one with waiting := .request nowhere.method nowhere.url } else one }
  let live := { live with choices := [], config := { live.config with host := { live.config.host with page := { live.config.host.page with page } } } }
  -- The turn that was about to begin begins later. What spins the event loop, such as the parser at its end, goes on behind it.
  let (told, store) := Web.newList (news.flatMap fun (why, tests) => [string why, string tests]) live.config.store
  if news.isEmpty then (.goesOn, live) else doFirst { live with stops := news.reverse ++ live.stops } n%"Wpt.TellInTasks" [told] store

def goOnWith {S : Setting R} (routes : List Web.Route) (without : List (Utf16 × Utf16 × String)) (x : Again (Live S)) : Came S :=
  match x.run (brought routes without) with
  | (.over why, x) => .over x.state why
  | (_, x) => goOn x (x.state.config.steps + LettingGo.leastPiece)

end Run.Harness
