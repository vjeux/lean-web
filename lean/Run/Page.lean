import EcmaParse.Es2026.AnnexB.Next.Later.Parser
import Run.Interfaces

/-!
# A page that is opened from files

`Run.Interfaces` has a window with an empty document. Here that document gets the text of a page: HTML's parser makes its tree, and the page's own scripts run where the parser comes to them, as a browser runs them. What a
page asks the network for are files beside it.

The parser works in a task, and so does all that comes later. The event loop turns until nothing waits any more (`Run.Interfaces.theNext` says what goes next where the texts leave that open), and then the page is idle.

What stands here in the place of steps that are not written yet: the spin of the event loop (HTML §8.1.7.3), and what Fetch does between a request and its answer (§4). Each has the name of the text's own operation and goes
as soon as that is there.
-/

namespace Run.Page

open Ecma Ecma.Notation
open Ecma.Machine (activate)
open Host.Test (var unused running realm operation atomic agentRecord)
open Run.Interfaces hiding ready shell webs defineGlobalProperties

abbrev yes : Expr := .lit (.bool true)
abbrev no : Expr := .lit (.bool false)
abbrev source (name : Name) : Expr := .lit (.enum name)

/-- Steps that are given to somebody, with what they know from here. -/
def steps (params captures : List Name) (steps : List Step) : Expr := .closure false (params.map fun x => { name := x }) captures steps

/-! ## The event loop -/

/-- “Spin the event loop until a condition _goal_ is met” (HTML §8.1.7.3): the loop turns in the call itself until it is. The JavaScript execution context stack is empty meanwhile, and another task is the running one; both are as
before when the call returns. By the text, steps in parallel look for the goal, and what called goes on in a task of its own. So of two spins that overlap the inner one has to end first here. -/
def spinTheEventLoop : Alg := operation n%"SpinTheEventLoop" [n%"goal"] [
  .let_ 1 n%"task" runningTask,
  .let_ 2 n%"contexts" (.list []),
  .while_ 3 (.not (.pred .contextStackEmpty [])) [
    .act 0x0301 .prepend [running, var n%"contexts"],
    .act 0x0302 .removeContext [running]],
  .perform 4 (.call n%"PerformAMicrotaskCheckpoint" []),
  .while_ 5 (.is (.apply (var n%"goal") []) no) [.perform 0x0501 (.call n%"Idl.GoOnOnce" [])],
  .forEach 6 n%"context" (var n%"contexts") [.act 0x0601 .pushContext [var n%"context"]],
  .set 7 runningTask (var n%"task"),
  .return_ 8 unused]

/-! ## The network -/

/-- An operation whose parameters behind the first ones can be left out. -/
def optionalBehind (count : Nat) (a : Alg) : Alg := { a with params := a.params.zipIdx.map fun (one, at_) => if at_ < count then one else { one with mode := .optional } }

/-- Fetch (§4) as far as a page sees it whose requests are answered by files: the request goes to the host, and its answer comes in a task on the networking task source. A response has what the steps behind it ask for:
its status, its headers, its URL, and its body, which comes with it as a whole. A file that isn't there is a network error. -/
def fetch : Alg := optionalBehind 1 <| operation n%"Fetch" [n%"request", n%"processRequestBodyChunkLength", n%"processRequestEndOfBody", n%"processEarlyHintsResponse", n%"processResponse", n%"processResponseEndOfBody", n%"processResponseConsumeBody"] [
  .let_ 1 n%"url" (.field (var n%"request") n%"URL"),
  .let_ 2 n%"global" (.call n%"GlobalObjectOf" [.field (var n%"request") n%"client"]),
  .perform 3 (.call n%"WaitForAnAnswer" [.field (var n%"request") n%"method", .call n%"URLSerializer" [var n%"url", yes],
    steps [n%"answer"] [n%"url", n%"global", n%"processResponse", n%"processResponseConsumeBody"] [
      .perform 1 (.call n%"QueueAGlobalTask" [source n%"networking task source", var n%"global",
        steps [] [n%"url", n%"answer", n%"processResponse", n%"processResponseConsumeBody"] [
          .perform 1 (.call n%"Page.TakeTheAnswer" [var n%"url", var n%"answer", var n%"processResponse", var n%"processResponseConsumeBody"]), .return_ 2 unused]]), .return_ 2 unused]]),
  .return_ 4 (.call n%"a new fetch controller" [.record n%"Record" [] []])]

def takeTheAnswer : Alg := operation n%"Page.TakeTheAnswer" [n%"url", n%"answer", n%"processResponse", n%"processResponseConsumeBody"] [
  .if_ 1 (.is (var n%"answer") (source n%"network error"))
    [.let_ 0x0101 n%"response" (.call n%"ANetworkError" []), .let_ 0x0102 n%"body" null]
    [.let_ 0x0103 n%"response" (.call n%"a new response" [.record n%"Record" [n%"type", n%"status", n%"status message", n%"header list", n%"URL list"]
        [text u%"basic", .field (var n%"answer") n%"status", .field (var n%"answer") n%"status message", .field (var n%"answer") n%"headers", .list [var n%"url"]]]),
      .let_ 0x0104 n%"body" (.field (var n%"answer") n%"body"),
      -- Who asks for the body alone gets its bytes; the steps of `fetch()` read it from a stream.
      .if_ 0x0105 (.isPresent (var n%"processResponseConsumeBody")) [] [.set 0x010501 (.field (var n%"response") n%"body") (.call n%"ByteSequenceAsABody" [var n%"body"])]],
  .if_ 2 (.isPresent (var n%"processResponse")) [.if_ 0x0201 (.is (var n%"processResponse") null) [] [.perform 0x020101 (.apply (var n%"processResponse") [var n%"response"])]] [],
  .if_ 3 (.isPresent (var n%"processResponseConsumeBody")) [.if_ 0x0301 (.is (var n%"processResponseConsumeBody") null) [] [.perform 0x030101 (.apply (var n%"processResponseConsumeBody") [var n%"response", var n%"body"])]] [],
  .return_ 4 unused]

/-! ## Opening a page -/

/-- The document of the window gets the address of the page, whose base URL is that of all its scripts (HTML §7.2.2.6), and a task has its text parsed. “User agents must decode” the bytes of a page by the rules of HTML §13.2.3.2; here they come as text. -/
def openAPage : Alg := operation n%"Page.Open" [n%"context", n%"address", n%"html"] [
  .act 1 .pushContext [var n%"context"],
  .let_ 2 n%"global" (.field realm n%"GlobalObject"),
  .let_ 3 n%"document" (.field (var n%"global") n%"associated Document"),
  .set 4 (.field (var n%"document") n%"URL") (.call n%"URLParser" [var n%"address"]),
  .set 5 (.field (.field (.field (var n%"global") n%"Realm") n%"HostDefined") n%"API base URL") (steps [] [n%"document"] [.return_ 1 (.call n%"DocumentBaseURL" [var n%"document"])]),
  -- What a window has that nobody has navigated is no part of the page (`PopulateWithHtmlHeadBody`): its tree is what the parser makes.
  .perform 0x0501 (.call n%"ReplaceAll" [null, var n%"document"]),
  .set 6 (.field (var n%"document") n%"current document readiness") (text u%"loading"),
  .perform 7 (.call n%"QueueAGlobalTask" [source n%"networking task source", var n%"global",
    steps [] [n%"document", n%"html"] [.perform 1 (.call n%"ParseHTMLFromAString" [var n%"document", var n%"html"]), .return_ 2 unused]]),
  .act 8 .removeContext [var n%"context"],
  .return_ 9 unused]

/-- The tree of the page as text, by HTML's own serialization (§13.3), in the realm of the page: the contents of a `template` are made when somebody asks for them first, and that can be here. -/
def theTreeOfThePage : Alg := operation n%"Page.TheTree" [n%"context"] [
  .act 1 .pushContext [var n%"context"],
  .let_ 2 n%"tree" (.call n%"HTMLFragmentSerializationAlgorithm" [.field (.field realm n%"GlobalObject") n%"associated Document", no, .list []]),
  .act 3 .removeContext [var n%"context"],
  .return_ 4 (var n%"tree")]

/-- `print(…)`: a line with the Strings of its arguments, and a space between two. -/
def printAll : Alg := { Host.Test.function n%"Page.print" [n%"all"] [
    .let_ 1 n%"line" (text u%""),
    .let_ 2 n%"isFirst" yes,
    .forEach 3 n%"one" (var n%"all") [
      .if_ 0x0301 (.is (var n%"isFirst") yes) [] [.set 0x030101 (var n%"line") (.prim .stringConcat [var n%"line", text u%" "])],
      .set 0x0302 (var n%"isFirst") no,
      .set 0x0303 (var n%"line") (.prim .stringConcat [var n%"line", .returnIfAbrupt (.call n%"ToString" [var n%"one"])])],
    .perform 4 (.call n%"HostPrint" [var n%"line"]),
    .return_ 5 (.lit .undefined)] with params := [{ name := n%"all", mode := .rest }] }

/-- “Create any host-defined global object properties” (ECMA-262 §9.3.1, step 17): `print`, and the document of the window. -/
def defineGlobalProperties : Alg := operation n%"HostDefineGlobalProperties" [n%"global"] [
  Host.Test.defineGlobal 1 u%"print" (Host.Test.newFunction printAll u%"print"),
  .perform 2 (.call n%"Idl.GiveADocument" [var n%"global"]),
  .return_ 3 unused]

/-- How large the window is that shows the page, in CSS pixels: 800 to 600, as a test of WPT has it at least. -/
def theSizeOfTheWindow : Alg := operation n%"TheSizeOfTheWindow" [] [.return_ 1 (.list [.lit (.math 800 1), .lit (.math 600 1)])]

/-- HTML §7.3.1.3, where no navigable is inside of another one. -/
def theTopLevelTraversable : Alg := operation n%"TopLevelTraversableOf" [n%"navigable"] [.return_ 1 (var n%"navigable")]

/-- HTML §6.6.3: no step here gives the focus to anything yet, so the chain has the viewport of the page alone, for which no element stands. -/
def noFocus : Alg := operation n%"CurrentFocusChain" [n%"traversable"] [.return_ 1 (.list [])]

/-- What a program of a page has in the place of the texts' own. -/
def inThePlaceOfTheTexts : List Alg := [fetch, spinTheEventLoop]

/-- HTML is written for ES2026, whose operation ModuleRequestsEqual has another name in Deferred Imports Evaluation (`docs/spec-issues/another-name-for-module-requests-equal.md`). -/
def moduleRequestsEqual : Alg := operation n%"ModuleRequestsEqual" [n%"left", n%"right"] [.return_ 1 (.call n%"ModuleRequestsKeyEqual" [var n%"left", var n%"right"])]

/-- `OnceForEachText` without what it keeps (CSS Cascade 5, `kept.notation`): the steps run each time. A page shows the same with it, only later. -/
def eachTime : Alg := operation n%"OnceForEachText" [n%"name", n%"text", n%"steps"] [.return_ 1 (.apply (var n%"steps") [])]

/-- `TheRulesThatCanApplyTo` without its index (`sheets.notation` there): all rules of a style sheet, so that each selector is held against each element. A page shows the same with it, too. -/
def allRules : Alg := operation n%"TheRulesThatCanApplyTo" [n%"element", n%"sheet"] [.return_ 1 (.field (var n%"sheet") n%"rules")]

/-- What it has besides: the steps above, and what of its host nobody else names. -/
def besideTheTexts : List Alg := [printAll, takeTheAnswer, openAPage, theTreeOfThePage, readTheStyleSheets, theSizeOfTheWindow, theTopLevelTraversable, noFocus, moduleRequestsEqual, atomic n%"WaitForAnAnswer" [n%"method", n%"url", n%"steps"]]

/-- The language of a page: ES2026 with the texts that came after it, as browsers have it. WebAssembly's modules in a graph are written for it: they ask for the source of a module (Source Phase Imports) and for a namespace whose module runs later
(Deferred Imports Evaluation). -/
def language : Program := Ecma.Gen.Es2026.AnnexB.Next.Later.program

/-- The programs of the texts for a page. -/
def webs (own : List Alg := inThePlaceOfTheTexts) : List Program := (Interfaces.websFor language).map fun p => { p with members := .leaf, algs := .ofEntries (p.algs.toList.filter fun (id, _) => !own.any (·.id == id)) }

/-- The shell of a window with the steps of a page, or the name of a stand-in that two of them have. -/
def shell (place : List Alg := inThePlaceOfTheTexts) : Except String Program := do
  let isDefined (id : AlgId) : Bool := (webs place).any (·.algs.contains id) || Interfaces.shell.algs.contains id
  let own := place ++ besideTheTexts.filter fun a => !isDefined a.id
  return { Interfaces.shell with
    algs := ← withoutTwice ((Interfaces.shell.algs.toList.filter fun (id, _) => !own.any (·.id == id)) ++ own.map fun a => (a.id, a))
    fills := Interfaces.shell.fills.filter (·.id != defineGlobalProperties.id) ++ [defineGlobalProperties] }

/-- The program of a page, made when somebody asks for it (`Interfaces.ready`). Without `keeps`, no value that depends on a text alone is kept (`eachTime`), and every rule is asked for (`allRules`). -/
def ready (keeps : Bool) : Except String Ready := do
  let place := if keeps then inThePlaceOfTheTexts else eachTime :: allRules :: inThePlaceOfTheTexts
  match Program.link (language :: (← shell place) :: webs place) with
  | .error (.definedTwice n) => .error s!"{Name.toString n} is defined twice"
  | .error (.notDeclared n) => .error s!"{Name.toString n} is not declared"
  | .ok p => .ok { program := lower p EcmaParse.Es2026.AnnexB.Next.Later.edition.ops, source := ← sourceOf p.algs }

/-! ## Running one -/

/-- A page with its window, and how it ended or why it stopped. -/
structure Opened where
  live : Live
  over : Option Over := none

/-- What a server says of an address where it has nothing. -/
def notFound : Host.ResponseSpec := .response { status := 404, statusText := "Not Found".toUTF8 }

/-- Where an address begins that a page's own server answers: its files are at `http://localhost/`. -/
def own : List Nat := Utf16.unitsOfString "http://localhost/"

/-- The routes that the server has none of, for the requests that wait: each gets `notFound`, since a server answers every request, and one for another server a network error, for there is no other. -/
def missingRoutes (s : Web.State M) : List Web.Route :=
  let isKnown (method url : Utf16) : Bool := s.server.any fun one => decide (one.method = method ∧ one.url = url)
  s.parallel.filterMap fun one => match one.waiting with
    | .request method url => if isKnown method url then none else
      some { method, url, responses := [if own.isPrefixOf url.units then notFound else .networkError] }
    | _ => none

/-- The choices of a run that nobody else makes: what goes next is `theNext`, the clock begins at noon of Jan 1 2027 (UTC), stands still while a task runs (`Interfaces.still`) and goes on when a timer's time comes, and each random number is another one. Nothing is collected. -/
def first (live : Web.State M) (drawn : Nat) : Web.Need → Option Host.Choice
  | .work => theNext live
  | .time => still .time live
  | .clock => still .clock live
  | .random => some (.random (UInt64.ofNat (drawn * 0x9E3779B97F4A7C15 % 2 ^ 64)))
  | .garbage _ => some (.collect [])

/-- Where a run is when a step is about to throw an error that the text names (“throw a *TypeError* exception”): the algorithm and those that called it. What a program throws itself is none. -/
def throwsNow (R : Ready) {H : HostOps M} (c : Machine.Config M H) : Option String := match c.frames with
  | .alg id pc .. :: _ => match Machine.fetch R.program id pc with
    | some ⟨_, .ret (.record _ _ es)⟩ => if es.any fun | .prim .newError _ => true | _ => false then some (whereItWas c.frames) else none
    | _ => none
  | _ => none

/-- Run to the end of an algorithm, with the first of the choices each time that the host asks for one. With `watched`, a line is printed for each error that a step throws (`throwsNow`). -/
def go (R : Ready) (watched : Bool) (agent : Ref) (budget drawn : Nat) (c : Machine.Config M (host R.source agent)) : Except Over (Value M × M.Store × State) :=
  match budget with
  | 0 => .error { why := "out of steps" ++ whereItWas c.frames, stop := some (.limit n%"steps"), printed := c.host.printed.reverse }
  | budget + 1 =>
    let c := if watched then match throwsNow R c with
        | some place => { c with host := { c.host with printed := s!"throws{place}" :: c.host.printed } }
        | none => c
      else c
    match Machine.step R.program (host R.source agent) c with
    | .next c => go R watched agent budget drawn c
    | .done v c => .ok (v, c.store, c.host)
    | .stop why c => .error { why := shown why ++ whereItWas c.frames, stop := some why, printed := c.host.printed.reverse }
    | .needs c k =>
      -- A request that no route is for gets one, and the step is taken again.
      match missingRoutes c.host.page with
      | _ :: _ => go R watched agent budget drawn { c with host := { c.host with page := { c.host.page with server := c.host.page.server ++ missingRoutes c.host.page } } }
      | [] =>
      let need := match Machine.nextCall R.program c with
        | some (alg, args) => Web.need alg args c.store
        | none => .work
      match (first c.host.page drawn need).bind k with
      | some c => go R watched agent budget (drawn + 1) c
      | none => .error { why := "a choice" ++ whereItWas c.frames, printed := c.host.printed.reverse }

def perform (R : Ready) (live : Live) (alg : AlgId) (args : List (Value M)) (budget : Nat) (watched : Bool := false) : Except Over (Value M × Live) :=
  match activate R.program alg args live.store with
  | .error why => .error { why := shown why, stop := some why }
  | .ok (frame, σ) => match go R watched live.agent budget 1 ⟨[frame], [], live.agent, σ, live.state, 0⟩ with
    | .ok (v, store, state) => .ok (v, { live with store, state })
    | .error over => .error over

/-- Turns of the event loop until nothing waits any more, or the page stops, or so many have been taken. -/
def takeTurns (R : Ready) (budget : Nat) (watched : Bool) : Nat → Live → Opened
  | 0, live => { live, over := some { why := "out of turns", stop := some (.limit n%"turns"), printed := live.state.printed.reverse } }
  | most + 1, live =>
    let live := { live with state := { live.state with page := { live.state.page with server := live.state.page.server ++ missingRoutes live.state.page } } }
    if live.state.page.offers.isEmpty then { live } else
    match perform R live n%"Idl.GoOnOnce" [] budget watched with
    | .ok (_, live) => takeTurns R budget watched most live
    | .error over => { live, over := some over }

/-- What every page begins with: a realm with a window, where the style sheets of HTML have been read. -/
def begun (R : Ready) : Except Over Live := do
  let live ← Live.new R "Window"
  return (← perform R live n%"Page.ReadTheStyleSheets" [live.context] budget).2

/-- Open a page, with the routes of its server, and take turns until it is idle. Who opens many gives each what they begin with, which is made once. -/
def openAt (R : Ready) (address html : String) (server : List Web.Route) (budget : Nat := Interfaces.budget) (most : Nat := turns) (watched : Bool := false) (first : Except Over Live := Live.new R "Window") : Except Over Opened := do
  let live ← first
  let live := { live with state := { live.state with page := { live.state.page with server } } }
  let (_, live) ← perform R live n%"Page.Open" [live.context, .str (M.strLit (.ofString address)), .str (M.strLit (.ofString html))] budget
  return takeTurns R budget watched most live

/-- The tree of a page as text. -/
def treeOf (R : Ready) (live : Live) : Except Over String := do
  match ← perform R live n%"Page.TheTree" [live.context] budget with
  | (.str text, _) => .ok (textOf (.str text))
  | _ => .error { why := "the serialization gives no String" }

/-- What nobody caught, in the order in which it was reported: `Error: message`, or the String of what is no object. -/
def errorsOf (live : Live) : List String := live.state.page.ledger.errors.reverse.map fun one => if one.name.isEmpty then one.message else s!"{one.name}: {one.message}"

end Run.Page
