import Ecma.Gen.Es2026.AnnexB.Program
import Ecma.Lower.Program
import Ecma.Machine.Run
import EcmaEngine.Model
import EcmaEngine.Profile
import EcmaParse.Es2026.AnnexB.Parser
import Host.Test.Program
import Host.Test.State
import Web.Gen.Latest
import Web.Idl.Bindings
import Web.Indexes
import Run.LettingGo
import Std.Data.HashSet

/-!
# A realm with the interfaces of the web, and nothing else of a page

Scripts run here in a realm whose global object is of an interface that the IDL declares, `Window` or `DedicatedWorkerGlobalScope`, or of one of our own that has the global name of no other, as a shell has it.
There is no network. Each script runs in a task of its own, and the event loop turns until nothing waits any more: timers, and the tasks that the texts queue. Of HTML's page there is nothing else: what the interfaces
are, and what the members do that need none of these. A window has a document that is as empty as one that nobody has navigated yet, once the DOM Standard is there to make it. The programs are in `InterfacesMain.lean`,
and `tests/idl/README.md` says what is compared with browsers.

It is no host of the web: that is HTML's, whose algorithms make a realm for a document or a worker (`spec-data/html/`). Those are not all written yet, and then this shell is theirs too.
-/

namespace Run.Interfaces

open Ecma Ecma.Notation
open Ecma.Machine (activate createAgent)
open Host.Test (var undef unused running realm operation)

/-- The implementation: V8, but that it has the sources of modules, as Node has (`import source`, TC39's Source Phase Imports), for the steps of WebAssembly's modules in a graph ask for them. ES2026 alone knows nothing of them, and the
correction that takes them away is one of the text that brings them. -/
def implementation : EcmaEngine.Profile := { EcmaEngine.Profile.v8 with corrections := EcmaEngine.Profile.v8.corrections.filter (· != n%"no-source-phase-imports") }

abbrev M : Model := EcmaEngine.model implementation

/-! ## The shell's algorithms -/

/-- "If the host requires use of an exotic object to serve as _realm_'s global object" (ECMA-262 §9.3.1, step 10): it does, for a global object is a platform object. -/
def requiresGlobalObject : Alg := operation n%"HostRequiresGlobalObject" [n%"realm"] [.return_ 1 (.lit (.bool true))]

/-- "that the `this` binding in _realm_'s global scope return an object other than the global object": here it is the object itself, since there is no browsing context whose proxy it could be. -/
def requiresGlobalThis : Alg := operation n%"HostRequiresGlobalThis" [n%"realm"] [.return_ 1 (.lit (.bool false))]

def text (s : Utf16) : Expr := .lit (.string s)

/-- The embedder policy of a page that says nothing: “A value, which is an embedder policy value, initially *"unsafe-none"*” (HTML §7.1.4). -/
def newEmbedderPolicy : Expr := .record n%"embedder policy" [n%"value", n%"reporting endpoint", n%"report-only value", n%"report-only reporting endpoint"] [text u%"unsafe-none", text u%"", text u%"unsafe-none", text u%""]

/-- A new policy container (HTML §7.1.7), as far as steps ask for it. Its referrer policy is “initially the default referrer policy”, which Referrer Policy §3 gives. -/
def newPolicyContainer : Alg := operation n%"a new policy container" [n%"given"] [
  .return_ 1 (.record n%"policy container" [n%"CSP list", n%"embedder policy", n%"referrer policy"] [.list [], newEmbedderPolicy, text u%"strict-origin-when-cross-origin"])]

/-- The address of the shell's page. A program whose pages have others has an operation of its host in its place. -/
def theAddress : Alg := operation n%"Idl.TheAddress" [] [.return_ 1 (text u%"http://localhost/")]

/-- What gives the address of the shell's page, and its origin. -/
def address : Expr := .call n%"URLParser" [.call n%"Idl.TheAddress" []]
def origin : Expr := .call n%"OriginOfURL" [address]

/-- An algorithm that gives what an expression says, with what it knows from here. -/
def gives (e : Expr) (captures : List Name := []) : Expr := .closure false [] captures [.return_ 1 e]

/-- The environment settings object of a realm here, as far as steps ask for it (HTML §8.1.3.1, §8.1.3.4). It is that of a page of `http://localhost/`: a secure context without isolation, whose objects every realm of
the shell may use, since all have this origin. Its realm execution context is the one in which the realm was made, and its module map that of the global object's document, or of the global object itself. What HTML gives as
an algorithm is a closure here, and what an environment has by itself is a value. Its time origin is what the monotonic clock shows when the realm is made, for its document begins then. -/
def newSettings : Expr :=
  .record n%"environment settings object"
    [n%"realm execution context", n%"module map", n%"API base URL", n%"origin", n%"has cross-site ancestor", n%"policy container", n%"cross-origin isolated capability", n%"time origin", n%"creation URL", n%"top-level creation URL",
      n%"top-level origin"]
    [gives (var n%"context") [n%"context"], .closure false [] [n%"realm"] [
        .let_ 1 n%"global" (.field (var n%"realm") n%"GlobalObject"),
        .if_ 2 (.hasSlot (var n%"global") n%"associated Document") [.return_ 0x0201 (.field (.field (var n%"global") n%"associated Document") n%"module map")] [],
        .return_ 3 (.field (var n%"global") n%"module map")],
      gives address, gives origin, gives (.lit (.bool false)), gives (var n%"policies") [n%"policies"], .lit (.algorithm n%"Idl.IsNotIsolated"), gives (var n%"begun") [n%"begun"], address, address, origin]

def isNotIsolated : Alg := operation n%"Idl.IsNotIsolated" [] [.return_ 1 (.lit (.bool false))]

/-- The settings objects of the shell's realms, all of one agent, whose event loop is the “responsible event loop” of each. -/
def settingsField : Name := n%"settings objects of the shell"

def settingsObjects : Expr := .field Host.Test.agentRecord settingsField

/-- “`Window`'s global object is a new `Window` object” (HTML §7.5.1): the global object of a realm is a platform object of the interface that the shell was asked for, made when the realm has nothing but
its intrinsics. The steps for that ask which interfaces are exposed in the realm, and that asks for its global object, so an object of the interface that has no property yet is it until then. -/
def createGlobalObject : Alg := operation n%"HostCreateGlobalObject" [n%"realm"] [
  .let_ 1 n%"context" running,
  .let_ 2 n%"policies" (.call n%"a new policy container" [.record n%"Record" [] []]),
  .let_ 0x0201 n%"begun" (.call n%"CoarsenTime" [.call n%"UnsafeSharedCurrentTime" [], .lit (.bool false)]),
  .set 3 (.field (var n%"realm") n%"HostDefined") newSettings,
  .if_ 0x0301 (.hasField Host.Test.agentRecord settingsField) [] [.set 0x030101 settingsObjects (.list [])],
  .act 0x0302 .append [.field (var n%"realm") n%"HostDefined", settingsObjects],
  .let_ 4 n%"interface" (.call n%"TheInterface" [.call n%"Idl.TheGlobal" []]),
  .let_ 5 n%"before" (.call n%"MakeBasicObject" [.list [.lit (.field n%"Prototype"), .lit (.field n%"Extensible"), .lit (.field n%"PrimaryInterface"), .lit (.field n%"Realm")]]),
  .set 6 (.field (var n%"before") n%"PrimaryInterface") (var n%"interface"),
  .set 7 (.field (var n%"realm") n%"GlobalObject") (var n%"before"),
  .return_ 8 (.call n%"NewObjectImplementing" [var n%"interface", var n%"realm"])]

/-- The first state of a window here. Its document is made a little later (`defineGlobalProperties`), for that needs the realm's global object. It runs where a text declares both interfaces. -/
def beginWindow : Alg := operation n%"initial Window of the shell" [n%"object"] [.set 1 (.field (var n%"object") n%"associated Document") (.lit .null), .return_ 2 unused]

/-- The document of a window: a new one, as it is for a window that nobody has navigated yet (HTML §7.3.2.1, creating a new browsing context, whose document is “marked as initial `about:blank`”). -/
def giveADocument : Alg := operation n%"Idl.GiveADocument" [n%"global"] [
  .let_ 1 n%"document" (.call n%"CreateADocument" [.call n%"TheInterface" [text u%"Document"], realm]),
  .set 2 (.field (var n%"document") n%"type") (text u%"html"),
  .set 3 (.field (var n%"document") n%"content type") (text u%"text/html"),
  .set 4 (.field (var n%"global") n%"associated Document") (var n%"document"),
  .set 5 (.field (var n%"document") n%"origin") origin,
  .perform 6 (.call n%"PopulateWithHtmlHeadBody" [var n%"document"]),
  .perform 7 (.call n%"KeepTheDocument" [var n%"document"]),
  .perform 8 (.call n%"Idl.GiveANavigable" [var n%"document"]),
  .return_ 9 unused]

/-- What HTML says of that document: it is the active one of a top-level traversable (§7.3.1), so scripts run in it. Its browsing context has the global object itself for the `WindowProxy`, as `this` is that object here
(`requiresGlobalThis`), and nobody has opened it. Without HTML's fields of a document nobody asks. -/
def giveANavigable : Alg := operation n%"Idl.GiveANavigable" [n%"document"] [
  .if_ 1 (.hasField Host.Test.agentRecord n%"navigables") [
    .set 0x0101 (.field (var n%"document") n%"browsing context")
      (.record n%"browsing context" [n%"WindowProxy", n%"opener browsing context"] [.field (.field (var n%"document") n%"Realm") n%"GlobalObject", .lit .null]),
    .act 0x0102 .append [.record n%"navigable" [n%"parent", n%"container", n%"is closing", n%"is delaying load events", n%"ongoing navigation", n%"system focus", n%"sequential focus navigation starting point", n%"active session history entry"]
      [.lit .null, .lit .null, .lit (.bool false), .lit (.bool false), .lit .null, .lit (.bool true), .lit .null, .record n%"session history entry" [n%"document state"]
        [.record n%"document state" [n%"document", n%"navigable target name"] [var n%"document", text u%""]]], .field Host.Test.agentRecord n%"navigables"]] [],
  .return_ 2 unused]

/-- `newRealm()`: a new realm of the same kind, and its global object, as a page has that of a frame. -/
def newRealmFunction : Alg := Host.Test.function n%"Idl.newRealm" [] [
  .let_ 1 n%"caller" running,
  .act 2 .suspend [var n%"caller"],
  .perform 3 (.returnIfAbrupt (.call n%"InitializeHostDefinedRealm" [])),
  .let_ 4 n%"global" (.field realm n%"GlobalObject"),
  .act 5 .removeContext [running],
  .act 6 .resumeTopContext [],
  .return_ 7 (var n%"global")]

/-- "Create any host-defined global object properties" (§9.3.1, step 17): `print`, as a shell has it, and `newRealm`. -/
def defineGlobalProperties : Alg := operation n%"HostDefineGlobalProperties" [n%"global"] [
  Host.Test.defineGlobal 1 u%"print" (Host.Test.newFunction Host.Test.print u%"print"),
  Host.Test.defineGlobal 2 u%"newRealm" (Host.Test.newFunction newRealmFunction u%"newRealm"),
  .if_ 3 (.hasSlot (var n%"global") n%"associated Document") [.perform 0x0301 (.call n%"Idl.GiveADocument" [var n%"global"])] [],
  .return_ 4 unused]

/-- A new realm; the value is its execution context, which is on no stack. Its document is the one of the page, whose tasks run (HTML §8.1.7.1), and that of a realm which a program makes with `newRealm()` is not. -/
def newRealm : Alg := operation n%"Idl.NewRealm" [] (completion := true) [
  .perform 1 (.returnIfAbrupt (.call n%"InitializeHostDefinedRealm" [])),
  .let_ 2 n%"context" running,
  .if_ 3 (.hasSlot (.field realm n%"GlobalObject") n%"associated Document") [.perform 0x0301 (.call n%"KeepTheDocument" [.field (.field realm n%"GlobalObject") n%"associated Document"])] [],
  .act 4 .removeContext [var n%"context"],
  .return_ 5 (var n%"context")]

/-- “the event loop's currently running task” (HTML §8.1.7.1). -/
def runningTask : Expr := .field (.field Host.Test.agentRecord n%"event loop") n%"currently running task"

/-- A new task, in which a script runs. HTML's “prepare to run script” adds the settings object of whatever runs to its set. -/
def newTask : Expr := .record n%"task" [n%"script evaluation environment settings object set"] [.list []]

/-- A new classic script (HTML §8.1.4.1) of the realm that runs, with the fields that ECMA-262's hooks ask of the script that runs, and the default script fetch options. Its source text comes from a file of the shell, so its errors are told. -/
def newScript : Expr :=
  .record n%"classic script"
    [n%"settings object", n%"record", n%"parse error", n%"error to rethrow", n%"fetch options", n%"base URL", n%"muted errors"]
    [.field realm n%"HostDefined", .lit .null, .lit .null, .lit .null, .call n%"TheDefaultScriptFetchOptions" [], address, .lit (.bool false)]

/-- Runs a script in the realm of an execution context, in a task of its own. HTML's “clean up after running script” does the microtasks behind it, since nothing else is on the stack. The value is its completion, or the
List of the errors in its text. -/
def runScript : Alg := operation n%"Idl.RunScript" [n%"context", n%"sourceText"] [
  .set 1 runningTask newTask,
  .act 2 .pushContext [var n%"context"],
  .let_ 3 n%"settings" (.field realm n%"HostDefined"),
  .let_ 4 n%"script" newScript,
  .let_ 5 n%"result" (.call n%"ParseScript" [var n%"sourceText", realm, var n%"script"]),
  .act 6 .removeContext [var n%"context"],
  .if_ 7 (.isA (var n%"result") (.kind .list)) [.set 0x0701 runningTask (.lit .null), .return_ 0x0702 (var n%"result")] [],
  .set 8 (.field (var n%"script") n%"record") (var n%"result"),
  .perform 9 (.call n%"PrepareToRunScript" [var n%"settings"]),
  .let_ 10 n%"status" (.call n%"Completion" [.call n%"ScriptEvaluation" [var n%"result"]]),
  .perform 11 (.call n%"CleanUpAfterRunningScript" [var n%"settings"]),
  .set 12 runningTask (.lit .null),
  .return_ 13 (var n%"status")]

/-- Calls a function of a script with one value, in the realm of an execution context and in a task of its own. The value is the completion. -/
def callFunction : Alg := operation n%"Idl.CallFunction" [n%"context", n%"function", n%"value"] [
  .set 1 runningTask newTask,
  .act 2 .pushContext [var n%"context"],
  .let_ 3 n%"result" (.call n%"Completion" [.call n%"Call" [var n%"function", undef, .list [var n%"value"]]]),
  .act 4 .removeContext [var n%"context"],
  .set 5 runningTask (.lit .null),
  .return_ 6 (var n%"result")]

def nothing (id : Name) (params : List Name) : Alg := operation id params [.return_ 1 unused]

/-- One thing happens to the page, and the event loop turns once. `NextWork` takes the choice of what it is: it gives the steps that queue a task where something arrives from outside, such as a timer whose time has
come, ~empty~ where a task that waits goes next, and ~unused~ where only the clock has moved. -/
def goOnOnce : Alg := operation n%"Idl.GoOnOnce" [] [
  .let_ 1 n%"work" (.call n%"NextWork" []),
  .if_ 2 (.is (var n%"work") unused) [.return_ 0x0201 unused] [],
  .if_ 3 (.is (var n%"work") (.lit (.enum n%"empty"))) [] [.perform 0x0301 (.apply (var n%"work") [])],
  .perform 4 (.call n%"RunTheEventLoopOnce" []),
  .return_ 5 unused]

/-! What DOM's steps ask of HTML, for a window whose document nobody has navigated. There are no custom elements, since nobody declares their registry, and no policy that asks for trusted types. An element in HTML's
namespace has an interface of HTML's, which nobody has written yet, so a run stops where one is created; elements of other namespaces are `Element`s (DOM §4.9). -/

def null : Expr := .lit .null

/-- “A JavaScript MIME type is any MIME type whose essence is one of the following” (MIME Sniffing §4.6). -/
def javaScriptTypes : List Utf16 := [u%"application/ecmascript", u%"application/javascript", u%"application/x-ecmascript", u%"application/x-javascript", u%"text/ecmascript", u%"text/javascript", u%"text/javascript1.0",
  u%"text/javascript1.1", u%"text/javascript1.2", u%"text/javascript1.3", u%"text/javascript1.4", u%"text/javascript1.5", u%"text/jscript", u%"text/livescript", u%"text/x-ecmascript", u%"text/x-javascript"]

/-- An element in HTML's namespace with a local name. -/
def isAnHTMLElement (e : Expr) (name : Utf16) : Cond :=
  .and [.isA e (.withSlot n%"Element"), .is (.field e n%"namespace") (text u%"http://www.w3.org/1999/xhtml"), .is (.field e n%"local name") (text name)]

/-- What the end of a microtask checkpoint asks for (HTML §8.1.7.3, steps 4 to 7): the settings objects whose responsible event loop is the agent's, which are those of all realms of the shell. There are no databases, and
nobody asks for its times. -/
def ofACheckpoint : List Alg := [
  -- The global object of the shell itself is no event target, so nobody could be told of a promise there (`unhandledrejection`), and the event loop asks these objects for nothing else that it has.
  operation n%"TheSettingsObjectsOf" [n%"eventLoop"] [
    .let_ 1 n%"found" (.list []),
    .forEach 2 n%"one" settingsObjects [
      .if_ 0x0201 (.hasSlot (.call n%"GlobalObjectOf" [var n%"one"]) n%"event listener list") [.act 0x020101 .append [var n%"one", var n%"found"]] []],
    .return_ 3 (var n%"found")],
  nothing n%"CleanupIndexedDatabaseTransactions" [], nothing n%"RecordTimingInfoForMicrotaskCheckpoint" []]

/-- What Long Animation Frames (§3.2.2) is told when a script is made and when one begins to run. Nobody asks for its times here either. -/
def ofAScript : List Alg := [nothing n%"RecordClassicScriptCreationTime" [n%"script", n%"originalSourceURL"], nothing n%"RecordClassicScriptExecutionStartTime" [n%"script"], nothing n%"RecordModuleScriptExecutionStartTime" [n%"script"]]

/-- What a document that is opened anew asks of its navigable (HTML §8.4.1, steps 8 and 12.3), as far as somebody could see it here. “Set the URL given _document_ to _newURL_” is one of the steps to update the URL and the history (§7.4.4), and the
entry that the new one takes the place of is the only one. No navigation is ever under way, so there is none to stop. -/
def ofAnOpenedDocument : List Alg := [
  operation n%"URLAndHistoryUpdateSteps" [n%"document", n%"newURL"] [.set 1 (.field (var n%"document") n%"URL") (var n%"newURL"), .perform 2 (.call n%"RespondToBaseURLChanges" [var n%"document"]), .return_ 3 unused],
  nothing n%"StopLoading" [n%"navigable"]]

/-- What HTML asks of CSS for a page that nobody lays out. CSSOM's “create a CSS style sheet” (§6.2) makes the style sheet and gives it to its owner node, here without the rules in it, and none of them has anything to wait for, so its `style`
element gets its `load` event (HTML §4.2.6). -/
def ofAStyleSheet : List Alg := [
  operation n%"CreateACSSStyleSheet" [n%"properties"] [
    .let_ 1 n%"owner" (.field (var n%"properties") n%"owner node"),
    -- “Unset by default”, and HTML leaves it at that.
    .set 2 (.field (var n%"properties") n%"disabled flag") (.lit (.bool false)),
    .set 3 (.field (var n%"owner") n%"associated CSS style sheet") (var n%"properties"),
    .perform 4 (.call n%"TheStyleSheetIsProcessed" [var n%"properties", .lit (.bool false)]),
    .return_ 5 unused],
  operation n%"RemoveACSSStyleSheet" [n%"styleSheet"] [.set 1 (.field (.field (var n%"styleSheet") n%"owner node") n%"associated CSS style sheet") null, .return_ 2 unused]]

/-- What the end of loading tells others (HTML §13.2.7, step 9.16 and the two behind it): Navigation Timing (§4) gets its entry when somebody asks for it, and nobody prints the page. -/
def ofALoadedPage : List Alg := [nothing n%"QueueTheNavigationTimingEntry" [n%"document"], nothing n%"PrintingSteps" [n%"document"]]

def ofHTMLForDOM : List Alg := [
  -- “Ensure that the CSS `:link`/`:visited`/etc. pseudo-classes are updated appropriately” when a base URL changes (HTML §2.4.3): whoever asks for one asks for the URLs of that moment.
  nothing n%"UpdateThePseudoClassesOfLinks" [n%"document"],
  -- The implied document of a task that is “queued by or for a script” is that of “the script's settings object's global object” (§8.1.7.2), and here a script queues all of them.
  operation n%"ImpliedDocument" [] [
    .let_ 1 n%"global" (.field realm n%"GlobalObject"),
    .if_ 2 (.hasSlot (var n%"global") n%"associated Document") [.return_ 0x0201 (.field (var n%"global") n%"associated Document")] [],
    .return_ 3 null],
  -- “A `Document` _d_ is said to be fully active when _d_ is the active document of a navigable” (§7.3.1): of the shell's windows, each has its own.
  operation n%"IsFullyActive" [n%"d"] [
    .if_ 1 (.is (.field (.field (.field (var n%"d") n%"Realm") n%"GlobalObject") n%"associated Document") (var n%"d")) [.return_ 0x0101 (.lit (.bool true))] [],
    .return_ 2 (.lit (.bool false))],
  -- “The body element of a document is the first of the `html` element's children that is either a `body` element or a `frameset` element, or null if there is no such element” (§3.1.3).
  operation n%"TheBodyElement" [n%"document"] [
    .let_ 1 n%"html" (.call n%"DocumentElement" [var n%"document"]),
    .if_ 2 (.is (var n%"html") null) [.return_ 0x0201 null] [],
    .if_ 3 (.not (isAnHTMLElement (var n%"html") u%"html")) [.return_ 0x0301 null] [],
    .forEach 4 n%"child" (.field (var n%"html") n%"children") [
      .if_ 0x0401 (.or [isAnHTMLElement (var n%"child") u%"body", isAnHTMLElement (var n%"child") u%"frameset"]) [.return_ 0x040101 (var n%"child")] []],
    .return_ 5 null],
  -- “Look up a custom element registry” (§4.13.4).
  operation n%"LookUpACustomElementRegistry" [n%"node"] [
    .if_ 1 (.or ([n%"Element", n%"ShadowRoot", n%"Document"].map fun one => .isA (var n%"node") (.withSlot one))) [.return_ 0x0101 (.field (var n%"node") n%"custom element registry")] [],
    .return_ 2 null],
  -- “Look up a custom element definition” (§4.13.3), whose first two steps answer for a registry that is null and for other namespaces. What a registry has is HTML's.
  operation n%"LookUpACustomElementDefinition" [n%"registry", n%"namespace", n%"localName", n%"isValue"] [
    .if_ 1 (.is (var n%"registry") null) [.return_ 0x0101 null] [],
    .if_ 2 (.is (var n%"namespace") (text u%"http://www.w3.org/1999/xhtml")) [] [.return_ 0x0201 null],
    .return_ 3 (.call n%"TheCustomElementDefinitionIn" [var n%"registry", var n%"localName", var n%"isValue"])],
  operation n%"TryToUpgradeAnElement" [n%"element"] [
    .let_ 1 n%"definition" (.call n%"LookUpACustomElementDefinition"
      ([n%"custom element registry", n%"namespace", n%"local name", n%"is value"].map fun field => .field (var n%"element") field)),
    .if_ 2 (.is (var n%"definition") null) [] [.perform 0x0201 (.call n%"EnqueueACustomElementUpgradeReaction" [var n%"element", var n%"definition"])],
    .return_ 3 unused],
  -- “A string _name_ is a valid custom element name if all of the following are true” (§4.13.3).
  operation n%"IsAValidCustomElementName" [n%"name"] [
    .if_ 1 (.is (.call n%"IsAValidElementLocalName" [var n%"name"]) (.lit (.bool false))) [.return_ 0x0101 (.lit (.bool false))] [],
    .if_ 2 (.is (.call n%"IsAnASCIILowerAlpha" [.call n%"CodePointWithIndex" [var n%"name", .lit (.math 0 1)]]) (.lit (.bool false))) [.return_ 0x0201 (.lit (.bool false))] [],
    .if_ 3 (.is (.call n%"AsciiLowercase" [var n%"name"]) (var n%"name")) [] [.return_ 0x0301 (.lit (.bool false))],
    .if_ 4 (.is (.call n%"ContainsAnyCodeUnitOf" [var n%"name", .list [.lit (.math 0x2D 1)]]) (.lit (.bool false))) [.return_ 0x0401 (.lit (.bool false))] [],
    .if_ 5 (.isOneOf (var n%"name") ([u%"annotation-xml", u%"color-profile", u%"font-face", u%"font-face-src", u%"font-face-uri", u%"font-face-format", u%"font-face-name", u%"missing-glyph"].map text))
      [.return_ 0x0501 (.lit (.bool false))] [],
    .return_ 6 (.lit (.bool true))],
  -- Trusted Types §3.8: “If _newValue_ is a string, return _newValue_”, which the steps come to where no policy asks for a trusted type, and no object here is one.
  { operation n%"GetTrustedTypeCompliantAttributeValue" [n%"attributeName", n%"attributeNs", n%"element", n%"newValue"] [.return_ 1 (var n%"newValue")] with completion := true },
  { operation n%"GetTrustedTypeCompliantString" [n%"expectedType", n%"global", n%"input", n%"sink", n%"sinkGroup"] [.return_ 1 (var n%"input")] with completion := true },
  -- There is no console that a page sees, and nobody asks here for the times of listeners (Event Timing).
  nothing n%"RecordTimingInfoForEventListener" [n%"event", n%"listener"], nothing n%"ReportAWarningToTheConsole" [n%"message"],
  nothing n%"MayReportAnErrorToTheDeveloperConsole" [n%"exception"],
  -- Content Security Policy §4.2.4, §4.2.3: a document without a policy blocks nothing.
  operation n%"ShouldElementsInlineBehaviorBeBlocked" [n%"element", n%"type", n%"source"] [.return_ 1 (text u%"Allowed")],
  operation n%"IsBaseAllowedForDocument" [n%"base", n%"document"] [.return_ 1 (text u%"Allowed")],
  -- Service Workers §3.4: nobody has sent a message to this page. WebDriver BiDi §7.3: no session is there that somebody would have to tell.
  nothing n%"EnableTheClientMessageQueueOf" [n%"document"],
  nothing n%"InvokeWebDriverBiDiDOMContentLoaded" [n%"context", n%"status"], nothing n%"InvokeWebDriverBiDiLoadComplete" [n%"context", n%"status"],
  -- MIME Sniffing §4.6: one of the 16 names of JavaScript, in any case.
  operation n%"IsAJavaScriptMIMETypeEssenceMatch" [n%"string"] [
    .if_ 1 (.contains (.list (javaScriptTypes.map text)) (.call n%"AsciiLowercase" [var n%"string"])) [.return_ 0x0101 (.lit (.bool true))] [],
    .return_ 2 (.lit (.bool false))]]

/-- The slots that the shell's own global object has, which no text declares: what “a global object has” for the promises that are rejected and that nobody handles (HTML §8.1.4.7), as a worklet's has it there. -/
def slotsOfTheShell : NameMap (List Member) := .ofEntries [
  (n%"ShellGlobalScope", [
    { name := n%"about-to-be-notified rejected promises list", steps := some n%"the first about-to-be-notified rejected promises list of WorkletGlobalScope" },
    { name := n%"outstanding rejected promises weak set", steps := some n%"the first outstanding rejected promises weak set of WorkletGlobalScope" }])]

/-- What no program of a text declares yet, and the host of a page does: the queue of microtasks and the monotonic clock (High Resolution Time §2.1). Secure Contexts (§3.2): `localhost` is potentially trustworthy, and nothing else is asked about here. And Web Cryptography's random UUIDs (§10.1.2), of which Fetch gives one to each request for
WebDriver, which nobody drives the shell by: they only differ from each other. -/
def ofLater : List Alg := [
  newPolicyContainer,
  operation n%"GenerateARandomUUID" [] [.return_ 1 (.call n%"SerializedInteger" [.call n%"Idl.ANewNumber" []])],
  Host.Test.atomic n%"UnsafeSharedCurrentTime" [], Host.Test.atomic n%"KeepTheDocument" [n%"document"],
  Host.Test.atomic n%"EnqueueAMicrotask" [n%"microtask"], Host.Test.atomic n%"HasAMicrotask" [], Host.Test.atomic n%"DequeueAMicrotask" [],
  -- Long Tasks (§4), Event Timing and Long Animation Frames (§3.2) are told how long a task took, and `requestIdleCallback` when the page is idle. Nobody asks for either here.
  nothing n%"RecordTaskStartTime" [n%"time", n%"document"], nothing n%"RecordTaskEndTime" [n%"time", n%"document"], nothing n%"RecordTimingInfoForTimerHandler" [n%"handler", n%"settings", n%"repeat"],
  nothing n%"ReportLongTasks" [n%"start", n%"end", n%"contexts", n%"task"], nothing n%"StartAnIdlePeriod" [n%"window", n%"getDeadline"],
  -- “A browsing context's active document is its active window's associated `Document`” (HTML §7.3.2), and its `WindowProxy` is the window itself here (`giveANavigable`).
  operation n%"ActiveDocumentOfABrowsingContext" [n%"browsingContext"] [.return_ 1 (.field (.field (var n%"browsingContext") n%"WindowProxy") n%"associated Document")],
  -- Content Security Policy §4.5.1: a page without a policy may make code of a String.
  { operation n%"EnsureCSPDoesNotBlockStringCompilation" [n%"realm", n%"parameterStrings", n%"bodyString", n%"codeString", n%"compilationType", n%"parameterArgs", n%"bodyArg"]
      [.return_ 1 (.call n%"NormalCompletion" [unused])] with completion := true },
  -- Permissions Policy (§9.10): a page without a policy may use what the default allowlist `*` or `'self'` gives to its own origin, and that is every feature that is asked for here.
  operation n%"IsFeatureEnabledInDocumentForOrigin" [n%"feature", n%"document", n%"origin"] [.return_ 1 (text u%"Enabled")],
  operation n%"IsUrlPotentiallyTrustworthy" [n%"url"] [.return_ 1 (text u%"Potentially Trustworthy")]]

/-- The operations that the shell itself does. -/
def atoms : List Alg := [Host.Test.atomic n%"HostPrint" [n%"text"], Host.Test.atomic n%"Idl.TheGlobal" [], Host.Test.atomic n%"Idl.ANewNumber" [], Host.Test.atomic n%"KeepTheDocument" [n%"document"], Host.Test.atomic n%"NextWork" []]

/-- The first name that two of these entries have, in the order in which they stand. `NameMap.ofEntries` keeps one of them without a word, so whoever puts stand-ins beside the shell's own asks this first: two
hand-offs that each bring a stand-in for the same algorithm are right by themselves and wrong together (Jan 1 2027, `CreateACSSStyleSheet`). -/
def twice {α : Type} (entries : List (Name × α)) : Option Name :=
  let rec go : List (Name × α) → Std.HashSet Name → Option Name
    | [], _ => none
    | (name, _) :: rest, seen => if seen.contains name then some name else go rest (seen.insert name)
  go entries {}

/-- The entries as a map, or the name that two of them have, as the linker says it of two programs. -/
def withoutTwice {α : Type} (entries : List (Name × α)) : Except String (NameMap α) :=
  match twice entries with
  | some name => .error s!"{Name.toString name} is defined twice"
  | none => .ok (.ofEntries entries)

/-- The programs of the web's texts, for a program of the language; what they leave to others is `ofACheckpoint`, `ofHTMLForDOM` and `ofLater` where they have nothing. ES2026 without the texts that came after it does not declare what
Source Phase Imports ask a host for, and what WebAssembly's modules define for them is left out there. -/
def websFor (language : Program) : List Program :=
  -- HTML §8.1.6.2 and §8.1.6.3 are written for the proposal Dynamic Code Brand Checks, where the first of these hooks has seven parameters. That of ES2026 has four (§19.2.1.2).
  let isThere (id : AlgId) : Bool := match Nat.beq id n%"HostGetModuleSourceModuleRecord", Nat.beq id n%"HostEnsureCanCompileStrings" || Nat.beq id n%"HostGetCodeForEval" with
    | true, _ => language.algs.contains id
    | _, true => language.algs.contains n%"HostGetCodeForEval"
    | _, _ => true
  Web.Gen.Latest.programs.map fun p => { p with fills := p.fills.filter fun a => isThere a.id }

/-- The same for the language of the shell, which is ES2026. -/
def webs : List Program := websFor Ecma.Gen.Es2026.AnnexB.program

/-- Whether the texts' steps can make a document. -/
def haveDocuments : Bool := webs.any (·.algs.contains n%"CreateADocument")

def shell : Program where
  algs := .ofEntries (([theAddress, isNotIsolated, newRealm, newRealmFunction, runScript, callFunction, goOnOnce, Host.Test.print] ++
    (if haveDocuments then [beginWindow, giveADocument, giveANavigable] else [nothing n%"Idl.GiveADocument" [n%"global"]]) ++ atoms ++
    (ofACheckpoint ++ ofAScript ++ ofAnOpenedDocument ++ ofAStyleSheet ++ ofALoadedPage ++ ofHTMLForDOM ++ ofLater).filter fun a => !webs.any (·.algs.contains a.id)).map fun a => (a.id, a))
  fills := [requiresGlobalObject, requiresGlobalThis, createGlobalObject, defineGlobalProperties]

/-! ## What is declared -/

/-- What the texts declare, each with the meaning of its time (`Web.Idl.ofItsTime`), and nothing that inherits from what none of them declares. -/
def ofTheTexts : Web.Idl.Fragments := Web.Idl.ofItsTime Web.Gen.Latest.declared.flatten

/-- The interfaces of a realm's global object: the texts' own, once everything that it inherits from is declared, and until then one with the same global names and without members. The last is that of a shell:
“A `*` indicates that the interface … is exposed in all realms” (Web IDL §3.3.5), and an interface with this one's name as its global name is exposed in no other. -/
def globals : List (String × String) := [
  ("Window", "[Global=Window, Exposed=Window] interface Window { };"),
  ("DedicatedWorkerGlobalScope", "[Global=(Worker,DedicatedWorker), Exposed=DedicatedWorker] interface DedicatedWorkerGlobalScope { };"),
  ("ShellGlobalScope", "[Global=ShellGlobalScope, Exposed=ShellGlobalScope] interface ShellGlobalScope { };")]

def textOfString (s : String) : Web.Idl.Text := s.toList.map Char.toNat


/-- The entries of tables that several programs have, those of the same name in one list. -/
def together {α : Type} (tables : List (NameMap (List α))) : NameMap (List α) :=
  let entries := Web.Bindings.byName (tables.flatMap (·.toList))
  .ofSorted (entries.foldr (fun one done => match done with
    | [] => [one]
    | next :: more => match Nat.beq one.1 next.1 with
      | true => (one.1, one.2 ++ next.2) :: more
      | false => one :: next :: more) [])

/-- What Web IDL's steps ask for, from what the texts declare and from fragments and slots that a runner adds for the texts that are not there yet. -/
def sourceOf (algs : NameMap Alg) (more : Web.Idl.Fragments := []) (slots : NameMap (List Member) := .ofSorted []) : Except String Web.Bindings.Source := do
  let others := NameMap.ofSorted (Web.Bindings.sorted (Web.Gen.Latest.otherNames.flatten))
  let whole := Web.Bindings.whatIsWhole (more ++ ofTheTexts)
  let missing := globals.filter fun one => !Web.Idl.isDefined whole .interface (textOfString one.1)
  let own ← missing.mapM fun one => match Web.Idl.definitions (textOfString one.2) with
    | .ok all => .ok all
    | .error _ => .error s!"the shell's own IDL of {one.1} is none"
  let ofWindows : List (Name × Name × List Name) := if haveDocuments then [(n%"Window", n%"initial Window of the shell", [n%"associated Document"])] else []
  return { declared := Web.Bindings.declared (whole ++ own.flatten) { other := others.find?, isDefined := algs.contains }
           slots := together (slots :: slotsOfTheShell :: webs.map (·.members))
           firstStates := together ((ofWindows :: Web.Gen.Latest.firstStates).map fun one => .ofSorted (one.map fun (interface, state) => (interface, [state])))
           params := fun id => (algs.find? id).map (·.params)
           algorithms := algs.toList.filterMap fun (id, _) => if id.bytes.contains 0x20 then some id else none }

/-! ## The host

It is the host of a page (`Web.environment`): what a page has without a document and without a task, and beside it the operations of the interfaces and of the encodings, on the store. -/

/-- What a program calls an act of somebody before the page (`act`, `Run.User`): a key goes down, repeats or goes up, or an input method shows a text or gives the one that the user has accepted. -/
def _root_.Host.UserEvent.ofAct (act what : String) : Option Host.UserEvent := match act with
  | "down" => some (.keyDown what)
  | "repeat" => some (.keyHeld what)
  | "up" => some (.keyUp what)
  | "compose" => some (.compose what)
  | "commit" => some (.commit what)
  | _ => none

/-- What was printed, what the global object is of, and the state of the page. -/
structure State where
  printed : List String := []
  global : Utf16
  /-- how many numbers the stand-in for a random UUID has taken -/
  numbers : Nat := 0
  /-- what a user will do, and when somebody hears that it is done (`Run.User`) -/
  acts : List (Option Host.UserEvent) := []
  page : Web.State M

def textOf (v : Value M) : String := match v with
  | .str s => Host.Test.textOf s
  | _ => "?"

/-- The operations on the store that the texts here ask for. -/
def onTheStore (S : Web.Bindings.Source) (agent : Ref) : Web.StoreOps M := fun alg args => Web.Bindings.bindings S agent alg args <|> Web.Indexes.own alg args

/-- The host of the shell. `more` has operations on the store for what a program runs beside the texts' interfaces, such as a GPU. -/
def host (S : Web.Bindings.Source) (agent : Ref) (more : Web.StoreOps M := fun _ _ => none) : HostOps M where
  State := State
  Choice := Host.Choice
  op alg args step σ s := match alg, args with
    | n%"HostPrint", [text] => .value (.enum n%"unused") σ { s with printed := textOf text :: s.printed }
    | n%"Idl.TheGlobal", [] => .value (.str (M.strLit s.global)) σ s
    | n%"Idl.ANewNumber", [] => .value (.math (.int (.ofNat s.numbers))) σ { s with numbers := s.numbers + 1 }
    | n%"HostTheUserWill", [.str act, .str what] => match (Host.UserEvent.ofAct (Host.Test.textOf act) (Host.Test.textOf what)) with
      | some event => .value (.enum n%"unused") σ { s with acts := s.acts ++ [some event] }
      | none => .stop (.unsupported n%"an act that no user does here")
    | n%"HostTheUserIsDone", [] => .value (.enum n%"unused") σ { s with acts := s.acts ++ [none] }
    | alg, args => match (Web.environment M (fun alg args => onTheStore S agent alg args <|> more alg args) Web.Assembly.own).op alg args step σ s.page with
      | .value v σ page => .value v σ { s with page }
      | .call alg args σ page => .call alg args σ { s with page }
      | .choose answer => .choose fun x => (answer x).map fun (v, σ, page) => (v, σ, { s with page })
      | .stop why => .stop why

/-! ## Running -/

/-- The step of an algorithm, as the standard numbers it. -/
def showStep (step : Nat) : String :=
  let rec digits : Nat → Nat → List Nat → List Nat
    | 0, _, acc => acc
    | _, 0, acc => acc
    | f + 1, n, acc => digits f (n / 256) (n % 256 :: acc)
  ".".intercalate ((digits 16 step []).map toString)

/-- How a run is reported that stops. -/
def shown : Stop → String
  | .assertionFailed alg step => s!"an assertion is wrong: {Name.toString alg}, step {showStep step}"
  | .limit which => s!"limit: {Name.toString which}"
  | .invalidChoice => "a choice"
  | .unsupported what => s!"unsupported: {Name.toString what}"
  | .stuck alg step why => s!"stuck: {Name.toString alg}, step {showStep step}: {Name.toString why}"

/-- Everything a run starts from. -/
structure Ready where
  program : Machine.Program
  source : Web.Bindings.Source

/-- The shell with a program of the language and its parser. What objects of an interface have is left out where the texts are linked: several say something of the same one, as Streams and HTML do of a global object, and
`sourceOf` puts that together. -/
def readyFor (language : Program) (parser : ParserOps) : Except String Ready := do
  match Program.link (language :: shell :: (websFor language).map fun p => { p with members := .leaf }) with
  | .error (.definedTwice n) => .error s!"{Name.toString n} is defined twice"
  | .error (.notDeclared n) => .error s!"{Name.toString n} is not declared"
  | .ok p => .ok { program := lower p parser, source := ← sourceOf p.algs }

/-- It is made when somebody asks for it: a constant would be made again by every program that has this module somewhere, before it reads anything. -/
def ready (_ : Unit) : Except String Ready := readyFor Ecma.Gen.Es2026.AnnexB.program EcmaParse.Es2026.AnnexB.edition.ops

/-- How many steps an algorithm of the shell may take. -/
def budget : Nat := 200000000

/-- The algorithms that a run was in when it stopped, the innermost first. -/
def whereItWas (frames : List (Ecma.Frame M.toSorts)) : String :=
  let names := frames.filterMap fun | .alg id .. => some (Name.toString id) | _ => none
  match names.take 12 with
  | [] => ""
  | names => s!", in {" < ".intercalate names}"

/-- A run that ended before it was over: why, with where it was, what stopped it if a step did, and what had been printed. -/
structure Over where
  why : String
  stop : Option Stop := none
  printed : List String := []

/-- How a run answers what it asks for besides its next work: what it needs and the page as it is then, and the choice, if there is one. -/
abbrev Answers := Web.Need → Web.State M → Option Host.Choice

/-- What the wall clock of a run shows when its monotonic clock begins, in nanoseconds since the Unix epoch: noon of Jan 1 2027 (UTC). -/
def noon : Nat := 1798804800000000000

/-- Both clocks stand still while a task runs, and go on from one timer's time to the next, the wall clock with the other one: one of the bounds of these runs (spec 014 FR14). Nothing else is answered. -/
def still : Answers := fun need s => match need with
  | .time => some (.now (noon + s.clock))
  | _ => need.still s

/-- `Machine.run` of at most `budget` steps in all, where what the choices don't answer is asked of `answers`. `pieces` bounds how often that can be, and each time takes a step. `held` are the values of the program that the
runner has itself: what neither they nor the page nor the run refers to is let go of on the way, which changes nothing (`Run.LettingGo.runLettingGo_eq`). -/
def runAnswering (budget : Nat) (P : Machine.Program) (H : HostOps M) (page : H.State → Web.State M) (choice : Host.Choice → H.Choice) (answers : Answers) (held : List (Value M) := []) :
    (pieces : Nat) → Machine.Config M H → List H.Choice → Machine.RunResult M H
  | 0, c, cs => .outOfSteps c cs
  | n + 1, c, cs => match LettingGo.runLettingGo (budget - c.steps) P (fun s => Web.State.values (page s)) held c cs with
    | .needsChoice c => match (Machine.nextCall P c).bind fun (alg, args) => answers (Web.need alg args c.store) (page c.host) with
      | some x => runAnswering budget P H page choice answers held n c [choice x]
      | none => .needsChoice c
    | ended => ended

/-- Run an algorithm of the shell to its end. A run that needs a choice takes the one that is given, and then what `answers` says. The machine takes none that the page doesn't offer then (`Web.need_exact`), so the run is
one that the texts allow; without one it is over there. -/
def call (R : Ready) (agent : Ref) (alg : AlgId) (args : List (Value M)) (σ : M.Store) (s : State) (choice : Option Host.Choice := none) (answers : Answers := still) (steps : Nat := budget) (held : List (Value M) := []) :
    Except Over (Value M × M.Store × State) :=
  match activate R.program alg args σ with
  | .error why => .error { why := shown why, stop := some why, printed := s.printed.reverse }
  | .ok (frame, σ) => match runAnswering steps R.program (host R.source agent) (·.page) id answers held steps ⟨[frame], [], agent, σ, s, 0⟩ choice.toList with
    | .done v c _ => .ok (v, c.store, c.host)
    | .stop why c _ => .error { why := shown why ++ whereItWas c.frames, stop := some why, printed := c.host.printed.reverse }
    | .outOfSteps c _ => .error { why := "out of steps" ++ whereItWas c.frames, stop := some (.limit n%"steps"), printed := c.host.printed.reverse }
    | .needsChoice c => .error { why := "a choice", printed := c.host.printed.reverse }

/-- A realm in which some scripts have run. -/
structure Live where
  agent : Ref
  context : Value M
  store : M.Store
  state : State

def sourceText (source : String) : Value M := .text (M.strOfUnits (Utf16.unitsOfString source))

/-- How a script ends: the completion's type and value, with the realm as it is then. -/
def Live.run (R : Ready) (r : Live) (source : String) (answers : Answers := still) (steps : Nat := budget) : Except Over (Name × Value M × Live) := do
  match ← call R r.agent n%"Idl.RunScript" [r.context, sourceText source] r.store r.state (answers := answers) (steps := steps) (held := [r.context]) with
  | (.list _, _, s) => .error { why := "a script has a syntax error", printed := s.printed.reverse }
  | (.completion t v _, store, state) => .ok (t, v, { r with store, state })
  | (v, store, state) => .ok (n%"normal", v, { r with store, state })

/-- What the texts say that an agent has from the start, each an operation that gives an Agent Record what it lacks of that: `a new agent of html`, its event loop (HTML §8.1.7.1), and what a similar-origin window agent
has beside it (HTML §4.13.6, the custom element reactions; DOM §4.3, the mutation observers; §5, the live ranges). The agent of the shell is that of a window, and nothing tells it from one of a worker here. -/
def ofAnAgent : List Name :=
  let isFirst (name : String) := name.startsWith "a new agent of " || name.startsWith "a new similar-origin window agent of "
  webs.flatMap fun p => p.algs.toList.filterMap fun (id, _) => if isFirst (Name.toString id) then some id else none

/-- How long it is here from the beginning of a page to its first script, in nanoseconds: one millisecond. It takes some time in a browser, too, so `performance.now()` is greater than 0 in each script. -/
def beforeTheFirstScript : Nat := 1000000

/-- A new realm with a global object of an interface, in an agent of its own, where WebAssembly has these proposals. -/
def Live.new (R : Ready) (global : String) (features : Wasm.Features := {}) : Except Over Live := do
  let (agent, σ) := createAgent R.program M 0 none M.empty
  let start : State := { global := .ofString global, page := { page := {}, events := [], server := [], assembly := { features } } }
  let (σ, state) ← ofAnAgent.foldlM (fun (σ, state) first => (·.2) <$> call R agent first [.record agent] σ state) (σ, start)
  let (context, store, state) ← call R agent n%"Idl.NewRealm" [] σ state
  let state := { state with page := { state.page with clock := state.page.clock + beforeTheFirstScript } }
  match context with
  | .completion t context _ => if Nat.beq t n%"normal" then .ok { agent, context, store, state } else .error { why := "no realm: an error" }
  | context => .ok { agent, context, store, state }

/-- Reads the style sheets that every document of HTML has. What they say depends on their texts alone and is kept with these (CSS Cascade 5, `kept.notation`), so a program for many pages begins each of them behind this, and every page shows the same as
without it: the suite `pages` runs one of its topics in both ways. -/
def readTheStyleSheets : Alg := operation n%"Page.ReadTheStyleSheets" [n%"context"] [
  .act 1 .pushContext [var n%"context"],
  .let_ 0x01FF n%"document" (.field (.field realm n%"GlobalObject") n%"associated Document"),
  .forEach 2 n%"one" (.call n%"TheStyleSheetsOfTheUserAgentFor" [var n%"document"]) [
    .let_ 0x0201 n%"sheet" (.call n%"TheStyleSheetWrittenAs" [.field (var n%"one") n%"text"]),
    .forEach 0x0202 n%"rule" (.field (var n%"sheet") n%"rules") [
      .if_ 0x020201 (.isA (var n%"rule") (.record n%"qualified rule")) [.forEach 0x02020100 n%"declaration" (.field (var n%"rule") n%"declarations") [.perform 0x0202010001 (.call n%"TheLonghandsGivenBy" [var n%"declaration"])]] [],
      .if_ 0x020202 (.isA (var n%"rule") (.record n%"at rule")) [.if_ 0x02020200 (.is (.field (var n%"rule") n%"name") (text u%"media")) [
        .perform 0x0202020000 (.call n%"DoesAMediaQueryListMatch" [.call n%"ParseAMediaQueryList" [.field (var n%"rule") n%"prelude"], var n%"document"])] []] []]],
  .act 3 .removeContext [var n%"context"],
  .return_ 4 unused]

/-- What a page does next when nobody says otherwise: of the tasks that wait and of what runs in parallel and may go on, the one that was begun first, whatever its queue. When there is none, the clock moves to the next timer's
time. Which queue goes next is “chosen in an implementation-defined manner” (HTML §8.1.7.3), and this is one of the orders that are allowed (`Web.State.offers`). -/
def theNext (s : Web.State M) : Option Host.Choice :=
  let begun : Host.Choice → Option Nat
    | .nextTask i => match Web.State.sources[i]? with
      | some source => (s.tasks.find? fun t => Nat.beq t.source source).map (·.made)
      | none => s.mail[i - Web.State.sources.length]?.map (·.made)
    | .timerFires id | .goesOn id | .response id _ => some id
    | _ => none
  let offered := s.offers
  let oldest := (offered.filterMap fun one => (begun one).map (·, one)).foldl (init := none) fun best one => match best with
    | none => some one
    | some best => if one.1 < best.1 then some one else some best
  oldest.map (·.2) <|> offered.head?

/-- How many turns of the event loop a program may take: one with an interval that nobody clears would go on for ever. -/
def turns : Nat := 10000

/-- The page goes on, one turn of the event loop after the other, until nothing waits any more. -/
def Live.goOn (R : Ready) (r : Live) (take : Web.State M → Option Host.Choice := theNext) (turns : Nat) (answers : Answers := still) (steps : Nat := budget) : Except Over Live := match turns with
  | 0 => .error { why := "out of turns", stop := some (.limit n%"turns"), printed := r.state.printed.reverse }
  | n + 1 => match take r.state.page with
    | none => .ok r
    | some choice => do
      let (_, store, state) ← call R r.agent n%"Idl.GoOnOnce" [] r.store r.state (some choice) answers steps [r.context]
      goOn R { r with store, state } take n answers steps

/-- Run scripts in one new realm, one after the other, each with the tasks that come of it: what they print, and why the last one ended, if it did not end normally. -/
def runScripts (R : Ready) (global : String) (sources : List String) : List String × Option String := match Live.new R global with
  | .error over => (over.printed, some s!"no realm: {over.why}")
  | .ok r => go R r sources
where
  go (R : Ready) (r : Live) : List String → List String × Option String
    | [] => (r.state.printed.reverse, none)
    | source :: more => match r.run R source with
      | .error over => (over.printed, some over.why)
      | .ok (t, v, r) => match Nat.beq t n%"normal" with
        | true => match r.goOn R (take := theNext) turns with
          | .ok r => go R r more
          | .error over => (over.printed, some over.why)
        | false => (r.state.printed.reverse, some s!"throws {(Host.Test.describe r.store v).1}: {(Host.Test.describe r.store v).2}")

/-- What an expression gives, as the function `shown` of `tests/idl/objects.js` says it, or the name of what it throws. It runs as a script of its own, in the realm as it is: `(0, eval)`, which a page has for
that, would ask what HTML says of strings that become code. -/
def Live.gives (R : Ready) (r : Live) (expression : String) : Except Over String := do
  match ← r.run R "shown" with
  | (_, show_, _) => match ← r.run R expression with
    | (t, v, r) => match Nat.beq t n%"normal" with
      | false => .ok s!"throws {(Host.Test.describe r.store v).1}"
      | true => match ← call R r.agent n%"Idl.CallFunction" [r.context, show_, v] r.store r.state with
        | (.completion _ (.str text) _, _, _) => .ok (textOf (.str text))
        | _ => .error { why := "nothing that can be shown" }

/-! ## What a name has by the texts -/

/-- The names that the members of an interface, a callback interface or a namespace have: those of the IDL, and those that a declaration such as `iterable` brings. None for a name under which nothing is
declared. -/
def namesUnder (all : Web.Idl.Fragments) (name : Web.Idl.Text) : Option (List Web.Idl.Text) :=
  let own := [Web.Idl.Holder.interface, .callbackInterface, .namespace].flatMap fun kind => (Web.Idl.constructsOf all kind).filter fun c => Web.Idl.Text.is c.identifier name
  if own.isEmpty then none else some <| own.flatMap fun c =>
    let brought := Web.Idl.Rules.collections (c.members.map fun one => (one.place.part, one.member))
    (c.members.map (·.identifier)).filter (!·.isEmpty) ++ brought.flatMap fun one => one.names.1 ++ one.names.2

/-- What a name inherits from that no text declares, when that is so. -/
def lacks (name : Web.Idl.Text) : Option Web.Idl.Text :=
  (Web.Idl.parts ofTheTexts).findSome? fun part => if Web.Idl.Text.is part.identifier name then Web.Bindings.undeclaredAbove ofTheTexts (.holder part) else none

end Run.Interfaces
