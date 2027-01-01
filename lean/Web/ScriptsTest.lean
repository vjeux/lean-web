import Ecma.Gen.Es2026.Program
import Web.Gen.Html.R202607.Program
import Web.Gen.Url.R202608.Program
import Web.InfraRun

/-!
# Who runs a script, in which task, and what another origin may ask

HTML's steps of §8.1.3.3.2 (the incumbent settings object), §8.1.4.4 (calling scripts), §8.1.7 (the event loop), §7.1.1 (origins) and §7.2.1 (perform a security check), run on Records that a case makes: a
settings object is one with a realm execution context, and that is a Record with a realm. What these steps ask of texts that nobody has written yet is an algorithm of the case.
-/

namespace Web.ScriptsTest

open Ecma Machine Notation Web.InfraTest

/-- An algorithm of a case. -/
def case (id : Name) (params : List Name) (steps : List Step) (completion : Bool := false) : Alg :=
  { id, clause := n%"case", params := params.map fun x => { name := x }, completion, body := .steps steps }

def x (name : Name) : Expr := .var name
def text (s : Utf16) : Expr := .lit (.string s)
def eventLoop : Expr := .field (.prim .agentRecord []) n%"event loop"
def runningTask : Expr := .field eventLoop n%"currently running task"

/-- An execution context with a realm, whose settings object has a name and this context. `script` is its ScriptOrModule component: a script, or *null*. -/
def newContext : Alg := case n%"ANewContext" [n%"name", n%"script"] [
  .let_ 1 n%"context" (.record n%"execution context" [n%"Realm", n%"ScriptOrModule"] [.lit .null, x n%"script"]),
  .let_ 2 n%"settings" (.record n%"environment settings object" [n%"name", n%"realm execution context"] [x n%"name", .closure false [] [n%"context"] [.return_ 1 (x n%"context")]]),
  .set 3 (.field (x n%"context") n%"Realm") (.record n%"Realm Record" [n%"HostDefined", n%"GlobalObject"] [x n%"settings", x n%"name"]),
  .return_ 4 (x n%"context")]

def settingsOf (context : Name) : Expr := .field (.field (x context) n%"Realm") n%"HostDefined"

/-- HTML's algorithms that are run here and what they call, with those of a case: these come first. -/
def programWith (own : List Alg) : Machine.Program :=
  let es := Ecma.Gen.Es2026.program
  let ofHtml := [n%"a new agent of html", n%"a new event loop", n%"RealmOf", n%"GlobalObjectOf", n%"IsAnEnvironmentSettingsObject", n%"TheCurrentSettingsObject", n%"TaskQueueOf",
    n%"PrepareToRunScript", n%"CleanUpAfterRunningScript", n%"TopmostScriptHavingExecutionContext", n%"SkipWhenDeterminingIncumbentCounterOf", n%"PrepareToRunACallback",
    n%"CleanUpAfterRunningACallback", n%"TheIncumbentSettingsObject", n%"QueueATask", n%"QueueAMicrotask", n%"PerformAMicrotaskCheckpoint", n%"IsAnOpaqueOrigin", n%"SameOrigin", n%"SameOriginDomain",
    n%"PerformASecurityCheck", n%"CrossOriginProperties", n%"IsPlatformObjectSameOrigin", n%"IsASecureContext", n%"IsANonSecureContext",
    n%"HasAMicrotask", n%"DequeueAMicrotask", n%"EnqueueAMicrotask", n%"RunStepsInARealm", n%"AnExecutionContextOfAScript", n%"OnlyStepsOfATaskRun", n%"QueueAGlobalTask", n%"ANewTimerID"]
  let ofLanguage := [n%"MakeBasicObject", n%"SameValue", n%"SameType", n%"SameValueNonNumber", n%"Completion", n%"ThrowCompletion", n%"NormalCompletion"]
  let given := newContext :: own ++ ofHtml.filterMap Gen.Html.R202607.program.algs.find? ++ ofLanguage.filterMap es.algs.find? ++ [n%"HostEquals"].filterMap Gen.Url.R202608.program.algs.find?
  let infra := Gen.Infra.R202607.program
  let others := infra.algs.toList.filter fun (id, _) => !given.any fun one => Nat.beq one.id id
  lower { es with
    algs := .ofEntries (given.map (fun a => (a.id, a)) ++ others)
    schemas := .ofEntries (es.schemas.toList ++ infra.schemas.toList), fills := [], sdos := .leaf, earlyErrors := .leaf, productions := .leaf }
    { parse := fun _ _ _ _ => .error .limit }

/-- What `Main` returns, or why it stops. No execution context is on the stack when it begins. -/
def gives (own : List Alg) (args : List V) : V :=
  let program := programWith own
  match createAgent program M 0 none M.empty with
  | (agent, σ) => match makeAll args σ with
    | (vs, σ) => match activate program n%"Main" vs σ with
      | .error why => .stops why
      | .ok (frame, σ) => match Machine.run 100000 program Web.InfraTest.host ⟨[frame], [], agent, σ, page, 0⟩ [] with
        | .done v c _ => show_ c.store 8 v
        | .stop why _ _ => .stops why
        | _ => .goesOn

/-! ## The incumbent settings object (§8.1.3.3.2) -/

/-- The names of the incumbent settings object while a script of `a` runs, while a callback that `b` gave runs above it, after that callback, and while a callback of `b` runs where no script is on the stack. -/
def mainOfIncumbents : Alg :=
  let incumbent : Expr := .field (.call n%"TheIncumbentSettingsObject" []) n%"name"
  let to (settings : Name) (alg : Name) (p : StepPath) : Step := .perform p (.call alg [settingsOf settings])
  case n%"Main" [] [
    .perform 1 (.call n%"a new agent of html" [.prim .agentRecord []]),
    .let_ 2 n%"a" (.call n%"ANewContext" [text u%"a", .record n%"Script Record" [] []]),
    .let_ 3 n%"b" (.call n%"ANewContext" [text u%"b", .lit .null]),
    .act 4 .pushContext [x n%"a"],
    .let_ 5 n%"found" (.list [incumbent]),
    to n%"b" n%"PrepareToRunACallback" 6,
    .act 7 .append [incumbent, x n%"found"],
    to n%"b" n%"CleanUpAfterRunningACallback" 8,
    .act 9 .append [incumbent, x n%"found"],
    .act 10 .removeContext [x n%"a"],
    .act 11 .pushContext [x n%"b"],
    to n%"b" n%"PrepareToRunACallback" 12,
    .act 13 .append [incumbent, x n%"found"],
    to n%"b" n%"CleanUpAfterRunningACallback" 14,
    .act 15 .append [.prim .listLength [.field eventLoop n%"backup incumbent settings object stack"], x n%"found"],
    .return_ 16 (x n%"found")]

/-- spec 020 FR24 (HTML §8.1.3.3.2): the incumbent settings object is that of the topmost script, and while a callback runs that of whoever gave the callback, also where no script is on the stack. After the
callback it is as before, and the backup stack is empty. -/
theorem incumbents_of_scripts_and_callbacks :
    same (gives [mainOfIncumbents] []) (.xs [.s u%"a", .s u%"b", .s u%"a", .s u%"b", 0]) = true := by decide +kernel

/-! ## Scripts, tasks and microtasks (§8.1.4.4, §8.1.7.3) -/

/-- What the microtask of a case does: it notes itself on the event loop, with whether the microtask is the running task then, which has a source as no task of a case has, and the realm in which it runs. -/
def noted : Alg := case n%"Noted" [] [
  .if_ 1 (.hasField runningTask n%"source") [.act 0x0101 .append [text u%"as the running task", .field eventLoop n%"microtasks"]] [.act 0x0102 .append [text u%"beside the running task", .field eventLoop n%"microtasks"]],
  .act 2 .append [.field (.prim .currentRealm []) n%"GlobalObject", .field eventLoop n%"microtasks"],
  .return_ 3 (.lit (.enum n%"unused"))]

/-- What a checkpoint asks of other texts, and of the host: the settings objects of its event loop, of which there are two here. Which global objects are told about their rejected promises is noted in `told`. -/
def asked : List Alg := [
  case n%"TheSettingsObjectsOf" [n%"eventLoop"] [.return_ 1 (.field (x n%"eventLoop") n%"settings objects")],
  case n%"NotifyAboutRejectedPromises" [n%"global"] [.act 1 .append [x n%"global", .field eventLoop n%"told"], .return_ 2 (.lit (.enum n%"unused"))],
  case n%"CleanupIndexedDatabaseTransactions" [] [.return_ 1 (.lit (.enum n%"unused"))], case n%"ClearKeptObjects" [] [.return_ 1 (.lit (.enum n%"unused"))],
  case n%"RecordTimingInfoForMicrotaskCheckpoint" [] [.return_ 1 (.lit (.enum n%"unused"))]]

/-- Two scripts of one realm run in one task, and the first one leaves a microtask. The value: whose rejected promises were looked at, whether the task is the running one again after each script, how many
settings objects are in its set, and whether the microtask has run. -/
def mainOfTasks : Alg :=
  let isRunning (p : StepPath) : Step := .if_ p (.is runningTask (x n%"task")) [.act (p * 256 + 1) .append [.lit (.bool true), x n%"found"]] [.act (p * 256 + 2) .append [.lit (.bool false), x n%"found"]]
  case n%"Main" [] [
    .perform 1 (.call n%"a new agent of html" [.prim .agentRecord []]),
    .let_ 2 n%"a" (.call n%"ANewContext" [text u%"a", .record n%"Script Record" [] []]),
    .let_ 3 n%"b" (.call n%"ANewContext" [text u%"b", .lit .null]),
    .set 4 (.field eventLoop n%"settings objects") (.list [settingsOf n%"a", settingsOf n%"b"]),
    .set 5 (.field eventLoop n%"told") (.list []),
    .set 5 (.field eventLoop n%"microtasks") (.list []),
    .let_ 6 n%"task" (.record n%"task" [n%"script evaluation environment settings object set"] [.list []]),
    .set 7 runningTask (x n%"task"),
    .let_ 8 n%"found" (.list []),
    .perform 9 (.call n%"PrepareToRunScript" [settingsOf n%"a"]),
    .perform 10 (.call n%"QueueAMicrotask" [.lit (.algorithm n%"Noted"), .lit .null]),
    .perform 11 (.call n%"CleanUpAfterRunningScript" [settingsOf n%"a"]),
    isRunning 12,
    .perform 13 (.call n%"PrepareToRunScript" [settingsOf n%"a"]),
    .perform 14 (.call n%"CleanUpAfterRunningScript" [settingsOf n%"a"]),
    isRunning 15,
    .act 16 .append [.prim .listLength [.field (x n%"task") n%"script evaluation environment settings object set"], x n%"found"],
    .act 17 .append [.field eventLoop n%"told", x n%"found"],
    .act 18 .append [.field eventLoop n%"microtasks", x n%"found"],
    .return_ 19 (x n%"found")]

/-- spec 020 FR24 (HTML §8.1.4.4, §8.1.7.3): behind the first script the stack is empty, so its microtask runs then, once, as the running task. After it the task runs on, where the text would leave none (correction
`running-task-after-a-checkpoint`), so the second script finds the set to which its settings object belongs, and that is there once. Each of the two checkpoints tells both settings objects' global objects. -/
theorem a_task_runs_on_behind_a_microtask :
    same (gives (mainOfTasks :: noted :: asked) [])
      (.xs [.b true, .b true, 1, .xs [.s u%"a", .s u%"b", .s u%"a", .s u%"b"], .xs [.s u%"as the running task", .s u%"a"]]) = true := by decide +kernel

/-- What the steps of a task do here: they note their realm, run a script of `b` that leaves a microtask, and note how much the microtask has noted then. -/
def taskOfAnotherRealm : Alg := case n%"TaskOfAnotherRealm" [] [
  .let_ 1 n%"b" (.field eventLoop n%"context b"),
  .act 2 .append [.field (.prim .currentRealm []) n%"GlobalObject", .field eventLoop n%"microtasks"],
  .perform 3 (.call n%"PrepareToRunScript" [settingsOf n%"b"]),
  .perform 4 (.call n%"QueueAMicrotask" [.lit (.algorithm n%"Noted"), .lit .null]),
  .perform 5 (.call n%"CleanUpAfterRunningScript" [settingsOf n%"b"]),
  .act 6 .append [.prim .listLength [.field eventLoop n%"microtasks"], .field eventLoop n%"microtasks"],
  .return_ 7 (.lit (.enum n%"unused"))]

/-- The task is queued for the global object of `a`, and the event loop takes it when no context is on the stack. The value: what was noted, and whether a context is left. -/
def mainOfRealms : Alg := case n%"Main" [] [
  .perform 1 (.call n%"a new agent of html" [.prim .agentRecord []]),
  .let_ 2 n%"a" (.call n%"ANewContext" [text u%"a", .lit .null]),
  .set 3 (.field eventLoop n%"context b") (.call n%"ANewContext" [text u%"b", .lit .null]),
  .set 4 (.field eventLoop n%"settings objects") (.list []),
  .set 5 (.field eventLoop n%"microtasks") (.list []),
  .let_ 6 n%"global" (.record n%"Record" [n%"Realm"] [.field (x n%"a") n%"Realm"]),
  .perform 7 (.call n%"QueueAGlobalTask" [.lit (.enum n%"timer task source"), x n%"global", .lit (.algorithm n%"TaskOfAnotherRealm")]),
  .set 8 runningTask (.field eventLoop n%"the task"),
  .perform 9 (.apply (.field runningTask n%"steps") []),
  .if_ 10 (.pred .contextStackEmpty []) [.return_ 0x0A01 (.list [.field eventLoop n%"microtasks", .lit (.bool false)])] [],
  .return_ 11 (.list [.field eventLoop n%"microtasks", .lit (.bool true)])]

/-- What the queue of the host does here with a task: it keeps it for the loop of `mainOfRealms`. Every object is of this agent. -/
def queueOfOneTask : List Alg := [
  case n%"AppendToTaskQueue" [n%"queue", n%"task"] [.set 1 (.field eventLoop n%"the task") (x n%"task"), .return_ 2 (.lit (.enum n%"unused"))],
  case n%"RelevantAgent" [n%"platformObject"] [.return_ 1 (.prim .agentRecord [])]]

/-- spec 020 FR24, spec 002 FR7 (HTML §8.1.7.2, §8.1.4.4, step 3): the steps of a global task run in the realm of its global object, and those of a microtask in the one of the script that queued it, where the text has none
(correction `steps-without-a-realm`). The microtask runs behind that script, as if nothing were on the stack, and nothing is left there. -/
theorem steps_of_tasks_have_a_realm :
    same (gives (mainOfRealms :: taskOfAnotherRealm :: noted :: asked ++ queueOfOneTask) [])
      (.xs [.xs [.s u%"a", .s u%"as the running task", .s u%"b", 3], .b false]) = true := by decide +kernel

/-- `Main ( isOwn )`: a task is queued on this agent's event loop, or on another one. -/
def mainOfQueues : Alg :=
  case n%"Main" [n%"isOwn"] [
    .perform 1 (.call n%"a new agent of html" [.prim .agentRecord []]),
    .let_ 2 n%"eventLoop" eventLoop,
    .if_ 3 (.is (x n%"isOwn") (.lit (.bool false))) [.set 0x0301 (x n%"eventLoop") (.call n%"a new event loop" [.record n%"event loop" [] []])] [],
    .return_ 4 (.call n%"QueueATask" [.lit (.enum n%"timer task source"), .lit .null, x n%"eventLoop", .lit .null])]

/-- spec 004 FR17 (HTML §8.1.7.1): a page has the event loop of its own agent, and the host has its queues. A task for another agent's event loop stops the run with the name of what is missing, and does not
land in this one's queue. -/
theorem no_task_goes_to_another_agent :
    let host : Alg := case n%"AppendToTaskQueue" [n%"queue", n%"task"] [.return_ 1 (x n%"queue")]
    let queues := [true, false].map fun isOwn => gives [mainOfQueues, host] [.b isOwn]
    same (.xs queues) (.xs [.e n%"unused", .stops (.unsupported n%"TheTaskQueueOfAnotherAgent")]) = true := by decide +kernel

/-! ## Origins (§7.1.1) -/

/-- `Main ( A, B )`: whether two origins are same origin, and whether they are same origin-domain. -/
def mainOfOrigins : Alg := case n%"Main" [n%"A", n%"B"] [.return_ 1 (.list [.call n%"SameOrigin" [x n%"A", x n%"B"], .call n%"SameOriginDomain" [x n%"A", x n%"B"]])]

def tuple (scheme : Utf16) (port domain : V) : V := .r n%"tuple origin" [(n%"scheme", .s scheme), (n%"host", .s u%"example.org"), (n%"port", port), (n%"domain", domain)]

/-- spec 020 FR24 (HTML §7.1.1, its example): the five pairs of origins there with the two answers of each, and two opaque origins that are not one. -/
theorem origins_of_the_examples :
    let https := u%"https"
    let domain : V := .s u%"example.org"
    [(tuple https .null .null, tuple https .null .null, true, true),
     (tuple https 314 .null, tuple https 420 .null, false, false),
     (tuple https 314 domain, tuple https 420 domain, false, true),
     (tuple https .null .null, tuple https .null domain, true, false),
     (tuple https .null domain, tuple u%"http" .null domain, false, false),
     (.r n%"opaque origin" [], .r n%"opaque origin" [], false, false)].all (fun (a, b, one, two) => same (gives [mainOfOrigins] [a, b]) (.xs [.b one, .b two])) = true := by decide +kernel

/-- `Main ( A, B )`: whether `A` is an opaque origin, whether it is same origin and same origin-domain with itself, and whether with `B`. -/
def mainOfOpaque : Alg :=
  let with_ (alg other : Name) : Expr := .call alg [x n%"A", x other]
  case n%"Main" [n%"A", n%"B"] [.return_ 1 (.list [.call n%"IsAnOpaqueOrigin" [x n%"A"], with_ n%"SameOrigin" n%"A", with_ n%"SameOriginDomain" n%"A", with_ n%"SameOrigin" n%"B", with_ n%"SameOriginDomain" n%"B"])]

/-- spec 020 FR24 (HTML §7.1.1, §7.1.1.1): an opaque origin is the same as itself and as no other origin, and a tuple origin is none. What is no origin at all is not taken for an opaque one. -/
theorem opaque_origins :
    let one : V := .r n%"opaque origin" []
    let site : V := tuple u%"https" .null .null
    let own : List Alg := [case n%"Main" [n%"origin"] [.return_ 1 (.call n%"IsAnOpaqueOrigin" [x n%"origin"])]]
    ([(one, one, true), (one, site, true), (site, one, false)].all fun (a, b, isOpaque) =>
      same (gives [mainOfOpaque] [a, b]) (.xs [.b isOpaque, .b true, .b true, .b false, .b false])) &&
    ([.null, .e n%"opaque origin", .r n%"origin" [], 1].all fun thing => same (gives own [thing]) (.b false)) = true := by decide +kernel

/-! ## Perform a security check (§7.2.1) -/

/-- `Main ( origin, slot, members )`: the types of the completions of the check for an object with this slot, which is of an `http` page, when it is asked from a realm of the origin; one for each pair of an
identifier and a type. -/
def mainOfChecks : Alg :=
  let ofOrigin (origin : Expr) : Expr := .record n%"environment settings object" [n%"origin"] [.closure false [] [n%"origin", n%"own"] [.return_ 1 origin]]
  case n%"Main" [n%"origin", n%"slot", n%"members"] [
    .let_ 1 n%"own" (.record n%"tuple origin" [n%"scheme", n%"host", n%"port", n%"domain"] [text u%"http", text u%"example.org", .lit .null, .lit .null]),
    .let_ 2 n%"context" (.record n%"execution context" [n%"Realm"] [.record n%"Realm Record" [n%"HostDefined"] [ofOrigin (x n%"origin")]]),
    .act 3 .pushContext [x n%"context"],
    .let_ 4 n%"object" (.call n%"MakeBasicObject" [.list [.lit (.field n%"Realm"), x n%"slot"]]),
    .set 5 (.field (x n%"object") n%"Realm") (.record n%"Realm Record" [n%"HostDefined"] [ofOrigin (x n%"own")]),
    .let_ 6 n%"found" (.list []),
    .forEach 7 n%"member" (x n%"members") [
      .let_ 0x0701 n%"answer" (.call n%"Completion" [.call n%"PerformASecurityCheck" [x n%"object", .index (x n%"member") (.lit (.math 0 1)), .index (x n%"member") (.lit (.math 1 1))]]),
      .act 0x0702 .append [.field (x n%"answer") n%"Type", x n%"found"]],
    .return_ 8 (x n%"found")]

/-- What the check throws is Web IDL's to make. -/
def newException : Alg := case n%"NewDOMException" [n%"name"] [.return_ 1 (x n%"name")]

/-- spec 020 FR24 (HTML §7.2.1.1, §7.2.1.3.1): from another origin a `Window` lets `close` be called, `closed` be read and `location` be read and set; it lets nobody set `closed`, call `closed` or read
`document`. From its own origin all of that is allowed, and an object that is neither a `Window` nor a `Location` is not looked at. -/
theorem what_another_origin_may_ask :
    let members : V := .xs ([(u%"close", u%"method"), (u%"closed", u%"getter"), (u%"location", u%"getter"), (u%"location", u%"setter"), (u%"closed", u%"setter"), (u%"closed", u%"method"),
      (u%"document", u%"getter")].map fun (name, kind) => .xs [.s name, .s kind])
    let allowed (types : List Bool) : V := .xs (types.map fun is => .e (if is then n%"normal" else n%"throw"))
    [(u%"https", n%"Window", [true, true, true, true, false, false, false]), (u%"http", n%"Window", [true, true, true, true, true, true, true]),
     (u%"https", n%"Node", [true, true, true, true, true, true, true])].all (fun (scheme, slot, types) =>
      same (gives [mainOfChecks, newException] [tuple scheme .null .null, .e slot, members]) (allowed types)) = true := by decide +kernel

/-! ## The numbers of timers (§8.7) -/

/-- `Main ( last, kept )`: the next four numbers that a window gives to timers when `last` was the one before, and the keys of `kept` are those of timers that still wait. -/
def mainOfTimers : Alg :=
  let next : Expr := .call n%"ANewTimerID" [x n%"global"]
  case n%"Main" [n%"last", n%"kept"] [
    .let_ 1 n%"global" (.record n%"global object" [n%"last timer ID", n%"map of setTimeout and setInterval IDs"] [x n%"last", x n%"kept"]),
    .let_ 2 n%"ids" (.list [next]),
    .act 3 .append [next, x n%"ids"], .act 4 .append [next, x n%"ids"], .act 5 .append [next, x n%"ids"],
    .return_ 6 (x n%"ids")]

/-- spec 020 FR1 (HTML §8.7, the timer initialization steps, step 2): a window counts its timers from 1 on, and behind the last number that `setTimeout()` can return, a `long`, from 1 on again, past those that still
wait. All three browsers count so (docs/open-points.md). -/
theorem numbers_of_timers_begin_anew :
    same (.xs [gives [mainOfTimers] [0, .m []], gives [mainOfTimers] [2147483646, .m [(1, .null), (3, .null)]]]) (.xs [.xs [1, 2, 3, 4], .xs [2147483647, 2, 4, 5]]) = true := by
  decide +kernel

/-! ## Secure contexts (§8.1.3.5) -/

/-- `Main ( url, slots, ownersUrl )`: whether an environment is a secure context. Without slots it is no settings object; with them, one whose global object has these. The owner of a worker is a window with a URL
of its own. -/
def mainOfSecure : Alg :=
  let settingsWith (url global : Expr) : Expr := .record n%"environment settings object" [n%"top-level creation URL", n%"realm execution context"]
    [url, .closure false [] [n%"global"] [.return_ 1 (.record n%"execution context" [n%"Realm"] [.record n%"Realm Record" [n%"GlobalObject"] [global]])]]
  case n%"Main" [n%"url", n%"slots", n%"ownersUrl"] [
    .if_ 1 (.is (x n%"slots") (.lit .null)) [.return_ 0x0101 (.call n%"IsASecureContext" [.record n%"environment" [n%"top-level creation URL"] [x n%"url"]])] [],
    .let_ 2 n%"global" (.call n%"MakeBasicObject" [.list []]),
    .let_ 3 n%"owner" (.call n%"MakeBasicObject" [.list [.lit (.field n%"Realm")]]),
    .set 4 (.field (x n%"owner") n%"Realm") (.record n%"Realm Record" [n%"HostDefined"] [settingsWith (x n%"ownersUrl") (x n%"global")]),
    .let_ 5 n%"global" (.call n%"MakeBasicObject" [x n%"slots"]),
    .if_ 6 (.hasSlot (x n%"global") n%"owner set") [.set 0x0601 (.field (x n%"global") n%"owner set") (.list [x n%"owner"])] [],
    .return_ 7 (.call n%"IsASecureContext" [settingsWith (x n%"url") (x n%"global")])]

/-- What a URL is for Secure Contexts §3.2: here it says so itself. -/
def trustworthy : Alg := case n%"IsUrlPotentiallyTrustworthy" [n%"url"] [.return_ 1 (x n%"url")]

/-- spec 020 FR24 (HTML §8.1.3.5): an environment and a window's settings object are what their URL is; a worker's is what its owner's is, whatever its own URL is; and a worklet's always is a secure context. -/
theorem secure_contexts :
    let yes : V := .s u%"Potentially Trustworthy"
    let no : V := .s u%"Not Trustworthy"
    let worker : V := .xs [.e n%"WorkerGlobalScope", .e n%"owner set"]
    [(yes, V.null, no, true), (no, .null, yes, false), (yes, .xs [], no, true), (no, .xs [], yes, false), (yes, worker, no, false), (no, worker, yes, true), (yes, worker, yes, true), (no, worker, no, false),
     (no, .xs [.e n%"WorkletGlobalScope"], no, true)].all (fun (url, slots, ownersUrl, answer) => same (gives [mainOfSecure, trustworthy] [url, slots, ownersUrl]) (.b answer)) = true := by decide +kernel

end Web.ScriptsTest
