import Host.Observation
import Protocol.Json

/-!
# Choices and observations as JSON

`*.choices` files and observations (spec 014 FR7, FR8). A `*.choices` file is JSON Lines: a header
that names the input the run starts from, then one array per choice:

```
{"format":"lean-web choices","version":2,"input":"sha256:…","versions":"latest"}
["userEvent","click","#go"]
["nextTask",0]
["response",0,{"status":200,"statusText":"OK","headers":[],"body":"hello"}]
```

A choice is written as an array: its constructor's name, then its arguments. Names and argument
order are part of the format; adding a constructor does not change the version, changing one does.
-/

namespace Host

open Protocol

/-- A constructor and its arguments. -/
private def node (name : String) (args : List Json) : Json := .arr (.str name :: args)

private def nat (n : Nat) : Json := .num n

/-- What a value reads back as, or why it does not. -/
private def expect {α : Type} (what : String) : Option α → Except String α
  | some a => .ok a
  | none => .error s!"expected {what}"

/-! ## Choices -/

def Response.toJson (r : Response) : Json :=
  .obj [("status", nat r.status), ("statusText", .ofBytes r.statusText),
    ("headers", .arr (r.headers.map fun (k, v) => .arr [.ofBytes k, .ofBytes v])),
    ("body", .ofBytes r.body)]

def Response.ofJson (j : Json) : Except String Response := do
  let status ← expect "a status" ((j.field? "status").bind (·.nat?))
  let statusText ← expect "a statusText" ((j.field? "statusText").bind (·.bytes?))
  let headers ← expect "headers" ((j.field? "headers").bind (·.arr?))
  let headers ← headers.mapM fun
    | .arr [k, v] => return (← expect "a header's name" k.bytes?, ← expect "a header's value" v.bytes?)
    | _ => .error "expected a header as [name, value]"
  let body ← expect "a body" ((j.field? "body").bind (·.bytes?))
  return { status, statusText, headers, body }

def Choice.toJson : Choice → Json
  | .nextTask i => node "nextTask" [nat i]
  | .timerFires i => node "timerFires" [nat i]
  | .goesOn i => node "goesOn" [nat i]
  | .response i (.response r) => node "response" [nat i, r.toJson]
  | .response i .networkError => node "response" [nat i, .str "networkError"]
  | .userEvent (.click t) => node "userEvent" [.str "click", .str t]
  | .userEvent (.input t v) => node "userEvent" [.str "input", .str t, .str v]
  | .userEvent (.press k) => node "userEvent" [.str "press", .str k]
  | .userEvent (.keyDown k) => node "userEvent" [.str "keyDown", .str k]
  | .userEvent (.keyHeld k) => node "userEvent" [.str "keyHeld", .str k]
  | .userEvent (.keyUp k) => node "userEvent" [.str "keyUp", .str k]
  | .userEvent (.compose text) => node "userEvent" [.str "compose", .str text]
  | .userEvent (.commit text) => node "userEvent" [.str "commit", .str text]
  | .userEvent (.focus t) => node "userEvent" [.str "focus", .str t]
  | .userEvent .blur => node "userEvent" [.str "blur"]
  | .now ns => node "now" [nat ns]
  | .random bits => node "random" [nat bits.toNat]
  | .collect objs => node "collect" [.arr (objs.map nat)]
  | .openPoint p a => node "openPoint" [nat p, nat a]
  | .interleave a => node "interleave" [nat a]
  | .io op (.ok bytes) => node "io" [nat op, .str "ok", .ofBytes bytes]
  | .io op (.error code) => node "io" [nat op, .str "error", .str code]

def UserEvent.ofJson : List Json → Except String UserEvent
  | [.str "click", .str t] => .ok (.click t)
  | [.str "input", .str t, .str v] => .ok (.input t v)
  | [.str "press", .str k] => .ok (.press k)
  | [.str "keyDown", .str k] => .ok (.keyDown k)
  | [.str "keyHeld", .str k] => .ok (.keyHeld k)
  | [.str "keyUp", .str k] => .ok (.keyUp k)
  | [.str "compose", .str text] => .ok (.compose text)
  | [.str "commit", .str text] => .ok (.commit text)
  | [.str "focus", .str t] => .ok (.focus t)
  | [.str "blur"] => .ok .blur
  | _ => .error "unknown user event"

def Choice.ofJson : Json → Except String Choice
  | .arr (.str name :: args) =>
    let nats := args.mapM (·.nat?)
    match name, nats, args with
    | "nextTask", some [i], _ => .ok (.nextTask i)
    | "timerFires", some [i], _ => .ok (.timerFires i)
    | "goesOn", some [i], _ => .ok (.goesOn i)
    | "response", _, [.num (.ofNat i), .str "networkError"] => .ok (.response i .networkError)
    | "response", _, [.num (.ofNat i), r] => return .response i (.response (← Response.ofJson r))
    | "userEvent", _, ev => return .userEvent (← UserEvent.ofJson ev)
    | "now", some [ns], _ => .ok (.now ns)
    | "random", some [bits], _ =>
      if bits < 2 ^ 64 then .ok (.random (UInt64.ofNat bits)) else .error "random takes 64 bits"
    | "collect", _, [.arr objs] => return .collect (← expect "object numbers" (objs.mapM (·.nat?)))
    | "openPoint", some [p, a], _ => .ok (.openPoint p a)
    | "interleave", some [a], _ => .ok (.interleave a)
    | "io", _, [.num (.ofNat op), .str "ok", bytes] =>
      return .io op (.ok (← expect "bytes" bytes.bytes?))
    | "io", _, [.num (.ofNat op), .str "error", .str code] => .ok (.io op (.error code))
    | _, _, _ => .error s!"unknown choice {name}, or wrong arguments for it"
  | _ => .error "expected a choice as [name, arguments…]"

/-- A `*.choices` file: what the run starts from, and its choices. -/
structure ChoiceFile where
  /-- the content hash of the input directory's manifest (spec 040 FR9) -/
  input    : String
  /-- the version set the run used (spec 001 FR12) -/
  versions : String
  choices  : List Choice
deriving DecidableEq, Repr, Inhabited

namespace ChoiceFile

def format : String := "lean-web choices"
def version : Nat := 2

/-- The file's text: a header line, then a line per choice. -/
def print (f : ChoiceFile) : String :=
  let header : Json := .obj [("format", .str format), ("version", nat version),
    ("input", .str f.input), ("versions", .str f.versions)]
  String.join ((header :: f.choices.map (·.toJson)).map fun j => toString j ++ "\n")

/-- Read a file's text. Blank lines are allowed; anything else that is not a choice is an error
that names its line. -/
def read (text : String) : Except String ChoiceFile := do
  let lines := (text.splitOn "\n").zipIdx 1 |>.filter fun (l, _) => !l.trimAscii.isEmpty
  let parse : String × Nat → Except String Json := fun (l, n) =>
    (Json.read l).mapError fun e => s!"line {n}: {e}"
  match lines with
  | [] => .error "empty file"
  | header :: rest =>
    let h ← parse header
    if (h.field? "format").bind (·.str?) ≠ some format then .error "not a choices file"
    if (h.field? "version").bind (·.nat?) ≠ some version then .error "unknown version of the choices format"
    let input ← expect "an input hash" ((h.field? "input").bind (·.str?))
    let versions ← expect "a version set" ((h.field? "versions").bind (·.str?))
    let choices ← rest.mapM fun (l, n) => do
      let j ← parse (l, n)
      (Choice.ofJson j).mapError fun e => s!"line {n}: {e}"
    return { input, versions, choices }

end ChoiceFile

/-! ## Observations -/

def RequestKind.toJson : RequestKind → Json
  | .fetch destination initiatorType => .arr [.str "fetch", .str destination, .str initiatorType]
  | .webSocket => .str "webSocket"
  | .socket => .str "socket"

def RequestKind.ofJson : Json → Except String RequestKind
  | .arr [.str "fetch", .str destination, .str initiatorType] => .ok (.fetch destination initiatorType)
  | .str "webSocket" => .ok .webSocket
  | .str "socket" => .ok .socket
  | _ => .error "unknown kind of request"

def StorageArea.name : StorageArea → String
  | .localStorage => "localStorage"
  | .sessionStorage => "sessionStorage"
  | .cookie => "cookie"
  | .indexedDB => "indexedDB"

def StorageArea.all : List StorageArea := [.localStorage, .sessionStorage, .cookie, .indexedDB]

def Level.name : Level → String
  | .debug => "debug"
  | .log => "log"
  | .info => "info"
  | .warn => "warn"
  | .error => "error"

def Level.all : List Level := [.debug, .log, .info, .warn, .error]

/-- The value with a name, among a type's values. -/
private def byName {α : Type} (all : List α) (name : α → String) (s : String) : Except String α :=
  expect s!"a known name instead of {s}" (all.find? fun a => name a = s)

def Stream.toJson : Stream → Json
  | .stdout => .str "stdout"
  | .stderr => .str "stderr"
  | .file path => .arr [.str "file", .str path]

def Stream.ofJson : Json → Except String Stream
  | .str "stdout" => .ok .stdout
  | .str "stderr" => .ok .stderr
  | .arr [.str "file", .str path] => .ok (.file path)
  | _ => .error "unknown stream"

def FsOp.toJson : FsOp → Json
  | .create => .str "create"
  | .remove => .str "remove"
  | .rename to => .arr [.str "rename", .str to]
  | .mkdir => .str "mkdir"
  | .link to => .arr [.str "link", .str to]
  | .setAttributes => .str "setAttributes"

def FsOp.ofJson : Json → Except String FsOp
  | .str "create" => .ok .create
  | .str "remove" => .ok .remove
  | .arr [.str "rename", .str to] => .ok (.rename to)
  | .str "mkdir" => .ok .mkdir
  | .arr [.str "link", .str to] => .ok (.link to)
  | .str "setAttributes" => .ok .setAttributes
  | _ => .error "unknown file system change"

def Effect.toJson : Effect → Json
  | .request kind method url => node "request" [kind.toJson, .str method, .str url]
  | .connection origin => node "connection" [.str origin]
  | .navigation url => node "navigation" [.str url]
  | .storageWrite area key => node "storageWrite" [.str area.name, .str key]
  | .console level text => node "console" [.str level.name, .str text]
  | .write stream bytes => node "write" [stream.toJson, .ofBytes bytes]
  | .fsChange op path => node "fsChange" [op.toJson, .str path]
  | .processExit code => node "processExit" [.num code]
  | .other name detail => node "other" [.str name, .str detail]

def Effect.ofJson : Json → Except String Effect
  | .arr [.str "request", kind, .str method, .str url] => return .request (← RequestKind.ofJson kind) method url
  | .arr [.str "connection", .str origin] => .ok (.connection origin)
  | .arr [.str "navigation", .str url] => .ok (.navigation url)
  | .arr [.str "storageWrite", .str area, .str key] =>
    return .storageWrite (← byName StorageArea.all StorageArea.name area) key
  | .arr [.str "console", .str level, .str text] =>
    return .console (← byName Level.all Level.name level) text
  | .arr [.str "write", stream, bytes] =>
    return .write (← Stream.ofJson stream) (← expect "bytes" bytes.bytes?)
  | .arr [.str "fsChange", op, .str path] => return .fsChange (← FsOp.ofJson op) path
  | .arr [.str "processExit", .num code] => .ok (.processExit code)
  | .arr [.str "other", .str name, .str detail] => .ok (.other name detail)
  | _ => .error "unknown effect"

def Origin.toJson : Origin → Json
  | .load => node "load" []
  | .moduleEvaluation => node "moduleEvaluation" []
  | .userEvent ev => (Choice.userEvent ev).toJson
  | .timer i => node "timer" [nat i]
  | .response i => node "response" [nat i]
  | .message p => node "message" [nat p]
  | .promiseJob => node "promiseJob" []
  | .microtask => node "microtask" []
  | .task => node "task" []
  | .listener => node "listener" []
  | .animationFrame => node "animationFrame" []
  | .io op => node "io" [nat op]

def Origin.ofJson : Json → Except String Origin
  | .arr [.str "load"] => .ok .load
  | .arr [.str "moduleEvaluation"] => .ok .moduleEvaluation
  | .arr (.str "userEvent" :: ev) => return .userEvent (← UserEvent.ofJson ev)
  | .arr [.str "timer", .num (.ofNat i)] => .ok (.timer i)
  | .arr [.str "response", .num (.ofNat i)] => .ok (.response i)
  | .arr [.str "message", .num (.ofNat i)] => .ok (.message i)
  | .arr [.str "promiseJob"] => .ok .promiseJob
  | .arr [.str "microtask"] => .ok .microtask
  | .arr [.str "task"] => .ok .task
  | .arr [.str "listener"] => .ok .listener
  | .arr [.str "animationFrame"] => .ok .animationFrame
  | .arr [.str "io", .num (.ofNat i)] => .ok (.io i)
  | _ => .error "unknown origin"

def Cause.toJson (c : Cause) : Json :=
  .obj [("id", nat c.id), ("origin", c.origin.toJson), ("parents", .arr (c.parents.map nat))]

def Cause.ofJson (j : Json) : Except String Cause := do
  let id ← expect "a cause's id" ((j.field? "id").bind (·.nat?))
  let origin ← Origin.ofJson (← expect "an origin" (j.field? "origin"))
  let parents ← expect "parents" ((j.field? "parents").bind (·.arr?) |>.bind (·.mapM (·.nat?)))
  return { id, origin, parents }

def EffectEntry.toJson (e : EffectEntry) : Json :=
  .obj [("step", nat e.step), ("cause", nat e.cause), ("effect", e.effect.toJson)]

def EffectEntry.ofJson (j : Json) : Except String EffectEntry := do
  let step ← expect "a step" ((j.field? "step").bind (·.nat?))
  let cause ← expect "a cause" ((j.field? "cause").bind (·.nat?))
  let effect ← Effect.ofJson (← expect "an effect" (j.field? "effect"))
  return { effect, cause, step }

def ErrorKind.name : ErrorKind → String
  | .exception => "exception"
  | .rejection => "rejection"

def ErrorReport.toJson (e : ErrorReport) : Json :=
  .obj [("step", nat e.step), ("cause", nat e.cause), ("kind", .str e.kind.name),
    ("name", .str e.name), ("message", .str e.message)]

def ErrorReport.ofJson (j : Json) : Except String ErrorReport := do
  let step ← expect "a step" ((j.field? "step").bind (·.nat?))
  let cause ← expect "a cause" ((j.field? "cause").bind (·.nat?))
  let kind ← expect "a kind" ((j.field? "kind").bind (·.str?))
  let kind ← byName [.exception, .rejection] ErrorKind.name kind
  let name ← expect "a name" ((j.field? "name").bind (·.str?))
  let message ← expect "a message" ((j.field? "message").bind (·.str?))
  return { kind, name, message, cause, step }

def Exit.toJson : Exit → Json
  | .completed => node "completed" []
  | .exited code => node "exited" [.num code]
  | .outOfSteps => node "outOfSteps" []
  | .invalidChoice => node "invalidChoice" []
  | .unsupported what => node "unsupported" [.str what]
  | .stopped why => node "stopped" [.str why]

def Exit.ofJson : Json → Except String Exit
  | .arr [.str "completed"] => .ok .completed
  | .arr [.str "exited", .num code] => .ok (.exited code)
  | .arr [.str "outOfSteps"] => .ok .outOfSteps
  | .arr [.str "invalidChoice"] => .ok .invalidChoice
  | .arr [.str "unsupported", .str what] => .ok (.unsupported what)
  | .arr [.str "stopped", .str why] => .ok (.stopped why)
  | _ => .error "unknown exit"

namespace Observation

def format : String := "lean-web observation"
def version : Nat := 2

def toJson (o : Observation) : Json :=
  .obj [("format", .str format), ("version", nat version), ("exit", o.exit.toJson),
    ("effects", .arr (o.effects.map (·.toJson))), ("errors", .arr (o.errors.map (·.toJson))),
    ("causes", .arr (o.causes.map (·.toJson))), ("final", .str o.final)]

def ofJson (j : Json) : Except String Observation := do
  if (j.field? "format").bind (·.str?) ≠ some format then .error "not an observation"
  if (j.field? "version").bind (·.nat?) ≠ some version then .error "unknown version of the observation format"
  let list := fun name => expect name ((j.field? name).bind (·.arr?))
  let exit ← Exit.ofJson (← expect "an exit" (j.field? "exit"))
  let effects ← (← list "effects").mapM EffectEntry.ofJson
  let errors ← (← list "errors").mapM ErrorReport.ofJson
  let causes ← (← list "causes").mapM Cause.ofJson
  let final ← expect "a final state" ((j.field? "final").bind (·.str?))
  return { effects, errors, causes, final, exit }

end Observation
end Host
