import NodeHost.Process
import Protocol.Batch

/-!
# `lean-web-node`: a script as the pinned Node runs it (spec 021)

The runner gives a process what it asks of the world: Node's own JavaScript from the pinned source, the files of the directories that it's started in, the clock and random numbers. The threads take turns,
as the agents of a test do.

Without arguments it answers requests, one on each line, as a suite's runner (`answer`). `lean-web-node BUDGET [--external DIRECTORY] [--library DIRECTORY] [--set NAME=VALUE]… [--trace] ARGUMENT…` runs the
process for at most so many steps of the machine, as if it was started with the arguments,
of which the first is the name of the program. `--external` says where the project's inputs are, when that isn't `external` in the directory that the process starts in; `--library` takes Node's own JavaScript
from another directory than that of the release, `--set` puts a variable into the environment of the process, and `--trace` writes a line for each call of C++: how many steps and milliseconds it comes after,
what is called, and the JavaScript that calls it.
-/

namespace NodeHost

open Ecma Ecma.Machine Host

def showStop : Ecma.Stop → String
  | .assertionFailed alg step => s!"assertion failed: {Name.toString alg}, step {step}"
  | .limit which => s!"limit: {Name.toString which}"
  | .invalidChoice => "a choice that is not allowed"
  | .unsupported what => s!"unsupported: {Name.toString what}"
  | .stuck alg step why => s!"stuck: {Name.toString alg}, step {step}: {Name.toString why}"

/-- A value for who reads a trace. -/
def showValue (σ : Js.Store) : (fuel : Nat) → Val → String
  | 0, _ => "…"
  | f + 1, v => match v with
    | .undefined => "undefined"
    | .null => "null"
    | .bool b => toString b
    | .str s => (String.ofList (((Js.strUnits s).take 80).map Char.ofNat)).quote
    | .num x => match Js.numMath x with
      | some (.int n) => s!"{n}𝔽"
      | some _ => "a fraction"
      | none => "NaN"
    | .math (.int n) => toString n
    | .math _ => "a number"
    | .enum n => s!"~{Name.toString n}~"
    | .alg n => s!"algorithm {Name.toString n}"
    | .list r => s!"« {", ".intercalate (((Js.elems σ r).take 6).map (showValue σ f))}{if (Js.length σ r) > 6 then s!", … {Js.length σ r}" else ""} »"
    | .record r =>
      let fields := ((Js.fields σ r).take 8).map fun (n, v) => s!"{Name.toString n}: {showValue σ f v}"
      s!"{((Js.kind σ r).map Name.toString).getD "?"}@{r}\{{", ".intercalate fields}}"
    | .obj r => s!"Object@{r}"
    | .completion t v _ => s!"{Name.toString t}({showValue σ f v})"
    | .closure a _ => s!"closure {Name.toString a}"
    | .node t n =>
      let whole := match Js.field σ t n%"Text" with
        | .text s => Js.strUnits s
        | _ => []
      let line := (whole.take n.start).countP (· == 10) + 1
      s!"line {line}: `{String.ofList (((whole.take n.stop).drop n.start).take 90 |>.map fun u => if u == 10 then ' ' else Char.ofNat u)}`"
    | .text s => s!"the text {(String.ofList (((Js.strUnits s).take 60).map Char.ofNat)).quote}"
    | .absent => "—"
    | _ => "a value"

/-- What an error says of itself: some of the own properties of an object. -/
def showObject (σ : Js.Store) (r : Ref) : String :=
  let own (n : String) : Option String := match Js.prop σ r (.str (Js.strOfUnits (n.toList.map (·.toNat)))) with
    | some (.data v ..) => some s!"{n}: {showValue σ 2 v.val}"
    | _ => none
  "{ " ++ ", ".intercalate (["name", "message", "code", "stack"].filterMap own) ++ " }"

/-- The activations of a thread, the innermost first. -/
def showFrames (P : Machine.Program) (σ : Js.Store) (frames : List (Frame Js.toSorts)) (most : Nat) : List String :=
  (frames.take most).map fun
    | .alg id pc L _ =>
      let step := match fetch P id pc with
        | some l => toString l.at
        | none => "?"
      let names := match P.def? id with
        | some (.proc p) => p.names
        | _ => []
      let locals := (names.zip L.toList).filterMap fun (n, v) => match v with
        | .absent => none
        | _ => some s!"{Name.toString n} = {showValue σ 2 v}"
      s!"  {Name.toString id}, step {step}: {"; ".intercalate locals}"
    | _ => "  (another activation)"

/-- The innermost node of JavaScript that is evaluated. -/
def showPlace (P : Machine.Program) (σ : Js.Store) : List (Frame Js.toSorts) → String
  | .alg id _ L _ :: rest => match L.toList.find? fun | .node .. => true | _ => false with
    | some v => s!"{Name.toString id}: {showValue σ 1 v}"
    | none => showPlace P σ rest
  | _ :: rest => showPlace P σ rest
  | [] => "nothing of JavaScript"

/-! ## The world outside -/

/-- Bytes of a text as the program's Strings have them: a character for each. -/
def ofBytes (b : ByteArray) : String := .ofList (b.toList.map fun b => Char.ofNat b.toNat)
def toBytes (s : String) : ByteArray := ⟨(s.toList.map fun c => c.toNat.toUInt8).toArray⟩
/-- The name of a file that a path of the program means. -/
def nameOutside (path : String) : String := (String.fromUTF8? (toBytes path)).getD path

/-- What a path leads to, as `Disk.Files.learn` reads it. -/
def entryOutside (path : String) : IO Host.IoResult := do
  let p : System.FilePath := nameOutside path
  let head (s : String) : ByteArray := (s ++ "\n").toUTF8
  if path == "/dev/null" then return .ok (head "c3")
  if path == "/dev/zero" then return .ok (head "c5")
  match ← p.symlinkMetadata.toBaseIO with
  | .error _ => return .error "ENOENT"
  | .ok data => match data.type with
    | .dir => return .ok (head "d755")
    | .file => match ← (IO.FS.readBinFile p).toBaseIO with
      | .ok bytes => return .ok (head "f644" ++ bytes)
      | .error _ => return .ok (head "f0")
    | .symlink => return .ok (head "l777" ++ (← IO.FS.realPath p).toString.toUTF8)
    | .other => return .ok (head "f0")

/-- The names in a directory, with a zero between two. -/
def namesOutside (path : String) : IO Host.IoResult := do
  match ← (System.FilePath.readDir (nameOutside (if path.isEmpty then "/" else path))).toBaseIO with
  | .ok all => return .ok ("\x00".intercalate ((all.map (·.fileName)).qsort (· < ·)).toList).toUTF8
  | .error _ => return .error "EACCES"

/-! ### Node's own JavaScript, as `tools/js2c.cc` puts it into the program -/

/-- Where the files are that are a part of the program: those of `deps`, those of `lib`, and the configuration. -/
structure Sources where
  dependencies : System.FilePath
  library : System.FilePath
  configuration : System.FilePath
deriving BEq

/-- `deps_files` and `node_builtin_shareable_builtins` of `node.gyp`, without `deps/` in front. -/
def dependencyFiles : List String := [
  "v8/tools/splaytree.mjs", "v8/tools/codemap.mjs", "v8/tools/consarray.mjs", "v8/tools/csvparser.mjs", "v8/tools/profile.mjs",
  "v8/tools/profile_view.mjs", "v8/tools/logreader.mjs", "v8/tools/arguments.mjs", "v8/tools/tickprocessor.mjs", "v8/tools/sourcemap.mjs",
  "v8/tools/tickprocessor-driver.mjs", "acorn/acorn/dist/acorn.js", "acorn/acorn-walk/dist/walk.js", "minimatch/index.js",
  "undici/undici.js", "amaro/dist/index.js"]

/-- The file of a dependency by its id. That of `amaro` has another name in the program. -/
def dependency? (s : Sources) (id : String) : Option System.FilePath := do
  let short ← (id.dropPrefix? "internal/deps/").map (·.toString)
  if short == "amaro/dist/internal" then return s.dependencies / "amaro/dist/internal.js"
  let file ← dependencyFiles.find? fun f => f == short || f == short ++ ".js"
  return s.dependencies / file

/-- The files of a directory of `lib`, by their ids. -/
partial def idsBelow (directory : System.FilePath) (before : String) : IO (Array String) := do
  let mut out := #[]
  for e in ← directory.readDir do
    if ← e.path.isDir then
      out := out ++ (← idsBelow e.path (before ++ e.fileName ++ "/"))
    else if e.fileName.endsWith ".js" then
      out := out.push (before ++ (e.fileName.dropEnd 3).toString)
  return out

/-- The ids in the order of their bytes, with `.mjs` behind that of a module. -/
def sourceIds (s : Sources) : IO (List String) := do
  let deps := dependencyFiles.map fun f => "internal/deps/" ++ (if f == "amaro/dist/index.js" then "amaro/dist/internal" else if f.endsWith ".mjs" then f else (f.dropEnd 3).toString)
  return ((← idsBelow s.library "") ++ deps).qsort (· < ·) |>.toList

/-- `JSONify`: the configuration without its comments, whose texts "true" and "false" are truth values. -/
def config (s : Sources) : IO String := do
  let text ← IO.FS.readFile s.configuration
  let lines := (text.splitOn "\n").filter fun l => !l.startsWith "#"
  return ("\n".intercalate lines).replace "\"true\"" "true" |>.replace "\"false\"" "false"

/-- The code units of a file of the program by its number, two bytes for each. The first is the configuration. -/
def sourceOutside (s : Sources) (ids : Array String) (file : Nat) : IO Host.IoResult := do
  let text? ← (if file == 0 then config s else match ids[file - 1]? with
    | none => throw (IO.userError "no such file")
    | some id => match dependency? s id with
      | some path => IO.FS.readFile path
      | none => IO.FS.readFile (s.library / (id ++ ".js"))).toBaseIO
  let .ok text := text? | return .error "ENOENT"
  -- `Simplify`
  let text := if ids[file - 1]? == some "internal/deps/undici/undici" then text.replace "’" "'" else text
  let mut out : ByteArray := .emptyWithCapacity (2 * text.length)
  for u in Utf16.unitsOfString text do
    out := (out.push (u % 256).toUInt8).push (u / 256).toUInt8
  return .ok out

/-! ## Turns -/

section
variable (P : Machine.Program) (S : Sides)

abbrev H : HostOps Js := (environment S).toOps

/-- The state of a run between two turns. -/
structure Now where
  cluster : Cluster (H S)
  /-- The texts that the run has parsed, each with its tree, so that no turn parses one again (`Machine.runKeeping`). -/
  trees : Trees Js P.parser := []
  /-- How many nanoseconds its time has jumped. -/
  jumped : Nat := 0
  /-- Whose turn it is, how many threads wait since something was done, and the first time that one of them waits for. -/
  turn : Nat := 0
  waiting : Nat := 0
  wake : Option Nat := none

/-- How a run ended. -/
inductive Ended where
  | returned (v : Val)
  | stopped (why : Ecma.Stop) (thread : Nat)
  | exited (code : Int)
  | outOfSteps (now : Now P S)
  /-- It is about to ask for the path of `Asks.link`. -/
  | reached (now : Now P S)
  | allWait

/-- What a run needs beside the machine. -/
structure Asks where
  budget : Nat
  /-- Where Node's own JavaScript is, and the names of its files. -/
  sources : Sources
  ids : Array String
  /-- Whether each call of C++ gets a line, and when the run began. -/
  isTraced : Bool := false
  began : Nat := 0
  /-- A path that leads to another one, as a symbolic link does, and nobody outside has to have it. -/
  link : Option (String × String) := none
  /-- Whether the run stops before it asks for that path the first time, so that somebody can go on from there. -/
  isToStop : Bool := false

/-- How many steps a thread takes before the next one goes on. -/
def turnSteps : Nat := 100000

def randomBits (steps : Nat) : UInt64 :=
  let z := (steps.toUInt64 + 1) * 0x9E3779B97F4A7C15
  let z := (z ^^^ (z >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  z ^^^ (z >>> 31)

/-- The time after so many steps, and what it has jumped over. Ten steps are a nanosecond: the release starts in about 20 ms, and a start takes 200 million steps here, so a timer of 5 ms comes behind what the
release does before it. -/
def time (steps jumped : Nat) : Nat := 1700000000000000000 + steps / 10 + jumped

/-- How many nanoseconds each look at the clock takes. A program that waits by looking again and again comes to its end by that. -/
def reading : Nat := 1000

/-- What is measured of a run: the memory of the machine's own store, 16 bytes for each address, and a quarter of it for the rest. A choice of this runner,
which no program may count on. -/
def measuredOutside (C : Cluster (H S)) (what : String) (count : Nat) : Host.IoResult :=
  let used := if what.startsWith "space " && what != "space old_space" then 0 else 16 * C.store.size
  .ok (" ".intercalate ((List.range count).map fun i => toString (if i == 0 then used else used / 4))).toUTF8

/-- What a thread did in its turn. -/
inductive Turn where
  | done (v : Val)
  | stop (why : Ecma.Stop)
  | steps
  | waits (time : Option Nat)
  | reached
  | cannot

partial def turn (l : Asks) (last jumped k : Nat) (trees : Trees Js P.parser) (C : Cluster (H S)) (choices : List Choice) :
    IO (Turn × Nat × Trees Js P.parser × Cluster (H S)) := do
  let all := C.agents
  match Cluster.config (agents S) C k with
  | none => return (.cannot, jumped, trees, C)
  | some c =>
    let (result, trees, _) := runKeeping (last - c.steps) 0 P (H S) trees c choices
    match result with
    | .done v c _ => return (.done v, jumped, trees, Cluster.put all k c)
    | .stop why c _ => return (.stop why, jumped, trees, Cluster.put all k c)
    | .outOfSteps c _ => return (.steps, jumped, trees, Cluster.put all k c)
    | .needsChoice c =>
      let what : Need := match nextCall P c with
        | some (alg, args) => need S alg args c.store c.host
        | none => .others
      if let some (alg, [kind, arguments]) := if l.isTraced then nextCall P c else none then
        if Nat.beq alg n%"cpp::begin" then
          IO.eprintln s!"{c.steps} steps, {(← IO.monoMsNow) - l.began} ms: {showValue c.store 1 kind} {showValue c.store 2 arguments} at {showPlace P c.store c.frames}"
      let C := Cluster.put all k c
      match what with
      | .random => turn l last jumped k trees C [.random (randomBits C.steps)]
      | .time t =>
        let now := time C.steps jumped
        if t ≤ now then turn l last (jumped + reading) k trees C [.now now] else return (.waits (some t), jumped, trees, C)
      | .ask n (.entry _ _ path) =>
        if let some (own, to_) := l.link then
          if path == own then
            if l.isToStop then return (.reached, jumped, trees, C)
            return ← turn l last jumped k trees C [.io n (.ok ("l777\n" ++ nameOutside to_).toUTF8)]
        turn l last jumped k trees C [.io n (← entryOutside path)]
      | .ask n (.names _ path) => turn l last jumped k trees C [.io n (← namesOutside path)]
      | .source n file => turn l last jumped k trees C [.io n (← sourceOutside l.sources l.ids file)]
      | .measure n what count => turn l last jumped k trees C [.io n (measuredOutside S C what count)]
      | .garbage _ => turn l last jumped k trees C [.collect []]
      | .others => return (.waits none, jumped, trees, C)
      | .nothing => return (.cannot, jumped, trees, C)

/-- The earlier of two times, if there is any. -/
def earlier : Option Nat → Option Nat → Option Nat
  | some a, some b => some (min a b)
  | some a, none => some a
  | none, b => b

partial def takeTurns (l : Asks) (now : Now P S) : IO (Ended P S × Cluster (H S)) := do
  let { cluster := C, trees, jumped, turn := k, waiting, wake } := now
  let kernel := C.host.kept.inner.kernel
  if let some code := kernel.exited then return (.exited code, C)
  let count := 1 + kernel.threads.length
  if waiting ≥ count then
    match wake with
    | some t => return ← takeTurns l { now with jumped := jumped + (t - time C.steps jumped), waiting := 0, wake := none }
    | none => return (.allWait, C)
  let k := if k < count then k else 0
  let next (trees : Trees Js P.parser) (jumped : Nat) (C : Cluster (H S)) (waiting : Nat) (wake : Option Nat) :=
    takeTurns l { cluster := C, trees, jumped, turn := k + 1, waiting, wake }
  if k == C.agents.length then
    match Cluster.step P (agents S) C k with
    | some (.next C) => return ← takeTurns l { cluster := C, trees, jumped, turn := k }
    | some (.stop why C) => return (.stopped why k, C)
    | _ => return ← next trees jumped C (waiting + 1) wake
  let first := C.steps
  let last := min l.budget (first + turnSteps)
  match ← turn P S l last jumped k trees C [] with
  | (.cannot, jumped, trees, C) => next trees jumped C (waiting + 1) wake
  | (.reached, jumped, trees, C) => return (.reached { cluster := C, trees, jumped, turn := k }, C)
  | (.waits t, jumped, trees, C) => if C.steps > first then next trees jumped C 1 t else next trees jumped C (waiting + 1) (earlier wake t)
  | (.steps, jumped, trees, C) =>
    if C.steps ≥ l.budget then return (.outOfSteps { cluster := C, trees, jumped, turn := k, waiting := 0, wake := none }, C) else next trees jumped C 0 none
  | (.done v, jumped, trees, C) => if k == 0 then return (.returned v, C) else next trees jumped C 0 none
  | (.stop why, _, _, C) => return (.stopped why k, C)

/-- What a run has written to one of its streams. -/
def written (C : Cluster (H S)) (stream : Stream) : ByteArray :=
  C.host.kept.ledger.effects.foldr (fun e all => match e.effect with
    | .write s bytes => if s == stream then all ++ bytes else all
    | _ => all) .empty

/-- How a run ended, in words, and in which thread. -/
def Ended.show (C : Cluster (H S)) : Ended P S → String × Nat
  | .returned v => (s!"returned {showValue C.store 3 v}", 0)
  | .stopped why k => (showStop why, k)
  | .exited code => (s!"exit {code}", 0)
  | .outOfSteps now => ("out of steps", now.turn)
  | .reached now => ("it has reached the link", now.turn)
  | .allWait => ("every thread waits", 0)

/-- Runs on from a state, and says how it ended. -/
def goOn (l : Asks) (now : Now P S) : IO UInt32 := do
  let started ← IO.monoMsNow
  let (ended, C) ← takeTurns P S l now
  let (what, thread) := ended.show P S C
  (← IO.getStdout).write (written S C .stdout); (← IO.getStdout).flush
  (← IO.getStderr).write (written S C .stderr); (← IO.getStderr).flush
  IO.eprintln s!"{what}; thread {thread} of {C.agents.length}; {C.steps} steps in {(← IO.monoMsNow) - started} ms"
  if let .exited code := ended then return code.toNat.toUInt32
  for (a, k) in C.agents.zipIdx do
    if k != thread && !(ended matches .allWait) then continue
    IO.eprintln s!"thread {k}: {a.frames.length} activations"
    for line in showFrames P C.store a.frames 14 do IO.eprintln (line.take 1200).toString
    if let some from_ := (← IO.getEnv "FRAMES").bind (·.toNat?) then
      for line in showFrames P C.store (a.frames.drop from_) 400 do IO.eprintln (line.take 200).toString
    -- The errors that somebody is told of.
    for f in a.frames.take 14 do
      if let .alg id _ L _ := f then
        for v in L.toList do
          if let .completion _ (.obj r) _ := v then IO.eprintln s!"  a completion in {Name.toString id} has {showObject C.store r}"
    for part in (C.host.kept.ownOf k).parts.take 6 do
      IO.eprintln s!"  C++: {Name.toString part.kind}, {part.replies.length} replies, {part.question.elim "asks nothing" fun q => s!"call {q.1}: {Name.toString q.2.alg}"}"
    let notes := notesOf P C.host.kept k C.store a.record a.context
    IO.eprintln s!"  {notes.length} calls of others, the last ones first:"
    for line in notes.take 16 do IO.eprintln s!"    {line}"
  return 1

end

/-- What the runner itself is told, and the arguments of the process behind that. -/
structure Options where
  external : System.FilePath := "external"
  library : Option System.FilePath := none
  set : List String := []
  isTraced : Bool := false
  arguments : List String := []

def Options.read (o : Options) : List String → Options
  | "--external" :: directory :: rest => { o with external := directory }.read rest
  | "--library" :: directory :: rest => { o with library := some directory }.read rest
  | "--set" :: one :: rest => { o with set := o.set ++ [one] }.read rest
  | "--trace" :: rest => { o with isTraced := true }.read rest
  | rest => { o with arguments := rest }

/-- Where the sources are among the inputs of the project. The release is the only directory where it was unpacked. -/
def Options.sources (o : Options) : IO Sources := do
  let node := o.external / "node" / release.name
  let #[unpacked] := (← (node / "release").readDir) | throw (.userError s!"{node / "release"} has not one directory")
  return { dependencies := o.external / "node-source" / release.name / "deps", library := o.library.getD (node / "lib"), configuration := unpacked.path / "include/node/config.gypi" }

/-- A process started in a directory, with its arguments and its environment besides what each has. -/
def started (P : Machine.Program) (arguments set ids : List String) (directory : String) : Except Ecma.Stop (Now P (sides P)) := do
  let bytes (s : String) := ofBytes s.toUTF8
  let environment := ["PATH=/usr/bin", "HOME=/", s!"PWD={directory}"] ++ set
  let cluster ← begin P { arguments := arguments.map bytes, environment := environment.map bytes, directory, sources := ids }
  return { cluster }

/-- What a process is started from, all but what stands at the path of a link. Two with the same start are in the same state until they ask for that path: a step depends on the state and on what comes from outside. -/
structure Beginning where
  sources : Sources
  arguments : List String
  set : List String
  directory : String
  link : Option String
deriving BEq

/-- A start that is kept, and the state before the link is asked for. -/
abbrev Kept? (P : Machine.Program) : Type := Option (Beginning × Now P (sides P))

/-- The answer to a request of a suite: `{"library": …, "dependencies": …, "configuration": …, "directory": …, "arguments": […], "environment": […], "link": […], "steps": …}`. The first three say where the files are
that are a part of the program (`Sources`), and then comes a process: its directory, its arguments and some variables. It takes at most so many steps. The answer has the code with which the process ended and
what it has written, `{"exit": 0, "stdout": …, "stderr": …, "steps": …}`, each a text, or a list of bytes when they are no UTF-8; or what it needs that isn't there yet.

`link` is a path and where that leads, when the process is to see a symbolic link that isn't outside. Nine steps of ten are Node's own start, the same whatever program it runs. So where several requests have the same start and
name their programs by such a link, the state before it is asked for is kept, and the next one goes on from there. That is the same run: a run that comes to a state goes on as one that begins with it (`Host.Reaches.trans`). -/
def answer (P : Machine.Program) (before : Kept? P) (request : Protocol.Json) : Except String (IO (Protocol.Json × Kept? P)) := do
  let strings (j : Protocol.Json) : Option (List String) := j.arr? >>= fun all => all.mapM (·.str?)
  let sources : Sources := ⟨← request.get "dependencies" (·.str?), ← request.get "library" (·.str?), ← request.get "configuration" (·.str?)⟩
  let arguments ← request.get "arguments" strings
  let set ← request.getD "environment" strings []
  let directory ← request.get "directory" (·.str?)
  let link ← request.getD "link" (fun j => strings j >>= fun | [one, other] => some (some (ofBytes one.toUTF8, ofBytes other.toUTF8)) | _ => none) none
  let budget ← request.get "steps" (·.nat?)
  request.only ["library", "dependencies", "configuration", "arguments", "environment", "directory", "link", "steps"]
  let own : Beginning := { sources, arguments, set, directory, link := link.map (·.1) }
  return do
    let S := sides P
    let ids ← sourceIds sources
    let asks : Asks := { budget, sources, ids := ids.toArray, link }
    let known := before.filter fun (one, _) => link.isSome && one == own
    -- A state that is not needed any more goes before another one is made.
    let begun : Except Protocol.Json (Now P S × Kept? P) ← match known with
      | some (_, now) => pure (.ok (now, known))
      | none => match started P arguments set ids directory with
        | .error why => pure (.error (Protocol.unsupported (showStop why)))
        | .ok now =>
          if link.isNone then pure (.ok (now, none)) else
          match ← takeTurns P S { asks with isToStop := true } now with
          | (.reached now, _) => pure (.ok (now, some (own, now)))
          -- It never asks for it, or not within so many steps: then it is run whole.
          | _ => pure (.ok (now, none))
    match begun with
    | .error said => return (said, none)
    | .ok (now, kept) =>
      let (ended, C) ← takeTurns P S asks now
      let text (stream : Stream) : Protocol.Json := .ofBytes (written S C stream)
      let said := match ended with
        | .exited code => .obj [("exit", .num code), ("stdout", text .stdout), ("stderr", text .stderr), ("steps", .num C.steps)]
        | .stopped (.unsupported what) _ => Protocol.unsupported (Name.toString what)
        | .outOfSteps _ => Protocol.limit "steps"
        | ended => .obj [("broken", .str (ended.show P S C).1), ("stdout", text .stdout), ("stderr", text .stderr), ("steps", .num C.steps)]
      return (said, kept)

def usage : String :=
  "lean-web-node BUDGET [--external DIRECTORY] [--library DIRECTORY] [--set NAME=VALUE]… [--trace] ARGUMENT…, or lean-web-node for requests on its input, a line for each"

/-- Runs a process, or answers the requests of a suite. -/
def run (args : List String) : IO UInt32 := do
  let P ← match program? with
    | .ok P => pure P
    | .error why => IO.eprintln why; return 2
  if args.isEmpty then return ← Protocol.serveFrom (none : Kept? P) (answer P)
  let some budget := args.head?.bind String.toNat? | IO.eprintln usage; return 2
  let o := ({} : Options).read args.tail
  let sources ← o.sources
  let ids ← sourceIds sources
  match started P o.arguments o.set ids (← IO.currentDir).toString with
  | .error why => IO.eprintln (showStop why); return 2
  | .ok now => goOn P (sides P) { budget, sources, ids := ids.toArray, isTraced := o.isTraced, began := ← IO.monoMsNow } now

end NodeHost

def main (args : List String) : IO UInt32 := NodeHost.run args
