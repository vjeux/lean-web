import Protocol.Batch
import Run.LongPage
import Web.Gpu.Draw

/-!
# `lean-web-gpu`

A page that runs for long (`Run.LongPage`), with WebGPU: what it runs beside the web's texts are the operations of WebGPU on the store, the shaders and the draws in Lean (`Web.Gpu`).

* `lean-web-gpu [--folder <folder>] <file>…` runs scripts, and modules where a name ends in `.mjs`, one after the other in one window. The page's server shows the folder, and a module is a file in it.
* `lean-web-gpu` answers one request for each line of standard input (spec 004 FR18): `{"folder": "<path>", "before": ["<script>", …], "script": "<script>", "steps": n}`. The state after what is `before` is
  kept for the requests that begin in the same way. So each case of a suite starts from the state in which its file is loaded, whatever the case before it did.

`--calls <algorithm>`, `--unmet` and `--throws` before the files say what an algorithm calls, which requirement of WebGPU's validation isn't met, and where an error begins: for whoever looks for the place of a mistake.
-/

namespace Run.Gpu

open Ecma Ecma.Notation
open Run.LongPage
open Run.Interfaces (M)

/-- Which requirement is not met, when a call of `RequirementsAreMet` returns with that: the last instruction of the steps that say no. -/
def unmet (program : Machine.Program) (before after : List (Ecma.Frame M.toSorts)) : Option (IO Unit) := match before, after with
  | .alg id at_ .. :: .alg r .. :: .alg caller .. :: _, .alg _ _ locals _ :: _ =>
    let saysNo : Value M → Bool := fun | .bool false | .completion _ (.bool false) _ => true | _ => false
    if Nat.beq r n%"RequirementsAreMet" && after.length < before.length && locals.toList.any saysNo then
      let place := match program.def? id with | some (.proc p) => (p.code[at_]?).map fun (line : Machine.Line) => Interfaces.showStep line.at | _ => none
      some (IO.eprintln s!"not met: {Name.toString id}, step {place.getD "?"}, in {Name.toString caller}")
    else none
  | _, _ => none

/-- Where an error begins: the algorithms that run when one gives a completion that throws, and did not have it from another one. -/
def throws (_ : Machine.Program) (before after : List (Ecma.Frame M.toSorts)) : Option (IO Unit) := match before, after with
  | .alg _ _ locals _ :: _ :: _, .alg _ _ behind _ :: _ =>
    let has (values : List (Value M)) : Bool := values.any fun | .completion t _ _ => Nat.beq t n%"throw" | _ => false
    if after.length < before.length && has behind.toList && !has locals.toList then
      let names := before.filterMap fun | .alg id .. => some (Name.toString id) | _ => none
      some (IO.eprintln s!"throws: {" < ".intercalate (names.take 14)}")
    else none
  | _, _ => none

/-! ## Answering requests -/

open Protocol (Json)

structure Request where
  before : List String
  script : String
  steps : Nat

/-- What requests start from: the scripts that ran, the last one first, and the state after it or why there is none. -/
structure PreparedWith (H : HostOps M) where
  before : List String
  state : Except Over (Value M × LongPage.Going H)

abbrev Prepared (R : Ready) (agent : Ref) := PreparedWith (LongPage.hostOf R agent)

/-- How many states are kept, those that were used last. -/
def kept : Nat := 6

/-- The state after `before`, whose last one comes first: one that is kept, or a new one, which is kept from now on as the ones on the way to it are. -/
def prepared {R : Ready} {agent : Ref} (start : LongPage.Live R agent) (l : LongPage.Limits) : (before : List String) → (cache : List (Prepared R agent)) → IO (Prepared R agent × List (Prepared R agent))
  | before, cache => do
    if let some i := cache.findIdx? fun x => x.before == before then
      if let some x := cache[i]? then return (x, x :: cache.eraseIdx i)
    let (state, cache) ← match before with
      | [] => pure (← (newRealm l start).run, cache)
      | last :: earlier =>
        let (x, cache) ← prepared start l earlier cache
        match x.state with
        | .ok (context, r) => match ← (runScript l context last { conf := .of r.state }).run with
          | .ok r => pure (.ok (context, r), cache)
          | .error o => pure (.error o, cache)
        | .error o => pure (.error o, cache)
    -- It is kept for other requests, so what no run can reach goes at once.
    let state := state.map fun (context, r) => (context, { conf := .of (LongPage.letGo [context] r).state })
    let x : Prepared R agent := { before, state }
    return (x, (x :: cache).take kept)

/-- The answer to a request: what the script printed and how many steps it took. What isn't there yet is `{"unsupported": …}` and what a limit stops is `{"limit": …}` (`Protocol.unsupported`). -/
def answer {R : Ready} {agent : Ref} (start : LongPage.Live R agent) (cache : List (Prepared R agent)) (request : Request) : IO (Json × List (Prepared R agent)) := do
  let (x, cache) ← prepared start { budget := request.steps } request.before.reverse cache
  let stopped (o : Over) (inFile : Bool) : Json :=
    if o.why.startsWith "unsupported: " then Protocol.unsupported (o.why.drop 13).toString
    else if o.why.startsWith "stuck: " || o.why.startsWith "an assertion is wrong: " then Protocol.unsupported o.why
    else if o.why.startsWith "out of steps" || o.why.startsWith "limit: " then Protocol.limit o.why
    else .obj [("printed", .arr (o.printed.map .str)), ("steps", .num o.steps), ("error", .str (if inFile then s!"{o.why}, and the script hasn't begun" else o.why))]
  match x.state with
  | .error o => return (stopped o true, cache)
  | .ok (context, r) =>
    let already := r.state.host.printed.length
    match ← (runScript { budget := r.state.steps + request.steps } context request.script { conf := .of r.state }).run with
    | .error o => return (stopped { o with printed := o.printed.drop already } false, cache)
    | .ok after =>
      let printed := (printedOf after.state).drop already
      return (.obj [("printed", .arr (printed.map .str)), ("steps", .num (after.state.steps - r.state.steps))], cache)

/-- The folder of the page, and the request that a JSON value asks. -/
def readRequest (j : Json) : Except String (String × Request) := do
  j.only ["folder", "before", "script", "steps"]
  let folder ← j.get "folder" Json.str?
  let before ← (← j.get "before" Json.arr?).mapM fun | .str script => .ok script | _ => .error "what is before is a list of scripts"
  return (folder, { before, script := ← j.get "script" Json.str?, steps := ← j.getD "steps" Json.nat? 1000000000000 })

/-- What a program keeps from one request to the next: the folder, and the states that requests of it begin with. `H` is the host of a page for a folder and an agent. -/
structure KeptWith (H : String → Ref → HostOps M) where
  folder : String
  agent : Ref
  start : LongPage.Going (H folder agent)
  cache : List (PreparedWith (H folder agent)) := []

abbrev Kept (R : Ready) := KeptWith fun folder agent => LongPage.hostOf { R with folder } agent

def Kept.of (R : Ready) (folder : String) : Kept R := match first { R with folder } with
  | ⟨agent, start⟩ => { folder, agent, start }

end Run.Gpu

def main (args : List String) : IO UInt32 := do
  match Run.LongPage.ready Web.Gpu.gpuOps with
  | .error why => IO.eprintln why; return 2
  | .ok R => read { R with folder := "." } args
where
  read (R : Run.LongPage.Ready) : List String → IO UInt32
    | "--folder" :: folder :: args => read { R with folder } args
    | "--calls" :: name :: args => read { R with watch := some (Ecma.Name.ofString name) } args
    | "--unmet" :: args => read { R with watch := some n%"--unmet", asked := Run.Gpu.unmet } args
    | "--throws" :: args => read { R with watch := some n%"--throws", asked := Run.Gpu.throws } args
    | "--profile" :: args => do read { R with profile := some (← IO.mkRef {}) } args
    | [] =>
      Protocol.serveFrom none fun (kept : Option (Run.Gpu.Kept R)) j => do
        let (folder, request) ← Run.Gpu.readRequest j
        let own := match kept with
          | some own => if own.folder = folder then own else .of R folder
          | none => .of R folder
        return do
          let (said, cache) ← Run.Gpu.answer own.start own.cache request
          return (said, some { own with cache })
    | files => do
      let (printed, why) ← Run.LongPage.runFiles R files
      printed.forM fun line => IO.println line
      if let some profile := R.profile then
        let counts := (← profile.get).toList.mergeSort fun a b => a.2.2 ≥ b.2.2
        IO.eprintln s!"{counts.foldl (fun n c => n + c.2.1) 0} steps in {counts.foldl (fun n c => n + c.2.2) 0 / 1000000} ms"
        (counts.take 60).forM fun (name, n, time) => IO.eprintln s!"{time / 1000000} ms, {n} steps, {Ecma.Name.toString name}"
      match why with
      | some why => IO.eprintln why; return 1
      | none => return 0
