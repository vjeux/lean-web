import IsoC.Whole
import Protocol.Batch

/-!
# Programs in C, translated and run

* `lean-web-c [--steps n] [--choices n] [--input file] [--whole | --least] [--ahead] [--signal number step …] [--unit file.c …] file.c [argument …]` translates files with our headers and runs them with the profile of GCC, or with one that has everything or only what each one has. What the
  program writes goes to the two streams, and its status is that of the runner. One that stops says why, and ends with 124.
* `lean-web-c --faults [--whole | --least]` says which places of the text that profile breaks, one on a line (C23 4p7): it has to be none.
* Without arguments it answers the suites of `subprojects/c-cpp/crates/c-cpp-tests`, a line of JSON for a line of JSON: `{"files": {"main.c": "…"}, "units": ["main.c"], "runs": 5}` runs a program five times, each time with other answers to what
  the text leaves open, and gives `{"ends": ["exits 0: …"]}`, every different end once.
-/

open IsoC Protocol

/-- What `#include` and `#embed` name in a file, by its text. That is more than is needed where a condition leaves something out. -/
def named (text : String) : List String :=
  (text.splitOn "\n").filterMap fun line =>
    let line := line.trimAscii.toString
    if !line.startsWith "#" then none
    else
      let rest := (line.drop 1).trimAscii.toString
      if rest.startsWith "include" || rest.startsWith "embed" then
        match rest.splitOn "\"" with
        | _ :: name :: _ :: _ => some name
        | _ => none
      else none

/-- A file and all that it names, by the names that the profile gives them. -/
def readAll (profile : Profile) : (fuel : Nat) → List String → Std.HashMap String (List UInt8) → IO (Std.HashMap String (List UInt8))
  | 0, _, found => pure found
  | _, [], found => pure found
  | fuel + 1, name :: rest, found => do
    if found.contains name || !(← System.FilePath.pathExists name) || (← System.FilePath.isDir name) then readAll profile fuel rest found
    else
      let bytes ← IO.FS.readBinFile name
      let more := (named ((String.fromUTF8? bytes).getD "")).flatMap fun other => profile.translation.findFile name other
      readAll profile fuel (more ++ rest) (found.insert name bytes.toList)

structure Options where
  steps : Nat := 1000000000
  choices : Nat := 0
  input : Option String := none
  profile : Profile := .gcc
  /-- Whether loads can take their values from stores that are still to come: most guesses are wrong, and end as `impossible`. -/
  looksAhead : Bool := false
  /-- Further files with translation units. -/
  units : List String := []
  /-- Signals, each behind so many steps. -/
  signals : List (Nat × Nat) := []
  /-- From which byte on reading the input is an error, and writing to the output. -/
  reads : Option Nat := none
  writes : Option Nat := none
  /-- Whether nothing runs, and the places come out that the profile breaks. -/
  asksFaults : Bool := false
  rest : List String := []

/-- The options from a command line. -/
def optionsOf : List String → Options → Options
  | "--steps" :: n :: rest, own => optionsOf rest { own with steps := (n.toNat?).getD own.steps }
  | "--choices" :: n :: rest, own => optionsOf rest { own with choices := (n.toNat?).getD 0 }
  | "--input" :: name :: rest, own => optionsOf rest { own with input := some name }
  | "--ahead" :: rest, own => optionsOf rest { own with looksAhead := true }
  | "--whole" :: rest, own => optionsOf rest { own with profile := .whole }
  | "--least" :: rest, own => optionsOf rest { own with profile := .least }
  | "--faults" :: rest, own => optionsOf rest { own with asksFaults := true }
  | "--signal" :: number :: step :: rest, own => optionsOf rest { own with signals := own.signals ++ [((step.toNat?).getD 0, (number.toNat?).getD 0)] }
  | "--unit" :: name :: rest, own => optionsOf rest { own with units := own.units ++ [name] }
  | rest, own => { own with rest }

/-- The answers to all questions: 0, or other ones that come one by one from a number. Of these one in four is the first possibility and one in four the last one, since most of what the text leaves open shows there: that two objects lie next to each
other, for example. -/
def choicesFrom (seed : Nat) : Choices :=
  let answer (number : Nat) : Nat :=
    let mixed (n : Nat) : Nat := let n := n * 0xbf58476d1ce4e5b9 % 2 ^ 64; Nat.xor n (n / 2 ^ 32)
    let own := mixed (mixed (seed * 0x9e3779b97f4a7c15 + number + 1))
    if seed = 0 || own % 4 = 0 then 0 else if own % 4 = 1 then 2 ^ 64 - 1 else own / 4
  { answer, isKept := false }

/-- The program that some files are, each a translation unit, with the answers that come from a number. -/
def translate (profile : Profile) (files : Std.HashMap String (List UInt8)) (names : List String) (seed : Nat) : Except (Stop × String) (Program × Bool) :=
  Program.ofFiles profile (fun name => files[name]?) names (choicesFrom seed)

/-- How a run has ended. -/
inductive Ended where
  | exits (status : Nat)
  | stops (why : Stop)
  | outOfSteps

/-- What one says of it. With Annex L it makes a difference what is undefined: only some of that can lead to a store outside of an object (C23 L.2p2). -/
def Ended.shown (profile : Profile) : Ended → String
  | .exits status => s!"exits {status}"
  | .stops (.undefined place isCritical) => toString (Stop.undefined place) ++ (if !profile.translation.isAnalyzable then "" else if isCritical then ", critical" else ", bounded")
  | .stops why => toString why
  | .outOfSteps => "out of steps"

/-- Runs in pieces, so that one sees what comes out in between: `tell` gets it. -/
def go (setup : Setup Library.OfLibrary) (tell : List Observation → IO Unit) : (fuel : Nat) → (signals : List (Nat × Nat)) → (done : Nat) → State Library.OfLibrary → Choices → IO Ended
  | 0, _, _, _, _ => return .outOfSteps
  | fuel + 1, signals, done, state, choices => do
    let count := match signals with
      | (step, _) :: _ => min 10000 (step - done)
      | [] => 10000
    let here := (signals.takeWhile fun (step, _) => step ≤ done + count).map (·.2)
    let whole : Except Stop (State Library.OfLibrary × Choices) := do
      let mut (state, choices) ← Machine.run setup count state choices
      for number in here do
        let (((), next), rest) ← Machine.receive setup number state choices
        (state, choices) := (next, rest)
      return (state, choices)
    match whole with
    | .error why => return .stops why
    | .ok (state, choices) =>
      let (signals, done) := (signals.drop here.length, done + count)
      tell state.observed.reverse
      match state.ended with
      | some status => return .exits (status % 256).toNat
      | none => go setup tell fuel signals done { state with observed := [] } choices

/-- One run of a program. -/
def run (program : Program) (options : Options) (arguments : List String) (input : Array UInt8) (tell : List Observation → IO Unit) : IO Ended := do
  let setup : Setup Library.OfLibrary := { types := .of options.profile program.tags, program, library := Library.whole { Library.outside (arguments.headD "") [] input [] false with readFails := (options.reads.map fun n => (0, n)).toList, writeFails := (options.writes.map fun n => (1, n)).toList } }
  match Machine.start setup (arguments.map fun text => text.toUTF8.toList) { data := setup.library.initial, memory := { looksAhead := options.looksAhead } } (choicesFrom options.choices) with
  | .error why => return .stops why
  | .ok (((), state), choices) => go setup tell (options.steps / 10000 + 1 + options.signals.length) options.signals 0 state choices

/-- What one could see from outside goes there. -/
def show_ (observed : List Observation) : IO Unit := do
  let (out, err) := (← IO.getStdout, ← IO.getStderr)
  for own in observed do
    if let .output stream bytes := own then
      let target := if stream = "stderr" then err else out
      target.write ⟨bytes.toArray⟩
  out.flush

/-- Runs the program that some files are. -/
def runFiles (options : Options) : IO UInt32 := do
  if options.asksFaults then
    let faults := options.profile.faults
    faults.forM fun place => IO.println (toString place)
    return if faults.isEmpty then 0 else 1
  let file :: rest := options.rest | do IO.eprintln "which file?"; return 2
  let names := file :: options.units
  let files ← readAll options.profile 100000 names {}
  match translate options.profile files names options.choices with
  | .error (why, place) => do IO.eprintln s!"{place}: {why}"; return 124
  | .ok (program, _) =>
    let input ← match options.input with
      | some name => pure (← IO.FS.readBinFile name).data
      | none => pure #[]
    match ← run program options (file :: rest) input show_ with
    | .exits status => return UInt32.ofNat status
    | why => do IO.eprintln (why.shown options.profile); return 124

/-! ## The suites -/

/-- Some bytes as text: those that are no UTF-8 as `\xff`. -/
def shown (bytes : List UInt8) : String :=
  match String.fromUTF8? ⟨bytes.toArray⟩ with
  | some text => text
  | none => String.join (bytes.map fun byte => if byte < 128 then String.singleton (Char.ofNat byte.toNat) else "\\x" ++ String.ofList (Nat.toDigits 16 byte.toNat))

/-- The answer to a request of the suites: each different end that so many runs have, with what the program has written until then. Where the text leaves the translation open, too, each run has its own one. Answers that are none of the possible ones make no run, and so no end. -/
def answer (request : Json) : Except String (IO Json) := do
  let .obj given ← request.get "files" some | throw "`files` has each file by its name"
  let files ← given.mapM fun (name, text) => match text.str? with
    | some text => pure (name, text.toUTF8.toList)
    | none => throw s!"`{name}` is no text"
  let texts (name : String) : Except String (List String) := do
    return (← request.getD name Json.arr? []).filterMap Json.str?
  let signals := (← request.getD "signals" Json.arr? []).filterMap fun own => match own with
    | .arr [.num number, .num step] => some (step.toNat, number.toNat)
    | _ => none
  let number (name : String) : Except String (Option Nat) := do
    let .obj all := request | return none
    if all.any (·.1 = name) then some <$> request.get name Json.nat? else return none
  let (isWhole, isLeast) := (← request.getD "whole" Json.bool? false, ← request.getD "least" Json.bool? false)
  let options : Options :=
    { profile := if isWhole then .whole else if isLeast then .least else .gcc, looksAhead := ← request.getD "ahead" Json.bool? false, steps := ← request.getD "steps" Json.nat? 2000000, signals
      reads := ← number "reads", writes := ← number "writes" }
  let units ← texts "units"
  let arguments := units.headD "" :: (← texts "arguments")
  let input := (← request.getD "input" Json.str? "").toUTF8.data
  let runs ← request.getD "runs" Json.nat? 1
  return do
    let files := Std.HashMap.ofList files
    let mut translated := translate options.profile files units 0
    -- One that stops could have asked something before.
    let isOpen := match translated with
      | .ok (_, isOpen) => isOpen
      | .error _ => true
    let mut ends : List String := []
    for choices in List.range runs do
      if isOpen then translated := translate options.profile files units choices
      let own ← match translated with
        | .error (why, _) => pure ((Ended.stops why).shown options.profile)
        | .ok (program, _) =>
          let written : IO.Ref (List UInt8) ← IO.mkRef []
          let tell (observed : List Observation) : IO Unit := written.modify fun before => observed.foldl (fun all own => match own with | .output _ bytes => bytes.reverse ++ all | _ => all) before
          let ended ← run program { options with choices } arguments input tell
          let text := shown (← written.get).reverse
          pure (ended.shown options.profile ++ (if text.isEmpty then "" else ": " ++ text))
      if own.startsWith "unsupported" then return unsupported own
      if !own.startsWith "impossible" && !ends.contains own then ends := own :: ends
    return .obj [("ends", .arr ((ends.toArray.qsort (· < ·)).toList.map Json.str))]

/-- `lean-web-c`. -/
def main (arguments : List String) : IO UInt32 :=
  if arguments.isEmpty then serve answer else runFiles (optionsOf arguments {})
