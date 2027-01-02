import IsoC.Library.Whole
import IsoC.Profile.Faults
import IsoC.Profile.Least
import IsoC.Profile.Whole
import IsoC.Startup
import IsoC.Translate.Whole

/-!
# A program from its text to its end

All phases of translation (C23 5.2.1.2) and a run (C23 5.2.2.4) in one: what a program does by a profile, by the answers to what the text leaves open.
-/

namespace IsoC

/-- The program that some files are, and whether anything was asked for it: `contents` has what a file has, by its name, and `units` are the names of those that are translation units. A rule that is broken stops it, at a place. `choices`
are for what the text leaves open there (C23 6.10.5.5p2, 6.10.6p3, 5.2.1.2p1/23). -/
def Program.ofFiles (profile : Profile) (contents : String → Option (List UInt8)) (units : List String) (choices : Choices := {}) : Except (Stop × String) (Program × Bool) :=
  let all := units.zipIdx.map fun (name, unit) => match preprocess profile (.with profile contents) name choices with
    | .ok ((tokens, _, noted), choices) => translateTokens profile unit tokens choices (noted.map fun why => ⟨why, name, 0⟩)
    | .error why => .error ⟨why, name, 0⟩
  (linked profile all).mapError fun mistake => (mistake.why, s!"{mistake.file}:{mistake.line}")

/-- The program that one file is. -/
def Program.ofText (profile : Profile) (text : String) : Except Stop Program :=
  match Program.ofFiles profile (fun name => if name = "main.c" then some text.toUTF8.toList else none) ["main.c"] with
  | .ok (program, _) => .ok program
  | .error (why, _) => .error why

/-- What one can see of a run that has come to its end: the status, and what went to the standard streams. -/
structure Ending where
  status : Int
  output : String
deriving DecidableEq, Repr, Inhabited

/-- The library with these files and with this input, for a program that is called by the first one of its arguments (C23 5.2.2.3.2p2). -/
def libraryWith (arguments : List String) (input : String := "") (files : List (String × String) := []) : Library Library.OfLibrary :=
  Library.whole (Library.outside (arguments.headD "") (files.map fun (name, text) => (name, text.toUTF8.data)) input.toUTF8.data [] false)

/-- One run of a program: the answers to all questions come from outside. None where so many steps aren't enough. -/
def Program.outcome (program : Program) (profile : Profile) (answer : Nat → Nat := fun _ => 0) (arguments : List String := ["main.c"]) (input : String := "") (steps : Nat := 1000000) : Except Stop (Option Ending) := do
  let (state, _) ← program.run profile (libraryWith arguments input) (arguments.map fun text => text.toUTF8.toList) { answer } steps
  let bytes := state.observed.reverse.flatMap fun own => match own with
    | .output _ bytes => bytes
    | _ => []
  return state.ended.map fun status => { status, output := (String.fromUTF8? ⟨bytes.toArray⟩).getD "" }

/-- Whether nothing that a program does is undefined, whatever its arguments and its input are and whatever is chosen where the text leaves something open (C23 4p5). -/
def Program.isDefined (program : Program) (profile : Profile) : Prop :=
  ∀ (arguments : List String) (input : String) (answer : Nat → Nat) (steps : Nat) (place : Place) (isCritical : Bool), program.outcome profile answer arguments input steps ≠ .error (.undefined place isCritical)

end IsoC
