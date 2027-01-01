import Pdf.Compatibility
import Pdf.Graphics.Halftone

/-!
# Halftones by their names (ISO 32000-2, tables 126 and 128)
-/

namespace Pdf.HalftoneTest

/-- What comes of a halftone of type 1 with this spot function: a screen of its own, the one of the device, or where it stops. -/
def asked (spot : Object) : String :=
  match Halftone.read { version := ⟨2, 0⟩ } {} 5 (.dictionary [("Type", .name "Halftone"), ("HalftoneType", .integer 1),
      ("Frequency", .integer 60), ("Angle", .integer 45), ("SpotFunction", spot)]) with
  | .ok .default => "device"
  | .ok (.one (.spot ..) _) => "own"
  | .ok _ => "other"
  | .error (.wrong ⟨place, .program⟩) => s!"wrong at {place}"
  | .error _ => "wrong"

/-- spec 070 FR13: each name of table 126 has its program, but `Diamond`, whose program is none
(`docs/spec-issues/pdf-diamond-spot-function.md`): whoever asks for it is told where it stops. A name that the table does not have gives the
halftone of the device, and of a list the first name counts that is known (table 128). -/
def named_spots_are_those_of_the_table : Bool :=
  (Gen.spotFunctions.filter fun row => asked (.name row.name) != "own").map (·.name) == ["Diamond"]
    && Gen.spotFunctions.length == 21 && asked (.name "Diamond") == "wrong at 150" && asked (.name "Nobody") == "device"
    && asked (.array [.name "Nobody", .name "Diamond", .name "Round"]) == "wrong at 150"
    && asked (.array [.name "Nobody", .name "Round", .name "Diamond"]) == "own" && asked (.array [.name "Nobody"]) == "device"

#guard named_spots_are_those_of_the_table

/-- spec 070 FR13: a pixel of a cell becomes white in the order that the function gives (10.6.3): of a cell with 16 pixels none at 0, half
of them at a half, and all at 1, and what is white for a gray is so for every lighter one. A program that fails says why. -/
def cells_become_white_in_order : Bool :=
  let screen (program : String) : Screen :=
    .spot 1 0 (.calculator [(-1, 1), (-1, 1)] [(-1, 1)] ((Calculator.program program.toUTF8).toOption.getD []))
  let cell : List (Int × Int) := (List.range 16).map fun (i : Nat) => ((i % 4 : Nat), (i / 4 : Nat))
  let whites (gray : Rat) : Option (List Bool) := (cell.mapM fun (x, y) => Halftone.isWhite (screen "{ pop }") 4 gray x y).toOption
  let counts := [0, 1 / 4, 1 / 2, 3 / 4, 1].map fun gray => (whites gray).map fun all => all.count true
  let grows (a b : Rat) : Bool := match whites a, whites b with | some a, some b => (a.zip b).all fun (a, b) => !a || b | _, _ => false
  counts == [some 0, some 4, some 8, some 12, some 16] && grows (1 / 4) (1 / 2) && grows (1 / 2) (3 / 4)
    && whites (1 / 4) == some ((List.range 16).map (· % 4 == 0))
    && (match Halftone.isWhite (screen "{ pop pop 0 0 div }") 4 (1 / 2) 0 0 with | .error .undefinedResult => true | _ => false)

#guard cells_become_white_in_order

/-- spec 070 FR14: a halftone that has a name needs nothing else, not even its type (10.6.5.1), and is the device's own then, also as one of several for inks. Without a
name it has to have a type. -/
def halftones_can_have_only_a_name : Bool :=
  let read (entries : Dictionary) : Option Bool := match Halftone.read { version := ⟨2, 0⟩ } {} 5 (.dictionary entries) with
    | .ok .default => some true
    | .ok (.each [("Cyan", .default)] .default) => some false
    | _ => none
  let named : Dictionary := [("HalftoneName", .string "Fine".toUTF8)]
  read named == some true && read (("Type", .name "Halftone") :: named) == some true && read [] == none && read [("HalftoneType", .integer 7)] == none
    && read [("HalftoneType", .integer 5), ("Cyan", .dictionary named), ("Default", .dictionary named)] == some false

#guard halftones_can_have_only_a_name

/-- spec 070 FR26: of what nobody here knows a user is told once (I.2), and of all else that fails each time. -/
def unknown_things_are_told_once : Bool :=
  let (first, second, lost) := (Stop.unsupported "a", Stop.unsupported "b", Stop.password)
  let told := [lost, first, second, lost, first].foldl Told.after {}
  told.errors == [lost, first, lost] && told.hasUnknown && !([lost, lost].foldl Told.after {}).hasUnknown

#guard unknown_things_are_told_once

end Pdf.HalftoneTest
