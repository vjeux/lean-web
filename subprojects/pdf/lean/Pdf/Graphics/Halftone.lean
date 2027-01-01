import Pdf.Graphics.Device

/-!
# Halftones and pixels (ISO 32000-2, 10.6 and 10.7)

A device with few colors mixes them by the pixel. Whether it does is its own (10.6.1, 0xf364bc50), and a page can say how (table 52,
0x0a27d833). All of it is about pixels of the device, whatever the transformation is (10.6.1, 0x71f103a6; 10.6.2, 0xd26c57e7), and about
each component by itself (0xff12036e), as light and not as ink (0xc263247b), after the transfer functions (10.5, 0x0dd3d29a; 10.6.1:
0x35b7bb92, 0x0a49b268, 0xd0c04056).
-/

namespace Pdf

/-- One screen for one component. -/
inductive Screen where
  /-- Type 1 (10.6.5.2, table 128): cells with a frequency, an angle, and a function that says in which order their pixels become white
  (10.6.3). -/
  | spot (frequency angle : Rat) (function : Function)
  /-- Types 6, 10 and 16 (10.6.4; 10.6.5.3, 10.6.5.4, 10.6.5.5): one or two rectangles of numbers for the pixels, the first number at the
  pixel `(0, 0)`, each with its width, its height and its numbers. `greatest` is the number that stands for white. -/
  | thresholds (rectangles : List (Nat × Nat × List Nat)) (greatest : Nat)

/-- A halftone (10.6.5.1): a screen with a function that comes before the one of the graphics state (10.5, 0xed435d41; table 130,
0x7b5884de), or one for each ink by its name, and one for all others (10.6.5.6). -/
inductive Halftone where
  /-- What the device does by itself. -/
  | default
  | one (screen : Screen) (transfer : Option Tone)
  /-- Type 5 (0x4d68c288, 0x47809324, 0xb3b5998a, table 132: 0xb44bd66d, 0x638c4db8, 0xe0e17b59). -/
  | each (screens : List (String × Halftone)) (others : Halftone)
deriving Inhabited

/-- The program that computes a formula, for a stack with `x`, `y` and `above` more items. Each number is taken from its place there. -/
def Formula.instructions (above : Nat) : Formula → Option (List Calculator.Instruction)
  | .x => (Calculator.operator? "index").map fun does => [.push (.integer (above + 1)), .operator does]
  | .y => (Calculator.operator? "index").map fun does => [.push (.integer above), .operator does]
  | .number value => some [.push (.real value)]
  | .one name a => do return (← a.instructions above) ++ [.operator (← Calculator.operator? name)]
  | .two name a b => do return (← a.instructions above) ++ (← b.instructions (above + 1)) ++ [.operator (← Calculator.operator? name)]
  | .choice condition first second => do
    return (← condition.instructions above) ++ [.choice (← first.instructions above) (← second.instructions above)]

/-- A formula as a function of type 4 from two numbers up to 1 to one (10.6.3), which leaves neither `x` nor `y` behind. -/
def Formula.function? (formula : Formula) : Option Function := do
  let drop ← ["exch", "pop", "exch", "pop"].mapM fun name => (Calculator.operator? name).map Calculator.Instruction.operator
  return .calculator [(-1, 1), (-1, 1)] [(-1, 1)] ((← formula.instructions 0) ++ drop)

namespace Halftone

def wrong : Stop := .wrong ⟨0, .function⟩

/-- The function for the spots by its name (table 126), which computes what the program in the table does. A name that the table does not have
gives nothing. One of its programs, that of `Diamond`, has a word that is no operator, and whoever asks for it stops at that place
(`docs/spec-issues/pdf-diamond-spot-function.md`). -/
def namedSpot? (name : String) : Except Stop (Option Function) :=
  match Gen.spotFunctions.find? (·.name == name) with
  | none => .ok none
  | some row => match row.formula with
    | .error place => .error (.wrong ⟨place, .program⟩)
    | .ok formula => match formula.function? with
      | some function => .ok (some function)
      | none => .error wrong

/-- The function that is an entry `TransferFunction`: `Identity` is none at all (table 128: 0x785302b1, 0xabd98dee). -/
def readTransfer (place : Place) (object : Option Object) (limits : Limits) : Except Stop (Option Tone) :=
  match object with
  | none => .ok none
  | some (.name _) => .ok (some Except.ok)
  | some object => (Function.read place object limits).map fun function => some function.single

/-- The numbers of a threshold array, of one or two bytes each, the high one first (10.6.5.5: 0x6708f55d, 0xdcb31350). -/
def numbers (data : ByteArray) (size : Nat) : List Nat :=
  (List.range (data.size / size)).map fun i => (data.extract (i * size) ((i + 1) * size)).toList.foldl (fun n c => 256 * n + c.toNat) 0

/-- The halftone that a dictionary or a stream describes (10.6.5.1: 0x335cbe5c, 0x0ca8cca0; table 127). Those with a halftone's name can be
one of the device by that name, which is the device's (table 128). With a name nothing else has to be there, not even the type (0x78fe53e0), and then it
is what the device does by itself (0x0ba9d6d3, 0xaa76bee3). -/
def read (place : Place) (limits : Limits) : (depth : Nat) → Object → Except Stop Halftone
  | 0, _ => .error (.limit "halftones in each other")
  | depth + 1, object => do
    let object := place.follow object
    let entries := object.entries
    let number (table : Table) (key : String) : Nat := match table.value? place entries key with
      | some (.integer n) => n.toNat
      | _ => 0
    match (place.find? entries "HalftoneType").map place.follow, object with
    | some (.integer 1), _ =>
      let get := Gen.Type1Halftone.get place entries
      let transfer ← readTransfer place (get Gen.Type1Halftone.TransferFunction) limits
      match (get Gen.Type1Halftone.Frequency).bind Object.number?, (get Gen.Type1Halftone.Angle).bind Object.number?,
          get Gen.Type1Halftone.SpotFunction with
      | some frequency, some angle, some spot =>
        -- Table 128: 0x0e6f2f4e, 0x8336515f, 0xdb08bcc5, 0xb7a39085. `AccurateScreens` (10.6.5.2: 0xf1a2adb6, 0x9f9e7755) asks for what
        -- `isWhite` always does.
        let function ← match spot with
          | .name name => namedSpot? name
          | .array names => names.findSomeM? fun name => match place.follow name with | .name name => namedSpot? name | _ => .ok none
          | spot => (Function.read place spot limits).map some
        match function with
        | some function =>
          if 0 < frequency && function.domain.length = 2 then return .one (.spot frequency angle function) transfer else throw wrong
        | none => return .default
      | _, _, _ => return .default
    | some (.integer 5), _ =>
      let screens ← entries.filterMapM fun (key, value) => do
        if ["Type", "HalftoneType", "HalftoneName"].contains key then return none
        match ← read place limits depth value with
        | .each .. => throw wrong
        | own => return some (key, own)
      return .each (screens.filter (·.1 != "Default")) ((screens.lookup "Default").getD .default)
    -- 10.6.5.3: 0xd45040d3, 0x25ee0bf9
    | some (.integer 6), .stream _ data =>
      let data ← decoded place entries data limits
      let (w, h) := (number Gen.Type6Halftone "Width", number Gen.Type6Halftone "Height")
      if 0 < w && 0 < h && w * h ≤ data.size then
        return .one (.thresholds [(w, h, (numbers data 1).take (w * h))] 255)
            (← readTransfer place (Gen.Type6Halftone.get place entries Gen.Type6Halftone.TransferFunction) limits)
      else throw wrong
    -- 10.6.5.4: 0xbae046b8, 0x984a5629, 0xb3346604, 0x8e66508d
    | some (.integer 10), .stream _ data =>
      let data ← decoded place entries data limits
      let (x, y) := (number Gen.Type10Halftone "Xsquare", number Gen.Type10Halftone "Ysquare")
      if 0 < x && 0 < y && x * x + y * y ≤ data.size then
        let all := numbers data 1
        return .one (.thresholds [(x, x, all.take (x * x)), (y, y, (all.drop (x * x)).take (y * y))] 255)
          (← readTransfer place (Gen.Type10Halftone.get place entries Gen.Type10Halftone.TransferFunction) limits)
      else throw wrong
    -- 10.6.5.5: 0x59e32a3a, 0xc621e67b; table 131: 0xad0443c3, 0x4d082b3d
    | some (.integer 16), .stream _ data =>
      let data ← decoded place entries data limits
      let (w, h, w₂, h₂) := (number Gen.Type16Halftone "Width", number Gen.Type16Halftone "Height", number Gen.Type16Halftone "Width2",
          number Gen.Type16Halftone "Height2")
      if 0 < w && 0 < h && (w₂ = 0) = (h₂ = 0) && 2 * (w * h + w₂ * h₂) ≤ data.size then
        let all := numbers data 2
        let first := (w, h, all.take (w * h))
        let second := if w₂ = 0 then [] else [(w₂, h₂, (all.drop (w * h)).take (w₂ * h₂))]
        return .one (.thresholds (first :: second) 65535)
            (← readTransfer place (Gen.Type16Halftone.get place entries Gen.Type16Halftone.TransferFunction) limits)
      else throw wrong
    | none, _ => if ((place.find? entries "HalftoneName").map place.follow).any (· matches .string _ | .name _) then return .default else throw wrong
    | _, _ => throw wrong

/-- The halftone for an ink or a component (`Cyan`, `Gray`, …). -/
def forInk : Halftone → String → Halftone
  | .each screens others, name => (screens.lookup name).getD others
  | own, _ => own

/-- The number for a pixel in one or two rectangles that fill the plane (10.6.4: 0x7a4bb612, 0xac42415a; 10.6.5.4, 0xd9487af1; 10.6.5.5:
0x7417b01d, 0x13212268, 0x0bb3683d; Figure 66, Figure 67, Figure 68). With two of them the second stands right below the first, with the
same left side, and right of the first with the same foot. So both are repeated by two steps: right by the width of the second and down by
the height of the first, and right by the width of the first and up by the height of the second. -/
def thresholdAt? (rectangles : List (Nat × Nat × List Nat)) (x y : Int) : Option Nat :=
  match rectangles with
  | [(w, h, all)] => all[(y % h).toNat * w + (x % w).toNat]?
  | [(w, h, all), (w₂, h₂, all₂)] =>
    let area := w * h + w₂ * h₂
    -- How often the first step was made, at most; how often the second was made follows from it.
    let most : Int := (h₂ * x + w * y) / area
    (List.range (w * h₂ / area + 3)).findSome? fun (k : Nat) =>
      let m := most - k
      let (along, under) := (x - m * w₂, y - h - m * h)
      let (row, column) := (y - m * h + along / w * h₂, along + under / h₂ * w)
      if 0 ≤ row && row < h then all[row.toNat * w + (along % w).toNat]?
      else if 0 ≤ column && column < w₂ then all₂[(under % h₂).toNat * w₂ + column.toNat]?
      else none
  | _ => none

/-- spec 070 FR13: Figure 68: below the first rectangle begins the second one, beside that another first one, and right of the first ends a
second one. Every number is there equally often, whatever sizes they have. -/
def rectangles_fill_the_plane : Bool :=
  let at' (w h w₂ h₂ : Nat) (x y : Int) : Option Nat :=
    thresholdAt? [(w, h, List.range (w * h)), (w₂, h₂, (List.range (w₂ * h₂)).map (100 + ·))] x y
  let sizes : List (Nat × Nat × Nat × Nat) := [(3, 2, 2, 3), (5, 5, 6, 6), (1, 4, 3, 1), (7, 1, 1, 5), (2, 6, 5, 2)]
  sizes.all fun (w, h, w₂, h₂) =>
    let (own, area) := (at' w h w₂ h₂, w * h + w₂ * h₂)
    let all := (List.range area).flatMap fun (y : Nat) => (List.range area).map fun (x : Nat) => own (x - 7) (y - 3)
    own 0 0 == some 0 && own 0 h == some 100 && own w₂ h == some 0 && own w (h - 1) == some (100 + (h₂ - 1) * w₂)
        && own (-1) (-1 + h + h₂) == some (w * h - 1)
      && all.all (·.isSome) && (List.range (w * h) ++ (List.range (w₂ * h₂)).map (100 + ·)).all fun n => all.count (some n) == area

#guard rectangles_fill_the_plane

/-- Whether a pixel is white for a gray by a threshold (10.6.4: 0xcebfda13, 0x6a6a4480): a threshold of 0 is as good as 1, so that black is
black. -/
def isWhiteBy (threshold greatest : Nat) (gray : Rat) : Bool := (max threshold 1 : Nat) ≤ gray * greatest

/-- spec 070 FR13: no threshold makes black white. -/
theorem black_is_black (threshold greatest : Nat) : isWhiteBy threshold greatest 0 = false := by
  unfold isWhiteBy
  simp only [decide_eq_false_iff_not, Rat.zero_mul]
  intro h
  have : ((max threshold 1 : Nat) : Rat) ≤ ((0 : Nat) : Rat) := by simpa using h
  have := Rat.natCast_le_natCast.mp this
  omega

/-- The cells of a screen (10.6.2, 10.6.3): for a pixel the place of its middle in its cell, from -1 to 1 along both axes, and which cell it
is. `resolution` is how many pixels an inch has, and `turn` has the cosine and the sine of the angle. -/
def placeInCell (frequency : Rat) (turn : Rat × Rat) (resolution : Rat) (x y : Int) : (Rat × Rat) × (Int × Int) :=
  let (cosine, sine) := turn
  let (px, py) : Rat × Rat := ((x : Rat) + 1 / 2, (y : Rat) + 1 / 2)
  let size := resolution / frequency
  let (u, v) := ((px * cosine + py * sine) / size, (py * cosine - px * sine) / size)
  ((2 * (u - u.floor) - 1, 2 * (v - v.floor) - 1), (u.floor, v.floor))

/-- Whether a pixel is white for a gray (10.6.2: 0x8c0f9870, 0x9c0ddd1f): of the `n` pixels of its cell the `floor (g n)` are white for
which the function gives the least numbers (10.6.3: 0x1333bf8c, 0xe8e96f09). Two with the same number are in the order of their rows here
(0xf56acccf, `docs/open-points.md`). -/
def isWhite (screen : Screen) (resolution : Rat) (gray : Rat) (x y : Int) : Except FunctionFailure Bool := do
  match screen with
  | .thresholds rectangles greatest => return (thresholdAt? rectangles x y).any fun threshold => isWhiteBy threshold greatest gray
  | .spot frequency angle function =>
    let value (p : Rat × Rat) : Except FunctionFailure Rat := do
      match ← function.values [p.1, p.2] with
      | [z] => return z
      | _ => throw .results
    let turn := (← Function.cosine angle, ← Function.sine angle)
    let (own, cell) := placeInCell frequency turn resolution x y
    let reach : Nat := (2 * resolution / frequency).ceil.toNat + 1
    let places : List (Int × Int) := (List.range (2 * reach + 1)).flatMap fun (i : Nat) =>
      (List.range (2 * reach + 1)).map fun (j : Nat) => (x + j - reach, y + i - reach)
    let around ← places.filterMapM fun (x', y') => do
      let (p, other) := placeInCell frequency turn resolution x' y'
      if other = cell then return some (← value p, y', x') else return none
    let mine := (← value own, y, x)
    let isBefore (a b : Rat × Int × Int) : Bool := a.1 < b.1 || a.1 = b.1 && (a.2.1 < b.2.1 || a.2.1 = b.2.1 && a.2.2 < b.2.2)
    return ((around.filter (isBefore · mine)).length : Int) < (gray * around.length).floor

/-- How light a pixel is on a device with several grays, from 0 for black to `steps` for white (10.6.4: 0xa6e1997b, 0xb422cd16): the screen
says which of the two next to a gray it is, by how far that is from the darker one. With one step it is `isWhite`. -/
def level (screen : Screen) (resolution : Rat) (steps : Nat) (gray : Rat) (x y : Int) : Except FunctionFailure Nat := do
  let scaled := gray * steps
  let below := scaled.floor.toNat
  return if ← isWhite screen resolution (scaled - below) x y then below + 1 else below

end Halftone

end Pdf
