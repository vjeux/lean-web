import Pdf.Jpeg2000.Arrays

/-!
# The whole image of a codestream (ITU-T T.800, 5.3, B.2, B.11)

The samples of each tile, put where they belong in the components of the image. These are the components of the stream, or what arrays make of them, and they can have gone
through a curve at the end.
-/

namespace Pdf.Jpeg2000

/-- Whether a component has the steps that belong to its filter: exponents alone for the reversible one (table A.29), and steps for the other one (table A.30). -/
def Choice.hasItsSteps (own : Choice) : Bool :=
  own.coding.isReversible = match own.quantization.steps with | .none _ => true | _ => false

/-- A component of an image: its samples row by row. -/
structure Plane where
  component : Component
  width : Nat
  height : Nat
  values : Array Int
deriving Repr, Inhabited

structure Picture where
  /-- The image, with the components that it has in the end. -/
  size : Size
  planes : Array Plane
  /-- What was wrong with the codestream and left nothing open. -/
  faults : List Fault := []
deriving Repr, Inhabited

/-- A tile put into the components of the image, of which each area is one of the same resolution (B-14). -/
def place (whole area : Area) (plane : Plane) (values : Array Int) : Plane :=
  let { component, width, height, values := all } := plane
  let all := area.height.fold (init := all) fun y _ all =>
    area.width.fold (init := all) fun x _ all =>
      all.setIfInBounds ((area.y0 + y - whole.y0) * width + (area.x0 + x - whole.x0)) (values[y * area.width + x]?.getD 0)
  { component, width, height, values := all }

/-- A component of which the last steps of the transform are left out: it has fewer resolution levels, and is the image of the last of these (5.3, B.5). -/
def TileComponent.reduced (own : TileComponent) (count : Nat) : TileComponent :=
  let left := own.choice.coding.levels - count
  { own with area := own.area.over (2 ^ (own.choice.coding.levels - left)) (2 ^ (own.choice.coding.levels - left)), levels := own.levels.take (left + 1) }

/-- A component of the image in one tile. -/
structure TilePlane where
  component : Component
  area : Area
  values : Array Int
deriving Inhabited

/-- The components of the image that arrays make of those of a stream (T.801, J.2). They aren't moved by half of their range (T.801, annex J). One that no stage makes has only 0s. -/
def madeByArrays (stages : List (List Collection)) (depths : List (Nat × Bool)) (without : Layer) (layers : Array Layer) (most : Nat) :
    Except Stop (Array TilePlane) := do
  let widest := stages.foldl (init := max layers.size depths.length) fun all stage => (stage.flatMap (·.inputs)).foldl max all + 1
  let largest := layers.foldl (init := 0) fun all own => max all (own.area.width * own.area.height)
  if most < widest * largest then throw (.limit "decoded data")
  let made ← applyStages stages depths.length (layers.map some)
  return made.zipWith (bs := depths.toArray) fun own (bits, isSigned) =>
    let { area, dx, dy, samples } := own.getD without
    let component : Component := { bits, isSigned, dx, dy }
    { component, area, values := unmoved component samples }

/-- The components of the image that are those of the stream (T.801, J.2.1). Where others can come from arrays in another tile, CBD says how many bits all have. -/
def madeByNone (components : Array Component) (depths : Option (List (Nat × Bool))) (layers : Array Layer) : Except Stop (Array TilePlane) := do
  if depths.any (·.length ≠ components.size) then throw (.wrong ⟨0, .jpeg2000 (ofT801 "J.2.2")⟩)
  let depths := depths.map (·.toArray)
  return (components.zipWith (bs := layers) fun component own => (component, own)).mapIdx fun i (component, own) =>
    let values := finished component own.samples
    match depths.bind (·[i]?) with
    | none => { component, area := own.area, values }
    | some (bits, isSigned) => { component := { component with bits, isSigned }, area := own.area, values := values.map (inRange bits isSigned) }

/-- The segments of T.801 that only the first part of a tile can have (T.801, A.3.7 to A.3.10). -/
def onlyFirstOfT801 : List Gen.Extension := [.MCT, .MCC, .MCO, .NLT]

/-- What the headers of a tile have of T.801. -/
def extensionsOf (extended : Option Nat) (stream : Codestream) (index : Nat) : Reader Extended := do
  match stream.parts.filter (·.tile = index) with
  | [] => return {}
  | first :: rest =>
    if rest.any fun part => part.settings.unknown.any fun (code, _) => (extensionOf? code).any onlyFirstOfT801.contains then
      throw (.wrong ⟨first.place, .jpeg2000 (ofT801 "A.3")⟩)
    readExtensions extended false first.settings.unknown

/-- The components of the image in a tile, from those of the stream before they are moved (T.801, J.2.1, K.1.1): through arrays if the tile has them, and through a curve at the
end. `main` is what the main header has of T.801. -/
def imageOf (stream : Codestream) (extended : Option Nat) (main : Extended) (tile : Tile) (reduction : Nat) (layers : Array Layer) (most : Nat) :
    Except Stop (Array TilePlane × List Fault) := do
  let (own, state) ← extensionsOf extended stream tile.index { data := .empty, pos := tile.place, stop := tile.place }
  let (stages, state) ← (if tile.style.hasArrays then stagesOf main own else pure []) state
  let planes ← match stages, main.depths with
    | [], depths => madeByNone stream.size.components depths layers
    | _, none => throw (.wrong ⟨tile.place, .jpeg2000 (ofT801 "A.3.6")⟩)
    | stages, some depths =>
      let without : Layer := { area := (stream.size.tile tile.index).over (2 ^ reduction) (2 ^ reduction), dx := 1, dy := 1 }
      madeByArrays stages depths without layers most
  let bent := planes.mapIdx fun i plane =>
    let curve := curveOf main own i
    -- A curve that keeps the bits says the same ones as before (T.801, K.1.3, K.2.3).
    let isWrong := curve.any fun own => !own.curve.changesBits && (own.bits, own.isSigned) ≠ (plane.component.bits, plane.component.isSigned)
    let (component, values) := bentBy curve plane.component plane.values
    (({ component, area := plane.area, values } : TilePlane), isWrong)
  return (bent.map (·.1), state.faults.reverse ++ if bent.any (·.2) then [⟨tile.place, .jpeg2000 (ofT801 "K.1.3")⟩] else [])

/-- A tile: its packets, and the samples that they give, without the last `reduction` steps of the transform. -/
def decodeTile (stream : Codestream) (extended : Option Nat) (main : Extended) (index reduction most : Nat) : Except Stop (Array TilePlane × List Fault) := do
  let size := stream.size
  if size.tilesWide * size.tilesHigh ≤ index then throw (.wrong ⟨0, .jpeg2000 "A.4.2"⟩)
  let tile ← tileOf stream index
  let components := componentsOf size tile
  let packets ← readPackets size tile components
  let components := components.map (·.reduced reduction)
  let all ← components.zipIdx.mapM fun (own, c) => samplesOf tile.data own (packets.precincts.filter (·.component = c))
  let isWrong := all.any (·.2)
  let samples := all.map (·.1)
  let samples ← if tile.style.isTransformed then unmixed components samples else pure samples
  let faults := if isWrong then ⟨tile.place, .jpeg2000 "D.5"⟩ :: packets.faults else packets.faults
  let faults := if tile.choices.all (·.hasItsSteps) then faults else ⟨tile.place, .jpeg2000 "A.6.4"⟩ :: faults
  -- The three have as many bits as each other, too.
  let depths := (components.toList.take 3).map (·.component.bits)
  let faults := if tile.style.isTransformed && depths.any (· ≠ depths.headD 0) then ⟨tile.place, .jpeg2000 "G.2"⟩ :: faults else faults
  let layers := components.zipWith (bs := samples) fun own samples =>
    { area := own.area, dx := own.component.dx, dy := own.component.dy, samples }
  let (planes, more) ← imageOf stream extended main tile reduction layers most
  return (planes, faults.reverse ++ more)

/-- Where a codestream begins, and what it says of T.801, which has to be known before anything is read that it changes: by `Rsiz` (T.801, A.2.1), which stands behind two markers and a
length (A.4.1, A.5.1), and by CAP right behind SIZ (A.5.2), which names that text by the second of its bits (T.801, A.3.13). -/
def startOf (data : ByteArray) (first stop : Nat) : State :=
  let pair (i : Nat) : Nat := 256 * (data[first + i]?.getD 0).toNat + (data[first + i + 1]?.getD 0).toNat
  let behind := 4 + pair 4
  let isNamed := pair behind = codeOf .CAP && (data[first + behind + 4]?.getD 0).toNat.testBit 6
  { data, pos := first, stop, extended := extendedBy (pair 6) <|> if isNamed then some 0 else none }

/-- A codestream (annex A), with no more samples than `most`. A tile of which nothing is there has only 0s. With a `reduction` the image has half as many
samples in both directions for each of its steps, and no more steps than the component with the fewest levels has (5.3). -/
def decode (data : ByteArray) (most : Nat) (first : Nat := 0) (last : Option Nat := none) (reduction : Nat := 0) : Except Stop Picture := do
  let start := startOf data first (last.getD data.size)
  let (stream, s) ← (do checkExtensions start.extended; readCodestream) start
  let (main, own) ← readExtensions s.extended true stream.main.unknown { s with faults := [] }
  let size := stream.size
  let tiles := (stream.parts.map (·.tile)).eraseDups
  let levels ← tiles.mapM fun index => return (← tileOf stream index).choices.foldl (init := reduction) fun all own => min all own.coding.levels
  let reduction := levels.foldl min reduction
  let areaOf (component : Component) : Area := (size.ofComponent component).over (2 ^ reduction) (2 ^ reduction)
  -- The components of the image without any samples.
  let empty (components : Array Component) : Except Stop (Array Plane) :=
    let areas := components.map fun component => (component, areaOf component)
    if most < (areas.toList.map fun (_, area) => area.width * area.height).sum then .error (.limit "decoded data")
    else .ok <| areas.map fun (component, area) =>
      { component, width := area.width, height := area.height, values := .replicate (area.width * area.height) 0 }
  let _ ← empty size.components
  let (planes, faults) ← tiles.foldlM (init := (none, [])) fun (planes, faults) index => do
    let (own, more) ← decodeTile stream s.extended main index reduction most
    let planes : Array Plane ← match planes with
      | some planes => pure planes
      | none => empty (own.map (·.component))
    -- A component of an image has one number of bits and one distance of its samples, and so each tile gives the same (T.801, J.2.1, M.11.5.1).
    if planes.map (·.component) ≠ own.map (·.component) then throw (.wrong ⟨0, .jpeg2000 (ofT801 "J.2.1")⟩)
    let planes := own.zipIdx.foldl (init := planes) fun planes (own, c) => planes.modify c fun plane =>
      place (areaOf own.component) own.area plane own.values
    return (some planes, faults ++ more)
  let planes ← match planes with
    | some planes => pure planes
    | none => empty size.components
  -- Each tile has a part at least (B.11).
  let isWhole := !stream.isWhole || size.tilesWide * size.tilesHigh ≤ tiles.length
  return { size := { size with components := planes.map (·.component) }, planes
           faults := stream.faults ++ own.faults.reverse ++ disagreements stream ++ (if isWhole then [] else [⟨0, .jpeg2000 "B.11"⟩]) ++ faults }

end Pdf.Jpeg2000
