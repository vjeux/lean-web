import Pdf.Graphics.Page

/-!
# The pixels of a page (ISO 32000-2, 10.7; spec 070 FR14)

A picture is a sheet that was asked for each of its pixels (`Page.Sheet.picture`), by the text's own rule or by the middles of the pixels
(`Target.asPixels`). A row of pixels meets only few sides of the shapes on a page, so the program asks each row with those alone, and
`Page.Sheet.picture_by_rows` says that the same comes out.
-/

namespace Pdf

open Raster (Point)

/-- Colors with a byte for each component, one row after the other from the top of the page down. -/
structure Picture where
  width : Nat
  height : Nat
  /-- How many components a color has. -/
  size : Nat
  bytes : ByteArray

/-- A component as a byte. -/
def Picture.byteOf (x : Rat) : UInt8 := (255 * ColorSpace.unit.clip x + 1 / 2).floor.toNat.toUInt8

/-! ## What a row of pixels can meet -/

/-- The look of a layer for a band across the page: of its clips only the sides there. -/
def LayerLook.within (look : LayerLook) (above below : Rat) : LayerLook := { look with regions := look.regions.map (·.within above below) }

/-- A shape for a band across the page: of what is filled only the sides there. -/
def Placed.within (above below : Rat) : Placed → Placed
  | .fill region => .fill (region.within above below)
  | shape => shape

/-- Whether a layer has nothing in a band: its clip has nothing there, or it fills something that isn't there. -/
def Layer.missesBand (above below : Rat) : Layer → Bool
  | .object (.fill region) _ look _ =>
    look.regions.any (·.missesBand above below) || region.places.isEmpty && region.missesBand above below
  | .object _ _ look _ | .group _ _ _ _ look _ => look.regions.any (·.missesBand above below)

/-- A layer for a band across the page, or nothing where it has nothing there. The cells of a pattern are asked at other points, so they
stay as they are. -/
def Layer.within? (above below : Rat) : Layer → Option Layer
  | .object shape source look mask =>
    if (Layer.object shape source look mask).missesBand above below then none
    else some (.object (shape.within above below) source (look.within above below) mask)
  | .group isIsolated isKnockout space layers look mask =>
    if (Layer.group isIsolated isKnockout space layers look mask).missesBand above below then none
    else some (.group isIsolated isKnockout space (layers.filterMap (Layer.within? above below)) (look.within above below) mask)

namespace Render

theorem pixelAround_middle (x y : Int) : pixelAround (middle x y) = ⟨x, y, x + 1, y + 1⟩ := by
  simp only [pixelAround, middle, Rectangle.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem sidesWithin_twice (sides : List Raster.Side) (above below : Rat) :
    Raster.sidesWithin (Raster.sidesWithin sides above below) above below = Raster.sidesWithin sides above below := by
  simp [Raster.sidesWithin]

/-- spec 070 FR14: what a pixel touches of some regions is decided by the sides in its row. -/
theorem touches_within (regions : List Region) (x y : Int) :
    touches (regions.map fun region => ((region.within y (y + 1)).rule, (region.within y (y + 1)).sides)) (middle x y)
      = touches (regions.map fun region => (region.rule, region.sides)) (middle x y) := by
  simp only [touches, pixelAround_middle, Region.within, List.map_map, Function.comp_def, sidesWithin_twice]

theorem touchesAll_within (regions : List Region) (x y : Int) :
    touchesAll (regions.map (·.within y (y + 1))) (middle x y) = touchesAll regions (middle x y) := by
  simp only [touchesAll, List.all_map, Function.comp_def, List.map_map, touches_within]
  rfl

theorem clipHas_within (asPixels : Bool) (clip : List Region) (x y : Int) :
    clipHas asPixels (clip.map (·.within y (y + 1))) (middle x y) = clipHas asPixels clip (middle x y) := by
  unfold clipHas
  cases asPixels
  · simp only [Bool.false_eq_true, ite_false, List.all_map]
    congr 1
    funext region
    exact Region.has_within region y (y + 1) (middle x y) (by simp only [middle]; grind) (by simp only [middle]; grind)
  · have same : (clip.map (·.within y (y + 1))).filter (!placeTouches · (middle x y))
        = (clip.filter (!placeTouches · (middle x y))).map (·.within y (y + 1)) := by
      rw [List.filter_map]
      rfl
    simp only [ite_true, same, touchesAll_within, List.isEmpty_map]

theorem fillTouches_within (region : Region) (x y : Int) :
    fillTouches (region.within y (y + 1)) (middle x y) = fillTouches region (middle x y) := by
  have := touchesAll_within [region] x y
  simp only [List.map_cons, List.map_nil] at this
  simp only [fillTouches, this]
  rfl

/-- What a layer has at a pixel follows from the sides in the row of that. -/
theorem shapeAt_within (shape : Placed) (look : LayerLook) (source : Unit → Except FunctionFailure (Option Sample)) (asPixels : Bool)
    (x y : Int) : shapeAt (shape.within y (y + 1)) (look.within y (y + 1)) source (middle x y) asPixels
      = shapeAt shape look source (middle x y) asPixels := by
  have has (region : Region) : (region.within y (y + 1)).has (middle x y) = region.has (middle x y) :=
    Region.has_within region y (y + 1) (middle x y) (by simp only [middle]; grind) (by simp only [middle]; grind)
  have clip : clipHas asPixels (look.within y (y + 1)).regions (middle x y) = clipHas asPixels look.regions (middle x y) :=
    clipHas_within asPixels look.regions x y
  cases shape with
  | fill region => simp only [shapeAt, clip, Placed.within, fillTouches_within, has]
  | _ => unfold shapeAt; rw [clip]; rfl

/-- What the state says of a color has nothing to do with the clip. -/
theorem inputs_within (target : Target) (mixing : Mixing) (p : Point) (look : LayerLook) (mask : Option Masking) (above below : Rat) :
    inputs target mixing p (look.within above below) mask = inputs target mixing p look mask := by
  unfold inputs
  rfl

theorem misses_of_band {region : Region} {x y : Int} (h : region.missesBand y (y + 1) = true) :
    region.misses (pixelAround (middle x y)) = true := by
  simp only [Region.missesBand, Bool.or_eq_true, decide_eq_true_eq] at h
  simp only [Region.misses, pixelAround_middle, Bool.or_eq_true, decide_eq_true_eq]
  grind

theorem box_has_not {region : Region} {x y : Int} (h : region.missesBand y (y + 1) = true) : region.box.has (middle x y) = false := by
  simp only [Region.missesBand, Bool.or_eq_true, decide_eq_true_eq] at h
  simp only [Raster.Box.has, middle]
  grind

theorem clip_missed {asPixels : Bool} {clip : List Region} {x y : Int} (own : ∀ region ∈ clip, region.places = [])
    (h : clip.any (·.missesBand y (y + 1)) = true) : clipHas asPixels clip (middle x y) = false := by
  obtain ⟨region, isThere, misses⟩ := List.any_eq_true.1 h
  cases asPixels with
  | true =>
    have some' : clip.isEmpty = false := by cases clip <;> simp_all
    have all : clip.all (!·.misses (pixelAround (middle x y))) = false :=
      List.all_eq_false.2 ⟨region, isThere, by simp [misses_of_band misses]⟩
    have paths : clip.filter (!placeTouches · (middle x y)) = clip :=
      List.filter_eq_self.2 fun region isThere => by simp [placeTouches, own region isThere]
    simp [clipHas, touchesAll, paths, some', all]
  | false =>
    exact List.all_eq_false.2 ⟨region, isThere, by simp [Region.has, box_has_not misses, own region isThere]⟩

theorem fill_missed {asPixels : Bool} {region : Region} {x y : Int} (h : (region.places.isEmpty && region.missesBand y (y + 1)) = true) :
    (if asPixels then fillTouches region (middle x y) else region.has (middle x y)) = false := by
  simp only [Bool.and_eq_true, List.isEmpty_iff] at h
  cases asPixels <;> simp [fillTouches, placeTouches, touchesAll, Region.has, box_has_not h.2, misses_of_band h.2, h.1]

/-- What a layer needs for this: a clip has only what its paths have, and no places of their own. -/
def _root_.Pdf.Layer.ClipsArePaths : Layer → Prop
  | .object _ _ look _ => ∀ region ∈ look.regions, region.places = []
  | .group _ _ _ layers look _ => (∀ region ∈ look.regions, region.places = []) ∧ ∀ layer ∈ layers, layer.ClipsArePaths

def _root_.Pdf.Layer.hasPathClips : Layer → Bool
  | .object _ _ look _ => look.regions.all (·.places.isEmpty)
  | .group _ _ _ layers look _ => look.regions.all (·.places.isEmpty) && layers.all Layer.hasPathClips

theorem _root_.Pdf.Layer.hasPathClips_iff {layer : Layer} : layer.hasPathClips = true ↔ layer.ClipsArePaths := by
  match layer with
  | .object .. => simp [Layer.hasPathClips, Layer.ClipsArePaths]
  | .group isIsolated isKnockout space layers look mask =>
    have all : (∀ layer ∈ layers, layer.hasPathClips = true) ↔ ∀ layer ∈ layers, layer.ClipsArePaths :=
      ⟨fun h layer isThere => have := List.sizeOf_lt_of_mem isThere; Layer.hasPathClips_iff.1 (h layer isThere),
        fun h layer isThere => have := List.sizeOf_lt_of_mem isThere; Layer.hasPathClips_iff.2 (h layer isThere)⟩
    simp [Layer.hasPathClips, Layer.ClipsArePaths, all]
termination_by sizeOf layer
decreasing_by all_goals simp; omega

theorem filterMapM_of_some {α β : Type} {f : α → Option α} {g : α → Except FunctionFailure (Option β)} (all : List α)
    (same : ∀ a ∈ all, (f a).elim (.ok none) g = g a) : (all.filterMap f).filterMapM g = all.filterMapM g := by
  induction all with
  | nil => rfl
  | cons a rest ih =>
    have own := same a List.mem_cons_self
    have later := ih fun b isThere => same b (List.mem_cons_of_mem _ isThere)
    cases h : f a with
    | none =>
      simp only [h, Option.elim] at own
      rw [List.filterMap_cons_none h, later, List.filterMapM_cons, ← own]
      cases rest.filterMapM g <;> rfl
    | some b =>
      simp only [h, Option.elim] at own
      rw [List.filterMap_cons_some h, List.filterMapM_cons, List.filterMapM_cons, own, later]

/-- A shape has nothing at a pixel whose row it misses. -/
theorem shapeAt_missed (shape : Placed) (source' : Source) (look : LayerLook) (mask : Option Masking)
    (source : Unit → Except FunctionFailure (Option Sample)) (asPixels : Bool) {x y : Int} (own : ∀ region ∈ look.regions, region.places = [])
    (h : (Layer.object shape source' look mask).missesBand y (y + 1) = true) :
    shapeAt shape look source (middle x y) asPixels = .ok none := by
  have clip (h : look.regions.any (·.missesBand y (y + 1)) = true) : shapeAt shape look source (middle x y) asPixels = .ok none := by
    unfold shapeAt
    simp [clip_missed own h]
  cases shape with
  | fill region =>
    simp only [Layer.missesBand, Bool.or_eq_true] at h
    rcases h with h | h
    · exact clip h
    · unfold shapeAt
      simp [fill_missed h]
  | _ => exact clip (by simpa [Layer.missesBand] using h)

/-- spec 070 FR14: a pixel has of a layer what it has of the part of it in the row of that pixel, and nothing where that part is nothing. -/
theorem element_within (target : Target) (mixing : Mixing) (x y : Int) (layer : Layer) (h : layer.ClipsArePaths) :
    (layer.within? y (y + 1)).elim (.ok none) (element target mixing (middle x y)) = element target mixing (middle x y) layer := by
  match layer with
  | .object shape source look mask =>
    rw [Layer.ClipsArePaths] at h
    rw [Layer.within?]
    by_cases misses : (Layer.object shape source look mask).missesBand y (y + 1) = true
    · rw [ite_eq_left misses, element, shapeAt_missed shape source look mask _ _ h misses]
      rfl
    · rw [ite_eq_right misses]
      simp only [Option.elim]
      rw [element, element, shapeAt_within]
      simp only [inputs_within]
      rfl
  | .group isIsolated isKnockout space layers look mask =>
    rw [Layer.ClipsArePaths] at h
    rw [Layer.within?]
    by_cases misses : (Layer.group isIsolated isKnockout space layers look mask).missesBand y (y + 1) = true
    · rw [ite_eq_left misses, element, clip_missed h.1 (by simpa [Layer.missesBand] using misses)]
      rfl
    · rw [ite_eq_right misses]
      simp only [Option.elim]
      have clip : clipHas target.asPixels (look.within y (y + 1)).regions (middle x y) = clipHas target.asPixels look.regions (middle x y) :=
        clipHas_within target.asPixels look.regions x y
      have own := filterMapM_of_some (f := Layer.within? y (y + 1))
        (g := fun layer => element target (mixing.below isIsolated (target.spaceOf space)) (middle x y) layer) layers fun layer isThere =>
          have := List.sizeOf_lt_of_mem isThere
          element_within target (mixing.below isIsolated (target.spaceOf space)) x y layer (h.2 layer isThere)
      rw [element, element, clip]
      simp only [inputs_within, own]
      rfl
termination_by sizeOf layer
decreasing_by simp; omega

end Render

namespace Page.Sheet

/-! ## A picture -/

/-- What the medium has where nothing is painted: all of its light, and no ink. -/
def medium (sheet : Sheet) : List Rat :=
  let device := sheet.target.device
  List.replicate device.space.size (if device.space.isSubtractive then (0 : Rat) else 1) ++ device.inks.map fun _ => 0

/-- The color of a pixel. -/
def pixelColor (sheet : Sheet) (x y : Int) : Except Stop (List Rat) :=
  (sheet.at sheet.medium (Render.middle x y)).mapError fun
    | .wrong stop => stop
    | _ => .wrong ⟨0, .function⟩

/-- The picture of a sheet whose colors somebody knows. -/
def pictureOf (sheet : Sheet) (row : (y : Nat) → (x : Nat) → Except Stop (List Rat)) : Except Stop Picture := do
  let size := sheet.medium.length
  let bytes ← (List.range sheet.height).foldlM (init := ByteArray.emptyWithCapacity (sheet.width * sheet.height * size)) fun bytes y =>
    let colorAt := row y
    (List.range sheet.width).foldlM (init := bytes) fun bytes x => do
      return (← colorAt x).foldl (fun bytes x => bytes.push (Picture.byteOf x)) bytes
  return { width := sheet.width, height := sheet.height, size, bytes }

/-- The picture of a sheet: each pixel has the color that the sheet has there. -/
def picture (sheet : Sheet) : Except Stop Picture := sheet.pictureOf fun y x => sheet.pixelColor x y

/-- The sheet for one row of pixels: of its layers those that have something there, with the sides that are there. -/
def row (sheet : Sheet) (y : Int) : Sheet := { sheet with layers := sheet.layers.filterMap (Layer.within? y (y + 1)) }

/-- The clips of a sheet are paths. Those of every sheet are that is made of marks; asked once, it needs no proof there. -/
def clipsArePaths (sheet : Sheet) : Bool := sheet.layers.all Layer.hasPathClips

def pictureByRows (sheet : Sheet) : Except Stop Picture :=
  if sheet.clipsArePaths then sheet.pictureOf fun y => let own := sheet.row y; fun x => own.pixelColor x y
  else sheet.pictureOf fun y x => sheet.pixelColor x y

theorem floor_middle (n : Int) : ((n : Rat) + 1 / 2).floor = n := by
  apply Int.le_antisymm
  · exact Int.lt_add_one_iff.mp (Rat.floor_lt_iff.mpr (by grind))
  · exact Rat.le_floor_iff.mpr (by grind)

/-- spec 070 FR14: a row has the same colors by its own sides. -/
theorem row_has_the_same (sheet : Sheet) (h : sheet.clipsArePaths = true) (x y : Int) :
    (sheet.row y).pixelColor x y = sheet.pixelColor x y := by
  have same (medium : List Rat) : (sheet.row y).at medium (Render.middle x y) = sheet.at medium (Render.middle x y) := by
    have isThere : (if sheet.target.asPixels then Render.middle (Render.middle x y).x.floor (Render.middle x y).y.floor
        else Render.middle x y) = Render.middle x y := by
      simp only [Render.middle, floor_middle, ite_self]
    have own (mixing : Mixing) := Render.filterMapM_of_some (f := Layer.within? y (y + 1))
      (g := fun layer => Render.element sheet.target mixing (Render.middle x y) layer) sheet.layers
      fun layer isIn => Render.element_within sheet.target mixing x y layer (Layer.hasPathClips_iff.1 (List.all_eq_true.1 h layer isIn))
    unfold Sheet.at row
    simp only [isThere, Render.pageAt, own]
  exact congrArg (Except.mapError _) (same sheet.medium)

/-- The colors of a row of pixels, for whoever makes something else of them than a picture. -/
def colorsOf (sheet : Sheet) (y x : Nat) : Except Stop (List Rat) := sheet.pixelColor x y

def colorsByRow (sheet : Sheet) (y : Nat) : Nat → Except Stop (List Rat) :=
  if sheet.clipsArePaths then let own := sheet.row y; fun x => own.pixelColor x y else fun x => sheet.pixelColor x y

/-- spec 070 FR14: they are the same by the sides that the row has. -/
@[csimp] theorem colors_by_row : @colorsOf = @colorsByRow := by
  funext sheet y x
  unfold colorsOf colorsByRow
  split
  · rename_i h
    exact (row_has_the_same sheet h x y).symm
  · rfl

/-- spec 070 FR14: a picture is the same row by row. -/
@[csimp] theorem picture_by_rows : @picture = @pictureByRows := by
  funext sheet
  unfold picture pictureByRows
  split
  · rename_i h
    simp only [row_has_the_same sheet h]
  · rfl

end Page.Sheet

end Pdf
