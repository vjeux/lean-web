import Pdf.Graphics.Cutting
import Pdf.Graphics.Inks

/-!
# The color of a page at a point (ISO 32000-2, 11.6, 11.7 and 10.7.4)

Every object of a page says at each point which color, shape and opacity it has (11.6.4.2, 0x680db4b3), and the groups that it is in say how
these come together. A screen has no inks, so an ink with a name is a color of its other space there (11.7.3: 0x54acb9c0, 0xc56ecf07,
0xa71d1142, 0xbbaf413a; 8.6.6.4: 0xc9e66651, 0x1d3c7850).
-/

namespace Pdf

open Raster (Point Transform FillRule)

/-- What a page is painted for. -/
structure Target where
  device : Device
  place : Place
  limits : Limits := {}
  /-- Whether not the color of a point is asked for but that of the pixel around it, as the text itself turns shapes into pixels
  (`Render.touches`). -/
  asPixels : Bool := false
  /-- Who shows it. -/
  profile : Profile := .standard

/-- The space in which a page wants its colors mixed. On a screen both viewers mix them in the space of that, whatever a page says
(`docs/spec-issues/pdf-blending-space-of-a-group.md`). -/
def Target.spaceOfPage (target : Target) (space : Option ColorSpace) : Option ColorSpace := if target.device.isScreen then none else space

/-- The same for a group. One with a gray space does become gray in Firefox's viewer, in a way of its own (`Target.turnsGray`), so it does by the text. -/
def Target.spaceOf (target : Target) (space : Option ColorSpace) : Option ColorSpace :=
  if !target.device.isScreen || target.profile = .standard && space.any (·.size = 1) then space else none

/-- Whether a group turns gray as a whole, and begins with nothing: in Firefox's viewer one whose space has a single component. -/
def Target.turnsGray (target : Target) (space : Option ColorSpace) : Bool :=
  target.device.isScreen && target.profile = .firefox && space.any (·.size = 1)

/-- The gray of such a group: how bright Firefox's viewer finds red, green and blue, which is what ITU-R BT.709 says of light. -/
def brightnessInFirefox : List Rat → Rat
  | [r, g, b] => 2126 / 10000 * r + 7152 / 10000 * g + 722 / 10000 * b
  | color => color.headD 0

/-- What a conversion of colors depends on (11.7.5.3: 0x5ce24210, 0xdc015d43, 0x72bc0c4c, 0xcb6cbe7c; 11.4.5, 0xe96d364f; 11.6.6,
0xdbcb011f). -/
def LayerLook.conversion (look : LayerLook) : ConversionState :=
  { intent := look.intent, blackPoint := blackPointCompensation look.blackPoint look.intent
    blackGeneration := look.blackTone, undercolorRemoval := look.undercolorTone }

/-! ## What an object has at a point -/

/-- The color, the shape and the opacity that an object has at a point. -/
structure Sample where
  space : ColorSpace
  color : List Rat
  /-- The color is one of the group already, with the inks of the device: that of a pattern. -/
  mixed : Bool := false
  /-- How it is to come out, where that isn't the look's to say: that of a shading pattern (11.6.7: 0x95f83304, 0x6a009b34, 0x966796f3; table 75:
  0xb31d7a54, 0xdd3a19e4). -/
  conversion : Option (Intent × Option Bool) := none
  shape : Rat := 1
  alpha : Rat := 1
  /-- What the cell of a tiling pattern has there if it is a group that isn't isolated: its objects meet what is below them (11.6.7). -/
  parts : List Element := []

namespace Render


/-! ### Pixels (10.7) -/

/-- The middle of a pixel, which is the one place of it that an image is asked for (10.7.4: 0x08b679dc, 0x6222d586, 0x7c4d9379). -/
def middle (i j : Int) : Point := ⟨(i : Rat) + 1 / 2, (j : Rat) + 1 / 2⟩

/-- The pixel around its middle (0x5111db73). In the cell of a pattern it can lie anywhere. -/
def pixelAround (p : Point) : Rectangle := ⟨p.x - 1 / 2, p.y - 1 / 2, p.x + 1 / 2, p.y + 1 / 2⟩

/-- Places in the pixel around `p`, one in each part that straight sides cut it into: a region that they bound has the whole of such a part
or nothing of it. Between two heights where a side begins or ends, meets another one or leaves the pixel, they are always in the same order.
-/
def placesIn (sides : List Raster.Side) (p : Point) : List Point :=
  let pixel := pixelAround p
  (between pixel.bottom pixel.top (Raster.heights sides pixel.left pixel.right)).flatMap fun (above, below) =>
    let y := (above + below) / 2
    (between pixel.left pixel.right ((Raster.crossed sides y).map (·.xAt y))).map fun (a, b) => ⟨(a + b) / 2, y⟩
where
  between (low high : Rat) (cuts : List Rat) : List (Rat × Rat) :=
    let all := low :: Raster.cutsWithin cuts low high ++ [high]
    (all.zip (all.drop 1)).filter fun (a, b) => a < b

theorem middle_of_between {low high : Rat} (h : low < high) {cuts : List Rat} {part : Rat × Rat} (isIn : part ∈ placesIn.between low high cuts) :
    low < (part.1 + part.2) / 2 ∧ (part.1 + part.2) / 2 < high := by
  simp only [placesIn.between, List.mem_filter, decide_eq_true_eq] at isIn
  obtain ⟨isIn, less⟩ := isIn
  have ends := List.of_mem_zip (a := part.1) (b := part.2) isIn
  have bounds : ∀ c ∈ low :: Raster.cutsWithin cuts low high ++ [high], low ≤ c ∧ c ≤ high := by
    intro c hc
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false, Raster.mem_cutsWithin] at hc
    grind
  have := bounds part.1 ends.1
  have := bounds part.2 (List.mem_of_mem_drop ends.2)
  constructor <;> grind

/-- The places in a pixel are in it, and not on its edges. -/
theorem placesIn_inside {sides : List Raster.Side} {p q : Point} (h : q ∈ placesIn sides p) :
    ((pixelAround p).left < q.x ∧ q.x < (pixelAround p).right) ∧ (pixelAround p).bottom < q.y ∧ q.y < (pixelAround p).top := by
  simp only [placesIn, List.mem_flatMap, List.mem_map] at h
  obtain ⟨row, hrow, column, hcolumn, rfl⟩ := h
  exact ⟨middle_of_between (by simp only [pixelAround]; grind) hcolumn, middle_of_between (by simp only [pixelAround]; grind) hrow⟩

/-- Whether the pixel around `p` has something of what some regions with straight sides have together, be it ever so little (10.7.4:
0x51e76892, 0xe0afaeb4, 0x989c9f69; 10.7.1, 0xba9f4942). Pixels and shapes have the sides that `floor` leads to and not the others
(0x32be3ac1, 0xaf1ab557), so what both have is an area or nothing. -/
def touches (regions : List (FillRule × List Raster.Side)) (p : Point) : Bool :=
  let pixel := pixelAround p
  let regions := regions.map fun (rule, sides) => (rule, Raster.sidesWithin sides pixel.bottom pixel.top)
  (placesIn (regions.flatMap (·.2)) p).any fun q => regions.all fun (rule, sides) => rule.fills (Raster.winding sides q.x q.y)

/-- Whether the pixel around `p` has something of what some regions have together. One that has nothing of the box around one of them has
nothing. -/
def touchesAll (regions : List Region) (p : Point) : Bool :=
  regions.all (!·.misses (pixelAround p)) && touches (regions.map fun region => (region.rule, region.sides)) p

/-- spec 070 FR14: which pixels some paths touch together is decided by their sides alone: their boxes take nothing away. -/
theorem touchesAll_by_sides (regions : List Region) (h : ∀ region ∈ regions, region.IsOfPath) (p : Point) :
    touchesAll regions p = touches (regions.map fun region => (region.rule, region.sides)) p := by
  unfold touchesAll
  cases all : regions.all (!·.misses (pixelAround p)) with
  | true => rfl
  | false =>
    obtain ⟨region, isThere, misses⟩ : ∃ region ∈ regions, region.misses (pixelAround p) = true := by simpa using all
    symm
    simp only [Bool.false_and, touches, List.any_eq_false, Bool.not_eq_true, List.all_eq_false]
    intro q hq
    obtain ⟨⟨x1, x2⟩, y1, y2⟩ := placesIn_inside hq
    refine ⟨(region.rule, Raster.sidesWithin region.sides (pixelAround p).bottom (pixelAround p).top),
      List.mem_map.2 ⟨(region.rule, region.sides), List.mem_map.2 ⟨region, isThere, rfl⟩, rfl⟩, ?_⟩
    obtain ⟨path, sides, box⟩ := h region isThere
    have outside : (boxAround (pointsIn path)).has q = false := by
      rw [← box]
      simp only [Region.misses, Bool.or_eq_true, decide_eq_true_eq] at misses
      simp only [Raster.Box.has]
      grind
    rw [Raster.winding_sidesWithin _ y1 y2, sides, winding_outside path outside, FillRule.fills_zero]

/-- The square of how far a point is from a polygon that bends nowhere inwards, 0 for a point in it. -/
def squaredDistance (corners : List Point) (p : Point) : Rat :=
  let pairs := corners.zip (corners.drop 1 ++ corners.take 1)
  let sides := pairs.map fun (a, b) => Stroke.cross (Stroke.minus b a) (Stroke.minus p a)
  if sides.all (0 ≤ ·) || sides.all (· ≤ 0) then 0
  else (pairs.map fun (a, b) =>
    let (d, v) := (Stroke.minus b a, Stroke.minus p a)
    let along := if Stroke.dot d d = 0 then 0 else max 0 (min 1 (Stroke.dot v d / Stroke.dot d d))
    let w := Stroke.minus v ⟨along * d.x, along * d.y⟩
    Stroke.dot w w).min?.getD 0

/-- Whether a subpath of nothing but one place has the pixel around `p` (8.5.3.3.1, 0x7352efc7). -/
def placeTouches (region : Region) (p : Point) : Bool :=
  let pixel := pixelAround p
  region.places.any fun q => pixel.left ≤ q.x && q.x < pixel.right && pixel.bottom ≤ q.y && q.y < pixel.top

/-- Whether a filled path has something of the pixel around `p`. -/
def fillTouches (region : Region) (p : Point) : Bool := touchesAll [region] p || placeTouches region p

/-- The same for a stroke (10.7.4, 0xc9e7bd86), by the pieces that it is made of. -/
def strokeTouches (stroked : Stroked) (p : Point) : Bool :=
  let (polygons, disks) := stroked.pieces.get
  polygons.any (fun polygon => touchesAll [polygon] p) || !disks.isEmpty &&
    let own := (pixelAround p).corners.map stroked.back.apply
    let isNear (corners : List Point) (center : Point) : Bool := squaredDistance corners center < (stroked.pen.width / 2) ^ 2
    disks.any fun (center, ahead) => isNear own center && (ahead.isEmpty ||
      let own := ahead.foldl (fun own way => Cutting.clipped (.ahead center way) own) own
      !Cutting.isFlat own && isNear own center)

/-- Whether a clip has a point, or something of the pixel around it (0x0dc56b9d): a clip of several paths is what they have together, and one that has
the pixel for a place takes nothing of it away. -/
def clipHas (asPixels : Bool) (clip : List Region) (p : Point) : Bool :=
  if asPixels then let left := clip.filter (!placeTouches · p); left.isEmpty || touchesAll left p else clip.all (·.has p)

/-- The sample of an object at a point of the device, or nothing where it does not reach (11.6.4.2: 0xd9f53942, 0x7ab5619d, 0x9aabe40e,
0xbff75654; 8.5.4, 0xbd1e0828; 11.6.2). `source` has the color for shapes that have none. With `asPixels` it is that of the pixel around the
point, and both the clip and the shape have to touch it (10.7.4, 0x673e287c). -/
def shapeAt (shape : Placed) (look : LayerLook) (source : Unit → Except FunctionFailure (Option Sample)) (p : Point) (asPixels : Bool := false)
    : Except FunctionFailure (Option Sample) :=
  if !clipHas asPixels look.regions p then .ok none
  else match shape with
    | .fill region => if (if asPixels then fillTouches region p else region.has p) then source () else .ok none
    | .stroke none => .ok none
    | .stroke (some stroked) => if (if asPixels then strokeTouches stroked p else stroked.has p) then source () else .ok none
    | .stencil stencil matrix => match (Matrix.inverse? matrix).bind fun back => Image.sampleAt? stencil.samples (back.apply p) with
      | some (x, y) => if stencil.paints x y then source () else .ok none
      | none => .ok none
    | .image image matrix => match (Matrix.inverse? matrix).bind fun back => image.at? (back.apply p) with
      | some (color, part) =>
        -- 11.6.5.2, 0x13d5234f; table 144
        let (space, color) := match image.space, image.soft.bind (·.matte) with
          | .indexed base _ table, some matte => (base, withoutMatte base matte part (base.entryAt table ((color.headD 0).floor.toNat)))
          | space, some matte => (space, withoutMatte space matte part color)
          | space, none => (space, color)
        .ok (some (if look.alphaIsShape then { space, color, shape := part, alpha := part } else { space, color, alpha := part }))
      | none => .ok none
    | .shading shading matrix => match (Matrix.inverse? matrix).map (·.apply p) with
      | some q => (shading.colorAt? q).map (·.map fun color => { space := shading.space, color })
      | none => .ok none

/-- The color of a sample in its group, and which inks it says something of (table 146): these alone get it where the object overprints. -/
def inkingOf (target : Target) (mixing : Mixing) (look : LayerLook) (source : Source) (sample : Sample)
    : Except FunctionFailure (List Rat × Inking) := do
  let state := match sample.conversion with
    | some (intent, blackPoint) => { look.conversion with intent, blackPoint }
    | none => look.conversion
  let inkContext : InkContext := { device := target.device, place := target.place, mixing, state }
  let (color, named) ← match sample.mixed with
    | true => pure (sample.color, none)
    | false => inkContext.colorOf sample.space sample.color
  return (color, match named, sample.space, source with
    | some places, _, _ => .spots places
    | none, .cmyk, .color .. => .directCmyk
    -- 8.6.7, 0x3050b1f3; 8.6.5.7, 0x1b992416: a color of the group's own profile is not converted either.
    | none, .icc profile _ _, .color .. => if mixing.isCmyk && mixing.hasProfile profile then .directCmyk else .process
    | none, _, _ => .process)

/-- The color of a shading pattern at a place of its space: its own, or the one behind it (`Shading.behind?`). Chromium's viewer adds the light of a patch to
that of the color behind it. -/
def patternAt (target : Target) (shading : Shading) (q : Point) : Except FunctionFailure (Option Sample) := do
  let behind := shading.behind? target.device.isScreen target.profile q
  let isAdded := target.device.isScreen && target.profile = .chromium && shading.shape matches .patches _
  match ← shading.colorAt? q, behind with
  | some color, some behind =>
    if !isAdded then return some { space := shading.space, color }
    let light (color : List Rat) := target.device.convert {} .rgb shading.space color
    return some { space := .rgb, color := ((← light color).zip (← light behind)).map fun (a, b) => min 1 (a + b) }
  | color, behind => return (color <|> behind).map fun color => { space := shading.space, color }

/-- What a soft mask asks of its group, with the color behind that in the space where the colors are mixed. On a screen that isn't the one that the
group says. -/
def backdropIn (target : Target) (own : ColorSpace) (space : Option ColorSpace) (kind : MaskKind) : Except FunctionFailure MaskKind :=
  match kind, space with
  | .luminosity color, some space => if target.device.isScreen then (target.device.convert {} own space color).map .luminosity else .ok kind
  | _, _ => .ok kind

mutual

/-- What a layer is in its group at a point (11.4), as an element with its colors in the space of that group (11.6.6, 0x7d2145b0; 11.7.2:
0x7ee8c83f, 0xc2c38a3e, 0x177e1c52, 0x74b8fecf; 11.3.4: 0x2209c695, 0x0015734e; 11.6.3, 0x490ea05d), or nothing where it does not reach. -/
def element (target : Target) (mixing : Mixing) (p : Point) : Layer → Except FunctionFailure (Option Element)
  | .object shape source look mask => do
    let some sample ← shapeAt shape look (fun _ => colorOf target mixing p source) p target.asPixels | return none
    let (color, inking) ← inkingOf target mixing look source sample
    let inputs ← inputs target mixing p look mask
    let painted (inputs : Inputs) : Element :=
      if sample.parts.isEmpty then .object color sample.shape sample.alpha inputs else .group false false Except.ok Except.ok sample.parts inputs
    if look.overprint && target.device.supportsOverprint then
      let blending := overprinting mixing inking look.overprintMode
      if look.blend = .normal then return some (painted { inputs with blending })
      -- 11.7.4.3: 0x0268b678, 0xb0626436
      else return some (.group false false Except.ok Except.ok [painted { blending }] inputs)
    else return some (painted inputs)
  | .group isIsolated isKnockout space layers look mask => do
    if !clipHas target.asPixels look.regions p then return none
    let isGray := target.turnsGray space
    let space := target.spaceOf space
    let own := mixing.below isIsolated space
    let elements ← layers.filterMapM fun layer => element target own p layer
    -- A group is nothing where nothing of it is (`Pile.add_of_nothing`).
    if elements.isEmpty then return none
    let state := look.conversion
    -- Between two spaces that are the same nothing is done.
    let into := mixing.onProcess (target.device.convert state own.space mixing.space)
    let out := own.onProcess (target.device.convert state mixing.space own.space)
    let isOther := isIsolated && space.isSome
    let grayed (color : List Rat) : Except FunctionFailure (List Rat) := let gray := brightnessInFirefox color; .ok (color.map fun _ => gray)
    return some (.group (isIsolated || isGray) isKnockout (if isOther then into else Except.ok)
      (if isGray then grayed else if isOther then out else Except.ok) elements (← inputs target mixing p look mask))
termination_by layer => sizeOf layer

/-- The color that an object is painted with at a point: one for all points, or that of a pattern, which is a group by itself (11.6.7:
0x1eb010bf, 0x8aaa5608; 11.6.4.2, 0x5b879f91; 8.6.6.2, 0xe80c4cd1). -/
def colorOf (target : Target) (mixing : Mixing) (p : Point) : Source → Except FunctionFailure (Option Sample)
  | .color space color => .ok (some { space, color })
  | .own => .ok none
  -- 11.6.7, 0x09918fa8
  | .shading shading matrix intent blackPoint => match (Matrix.inverse? matrix).map (·.apply p) with
    | none => .ok none
    | some q => do
      let sample ← patternAt target shading q
      return sample.map fun sample => { sample with conversion := some (intent, blackPointCompensation blackPoint intent) }
  | .tiling cell matrix layers isAlone => match Matrix.inverse? matrix with
    | none => .ok none
    | some back => do
      let q := back.apply p
      -- The cells that can have the point: it is moved back by the place of each, and the cell at the origin is asked.
      let cells := Pattern.cellsIn cell ⟨q.x, q.y, q.x, q.y⟩
      let elements ← cells.flatMapM fun at' =>
        layers.filterMapM fun layer => element target mixing (matrix.apply ⟨q.x - at'.x, q.y - at'.y⟩) layer
      let result ← composite mixing.nothing 0 true false elements
      return if result.shape = 0 then none else some { space := mixing.space, color := result.color, mixed := true, shape := result.shape
                                                       alpha := result.alpha, parts := if isAlone then [] else elements }
termination_by source => sizeOf source

/-- What the state gives to the shape and the opacity of an object (11.6.4, 0xd8327077; 11.6.2, 0x3bd53236), with
its blend mode for the colors of the group (11.7.4.2, 0x67d1d09d). -/
def inputs (target : Target) (mixing : Mixing) (p : Point) (look : LayerLook) (mask : Option Masking) : Except FunctionFailure Inputs := do
  let value ← match mask with
    | some mask => maskAt target mixing p mask
    | none => pure 1
  let blending := blendingWith mixing look.blend
  return if look.alphaIsShape then { maskShape := value, constantShape := look.alpha, blending }
    else { maskOpacity := value, constantOpacity := look.alpha, blending }
termination_by sizeOf mask

/-- The value of a soft mask at a point (11.6.5.1: 0x477e1cdf, 0x9dfa0d51, 0xf13bffb9; 11.5.2, 0x8ea7c312; 11.5.3, 0x694e4532; table 142,
0xe4008244). No ink of its own is in it (0x6fc7b6ea, 0xb6507ac7; 11.7.3, 0x9f824f9f). -/
def maskAt (target : Target) (mixing : Mixing) (p : Point) : Masking → Except FunctionFailure Rat
  | .mk kind space isIsolated isKnockout layers transfer => do
    let own : Mixing := match target.spaceOf space with
      | some space => { space := mixing.standsFor space, around := mixing.around }
      | none => { mixing with inks := [] }
    let kind ← backdropIn target own.space space kind
    let elements ← layers.filterMapM fun layer => element target own p layer
    let bright (color : List Rat) : Except FunctionFailure Rat :=
      if target.turnsGray space then .ok (brightnessInFirefox color) else target.device.brightness own.space (color.take own.space.size)
    let value ← maskValue kind bright isIsolated isKnockout elements
    match transfer with
    | some function => return ColorSpace.unit.clip (← function.single value)
    | none => return ColorSpace.unit.clip value
termination_by mask => sizeOf mask

end

/-- The color of a page at a point, in the space of the device (11.4.7: 0xfb14e2bc, 0xfbf624a5, 0x94ecf99f, 0xc70f83f3; 11.6.6, 0xb4255f9b;
11.7.5.3, 0xd2c53ff9): its colors are mixed in the space that the page says, or in that of the device, and the result is put on the color of
the paper or the screen (0x6d6499ad, 0x433f5124). All that is on a page is one group (0xefc2f38c), which is isolated there, whatever it says
itself (0x268d612b; table 145: 0x1c115343, 0x80bda570, 0xf6ef6f6c). The inks of the device stay beside it. On a screen no viewer takes the page for a
knockout group (`docs/spec-issues/pdf-blending-space-of-a-group.md`). -/
def pageAt (target : Target) (medium : List Rat) (isKnockout : Bool) (space : Option ColorSpace) (layers : List Layer) (p : Point)
    : Except FunctionFailure (List Rat) := do
  let mixing : Mixing := { space := (target.spaceOfPage space).getD target.device.space, inks := target.device.inks }
  let elements ← layers.filterMapM fun layer => element target mixing p layer
  let page ← composite mixing.nothing 0 true (isKnockout && !target.device.isScreen) elements
  let n := mixing.space.size
  let color := (← target.device.convert {} target.device.space mixing.space (page.color.take n)) ++ page.color.drop n
  return onMedium medium color page.alpha

end Render

end Pdf
