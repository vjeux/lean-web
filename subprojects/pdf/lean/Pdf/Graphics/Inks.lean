import Pdf.Graphics.Layer

/-!
# Inks of their own (ISO 32000-2, 8.6.6.4, 8.6.6.5 and 11.7.3)

A device that prints can have inks with names beside those of its own space. In a group each has a number of its own then (11.7.3:
0x8b43709e, 0x98923c28, 0xcb369f4c), which no conversion changes (0x6b085a1e), while there is one shape and one opacity for all of them
(0x1481b0b7). A color is a list here: first the components of the space in which a group mixes, then how much of each ink.
-/

namespace Pdf

/-- The space that a group mixes its colors in, the nearest ones of CIE around it (11.7.2: 0xa21c1a25, 0x489012ec), and the inks that it
keeps apart. -/
structure Mixing where
  space : ColorSpace
  /-- Spaces of CIE of the groups around, the nearest first. -/
  around : List ColorSpace := []
  inks : List String := []

namespace Mixing

def isOfDevice : ColorSpace → Bool
  | .gray | .rgb | .cmyk => true
  | _ => false

/-- Whether colors are mixed in the four inks of a process, by the space of the device or by a profile for these: `DeviceCMYK` keeps all that it
means then (11.7.2, 0x7bbc39cb; 8.6.5.7: 0x1b992416, 0x6436e112). -/
def isCmyk (mixing : Mixing) : Bool := match mixing.space with
  | .cmyk => true
  | .icc _ _ ranges => ranges.length = 4
  | _ => false

/-- Whether colors are mixed in the space of this profile, so that one of its colors needs no conversion (8.6.5.7, 0x1268296d). -/
def hasProfile (mixing : Mixing) (profile : ByteArray) : Bool := match mixing.space with
  | .icc own _ _ => own == profile
  | _ => false

/-- The space that stands for one of the device in a group that has a space of CIE with as many components, or is below such a one
(0xa0abd537, 0x489012ec). That is only for mixing, and it has all that the space of the device means (`isCmyk`). -/
def standsFor (mixing : Mixing) (space : ColorSpace) : ColorSpace :=
  if isOfDevice space then ((mixing.space :: mixing.around).find? fun other => !isOfDevice other && other.size = space.size).getD space
  else space

/-- The space of a group in another one (11.6.6: 0xa78b1575, 0xb2adaa1a, 0x14a228cd; 11.7.2: 0x0b8a07de, 0x6a6411a1; table 145, 0xf24f2a7b):
its own if it is isolated and has one, and otherwise that around it. -/
def below (mixing : Mixing) (isIsolated : Bool) (space : Option ColorSpace) : Mixing :=
  let around := if isOfDevice mixing.space then mixing.around else mixing.space :: mixing.around
  match isIsolated, space with
  | true, some space => { mixing with space := mixing.standsFor space, around }
  | _, _ => mixing

/-- No light is taken away: a component with this value leaves what is there (11.7.3, 0x9cf9a0f3). -/
def nothing (mixing : Mixing) : List Rat :=
  (List.replicate mixing.space.size (if mixing.space.isSubtractive then 0 else 1)) ++ mixing.inks.map fun _ => 0

/-- The place of an ink by its name: one of the device's own, or one of the four that a space with four components has (8.6.6.5, 0xd2ff23c8;
11.7.3, 0xe722b9fa). -/
def place? (mixing : Mixing) (name : String) : Option Nat :=
  ((mixing.inks.idxOf? name).map (mixing.space.size + ·)) <|>
    if mixing.space.isSubtractive && mixing.space.size = 4 then ["Cyan", "Magenta", "Yellow", "Black"].idxOf? name else none

/-- Do something with the components of the space, and leave the inks. -/
def onProcess (mixing : Mixing) (f : List Rat → Except FunctionFailure (List Rat)) (color : List Rat) : Except FunctionFailure (List Rat) :=
  do return (← f (color.take mixing.space.size)) ++ color.drop mixing.space.size

end Mixing

/-- What is known of a target when a color is converted. -/
structure InkContext where
  device : Device
  place : Place
  mixing : Mixing
  state : ConversionState

namespace InkContext

def converted (context : InkContext) (space : ColorSpace) (color : List Rat) : Except FunctionFailure (List Rat) :=
  context.device.convert context.state context.mixing.space (context.mixing.standsFor space) color

/-- Two colors over each other where the text says only that each is evaluated by itself (`docs/open-points.md`): the light that both let
through. -/
def together (isSubtractive : Bool) (a b : List Rat) : List Rat := (a.zip b).map fun (a, b) => if isSubtractive then union a b else a * b

/-- Whether the device has an ink by its name, so that it is painted with that. A screen has none (8.6.6.5, 0xee96645e). A group that mixes its colors by
a profile for four inks has those four on any other device (11.7.2, 0xa0abd537; `docs/spec-issues/pdf-inks-of-a-group-with-a-profile.md`). -/
def has (context : InkContext) (name : String) : Bool :=
  !context.device.isScreen && (context.device.space.isSubtractive || context.mixing.space matches .icc ..) && (context.mixing.place? name).isSome

/-- A color with names, some of which the device does not have, in a space of the subtype `NChannel` (8.6.6.5: 0xbb3c033e, 0x32648799,
0xc278832a, 0x6cf2e418): each ink that is not there by its own space, the components of a process together by the space of that. All spaces
of a document go this one way, so that an ink looks alike in each (8.6.6.5: 0xa21199ce, 0x19442ce0). -/
def apart (context : InkContext) (names : List String) (color : List Rat) (attributes : Dictionary) : Except FunctionFailure (List Rat) :=
  do
  let mixing := context.mixing
  let isInk := mixing.space.isSubtractive
  let blank := mixing.nothing.take mixing.space.size
  let inks ← (Inks.read context.place [] attributes).mapError .wrong
  let named := names.zip color
  let missing := named.filter fun (name, _) => name != "None" && !context.has name
  let (space, parts) : ColorSpace × List String := inks.process.getD (.cmyk, ["Cyan", "Magenta", "Yellow", "Black"])
  let ofProcess ← if missing.any fun (name, _) => parts.contains name then
      context.converted space (parts.map fun part => (missing.lookup part).getD (if space.isSubtractive then 0 else 1))
    else pure blank
  missing.foldlM (init := ofProcess) fun before (name, tint) => do
    if parts.contains name then return before
    let some space := inks.colorants.lookup name | throw .undefinedResult
    return together isInk before (← context.converted space [tint])

/-- The color of an object in a group, and the places of the inks that it names, if it paints these themselves (8.6.6.4: 0xc21f7d10,
0x525ba61e, 0xfe17f9f3, 0xacfff504, 0xc4544000, 0xe9b18d98; 8.6.6.5: 0x7326cc03, 0x85963cbc, 0x94a7197c, 0xc1bb76c7, 0x7e35e5f9, 0x9e705f9c;
11.7.3: 0x621f7b82, 0x0890fb50). On a screen that never happens, but the inks of an `NChannel` space are taken one by one there, too
(0x32648799). -/
def colorOf (context : InkContext) (space : ColorSpace) (color : List Rat) : Except FunctionFailure (List Rat × Option (List Nat)) := do
  let mixing := context.mixing
  let (space, color) := space.unindexed color
  let plain : Except FunctionFailure (List Rat × Option (List Nat)) := do
    return ((← context.converted space color) ++ mixing.inks.map fun _ => 0, none)
  let direct (names : List String) (first : List Rat) : List Rat × Option (List Nat) :=
    let places := (names.zip color).filterMap fun (name, tint) => (mixing.place? name).map (·, tint)
    (first.mapIdx fun i x => (places.lookup i).getD x, some (places.map (·.1)))
  match space with
  | .separation "All" .. =>
    if context.device.isScreen then plain
    else
      let tint := color.headD 0
      return ((List.range mixing.space.size).map (fun _ => if mixing.space.isSubtractive then tint else 1 - tint)
          ++ mixing.inks.map fun _ => tint, some (List.range (mixing.space.size + mixing.inks.length)))
  | .separation name .. => if context.has name then return direct [name] mixing.nothing else plain
  | .deviceN names _ _ attributes =>
    -- On a screen both viewers take its tint transformation, whatever its inks are and its subtype is (`docs/spec-issues/pdf-inks-none-and-all.md`).
    if context.device.isScreen then plain
    else if names.all fun name => name == "None" || context.has name then return direct names mixing.nothing
    else if attributes.lookup "Subtype" == some (.name "NChannel") then
      let own := (← context.apart names color attributes) ++ mixing.inks.map fun _ => 0
      return if names.any context.has then direct names own else (own, none)
    else plain
  | _ => plain

end InkContext

/-! ## Blending with inks (11.7.4) -/

/-- How a color comes onto what is below it: the mode for the components of the space, and for inks the same if it leaves white as it is, or
else the plain one (11.7.4.2: 0x62a602e5, 0x7da044b3, 0x67d1d09d, 0xc49b43df). -/
def blendingWith (mixing : Mixing) (mode : BlendMode) : Blending := fun b s =>
  let n := mixing.space.size
  mode.blend mixing.space.isSubtractive (b.take n) (s.take n) ++ (if mode.preservesWhite then mode
    else .normal).blend true (b.drop n) (s.drop n)

/-- The function that leaves inks as they are where an object overprints (11.7.4.3: 0xc522d57a, 0x5ad4fbc1): `overprinted` for amounts of
ink, for each component. -/
def overprinting (mixing : Mixing) (inking : Inking) (mode : Int) : Blending := fun b s =>
  let n := mixing.space.size
  (b.zip s).mapIdx fun i (b, s) =>
    let isInk := n ≤ i || mixing.space.isSubtractive
    let turned (x : Rat) := if isInk then x else 1 - x
    turned (overprinted inking true mode mixing.isCmyk (i < n) i (turned b) (turned s))

/-- spec 070 FR13: with `Darken` an ink that a color says nothing of stays as it is on something opaque (11.7.4.2: 0x273f9eac,
0x8d292edb). -/
theorem darken_leaves_white (b : Rat) (h : b ≤ 1) : BlendMode.darken.component b 1 = b := by simp only [BlendMode.component]; grind

end Pdf
