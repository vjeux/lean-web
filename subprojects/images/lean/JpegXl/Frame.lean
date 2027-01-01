import JpegXl.Header

/-!
# The header of a frame and its sections (ISO/IEC 18181-1, annex F and J.1)
-/

namespace JpegXl

/-- `RestorationFilter` (Table J.1). -/
structure Restoration where
  hasGabor : Bool := true
  /-- The two weights of each channel. -/
  gabor : Array (Float × Float) := #[(Gen.restoration.gab_x_weight1, Gen.restoration.gab_x_weight2), (Gen.restoration.gab_y_weight1, Gen.restoration.gab_y_weight2),
    (Gen.restoration.gab_b_weight1, Gen.restoration.gab_b_weight2)]
  /-- How often the edge-preserving filter runs. -/
  rounds : Nat := 2
  sharpness : Array Float := (Array.range 8).map fun i => Float.ofNat i / 7
  scales : Array Float := #[40.0, 5.0, 3.5]
  quantFactor : Float := Gen.restoration.epf_quant_mul
  firstScale : Float := Gen.restoration.epf_pass0_sigma_scale
  lastScale : Float := Gen.restoration.epf_pass2_sigma_scale
  borderFactor : Float := Gen.restoration.epf_border_sad_mul
  sigma : Float := Gen.restoration.epf_sigma_for_modular
deriving Repr, Inhabited

def Restoration.read (isModular : Bool) : M Restoration := do
  if ← bool then return {}
  let mut own : Restoration := { hasGabor := ← bool }
  if own.hasGabor then
    if ← bool then own := { own with gabor := ← many 3 do return (← f16, ← f16) }
  own := { own with rounds := ← u 2 }
  if own.rounds ≠ 0 then
    if !isModular then
      if ← bool then own := { own with sharpness := ← many 8 f16 }
    if ← bool then
      own := { own with scales := ← many 3 f16 }
      skip 32
    if ← bool then
      if !isModular then own := { own with quantFactor := ← f16 }
      own := { own with firstScale := ← f16, lastScale := ← f16, borderFactor := ← f16 }
    if isModular then own := { own with sigma := ← f16 }
  extensions
  return own

/-- `Passes` (Table F.6). -/
structure Passes where
  count : Nat := 1
  /-- By how many bits the numbers of each pass are shifted; those of the last one aren't. -/
  shifts : Array Nat := #[]
  /-- For how much smaller an image each pass is enough: the factor, and the pass. -/
  enough : Array (Nat × Nat) := #[]
deriving Repr, Inhabited

def Passes.read : M Passes := do
  let count ← u32 (.value 1) (.value 2) (.value 3) (.bits 3 4)
  if count = 1 then return {}
  let steps ← u32 (.value 0) (.value 1) (.value 2) (.bits 1 3)
  must "F.2" (steps < count)
  let shifts ← many (count - 1) (u 2)
  let factors ← many steps (u32 (.value 1) (.value 2) (.value 4) (.value 8))
  let last ← many steps (u32 (.value 0) (.value 1) (.value 2) (.bits 3))
  let enough := factors.zip last
  must "F.2" (last.all (· < count) && (List.range (steps - 1)).all fun i => factors.getD (i + 1) 0 < factors.getD i 0 && last.getD i 0 < last.getD (i + 1) 0)
  return { count, shifts, enough }

/-- The shift of a pass (F.2). -/
def Passes.shift (own : Passes) (pass : Nat) : Nat := own.shifts.getD pass 0

/-- What each pass has of the channels: from one number of halvings to another (G.4.2). A pass can be the last one for two sizes, for one that the header says and as the last of all for the whole (F.2): then it has all that the finer one asks for. -/
def Passes.ranges (own : Passes) : Array (Nat × Nat) := ((List.range own.count).foldl (init := ((#[] : Array (Nat × Nat)), 3)) fun (all, most) p =>
  let steps := (own.enough.push (1, own.count - 1)).filter (·.2 = p)
  let least := steps.foldl (fun least (factor, _) => min least (Nat.log2 factor)) most
  (all.push (least, most), least)).1

/-- How a frame is laid on what was there (Table F.7): 0 in its place, 1 added, 2 over it, 3 added by its transparency, 4 multiplied. -/
structure Blending where
  mode : Nat := 0
  alpha : Nat := 0
  isClamped : Bool := false
  source : Nat := 0
deriving Repr, DecidableEq, Inhabited

def Blending.read (hasExtra isFull : Bool) : M Blending := do
  let mode ← u32 (.value 0) (.value 1) (.value 2) (.bits 2 3)
  must "F.2" (mode ≤ 4)
  let alpha ← if hasExtra && (mode = 2 || mode = 3) then u32 (.value 0) (.value 1) (.value 2) (.bits 3 3) else pure 0
  -- The table asks for an extra channel also where samples are multiplied. The suite of part 3 has a file without one that says it (docs/spec-issues).
  let isClamped ← if hasExtra && (mode = 2 || mode = 3) || mode = 4 then bool else pure false
  let source ← if isFull && mode = 0 then pure 0 else u 2
  return { mode, alpha, isClamped, source }

/-- The sort of a frame (Table F.3). -/
inductive Sort_ where
  | regular
  | lowFrequency
  | reference
  | skipProgressive
deriving Repr, DecidableEq, Inhabited

/-- `FrameHeader` (Table F.2). -/
structure Header where
  type : Sort_ := .regular
  isModular : Bool := false
  flags : Nat := 0
  isYcbcr : Bool := false
  /-- 0 to 3 for each channel, for no subsampling, both ways, across and down. -/
  chroma : Array Nat := #[0, 0, 0]
  upsampling : Nat := 1
  extraUpsampling : Array Nat := #[]
  groupShift : Nat := 1
  xScale : Nat := 2
  bScale : Nat := 2
  passes : Passes := {}
  level : Nat := 0
  hasCrop : Bool := false
  x0 : Int := 0
  y0 : Int := 0
  /-- The size of the frame. -/
  width : Nat := 0
  height : Nat := 0
  blending : Blending := {}
  extraBlending : Array Blending := #[]
  duration : Nat := 0
  time : Nat := 0
  isLast : Bool := true
  saveAs : Nat := 0
  isSavedEarly : Bool := false
  name : String := ""
  restoration : Restoration := {}
deriving Repr, Inhabited

namespace Header

def hasNoise (own : Header) : Bool := own.flags.testBit 0
def hasPatches (own : Header) : Bool := own.flags.testBit 1
def hasSplines (own : Header) : Bool := own.flags.testBit 4
def usesLowFrequencyFrame (own : Header) : Bool := own.flags.testBit 5
def skipsSmoothing (own : Header) : Bool := own.flags.testBit 7

/-- `normal_frame` (F.2) -/
def isShown (own : Header) : Bool := own.type = .regular || own.type = .skipProgressive

/-- `full_frame` (F.2): whether it covers the image. -/
def isFull (own : Header) (image : Image) : Bool :=
  !own.hasCrop || (own.x0 ≤ 0 && own.y0 ≤ 0 && image.size.width ≤ own.x0 + own.width && image.size.height ≤ own.y0 + own.height)

/-- `resets_canvas` -/
def resets (own : Header) (image : Image) : Bool := own.isFull image && own.blending.mode = 0

/-- `can_reference` -/
def canReference (own : Header) : Bool := !own.isLast && (own.duration = 0 || own.saveAs ≠ 0) && own.type ≠ .lowFrequency

def read (image : Image) : M Header := do
  let extra := image.extra.size
  let one : Header := {
    extraUpsampling := .replicate extra 1, extraBlending := .replicate extra {}, width := image.size.width, height := image.size.height
    xScale := if image.isXyb then 3 else 2 }
  -- How much smaller a channel is by both of its factors together holds for all frames, and the one in front of them holds in each.
  let areKept (own : Header) : Bool := (List.range extra).all fun i => own.extraUpsampling.getD i 1 <<< (image.extra.getD i default).shift ≤ 64
  if ← bool then
    must "F.2" (areKept one)
    return one
  let mut own := one
  let type ← u 2
  let sorts : Array Sort_ := #[.regular, .lowFrequency, .reference, .skipProgressive]
  own := { own with type := sorts.getD type .regular, isModular := ← bool }
  own := { own with flags := ← u64 }
  if !image.isXyb then own := { own with isYcbcr := ← bool }
  if own.isYcbcr && !own.usesLowFrequencyFrame then own := { own with chroma := ← many 3 (u 2) }
  if !own.usesLowFrequencyFrame then
    let factor := u32 (.value 1) (.value 2) (.value 4) (.value 8)
    own := { own with upsampling := ← factor, extraUpsampling := ← many extra factor }
    must "F.2" ((List.range extra).all fun i => own.upsampling ≤ own.extraUpsampling.getD i 1 <<< (image.extra.getD i default).shift)
  must "F.2" (areKept own)
  own := { own with groupShift := ← if own.isModular then u 2 else pure 1 }
  must "D.3.6" (image.extra.all fun one => 1 <<< one.shift ≤ 128 <<< own.groupShift)
  own := { own with xScale := 2 }
  if image.isXyb && !own.isModular then own := { own with xScale := ← u 3, bScale := ← u 3 }
  if own.type ≠ .reference then own := { own with passes := ← Passes.read }
  if own.type = .lowFrequency then own := { own with level := 1 + (← u 2) }
  else own := { own with hasCrop := ← bool }
  if own.hasCrop then
    let one := u32 (.bits 8) (.bits 11 256) (.bits 14 2304) (.bits 30 18688)
    if own.type ≠ .reference then own := { own with x0 := signed (← one), y0 := signed (← one) }
    own := { own with width := ← one, height := ← one }
    must "F.2" (0 < own.width && 0 < own.height)
  let isFull := own.isFull image
  if own.isShown then
    let blending ← Blending.read (0 < extra) isFull
    must "F.2" (extra = 0 || blending.alpha < extra)
    own := { own with blending, extraBlending := ← many extra (Blending.read true isFull) }
    must "F.2" (own.extraBlending.all (·.alpha < extra))
    if let some animation := image.animation? then
      own := { own with duration := ← u32 (.value 0) (.value 1) (.bits 8) (.bits 32) }
      if animation.hasTimes then own := { own with time := ← u 32 }
    own := { own with isLast := ← bool }
  else own := { own with isLast := false }
  if own.type ≠ .lowFrequency && !own.isLast then own := { own with saveAs := ← u 2 }
  own := { own with isSavedEarly := !own.isShown }
  if own.type = .reference || (own.resets image && own.canReference) then own := { own with isSavedEarly := ← bool }
  if own.type = .reference && !own.isSavedEarly then must "F.2" (own.width = image.size.width && own.height = image.size.height)
  -- A frame that is kept has colors that can be computed without a profile. The text says it of all frames, but its own suite has others (docs/spec-issues).
  must "F.2" (own.isSavedEarly || !own.canReference || !(image.isXyb && image.colors.hasIcc))
  own := { own with name := ← readName "F.2" (← u32 (.value 0) (.bits 4) (.bits 5 16) (.bits 10 48)) }
  own := { own with restoration := ← Restoration.read own.isModular }
  extensions
  return own

/-- The size of the samples that are coded: of an image that is made larger afterwards, or of one that has the low frequencies of another (F.1). -/
def codedWidth (own : Header) : Nat := ceilDiv (ceilDiv own.width own.upsampling) (1 <<< (3 * own.level))
def codedHeight (own : Header) : Nat := ceilDiv (ceilDiv own.height own.upsampling) (1 <<< (3 * own.level))

/-- `group_dim` (F.2) -/
def group (own : Header) : Nat := 128 <<< own.groupShift

def groupsAcross (own : Header) : Nat := ceilDiv own.codedWidth own.group
def groupsDown (own : Header) : Nat := ceilDiv own.codedHeight own.group
def lowGroupsAcross (own : Header) : Nat := ceilDiv own.codedWidth (8 * own.group)
def lowGroupsDown (own : Header) : Nat := ceilDiv own.codedHeight (8 * own.group)
def groups (own : Header) : Nat := own.groupsAcross * own.groupsDown
def lowGroups (own : Header) : Nat := own.lowGroupsAcross * own.lowGroupsDown

/-- What `jpeg_upsampling` says of a channel: how many doublings there are, across and down. -/
def chromaFactor (own : Header) (channel : Nat) : Nat × Nat := match own.chroma.getD channel 0 with | 1 => (1, 1) | 2 => (1, 0) | 3 => (0, 1) | _ => (0, 0)

/-- The largest of them, by which the sizes of all channels are divided, rounding up. It can be more than any channel has fewer samples than another: where all three say the same. -/
def chromaMost (own : Header) : Nat × Nat := (List.range 3).foldl (init := (0, 0)) fun (a, b) c => let (h, v) := own.chromaFactor c; (max a h, max b v)

/-- By how many halvings a channel has fewer samples than another, across and down (F.2). A channel that has fewer is said by how many times fewer it has, and its size is that
of the largest one divided by the most and multiplied by its own. -/
def chromaShift (own : Header) (channel : Nat) : Nat × Nat :=
  let (most, one) := (own.chromaMost, own.chromaFactor channel)
  (most.1 - one.1, most.2 - one.2)

def isSubsampled (own : Header) : Bool := (List.range 3).any fun c => own.chromaShift c ≠ (0, 0)

end Header

/-- Where the sections of a frame are, by their order in Table F.1 (F.3): the first bit and the one behind the last. -/
def readContents (own : Header) : M (Array (Nat × Nat)) := do
  let count := if own.groups = 1 && own.passes.count = 1 then 1 else 2 + own.lowGroups + own.groups * own.passes.count
  let mut order? : Option (Array Nat) := none
  if ← bool then
    let coder ← readCoder 8
    coder.start
    order? := some (← permutation coder count 0)
    coder.finish
  toByte
  let sizes ← many count (u32 (.bits 10) (.bits 14 1024) (.bits 22 17408) (.bits 30 4211712))
  toByte
  let first := (← get).pos
  let (places, last) := sizes.foldl (init := (#[], first)) fun (all, place) size => (all.push (place, place + 8 * size), place + 8 * size)
  if (← read).limit < last then throw .short
  modify fun s => { s with pos := last }
  match order? with
  | some order => return order.map fun i => places.getD i default
  | none => return places

/-- Reads a section from its place, all of which is 0 behind what is read (F.3.1). -/
def section_ {α : Type} (place : Nat × Nat) (m : M α) : M α := fun own s =>
  match m { own with limit := place.2 } { pos := place.1 } with
  | .ok a t =>
    let rest := (List.range ((place.2 + 7) / 8 - t.pos / 8)).all fun i =>
      let b : UInt8 := own.data[t.pos / 8 + i]?.getD 0
      if i = 0 then b >>> (t.pos % 8).toUInt8 = 0 else b = 0
    if t.pos = place.2 || rest then .ok a s else .error (.wrong "F.3.1") s
  | .error e _ => .error e s

end JpegXl
