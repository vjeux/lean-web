import Pdf.Graphics.Color

/-!
# Compositing (ISO 32000-2, 11.2 to 11.5)

A page is a stack of objects, and its color at a point is what comes out when they are painted one over the other (11.2: 0xac5581ae,
0x372e631f, 0x77298ecd; 8.2, 0xbe577ae3). Each object has at each point a color, a shape that says how much the point is inside of it, and
an opacity (0xad358cbd, 0x73232c7a, 0xcd81f9ff, 0x425f9740). All of this is about one point here (11.3.2). Where every object is opaque the
last one that has the point gives its color (0xc7aa4d37, 8.2: 0xb00f6f56).

Where a number is not defined, as a color with the opacity 0 (0x490ef08e, 0x304b8a84), it makes no difference which it is (11.3.2,
0xfa10c9a2). A division by 0 gives 0 (0x91855244), as in Lean.
-/

namespace Pdf

/-- `Union(b, s) = 1 - (1 - b) (1 - s)` (11.3.7.3: 0x13203f64, 0x26a3692e). -/
def union (b s : Rat) : Rat := b + s - b * s

/-- spec 070 FR13: the union by its other formula. -/
theorem union_eq (b s : Rat) : union b s = 1 - (1 - b) * (1 - s) := by unfold union; grind

/-- spec 070 FR13: the union of two numbers from 0 to 1 is such a number. -/
theorem union_isPart {b s : Rat} (hb : 0 ≤ b ∧ b ≤ 1) (hs : 0 ≤ s ∧ s ≤ 1) : 0 ≤ union b s ∧ union b s ≤ 1 := by
  have h₁ : 0 ≤ (1 - b) * (1 - s) := Rat.mul_nonneg (by grind) (by grind)
  have h₂ : 0 ≤ b * (1 - s) := Rat.mul_nonneg hb.1 (by grind)
  rw [union_eq]
  constructor
  · have : 1 - (1 - b) * (1 - s) = b * (1 - s) + s := by grind
    rw [this]
    grind
  · grind

/-! ## Blend modes (11.3.5) -/

/-- How a color and the one below it make a third (11.2: 0x97571a7d, 0xe46ffd65; tables 134 and 135). -/
inductive BlendMode where
  | normal | multiply | screen | overlay | darken | lighten | colorDodge | colorBurn | hardLight | softLight | difference | exclusion
  | hue | saturation | color | luminosity
deriving Repr, DecidableEq, Inhabited

namespace BlendMode

/-- A mode by its name. `Compatible` is another name of the first (table 134: 0x2f876b60, 0xa44c7e42). -/
def of? : String → Option BlendMode
  | "Normal" | "Compatible" => some normal
  | "Multiply" => some multiply
  | "Screen" => some screen
  | "Overlay" => some overlay
  | "Darken" => some darken
  | "Lighten" => some lighten
  | "ColorDodge" => some colorDodge
  | "ColorBurn" => some colorBurn
  | "HardLight" => some hardLight
  | "SoftLight" => some softLight
  | "Difference" => some difference
  | "Exclusion" => some exclusion
  | "Hue" => some hue
  | "Saturation" => some saturation
  | "Color" => some color
  | "Luminosity" => some luminosity
  | _ => none

/-- Tables 134 and 135 have a mode of this name. -/
def IsBlendMode (name : String) : Prop := ∃ one ∈ Gen.separableBlendModes ++ Gen.nonSeparableBlendModes, one.name = name

/-- spec 070 FR13: the modes that are read are those of tables 134 and 135, and no others. -/
theorem modes_are_those_of_the_tables (name : String) : (of? name).isSome ↔ IsBlendMode name := by
  constructor
  · intro h
    unfold of? at h
    split at h <;> first
      | (simp [IsBlendMode, Gen.separableBlendModes, Gen.nonSeparableBlendModes]; done)
      | simp at h
  · rintro ⟨one, isThere, rfl⟩
    exact (by decide +kernel : ∀ one ∈ Gen.separableBlendModes ++ Gen.nonSeparableBlendModes, (of? one.name).isSome) one isThere

/-- The value of the parameter (table 57: 0x26f10491; table 51: 0x3bd7cfd0, 0x00e89ab2, 0xb3f07489; 11.6.3: 0x7e15cc1a, 0x1dfdcdfa): a name,
or an array of names, of which the first one counts that somebody knows (0xd1cad8d1; 11.6.3: 0xc4fc3dd5, 0x09f1dabd). -/
def ofNames (names : List String) : BlendMode := (names.findSome? of?).getD normal

/-- Each component of the result follows from those of the two colors alone (11.3.5.2). -/
def isSeparable : BlendMode → Bool
  | hue | saturation | color | luminosity => false
  | _ => true

/-- The table of a mode says that it takes each component by itself: that is what table 134 is for, and table 135 has all others. -/
def IsSeparable (mode : BlendMode) : Prop := ∃ one ∈ Gen.separableBlendModes, of? one.name = some mode

/-- spec 070 FR13: which modes take each component by itself is what the tables say. -/
theorem isSeparable_iff (mode : BlendMode) : mode.isSeparable = true ↔ mode.IsSeparable := by
  unfold IsSeparable
  cases mode <;> decide +kernel
/-- A separable function for one component, where 1 is the most light (table 134, 0x4b2524c8). -/
def component (mode : BlendMode) (b s : Rat) : Rat :=
  let multiplied (b s : Rat) := b * s
  let screened (b s : Rat) := b + s - b * s
  let hard (b s : Rat) := if s ≤ 1 / 2 then multiplied b (2 * s) else screened b (2 * s - 1)
  match mode with
  -- 0x56d89684
  | multiply => multiplied b s
  -- 0x78c9cb2d
  | screen => screened b s
  -- 0x37ce40af
  | overlay => hard s b
  -- 0xaf784e7d
  | darken => min b s
  -- 0x8c4bc76c
  | lighten => max b s
  -- 0xde61f0b0
  | colorDodge => if b = 0 then 0 else if 1 - s ≤ b then 1 else b / (1 - s)
  -- 0xb5cb6515
  | colorBurn => if b = 1 then 1 else if s ≤ 1 - b then 0 else 1 - (1 - b) / s
  -- 0xb144d943
  | hardLight => hard b s
  -- 0x7b20de39
  | softLight =>
    if s ≤ 1 / 2 then b - (1 - 2 * s) * b * (1 - b)
    else
      let d := if b ≤ 1 / 4 then ((16 * b - 12) * b + 4) * b else Function.root b
      b + (2 * s - 1) * (d - b)
  -- 0x54357ac4, 0x91555ce9
  | difference => if b ≤ s then s - b else b - s
  -- 0x209a8757
  | exclusion => b + s - 2 * b * s
  -- 0xeb4c88d2
  | _ => s

/-- Whether white over white stays white (11.7.4.2). Only such a mode can hold for an ink that has a name (11.3.5.2, 0x5dc0f65e; 11.7.4.2:
0x571a47d5, 0x8acf8a63). -/
def preservesWhite (mode : BlendMode) : Bool := mode.isSeparable && mode.component 1 1 == 1

/-- spec 070 FR13: white on white stays white with every separable mode but two. -/
theorem white_is_preserved_by_all_but_two :
    ([normal, multiply, screen, overlay, darken, lighten, colorDodge, colorBurn, hardLight, difference,
        exclusion].filter (!·.preservesWhite)) = [difference, exclusion] := by
  decide +kernel

/-! ### Modes about all components together (11.3.5.3) -/

/-- Red, green and blue. -/
structure Rgb where
  red : Rat
  green : Rat
  blue : Rat
deriving Repr, DecidableEq, Inhabited

namespace Rgb

def map (f : Rat → Rat) (c : Rgb) : Rgb := ⟨f c.red, f c.green, f c.blue⟩
def least (c : Rgb) : Rat := min c.red (min c.green c.blue)
def greatest (c : Rgb) : Rat := max c.red (max c.green c.blue)

/-- `Lum` (0x17939005). -/
def lum (c : Rgb) : Rat := 3 / 10 * c.red + 59 / 100 * c.green + 11 / 100 * c.blue

/-- `ClipColor`: what is below 0 or above 1 is moved towards the gray with the same luminosity. -/
def clipped (c : Rgb) : Rgb :=
  let (l, n, x) := (c.lum, c.least, c.greatest)
  let c := if n < 0 then c.map fun v => l + (v - l) * l / (l - n) else c
  if 1 < x then c.map fun v => l + (v - l) * (1 - l) / (x - l) else c

/-- `SetLum`. -/
def withLum (c : Rgb) (l : Rat) : Rgb := let d := l - c.lum; (c.map (· + d)).clipped

/-- `Sat`. -/
def sat (c : Rgb) : Rat := c.greatest - c.least

/-- `SetSat`: the least component becomes 0, the greatest `s`, and the third one lies between them as before. -/
def withSat (c : Rgb) (s : Rat) : Rgb := let (n, x) := (c.least, c.greatest); if n < x then c.map fun v => (v - n) * s / (x - n)
  else ⟨0, 0, 0⟩

end Rgb

/-- A function about red, green and blue together (table 135: 0xb7dd0760, 0xcce8ae83, 0x7b7d0b81, 0x5c64f056). -/
def together (mode : BlendMode) (b s : Rgb) : Rgb :=
  match mode with
  | hue => (s.withSat b.sat).withLum b.lum
  | saturation => (b.withSat s.sat).withLum b.lum
  | color => s.withLum b.lum
  | luminosity => b.withLum s.lum
  | _ => s

/-- What a mode makes of two colors with so many components, each from 0 to 1 (11.3.4, 0xbefc299e). In a space whose numbers are amounts of
ink they are turned around before and after (0x6644ed2b; 11.7.4.5, 0xf8b991f5). A gray is a color with three equal components for the modes
of table 135 (0x8fc20567), and of four inks these make the first three (0x03f1359f, 0x3092f5bd, 0x590f3d88, 0xce7ff12c), while the fourth is
one of the two (0x02827717). -/
def blend (mode : BlendMode) (isSubtractive : Bool) (b s : List Rat) : List Rat :=
  let turned (color : List Rat) := if isSubtractive then color.map (1 - ·) else color
  if mode.isSeparable then turned (((turned b).zip (turned s)).map fun (b, s) => mode.component b s)
  else match b, s with
    | [b], [s] => let own := together mode ⟨b, b, b⟩ ⟨s, s, s⟩; [own.lum]
    | [r, g, b], [r', g', b'] => let own := together mode ⟨r, g, b⟩ ⟨r', g', b'⟩; [own.red, own.green, own.blue]
    | [c, m, y, k], [c', m', y', k'] =>
      let own := together mode ⟨1 - c, 1 - m, 1 - y⟩ ⟨1 - c', 1 - m', 1 - y'⟩
      [1 - own.red, 1 - own.green, 1 - own.blue, if mode == luminosity then k' else k]
    | _, s => s

/-- spec 070 FR13: `Normal` gives the color of the source. -/
theorem blend_normal (isSubtractive : Bool) (b s : List Rat) (h : b.length = s.length) : normal.blend isSubtractive b s = s := by
  have same : ∀ (b s : List Rat), b.length = s.length → (b.zip s).map (fun (b, s) => normal.component b s) = s := by
    intro b
    induction b with
    | nil => intro s h; cases s <;> simp_all
    | cons x b ih => intro s h; cases s with
      | nil => cases h
      | cons y s => simp only [List.zip_cons_cons, List.map_cons]; rw [ih s (by simpa using h)]; rfl
  unfold blend
  cases isSubtractive
  · simpa [isSeparable] using same b s h
  · have := same (b.map (1 - ·)) (s.map (1 - ·)) (by simpa using h)
    simp only [isSeparable, ite_true, this, List.map_map]
    have : ((fun x : Rat => 1 - x) ∘ fun x => 1 - x) = id := by funext x; simp only [Function.comp, id]; grind
    rw [this, List.map_id]

end BlendMode

/-! ## One object over what is below it (11.3) -/

/-- What mixes a color into the one below it (11.3.3, 0x321cc462). -/
abbrev Blending := (backdrop source : List Rat) → List Rat

/-- The basic formula (11.3.3, 0x9df819fb; table 133), for each component by itself (11.3.4: 0xf2726228, 0x86e77bd4). -/
def basicColor (αb αs αr : Rat) (blending : Blending) (backdrop source : List Rat) : List Rat :=
  ((backdrop.zip source).zip (blending backdrop source)).map fun ((b, s), mixed) =>
    (1 - αs / αr) * b + αs / αr * ((1 - αb) * s + αb * mixed)

/-- What an object brings with it to be painted (tables 136 and 138; 11.3.7.2: 0x3e21f31e; 11.6.4.1: 0xa08a84a8, 0x0e79b4e7): parts of a
mask and constants, for its shape and its opacity, each from 0 to 1. -/
structure Inputs where
  maskShape : Rat := 1
  maskOpacity : Rat := 1
  constantShape : Rat := 1
  constantOpacity : Rat := 1
  blending : Blending := fun _ source => source

/-- An object at a point: with a color, or made of others (11.4.1: 0x0f252e39, 0x72503d92; 11.4.3, 0xa8b386e3). -/
inductive Element where
  /-- Its color, its shape, and the product of its shape and its own opacity (11.3.7.2: 0xf0377ef3, 0x325ef577; 11.6.4.2, 0x6296ef84). -/
  | object (color : List Rat) (shape alpha : Rat) (inputs : Inputs)
  /-- A group. An isolated one begins with nothing, any other with what is below it (11.4.1, 0xdd8875f3; 11.4.5, 0xee4e9751), and in a
  knockout one no object sees the ones before it (0xa96d4f8c; 11.4.6, 0x0b9a291e). `into` makes a color of the space around it one of its
  own, and `out` leads back. -/
  | group (isIsolated isKnockout : Bool) (into out : List Rat → Except FunctionFailure (List Rat)) (elements : List Element)
      (inputs : Inputs)

/-- What a stack of objects has come to: its color and alpha with what was below it, and its shape and alpha without that (11.4.4:
0xb287e167; table 140). -/
structure Pile where
  color : List Rat
  alpha : Rat
  groupShape : Rat := 0
  groupAlpha : Rat := 0
deriving Repr, DecidableEq, Inhabited

/-- What a group is as one object (11.4.4: 0x720d7042; table 139: 0xba1c7de7, 0xb76bdd83, 0x5f34ca3d). -/
structure Composite where
  color : List Rat
  shape : Rat
  alpha : Rat
deriving Repr, DecidableEq, Inhabited

/-- One more object on a pile (11.4.8, with those of 11.4.2, 11.4.4 and 11.4.6: 0x818160d0, 0x5ed36e52, 0x4f7a6624, 0xc92b55e9): `first` is
what the group began with, which is what each object of a knockout group sees (0x14d1b0be, 0x4c512713). -/
def Pile.add (pile : Pile) (isKnockout : Bool) (first : Pile) (color : List Rat) (shape alpha : Rat) (inputs : Inputs) : Pile :=
  let seen := if isKnockout then first else pile
  -- 11.3.7.2: 0x744d0d48, 0x5e3009e0; 11.3.7.1, 0xec221379
  let fs := shape * inputs.maskShape * inputs.constantShape
  let αs := alpha * (inputs.maskShape * inputs.maskOpacity) * (inputs.constantShape * inputs.constantOpacity)
  let groupAlpha := (1 - fs) * pile.groupAlpha + (fs - αs) * seen.groupAlpha + αs
  let α := union first.alpha groupAlpha
  let mixed := inputs.blending seen.color color
  let next := ((pile.color.zip seen.color).zip (color.zip mixed)).map fun ((before, b), s, mixed) =>
    let own := (fs - αs) * seen.alpha * b + αs * ((1 - seen.alpha) * s + seen.alpha * mixed)
    ((1 - fs) * pile.alpha * before + own) / α
  { color := next, alpha := α, groupShape := union pile.groupShape fs, groupAlpha }

/-- spec 070 FR13: an object without any shape, such as a group where nothing of it is, leaves a pile as it was: its shape, its alpha, and
its color unless there is none yet to be seen. -/
theorem Pile.add_of_nothing (pile first : Pile) (isKnockout : Bool) (color : List Rat) (inputs : Inputs)
    (h : pile.alpha = union first.alpha pile.groupAlpha) :
    (pile.add isKnockout first color 0 0 inputs).alpha = pile.alpha ∧ (pile.add isKnockout first color 0 0 inputs).groupShape = pile.groupShape
      ∧ (pile.add isKnockout first color 0 0 inputs).groupAlpha = pile.groupAlpha
      ∧ (pile.alpha ≠ 0 → ∀ i (seen : i < (pile.add isKnockout first color 0 0 inputs).color.length) (own : i < pile.color.length),
        (pile.add isKnockout first color 0 0 inputs).color[i] = pile.color[i]) := by
  have shape : (0 : Rat) * inputs.maskShape * inputs.constantShape = 0 := by grind
  have alpha : (0 : Rat) * (inputs.maskShape * inputs.maskOpacity) * (inputs.constantShape * inputs.constantOpacity) = 0 := by grind
  have left (a b : Rat) : (1 - 0) * a + (0 - 0) * b + 0 = a := by grind
  refine ⟨?_, ?_, ?_, fun some' i seen own => ?_⟩ <;> simp only [Pile.add, shape, alpha, left]
  · exact h.symm
  · unfold union; grind
  · simp only [List.getElem_map, List.getElem_zip, ← h]
    have cancel (x : Rat) : pile.alpha * x / pile.alpha = x := by rw [Rat.mul_comm, Rat.mul_div_cancel some']
    refine Eq.trans ?_ (cancel pile.color[i])
    congr 1
    grind

/-- What a pile is without that with which it began, which is to count only once (11.4.3, 0x0d0e4436; 11.4.4, 0x5ffe9a96). -/
def Pile.result (first pile : Pile) : Composite :=
  { color := (pile.color.zip first.color).map fun (c, c₀) => c + (c - c₀) * (first.alpha / pile.groupAlpha - first.alpha)
    shape := pile.groupShape
    alpha := pile.groupAlpha }

mutual

/-- Put an object on a pile. A group is composited by itself, on what it sees there or on nothing (11.4.5: 0xe5aa466d, 0x86425790,
0xcc8c7801, 0xeda752ff; 11.6.6: 0x850ca967, 0x2d058513, 0xd7ffd6d6), and then it is one object (11.4.1: 0xa09293bd, 0xa2f5068d, 0x4953eee3;
11.4.3: 0x420bcb75, 0xd3ee582a, 0x771b0125; 11.4.4: 0xb0b2b5e2, 0x703b999e, 0x41df6760; 11.4.5, 0x83609cf7; 11.3.7.2: 0xeb86153a,
0xea5e913e; 11.6.6, 0x9ceb8412). -/
def Element.onto (isKnockout : Bool) (first pile : Pile) : Element → Except FunctionFailure Pile
  | .object color shape alpha inputs => .ok (pile.add isKnockout first color shape alpha inputs)
  | .group isIsolated isKnockout' into out elements inputs => do
    let seen := if isKnockout then first else pile
    let own : Pile := { color := ← into seen.color, alpha := if isIsolated then 0 else seen.alpha }
    let result := own.result (← Element.allOnto isKnockout' own own elements)
    return pile.add isKnockout first (← out result.color) result.shape result.alpha inputs

/-- All objects of a stack, from the bottommost to the topmost one. -/
def Element.allOnto (isKnockout : Bool) (first pile : Pile) : List Element → Except FunctionFailure Pile
  | [] => .ok pile
  | element :: rest => do Element.allOnto isKnockout first (← element.onto isKnockout first pile) rest

end

/-- `Composite(C₀, α₀, G)` (11.4.8). The whole stack has a shape and an opacity as well (11.2, 0x38311cfc). -/
def composite (color : List Rat) (alpha : Rat) (isIsolated isKnockout : Bool) (elements : List Element)
    : Except FunctionFailure Composite :=
  let first : Pile := { color, alpha := if isIsolated then 0 else alpha }
  (Element.allOnto isKnockout first first elements).map first.result

/-! ### What the formulas say of simple cases -/

/-- spec 070 FR13: an object on a pile that is no knockout group is composited by the basic formula (11.3.8, 11.4.2). -/
theorem add_is_basic (first pile : Pile) (color : List Rat) (alpha : Rat) (blending : Blending)
    (h : pile.alpha = union first.alpha pile.groupAlpha) :
    (pile.add false first color 1 alpha { blending }).alpha = union pile.alpha alpha := by
  have e : (1 : Rat) * 1 * 1 = 1 := by grind
  have f : alpha * (1 * 1) * (1 * 1) = alpha := by grind
  have ring (a b c : Rat) : union a ((1 - 1) * b + (1 - c) * b + c) = union (union a b) c := by unfold union; grind
  simp only [Pile.add, h, Bool.false_eq_true, ite_false, e, f]
  exact ring ..

/-- spec 070 FR13: the first object on nothing keeps its color, whatever its blend mode is (11.3.6). -/
theorem alone_on_nothing (backdrop color : List Rat) (alpha : Rat) (blending : Blending) (some' : alpha ≠ 0)
    (same : backdrop.length = color.length)
    (mixed : (blending backdrop color).length = color.length) :
    (composite backdrop 0 true false [.object color 1 alpha { blending }]).map (·.color) = .ok color := by
  have go : ∀ (b c m : List Rat), b.length = c.length → m.length = c.length →
      ((((b.zip b).zip (c.zip m)).map fun ((before, b), s, mixed) =>
        ((1 - 1) * 0 * before + ((1 - alpha) * 0 * b + alpha * ((1 - 0) * s + 0 * mixed))) / alpha).zip b).map
          (fun (x, c₀) => x + (x - c₀) * (0 / alpha - 0)) = c := by
    intro b
    induction b with
    | nil => intro c m h _; cases c <;> simp_all
    | cons x b ih =>
      intro c m h h'
      match c, m with
      | [], _ => cases h
      | _ :: _, [] => cases h'
      | y :: c, z :: m =>
        simp only [List.zip_cons_cons, List.map_cons]
        rw [ih c m (by simpa using h) (by simpa using h')]
        congr 1
        have : (0 : Rat) / alpha = 0 := by rw [Rat.div_def, Rat.zero_mul]
        rw [this]
        have cancel : alpha * y / alpha = y := by rw [Rat.mul_comm, Rat.mul_div_cancel some']
        have : (1 - 1) * 0 * x + ((1 - alpha) * 0 * x + alpha * ((1 - 0) * y + 0 * z)) = alpha * y := by grind
        rw [this, cancel]
        grind
  have f : (1 : Rat) * 1 * 1 = 1 := by grind
  have a : alpha * (1 * 1) * (1 * 1) = alpha := by grind
  have e : (1 - (1 : Rat)) * 0 + (1 - alpha) * 0 + alpha = alpha := by grind
  have g : union 0 alpha = alpha := by unfold union; grind
  simp only [composite, Pile.result, Element.allOnto, Element.onto, bind, Except.bind, Except.map, Pile.add, ite_true, Bool.false_eq_true,
    ite_false, f, a, e, g]
  exact congrArg Except.ok (go backdrop color (blending backdrop color) same mixed)

/-- The shape and the opacity that a painted object leaves (11.3.7.3: 0xe8fad9b4, 0x11f6c49b, 0xf6e7aaad, 0x1c42007f, 0x1b6db2d3,
0xedde58b9; table 137): both are kept apart only where a knockout group asks for them (11.2, 0x38f61dd4; 11.4.6, 0xc2c1a463). -/
def resultShape (fb fs : Rat) : Rat := union fb fs
def resultOpacity (fb qb fs qs : Rat) : Rat := union (fb * qb) (fs * qs) / union fb fs

/-- spec 070 FR13: their product is the alpha that `Pile.add` computes (11.3.7.1, 0xec221379), and what a color has is divided by it again
(11.3.6, 0xe15b57b0). -/
theorem result_alpha (fb qb fs qs : Rat) (h : union fb fs ≠ 0) : resultShape fb fs * resultOpacity fb qb fs qs = union (fb * qb)
    (fs * qs) := by
  unfold resultShape resultOpacity
  rw [Rat.mul_comm, Rat.div_mul_cancel h]

/-- A pile has the shape and the opacity of table 137, of an object in front of a backdrop, with a product for the alpha. -/
def Pile.HasResult (pile : Pile) (fb qb fs qs : Rat) : Prop :=
  pile.groupShape = resultShape fb fs ∧ pile.groupAlpha = resultShape fb fs * resultOpacity fb qb fs qs

/-- spec 070 FR13: one more object on a pile gives it the shape and the opacity of table 137 (11.3.8). -/
theorem add_has_result (first pile : Pile) (color : List Rat) (fb qb fs qs : Rat) (blending : Blending) (shape : pile.groupShape = fb)
    (alpha : pile.groupAlpha = fb * qb) (h : union fb fs ≠ 0) :
    (pile.add false first color fs (fs * qs) { blending }).HasResult fb qb fs qs := by
  unfold Pile.HasResult
  rw [result_alpha fb qb fs qs h]
  simp only [Pile.add, shape, alpha, Bool.false_eq_true, ite_false, resultShape]
  constructor
  · unfold union; grind
  · unfold union; grind

/-- What is done to a color with itself and two others is done to pairs. -/
theorem map_of_zips {α : Type} (g : Rat → Rat → Rat → Rat → α) : ∀ backdrop source mixed : List Rat,
    ((backdrop.zip backdrop).zip (source.zip mixed)).map (fun ((a, b), s, m) => g a b s m)
      = ((backdrop.zip source).zip mixed).map (fun ((b, s), m) => g b b s m)
  | [], _, _ | _ :: _, [], _ | _ :: _, _ :: _, [] => by simp
  | b :: backdrop, s :: source, m :: mixed => by simp [map_of_zips g backdrop source mixed]

/-- spec 070 FR13: the color of an object on a pile that is no knockout group is that of the basic formula (11.3.3, table 133; 11.3.8). -/
theorem add_color_is_basic (first pile : Pile) (color : List Rat) (alpha : Rat) (blending : Blending)
    (h : pile.alpha = union first.alpha pile.groupAlpha) (isSeen : union pile.alpha alpha ≠ 0) :
    (pile.add false first color 1 alpha { blending }).color
      = basicColor pile.alpha alpha (union pile.alpha alpha) blending pile.color color := by
  have own := add_is_basic first pile color alpha blending h
  simp only [Pile.add] at own ⊢
  rw [own]
  simp only [Bool.false_eq_true, ite_false, basicColor]
  rw [map_of_zips (fun before b s mixed => ((1 - 1 * 1 * 1) * pile.alpha * before + ((1 * 1 * 1 - alpha * (1 * 1) * (1 * 1)) * pile.alpha * b
    + alpha * (1 * 1) * (1 * 1) * ((1 - pile.alpha) * s + pile.alpha * mixed))) / union pile.alpha alpha)]
  refine List.map_congr_left fun ((b, s), mixed) _ => ?_
  have (x : Rat) : x / union pile.alpha alpha = x * (union pile.alpha alpha)⁻¹ := Rat.div_def ..
  have inverse := Rat.mul_inv_cancel _ isSeen
  simp only [this]
  generalize hd : (union pile.alpha alpha)⁻¹ = d at *
  unfold union at inverse
  grind

/-! ## The page (11.4.7) -/

/-- The color of a page on something with a color of its own, paper or a screen (0x9164700d; table 141): of each component as much is the page's
as its alpha says, and the rest the medium's. -/
def onMedium (medium color : List Rat) (alpha : Rat) : List Rat := (medium.zip color).map fun (w, c) => (1 - alpha) * w + alpha * c

/-- spec 070 FR13: where nothing is painted the medium is seen, and where a page lets nothing through only the page (11.4.7). -/
theorem onMedium_ends (medium color : List Rat) (h : medium.length = color.length) :
    onMedium medium color 0 = medium ∧ onMedium medium color 1 = color := by
  constructor
  · refine List.ext_getElem (by simp [onMedium, h]) fun i _ _ => ?_
    simp only [onMedium, List.getElem_map, List.getElem_zip]
    grind
  · refine List.ext_getElem (by simp [onMedium, h]) fun i _ _ => ?_
    simp only [onMedium, List.getElem_map, List.getElem_zip]
    grind

/-! ## Soft masks (11.5) -/

/-- What a mask takes from a group (table 142: 0x709d5668, 0xa364928e, 0xd12baf69; 11.6.5.1, 0xba0bbf32). -/
inductive MaskKind where
  | alpha
  /-- How bright it is on a color (11.5.3, 0xd9dbc8fd). -/
  | luminosity (backdrop : List Rat)
deriving Repr, DecidableEq, Inhabited

/-- The value of a mask at a point before its transfer function: the alpha of the group (11.5.2: 0x568a6616, 0x9b57c4dc, 0x0ab13a09;
11.6.5.1: 0x98504017, 0x24e7cfd0), or how bright it is over an opaque color (11.5.3: 0x5ea18dc7, 0x4278a4a8, 0x474ff161; 11.6.5.1:
0x354efdcd). `brightness` is `Y` in a space of CIE and the gray of a color of a device. Outside of the box of the group there is nothing of
it, so what is left is 0, or the brightness of the color (0x4a0917df, 0x8ef33b89). -/
def maskValue (kind : MaskKind) (brightness : List Rat → Except FunctionFailure Rat) (isIsolated isKnockout : Bool)
    (elements : List Element) : Except FunctionFailure Rat :=
  match kind with
  | .alpha => (composite [] 0 isIsolated isKnockout elements).map (·.alpha)
  | .luminosity backdrop => do
    let group ← composite backdrop 1 isIsolated isKnockout elements
    brightness ((backdrop.zip group.color).map fun (c₀, c) => (1 - group.alpha) * c₀ + group.alpha * c)

/-- spec 070 FR13: outside of its group a mask is 0, or as bright as its color. -/
theorem mask_outside (backdrop : List Rat) (brightness : List Rat → Except FunctionFailure Rat) (isIsolated isKnockout : Bool) :
    maskValue .alpha brightness isIsolated isKnockout [] = .ok 0 ∧ maskValue (.luminosity backdrop) brightness isIsolated isKnockout []
        = brightness backdrop := by
  constructor
  · rfl
  · simp only [maskValue, composite, Pile.result, Element.allOnto, bind, Except.bind, Except.map]
    congr 1
    have go : ∀ (b c : List Rat), b.length ≤ c.length → (b.zip c).map (fun (c₀, c) => (1 - (0 : Rat)) * c₀ + 0 * c) = b := by
      intro b
      induction b with
      | nil => intro c _; rfl
      | cons x b ih =>
        intro c h
        cases c with
        | nil => simp at h
        | cons y c => simp only [List.zip_cons_cons, List.map_cons]; rw [ih c (by simpa using h)]; congr 1; grind
    exact go _ _ (by simp)

/-- A color that was mixed with another one for a mask (`Matte`), as it was before (11.6.5.2: 0x7cfa498e, 0x9553bdc8, 0xe8367635,
0xf1bc12a3, 0x070edae6, 0x7718d750, 0xdd7299c4, 0x0946a8bb; table 144: 0xaaf59e00, 0x43355e03, 0x031b9aea): `c' = m + α (c - m)`, and what
comes out is a color of the space (0xe07ae154). Without any of it left the color makes no difference. -/
def withoutMatte (space : ColorSpace) (matte : List Rat) (α : Rat) (color : List Rat) : List Rat :=
  if α = 0 then color else space.nearest ((color.zip matte).map fun (c, m) => m + (c - m) / α)

/-! ## Painting over other inks (8.6.7, 11.7.4) -/

/-- What the current color says of the inks that it is about (table 146). -/
inductive Inking where
  /-- `DeviceCMYK`, by the current color itself and no image. -/
  | directCmyk
  /-- Any other space of a process. -/
  | process
  /-- `Separation` or `DeviceN`: only some inks have a color, by their places in the group. -/
  | spots (named : List Nat)
  /-- A group, in which nobody knows any more what was painted. -/
  | group
deriving Repr, DecidableEq

/-- Whether painting leaves an ink as it is, for an amount `s` of it in the color (8.6.7: 0x26536907, 0xdd9aef75, 0x8dd76f96, 0x7f84f276,
0xcbb9a306, 0x8722e80a, 0x167b6957, 0x3050b1f3; 11.7.4.1, 0x5885d128; 11.7.4.3: 0x1bcfe42f, 0xbef21a53, 0xa15a609a, 0x1c232411, 0x1e7d4a62;
tables 52 and 146: 0x375ed481, 0x84b4e2d1). An ink that the color says nothing of has 0 (11.7.3: 0x9cf9a0f3, 0x621f7b82, 0x0890fb50;
11.7.4.2: 0x24bcdbd8, 0x8ab8723f). -/
def leavesInk (inking : Inking) (mode : Int) (isCmykGroup isProcess : Bool) (place : Nat) (s : Rat) : Bool :=
  match inking with
  | .directCmyk => !isProcess || isCmykGroup && mode = 1 && s = 0
  | .process => !isProcess
  | .spots named => !named.contains place
  | .group => false

/-- The component of the result for amounts of ink, when painting leaves other inks as they are. -/
def overprinted (inking : Inking) (overprints : Bool) (mode : Int) (isCmykGroup isProcess : Bool) (place : Nat) (b s : Rat) : Rat :=
  if overprints && leavesInk inking mode isCmykGroup isProcess place s then b else s

end Pdf
