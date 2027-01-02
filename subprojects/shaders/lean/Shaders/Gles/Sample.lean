import Shaders.Gles.Texture

/-!
# Sampling

What a lookup in a texture gives (OpenGL ES 3.0, §3.8.8 to §3.8.12, §3.8.15, §2.12.9, §3.9.2.1). A number in brackets is that of a sentence of OpenGL ES 3.0. Numbers are worked out to about one part in 10^5 and not
exactly [2.1.1/1 to 4], so a coordinate has a range, and what a lookup gives has the bounds of all texels that can be in it.
-/

namespace Shaders.Gles

open Raster.Real
open Shaders.Wgsl (Approx)

/-- A number that is used for a coordinate or a level of detail, with all that it can be; none if it isn't known at all. -/
abbrev Real' := Dyadic × Option Interval

/-- So much a number can be off after a calculation [2.1.1/4]. -/
def inexact (x : Dyadic) : Dyadic := abs x * twoTo (-16)

/-- A texel: the face, or the layer of an array texture, the level, and the place. -/
structure Address where
  face : Nat := 0
  level : Nat := 0
  x : Int := 0
  y : Int := 0
  z : Int := 0
deriving DecidableEq, Repr, Inhabited

/-- The texels that are taken, each with its share, and all others that can be in a result. -/
structure Selection where
  picks : List (Option Address × Dyadic)
  others : List Address := []
  /-- Nothing is known of where it is. -/
  isAnywhere : Bool := false
deriving Inhabited

/-! ## One dimension -/

/-- Table 3.22: the texel for a number beside an array of `size` texels [3.8.10.2/9, 18 to 21]. -/
def wrap (mode : Enumerant) (size : Nat) (i : Int) : Int :=
  let n : Int := size
  match mode with
  | "REPEAT" => i % n
  | "MIRRORED_REPEAT" =>
    let mirror (a : Int) : Int := if a ≥ 0 then a else -(1 + a)
    (n - 1) - mirror (i % (2 * n) - n)
  | _ => max 0 (min (n - 1) i)

/-- The texels along one axis: those that are taken with their shares, and the first and the last that can be, before they are wrapped. -/
structure Row where
  picks : List (Int × Dyadic)
  low : Int
  high : Int

/-- Where a coordinate is along an axis of `size` texels, moved by an offset [3.8.10.1/16 to 18, 21, 22], and the texels for it: the one that it is in [3.8.10.2/4 to 8], or the two whose middles it is
between [3.8.10.2/15, 22 to 31]. -/
def rowOf (isLinear : Bool) (size : Nat) (c : Real') (offset : Int) : Row :=
  let of (x : Dyadic) : Dyadic := (size : Dyadic) * x + (offset : Dyadic)
  let range := c.2.getD (.point c.1)
  let (u, low, high) := (of c.1, of range.low, of range.high)
  let slack := inexact (greatest (abs low) (abs high))
  let half := twoTo (-1)
  if isLinear then
    let first := floor (u - half)
    let part := u - half - (first : Dyadic)
    { picks := [(first, 1 - part), (first + 1, part)], low := floor (low - slack - half), high := floor (high + slack - half) + 1 }
  else { picks := [(floor u, 1)], low := floor (low - slack), high := floor (high + slack) }

def numbersFrom (first last : Int) : List Int := (List.range (last - first + 1).toNat).map fun k => first + Int.ofNat k

/-- The texels of a row that can be taken, wrapped. -/
def Row.all (r : Row) (mode : Enumerant) (size : Nat) : List Int :=
  if (r.high - r.low + 1).toNat ≥ 2 * size then numbersFrom 0 (size - 1) else ((numbersFrom r.low r.high).map (wrap mode size)).eraseDups

/-! ## One array -/

/-- The layer of an array texture: the nearest one, and of two that are as near the even one or the other [3.8.10.2/12 to 14, 17, 42, 43]. -/
def layerOf (count : Nat) (c : Real') : Nat × List Nat :=
  let of (n : Int) : Nat := (max 0 (min ((count : Int) - 1) n)).toNat
  let half := twoTo (-1)
  let range := c.2.getD (.point c.1)
  let (low, high) := (range.low - inexact range.low, range.high + inexact range.high)
  (of (roundEven c.1), if c.2.isNone then List.range count else ((numbersFrom (ceil (low - half)) (floor (high + half))).map of).eraseDups)

/-- The texels of an array of two or three dimensions [3.8.10.2/10, 11, 15, 31 to 41]. -/
def select (isLinear : Bool) (modes : List Enumerant) (size : Nat × Nat × Nat) (coordinates : List Real') (offset : List Int) (start : Address) : Selection :=
  let rows : List (List (Int × Dyadic) × List Int) := (coordinates.zip ([size.1, size.2.1, size.2.2].zip modes)).zipIdx.map fun ((c, n, mode), i) =>
    let r := rowOf isLinear n c (offset.getD i 0)
    (r.picks.map fun (k, w) => (wrap mode n k, w), if c.2.isNone then ([] : List Int) else r.all mode n)
  let put (a : Address) (axis : Nat) (k : Int) : Address := if axis = 0 then { a with x := k } else if axis = 1 then { a with y := k } else { a with z := k }
  { picks := rows.zipIdx.foldl (init := [(some start, 1)]) fun (all : List (Option Address × Dyadic)) ((picks, _), i) => all.flatMap fun (a, w) => picks.map fun (k, v) => (a.map (put · i k), w * v)
    others := rows.zipIdx.foldl (init := [start]) fun (all : List Address) ((_, others), i) => all.flatMap fun a => others.map (put a i)
    isAnywhere := coordinates.any (·.2.isNone) }

/-! ## Cube maps -/

private def onAxis (axis : Nat × Bool) (v : List Interval) : Interval := let i := v.getD axis.1 (.point 0); if axis.2 then i.neg else i

/-- The place on a face where a direction goes through it, if it can: its axis is the longest one, and the two others are divided by it [3.8.7/34 to 36; 3.8.9/1, 2, 5 to 8]. -/
def through (major s t : Nat × Bool) (v : List Interval) : Option (Interval × Interval) :=
  let m := onAxis major v
  let (s, t) := (onAxis s v, onAxis t v)
  let others := greatest s.abs.low t.abs.low
  if m.high ≤ 0 ∨ others > m.high then none
  else
    let least_ := greatest m.low (greatest others (m.high * twoTo (-64)))
    let half := twoTo (-1)
    let on (i : Interval) : Interval := let q := i.div 64 ⟨least_, m.high⟩; ⟨greatest 0 ((q.low + 1) * half), least 1 ((q.high + 1) * half)⟩
    some (on s, on t)

/-- The faces that a direction can go through, with the places there. Where two axes are as long, a rule of the implementation says which face it is [3.8.9/3, 4]: here y comes before z and this before x. -/
def facesOf (v : List Interval) : List (Nat × Interval × Interval) :=
  let order := [2, 3, 4, 5, 0, 1]
  if v.all fun i => i.has 0 then order.map (·, ⟨0, 1⟩, ⟨0, 1⟩)
  else order.filterMap fun i => match Gen.cubeFaces[i]? with
    | some (_, major, s, t) => (through major s t v).map (i, ·)
    | none => none

/-- The texel of a place on a face of `size` texels, or one step beside it, where it is the texel of the next face that lies there; none beyond a corner, where only three faces meet [3.8.9.1/1, 3 to 6]. -/
def across (size : Nat) (face : Nat) (x y : Int) : Option (Nat × Int × Int) :=
  let isInside (i : Int) : Bool := 0 ≤ i ∧ i < size
  if isInside x ∧ isInside y then some (face, x, y)
  else if !isInside x ∧ !isInside y then none
  else match Gen.cubeFaces[face]? with
    | none => none
    | some (_, major, s, t) =>
      -- Twice the coordinates of the middle of the texel, in a cube whose edges are `2 * size`.
      let n : Int := size
      let sign (axis : Nat × Bool) (i : Int) : Int := if axis.2 then -i else i
      let place (i : Int) : Int := 2 * i + 1 - n
      let at_ (axis : Nat) : Int := if axis = major.1 then sign major n else if axis = s.1 then sign s (place x) else sign t (place y)
      let axis := if isInside x then t.1 else s.1
      let beyond := at_ axis
      -- It is on the next face, as far from the edge as it was beside it.
      let depth := beyond.natAbs - n
      let new (i : Nat) : Int := if i = axis then (if beyond < 0 then -n else n) else if i = major.1 then sign major (n - depth) else at_ i
      (Gen.cubeFaces.findIdx? fun (_, m, _, _) => m = (axis, decide (beyond < 0))).bind fun g => (Gen.cubeFaces[g]?).map fun (_, _, s, t) =>
        let on (a : Nat × Bool) : Int := ((if a.2 then -new a.1 else new a.1) + n) / 2
        (g, on s, on t)

/-- The texels of a cube map for a direction. What its wrap modes are is nothing to it [3.8.9.1/1, 2]. Beyond a corner the mean of the other three is taken, and any other number that is the same where these are the same
[3.8.9.1/6 to 8]. -/
def selectOnCube (isLinear : Bool) (size : Nat) (direction : List Real') (level : Nat) : Selection :=
  let on (face : Nat) (x y : Int) : Option Address := if isLinear then (across size face x y).map fun (g, x, y) => { face := g, level, x, y }
    else some { face, level, x := max 0 (min (size - 1) x), y := max 0 (min (size - 1) y) }
  let row (c : Interval) : Row := rowOf isLinear size (c.middle, some c) 0
  let (face, s, t) := (facesOf (direction.map fun c => .point c.1)).headD default
  let (own, other) := (row (.point s.middle), row (.point t.middle))
  let picks := own.picks.flatMap fun (x, a) => other.picks.map fun (y, b) => (on face x y, a * b)
  let isAnywhere := direction.any (·.2.isNone)
  let ranges := if isAnywhere then [] else facesOf (direction.map fun c => let i := c.2.getD (.point c.1); ⟨i.low - inexact i.low, i.high + inexact i.high⟩)
  { picks, isAnywhere, others := (ranges.flatMap fun (i, s, t) =>
      let (r, q) := (row s, row t)
      (numbersFrom r.low r.high).flatMap fun x => (numbersFrom q.low q.high).filterMap (on i x)).eraseDups }

/-! ## Mixing -/

private def value : Approx → Dyadic
  | .float (.finite x) _ _ => x
  | .int n _ _ => (n : Dyadic)
  | _ => 0

/-- A mixture of texels, each with its share, and bounds that have every other mixture of those that can be taken [3.8.10.2/32 to 41]. One alone is what it is. `others` is what each of the others has. -/
def mix (picks : List (Option Approx × Dyadic)) (others : List Approx) : Approx :=
  let there : List (Approx × Dyadic) := (picks.filter (·.2 ≠ 0)).filterMap fun (x, w) => x.map (·, w)
  match there with
  | [(x, 1)] => others.foldl (fun x other => x.join (match x with | .int .. => .i32 | _ => .f32) other) x
  | _ =>
    let lost := (picks.map fun (x, w) => if x.isNone then w else 0).foldl (· + ·) 0
    let share := (quotient 64 lost ((max there.length 1 : Nat) : Dyadic)).middle
    let sum := there.foldl (fun sum (x, w) => sum + value x * (w + share)) 0
    let ranges := (there.map (·.1) ++ others).mapM fun
      | .float _ range _ => range
      | .int _ low high => some ⟨(low : Dyadic), (high : Dyadic)⟩
      | _ => none
    -- It is only as exact as all that the GL works out.
    .float (Wgsl.roundNearest binary32 sum) (ranges.bind fun
      | first :: rest =>
        let all := rest.foldl Interval.hull first
        if all.isPoint then Wgsl.roundedRange binary32 all else Wgsl.roundedRange binary32 ⟨all.low - inexact all.low, all.high + inexact all.high⟩
      | [] => none) none

/-! ## Levels of detail -/

/-- A level of detail, with all that it can be. -/
structure Detail where
  value : Dyadic
  range : Interval
deriving Inhabited

def Detail.point (x : Dyadic) : Detail := ⟨x, .point x⟩

/-- The logarithm of half of the exponent of a square; of 0 it is far below every level. -/
private def halfLog (square : Interval) : Interval :=
  let of (x : Dyadic) : Interval := match log2 40 x with
    | some i => ⟨i.low * twoTo (-1), i.high * twoTo (-1)⟩
    | none => .point (-10000)
  ⟨(of square.low).low, (of square.high).high⟩

/-- λ_base for the changes of the coordinates from one fragment to the next in x and in y, in texels of the first array [3.8.10.1/1, 2, 14, 15, 19, 20, 24 to 26; 3.9.2.1/14]. Any function between the greatest of these
changes and their sum will do [3.8.10.1/30 to 37]. Of a line it is another one, which is between the same [3.8.10.1/27 to 29]. -/
def Detail.ofChanges (x y : List Interval) : Detail :=
  let square (all : List Interval) : Interval := all.foldl (fun sum i => let a := i.abs; sum.add ⟨a.low * a.low, a.high * a.high⟩) (.point 0)
  let (a, b) := (square x, square y)
  let ideal := halfLog ⟨greatest a.low b.low, greatest a.high b.high⟩
  let most := (x.zip y).map fun (a, b) => (⟨greatest a.abs.low b.abs.low, greatest a.abs.high b.abs.high⟩ : Interval)
  let least_ := most.foldl (fun m i => greatest m i.low) 0
  let sum := most.foldl (fun m i => m + i.high) 0
  let (low, high) := (halfLog (.point (least_ * least_)), halfLog (.point (sum * sum)))
  let slack := twoTo (-10)
  { value := ideal.middle, range := ⟨low.low - slack, high.high + slack⟩ }

/-- λ from λ_base: the bias of the shader is added, which is limited itself [3.8.10.1/5, 8 to 10], and it is brought between two parameters. Where the lower limit is above the higher one it is undefined
[3.8.10.1/6, 7, 13]. -/
def Detail.limited (d : Detail) (s : Parameters) (bias : Interval) (mostBias : Dyadic) : Option Detail :=
  let (low, high) := (s.float "TEXTURE_MIN_LOD", s.float "TEXTURE_MAX_LOD")
  let bias := bias.rising fun x => greatest (-mostBias) (least mostBias x)
  let of (x : Dyadic) : Dyadic := greatest low (least high x)
  if high < low then none else some { value := of (d.value + bias.middle), range := (d.range.add bias).rising of }

/-! ## A lookup -/

/-- The components of a texel, by the letters of its format. -/
def Texture.read (t : Texture) (a : Address) : List (Char × Approx) :=
  let own := t.image a.face a.level
  let (w, h, _) := own.size
  own.format.read ((own.texels[((a.z.toNat * h + a.y.toNat) * w + a.x.toNat)]?).getD own.format.unspecified)

/-- Table 3.23: whether a reference value passes, as 1 or 0 [3.8.15.1/7 to 17]. Of a depth in a fixed point format, the reference is brought between 0 and 1 first [3.8.15.1/3, 4]. -/
def compare (function : Enumerant) (isFixed : Bool) (reference depth : Approx) : Approx :=
  let limited (x : Dyadic) : Dyadic := if isFixed then greatest 0 (least 1 x) else x
  let passes (a b : Dyadic) : Bool := match function with
    | "LEQUAL" => a ≤ b | "GEQUAL" => a ≥ b | "LESS" => a < b | "GREATER" => a > b | "EQUAL" => a = b | "NOTEQUAL" => a ≠ b | "ALWAYS" => true
    | _ => false
  let number (b : Bool) : Approx := .ofFloat (if b then 1 else 0)
  match reference, depth with
  | .float (.finite r) (some i) _, .float (.finite d) (some j) _ =>
    let i := i.rising limited
    let isSure : Bool := function = "ALWAYS" ∨ function = "NEVER" ∨ i.high < j.low ∨ j.high < i.low ∨ i.isPoint ∧ j.isPoint
    if isSure then number (passes (limited r) d) else .float (.finite (if passes (limited r) d then 1 else 0)) (some ⟨0, 1⟩) none
  | _, _ => if function = "ALWAYS" ∨ function = "NEVER" then number (function = "ALWAYS") else .float (.finite 0) (some ⟨0, 1⟩) none

/-- What is asked of a texture. -/
structure Lookup where
  coordinates : List Real'
  /-- Of an array texture. -/
  layer : Option Real' := none
  offset : List Int := []
  reference : Option Approx := none
  detail : Detail
  bias : Interval := .point 0

/-- The most that a bias can be, `MAX_TEXTURE_LOD_BIAS` [3.8.10.1/10]. -/
def mostBias : Dyadic := 2

/-- The texels of a lookup, each with its share. -/
def Texture.selection (t : Texture) (s : Parameters) (q : Lookup) : Selection × Bool :=
  let (small, large) := (s.enum "TEXTURE_MIN_FILTER", s.enum "TEXTURE_MAG_FILTER")
  let (base, last) := (t.baseLevel, t.lastLevel)
  let modes := [s.enum "TEXTURE_WRAP_S", s.enum "TEXTURE_WRAP_T", s.enum "TEXTURE_WRAP_R"]
  let layers : Nat × List Nat := match q.layer with
    | some c => layerOf (t.image 0 base).size.2.2 c
    | none => (0, [])
  let in_ (isLinear : Bool) (level : Nat) : Selection :=
    let size := (t.image 0 level).size
    if t.isCube then selectOnCube isLinear size.1 q.coordinates level
    else
      let own := select isLinear modes size q.coordinates q.offset { level, z := layers.1 }
      { own with others := own.others ++ (layers.2.filter (· ≠ layers.1)).flatMap fun z => own.others.map ({ · with z := (z : Int) }) }
  let half := twoTo (-1)
  let limited := q.detail.limited s q.bias mostBias
  let d := limited.getD q.detail
  -- The array that is the nearest to a level of detail, and the two that it is between [3.8.10.4/1, 20, 22 to 24, 26 to 29, 31, 32; 3.8.10.5/8].
  let nearest (x : Dyadic) (isUp : Bool) : Nat :=
    if x ≤ half then base else if (base : Dyadic) + x > (last : Dyadic) + half then last
    else (if isUp then floor ((base : Dyadic) + x + half) else ceil ((base : Dyadic) + x + half) - 1).toNat
  let isBetween := small.endsWith "MIPMAP_LINEAR"
  let isLinear := small.startsWith "LINEAR"
  -- Where λ is not above 0 the texture is magnified, from the first array alone [3.8.10/1 to 4; 3.8.10.1/11, 12; 3.8.11/1 to 4].
  let minified (x : Dyadic) : List (Nat × Dyadic) :=
    if !Texture.isMipmapped small then [(base, 1)]
    else if !isBetween then [(nearest x false, 1)]
    else if (base : Dyadic) + x ≥ (last : Dyadic) then [(last, 1)]
    else let first := floor x; let part := x - (first : Dyadic); [(base + first.toNat, 1 - part), (base + first.toNat + 1, part)]
  let own : List (Selection × Dyadic) := if d.value ≤ 0 then [(in_ (large = "LINEAR") base, 1)] else (minified d.value).map fun (level, w) => (in_ isLinear level, w)
  let levels : List Nat :=
    if !Texture.isMipmapped small then [base]
    else if limited.isNone then numbersFrom base last |>.map (·.toNat)
    else
      let (low, high) := (greatest 0 d.range.low, d.range.high)
      let (a, b) := if isBetween then (base + (floor low).toNat, base + (ceil high).toNat) else (nearest low false, nearest high true)
      (numbersFrom (min a last) (min b last)).map (·.toNat)
  let others : List Selection := (if d.range.low ≤ 0 ∨ limited.isNone then [in_ (large = "LINEAR") base] else [])
    ++ if 0 < d.range.high ∨ limited.isNone then levels.map (in_ isLinear) else []
  ({ picks := own.flatMap fun (one, w) => one.picks.map fun (a, v) => (a, v * w)
     others := (others.flatMap (·.others)).eraseDups, isAnywhere := others.any (·.isAnywhere) }, (own.any fun (one, _) => one.picks.length > 1) || own.length > 1)

/-- What the filtered texture has, by the letters of its format; of a comparison the one that each depth gives [3.8.8/1; 3.8.10.4/25, 30, 33, 34; 3.8.12/1, 2; 3.8.15/1, 2; 3.8.15.1/1, 2, 5, 6, 18, 19]. -/
def Texture.filtered (t : Texture) (s : Parameters) (q : Lookup) : List (Char × Approx) :=
  let (found, isMixed) := t.selection s q
  let format := (t.image 0 t.baseLevel).format
  let isFixed := (format.components.lookup 'D').any (·.kind.isNormalized)
  let read (a : Address) : List (Char × Approx) :=
    let all := t.read a
    match q.reference, all.lookup 'D' with
    | some r, some depth => [('D', compare (s.enum "TEXTURE_COMPARE_FUNC") isFixed r depth)]
    | _, _ => all
  let own := found.picks.map fun (a, w) => (a.map read, w)
  let taken := found.picks.filterMap (·.1)
  let others := (found.others.filter (!taken.contains ·)).map read
  let anything := if found.isAnywhere then [format.read format.unspecified] else []
  (format.components.filter (·.1 ≠ 'S')).map fun (letter, c) =>
    let of (all : List (Char × Approx)) : Approx := (all.lookup letter).getD (.any .f32)
    let x := mix (own.map fun (all, w) => (all.map of, w)) ((others ++ anything).map of)
    -- How many comparisons a mixture is made of is the implementation's.
    (letter, match x with
      | .float v (some i) none => if q.reference.isSome ∧ isMixed ∧ c.kind ≠ .unsignedInteger ∧ !i.isPoint then .float v (some ⟨0, 1⟩) none else x
      | _ => x)

/-- Table 3.24: the filtered components as a color [2.12.9.4/5, 14, 15; 3.9.2.1/3, 15, 16, 18 to 21]. -/
def baseColor (format : Internal) (all : List (Char × Approx)) : List Approx :=
  let constant (n : Nat) : Approx := if format.isInteger then .ofInt n else .ofFloat (n : Dyadic)
  let row := if isDepthBase format.base then ['D', '0', '0', '1'] else (Gen.baseColors.lookup format.base).getD []
  row.map fun
    | '0' => constant 0
    | '1' => constant 1
    | letter => (all.lookup letter).getD (constant 0)

/-- The color with its components exchanged [3.9.2.1/4 to 12]. -/
def swizzled (format : Internal) (s : Parameters) (c : List Approx) : List Approx :=
  ["TEXTURE_SWIZZLE_R", "TEXTURE_SWIZZLE_G", "TEXTURE_SWIZZLE_B", "TEXTURE_SWIZZLE_A"].map fun name => match s.enum name with
    | "RED" => c.getD 0 (.any .f32) | "GREEN" => c.getD 1 (.any .f32) | "BLUE" => c.getD 2 (.any .f32) | "ALPHA" => c.getD 3 (.any .f32)
    | "ONE" => if format.isInteger then .ofInt 1 else .ofFloat 1
    | _ => if format.isInteger then .ofInt 0 else .ofFloat 0

end Shaders.Gles
