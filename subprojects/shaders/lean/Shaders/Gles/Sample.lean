import Shaders.Gles.Texture

/-!
# Sampling

What a lookup in a texture gives (OpenGL ES 3.0, §3.8.8 to §3.8.12, §3.8.15, §2.12.9, §3.9.2.1). A number in brackets is that of a sentence of OpenGL ES 3.0. Numbers are not worked out exactly, so a coordinate has a range, and
what a lookup gives has the bounds of all texels that can be in it.
-/

namespace Shaders.Gles

open Raster.Real
open Shaders.Wgsl (Approx)

/-- A number that is used for a coordinate or a level of detail, with all that it can be; none if it isn't known at all. -/
abbrev Real' := Dyadic × Option Interval

/-- So much a number can be off after a calculation that nobody says more of: one part in 10^5 and less [2.1.1/1 to 4]. -/
def inexact (x : Dyadic) : Dyadic := abs x * twoTo (-16)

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

def numbersFrom (first last : Int) : List Int := (List.range (last - first + 1).toNat).map fun k => first + Int.ofNat k

/-- A place between two things in a row: the first of them, and the share of the second one, with all that this can be. -/
structure Step where
  first : Int
  part : Dyadic := 0
  range : Interval := .point 0
deriving Inhabited

/-- The place that is taken, and the others that it can be. -/
structure Row where
  own : Step
  others : List Step := []
deriving Inhabited

/-- So many places are followed; where there are more, nothing is said of where it is. -/
def mostSteps : Int := 32

/-- The places for a number between two others: the whole number before it and the rest. None if there are too many. -/
def rowWithin (isBetween : Bool) (x : Dyadic) (range : Interval) : Option Row :=
  let at_ (i : Int) (x : Dyadic) : Step := if isBetween then ⟨i, x - (i : Dyadic), ⟨greatest 0 (range.low - (i : Dyadic)), least 1 (range.high - (i : Dyadic))⟩⟩ else ⟨i, 0, .point 0⟩
  let (first, last) := (floor range.low, floor range.high)
  if last - first > mostSteps then none
  else some { own := at_ (floor x) x, others := ((numbersFrom first last).filter (· ≠ floor x)).map fun i => at_ i (greatest (i : Dyadic) range.low) }

/-- Where a coordinate is along an axis of `size` texels, moved by an offset [3.8.10.1/16 to 18, 21, 22]: at the texel that it is in [3.8.10.2/4 to 8], or between the two whose middles are beside it
[3.8.10.2/15, 22 to 31]. None: nothing is known of it. -/
def rowOf (isLinear : Bool) (size : Nat) (c : Real') (offset : Int) : Option Row := do
  let of (x : Dyadic) : Dyadic := (size : Dyadic) * x + (offset : Dyadic)
  let range ← c.2
  let (low, high) := (of range.low, of range.high)
  let slack := inexact (greatest (abs low) (abs high))
  let half := if isLinear then twoTo (-1) else 0
  rowWithin isLinear (of c.1 - half) ⟨low - slack - half, high + slack - half⟩

/-- The layer of an array texture: the nearest one, and of two that are as near the even one or the other [3.8.10.2/12 to 14, 17, 42, 43]. -/
def layerOf (count : Nat) (c : Real') : Nat × List Nat :=
  let of (n : Int) : Nat := (max 0 (min ((count : Int) - 1) n)).toNat
  let own := of (roundEven c.1)
  (own, (match c.2 with
    | none => List.range count
    | some range => (numbersFrom (of (roundEven range.low)) (of (floor (range.high + twoTo (-1))))).map (fun (n : Int) => n.toNat)).filter (· ≠ own))

/-! ## Mixing -/

/-- Two numbers that are mixed by the share of the second one. -/
private def between (s : Step) (a b : Approx) : Approx :=
  if s.range = .point 0 then a
  else match a, b with
    | .float (.finite x) i _, .float (.finite y) j _ =>
      let at_ (w : Dyadic) (x y : Dyadic) : Dyadic := x * (1 - w) + y * w
      .float (.finite (at_ s.part x y)) (do
        let (i, j) := (← i, ← j)
        let (v, w) := (s.range.low, s.range.high)
        return ⟨least (at_ v i.low j.low) (at_ w i.low j.low), greatest (at_ v i.high j.high) (at_ w i.high j.high)⟩) none
    | .float v _ _, _ => .float v none none
    | _, _ => .any .f32

private def joined (a b : List Approx) : List Approx := (a.zip b).map fun (a, b) => a.join (match a with | .int .. => .i32 | _ => .f32) b

/-- What comes of a row: of the place that is taken, with the bounds of all that it can be. `isMixed`: both things at a place are mixed. -/
def Row.mix (r : Row) (isMixed : Bool) (at_ : Int → List Approx) : List Approx :=
  let one (s : Step) : List Approx := if isMixed then ((at_ s.first).zip (at_ (s.first + 1))).map fun (a, b) => between s a b else at_ s.first
  r.others.foldl (fun all s => joined all (one s)) (one r.own)

/-- A filter on texels that lie in rows: `rows` has one for each axis, the last axis first, and `read` what a texel has [3.8.10.2/10, 11, 15, 31 to 41]. -/
def filter (isLinear : Bool) (read : List Int → List Approx) : List Row → List Int → List Approx
  | [], place => read place
  | r :: rest, place => r.mix isLinear fun k => filter isLinear read rest (k :: place)

/-- A number that was mixed, which is as exact as what the GL works out. -/
private def settled : Approx → Approx
  | .float (.finite x) range _ => .float (Wgsl.roundNearest binary32 x) (range.bind fun i =>
      Wgsl.roundedRange binary32 (if i.isPoint then i else ⟨i.low - inexact i.low, i.high + inexact i.high⟩)) none
  | x => x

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

/-- A filter on the faces of a cube map. What its wrap modes are is nothing to it [3.8.9.1/1, 2]. Beyond a corner the mean of the other three texels is taken; it can be any number, if these are not the same
[3.8.9.1/6 to 8]. -/
def filterCube (isLinear : Bool) (size : Nat) (read : Nat → Int → Int → List Approx) (direction : List Real') : Option (List Approx) := do
  let inside (i : Int) : Int := max 0 (min (size - 1) i)
  let texel (face : Nat) (place : List Int) : List Approx :=
    let (x, y) := (place.headD 0, place.getD 1 0)
    if !isLinear then read face (inside x) (inside y)
    else match across size face x y with
      | some (g, x, y) => read g x y
      | none =>
        let three := [(inside x, inside y), (x, inside y), (inside x, y)].filterMap fun (x, y) => (across size face x y).map fun (g, x, y) => read g x y
        match three with
        | first :: rest => if rest.all (· = first) then first else first.zipIdx.map fun (a, i) =>
            let sum := three.foldl (fun sum all => sum + match all.getD i a with | .float (.finite x) _ _ => x | _ => 0) 0
            .float (.finite (quotient 64 sum 3).middle) none none
        | [] => []
  let on (face : Nat) (s t : Real') : Option (List Approx) := do filter isLinear (texel face) [← rowOf isLinear size t 0, ← rowOf isLinear size s 0] []
  let ranges ← direction.mapM (·.2)
  let (own, s, t) ← (facesOf (direction.map fun c => .point c.1)).head?
  let taken : Real' × Real' := ((s.middle, some s), (t.middle, some t))
  -- The place that is taken, in the bounds of all that it can be on its face.
  let all := facesOf (ranges.map fun i => ⟨i.low - inexact i.low, i.high + inexact i.high⟩)
  let first ← match all.lookup own with
    | some (s, t) => on own (taken.1.1, some s) (taken.2.1, some t)
    | none => on own taken.1 taken.2
  let others ← (all.filter (·.1 ≠ own)).mapM fun (face, s, t) => on face (s.middle, some s) (t.middle, some t)
  return others.foldl joined first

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
def Texture.read (t : Texture) (face level : Nat) (x y z : Int) (isLinear : Bool := true) : List (Char × Approx) :=
  let own := t.image face level
  let (w, h, _) := own.size
  own.format.read ((own.texels[((z.toNat * h + y.toNat) * w + x.toNat)]?).getD own.format.unspecified) isLinear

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

/-- What the filter of a level gives, `isLinear` or the nearest texel [3.8.10.2/1 to 3]: the components of the format in their order, or the comparison with a reference value [3.8.15/1, 2; 3.8.15.1/1, 2, 5, 6]. -/
private def Texture.atLevel (t : Texture) (s : Parameters) (q : Lookup) (isRaw isLinear : Bool) (level : Nat) : Option (List Approx) :=
  let format := t.format
  let isFixed := (format.components.lookup 'D').any (·.kind.isNormalized)
  let read (face : Nat) (x y z : Int) : List Approx :=
    let all := t.read face level x y z (!isRaw)
    match q.reference, all.lookup 'D' with
    | some r, some depth => [compare (s.enum "TEXTURE_COMPARE_FUNC") isFixed r depth]
    | _, _ => all.map (·.2)
  let size := (t.image 0 level).size
  if t.isCube then filterCube isLinear size.1 (read · · · 0) q.coordinates
  else
    let axes : List (Nat × Enumerant × Real' × Int) := ((([size.1, size.2.1, size.2.2].zip ["TEXTURE_WRAP_S", "TEXTURE_WRAP_T", "TEXTURE_WRAP_R"]).zip q.coordinates).zipIdx).map fun (((n, mode), c), i) =>
      (n, s.enum mode, c, q.offset.getD i 0)
    let wrapped (place : List Int) : List Int := (place.zip axes).map fun (k, n, mode, _) => wrap mode n k
    let rows : Option (List Row) := axes.reverse.mapM fun (one : Nat × Enumerant × Real' × Int) => rowOf isLinear one.1 one.2.2.1 one.2.2.2
    rows.map fun rows =>
      let on (z : Nat) : List Approx := filter isLinear (fun place => match wrapped place with
        | [x, y, z] => read 0 x y z
        | [x, y] => read 0 x y z
        | _ => []) rows []
      match q.layer with
      | none => on 0
      | some c => let (own, others) := layerOf size.2.2 c; others.foldl (fun all z => joined all (on z)) (on own)

/-- The array that is the nearest to a level of detail, or for one that is between two the other one [3.8.10.4/22 to 24; 3.8.10.5/8]. -/
def nearestLevel (base last : Nat) (x : Dyadic) (isUp : Bool) : Nat :=
  let half := twoTo (-1)
  if x ≤ half then base else if (base : Dyadic) + x > (last : Dyadic) + half then last
  else (if isUp then floor ((base : Dyadic) + x + half) else ceil ((base : Dyadic) + x + half) - 1).toNat

/-- What comes of a level of detail: one where the texture is magnified, from the first array alone [3.8.10/1 to 4; 3.8.10.1/11, 12; 3.8.11/1 to 4], and one where it's minified, from the nearest array or from the two that it
is between [3.8.10.4/1, 20, 21, 25 to 34]. None: nothing is known of where it is. -/
private def Texture.atDetail (t : Texture) (s : Parameters) (d : Detail) (at_ : Bool → Nat → Option (List Approx)) : Option (List Approx) := do
  let (small, large) := (s.enum "TEXTURE_MIN_FILTER", s.enum "TEXTURE_MAG_FILTER")
  let (base, last) := (t.baseLevel, t.lastLevel)
  let isLinear := small.startsWith "LINEAR"
  let magnified : Unit → Option (List Approx) := fun _ => at_ (large = "LINEAR") base
  let minified (x : Dyadic) (range : Interval) : Option (List Approx) := do
    if !isMipmapped small then at_ isLinear base
    else if small.endsWith "MIPMAP_LINEAR" then
      -- From the last array on there is nothing behind it.
      let most : Dyadic := ((last - base : Nat) : Dyadic)
      let of (x : Dyadic) : Dyadic := greatest 0 (least most x)
      let row ← rowWithin true (of x) (range.rising of)
      let needed := (row.own :: row.others).flatMap fun s => if s.range = .point 0 then [s.first] else [s.first, s.first + 1]
      let all ← needed.eraseDups.mapM fun k => do pure (k, ← at_ isLinear (min last (base + k.toNat)))
      return row.mix true fun k => (all.lookup k).getD ((all.head?.map (·.2)).getD [])
    else
      let own := nearestLevel base last x false
      let all := (numbersFrom (nearestLevel base last range.low false) (nearestLevel base last range.high true)).map (·.toNat)
      let first ← at_ isLinear own
      return (← (all.filter (· ≠ own)).mapM (at_ isLinear)).foldl joined first
  if d.range.high ≤ 0 then magnified ()
  else if 0 < d.range.low then minified d.value d.range
  else
    let (a, b) := (← magnified (), ← minified (greatest 0 d.value) ⟨0, d.range.high⟩)
    return if d.value ≤ 0 then joined a b else joined b a

/-- What the filtered texture has, by the letters of its format [3.8.8/1; 3.8.12/1, 2]. Where sRGB is made linear behind the filter and not before it, that is right as well [3.8.16/3]. -/
def Texture.filtered (t : Texture) (s : Parameters) (q : Lookup) : List (Char × Approx) :=
  let format := t.format
  -- Where λ is undefined it can be any [3.8.10.1/7].
  let d := (q.detail.limited s q.bias mostBias).getD ⟨q.detail.value, ⟨-10000, 10000⟩⟩
  let way (isRaw : Bool) : Option (List Approx) := t.atDetail s d (t.atLevel s q isRaw)
  let isMixed : Bool := ["TEXTURE_MIN_FILTER", "TEXTURE_MAG_FILTER"].any fun name => s.enum name ≠ "NEAREST" ∧ s.enum name ≠ "NEAREST_MIPMAP_NEAREST"
  let letters := format.components.map (·.1)
  let all := if format.isSRGB ∧ isMixed then do return joined (← way false) ((letters.zip (← way true)).map fun (c, x) => format.decoded c x) else way false
  match all with
  | none => if q.reference.isSome then [('D', .float (.finite 0) (some ⟨0, 1⟩) none)] else format.read format.unspecified
  | some all =>
    let all := if isMixed ∧ !format.isInteger then all.map settled else all
    -- Of several comparisons, how the result hangs on how many of them pass is the implementation's [3.8.15.1/18, 19].
    if q.reference.isSome then [('D', match all.headD (.any .f32) with
      | .float v (some i) _ => if i.isPoint then .float v (some i) none else .float v (some ⟨0, 1⟩) none
      | x => x)]
    else letters.zip all

/-- Table 3.24: the filtered components as a color [2.12.9.4/5, 14, 15, 21; 3.9.2.1/3, 15, 16, 18 to 21, 27]. -/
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
