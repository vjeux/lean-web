import JpegXl.Header
import JpegXl.Plane

/-!
# Kinds of transforms, and samples from coefficients (ISO/IEC 18181-1, I.1, I.3.2, I.8 and I.9)

Every block has one of 27 transforms. The coefficients of a block stand in rows as long as its longer side, `c (x, y)` in the row `y`.
-/

namespace JpegXl

/-- A transform (Table I.1): its samples down and across, the matrix that it is multiplied by (Table I.4), and the order of its coefficients (Table I.7). -/
structure Kind where
  rows : Nat := 8
  columns : Nat := 8
  matrix : Nat
  order : Nat
deriving Repr, DecidableEq, Inhabited

namespace Kind

/-- Table I.1, with Tables I.4 and I.7. -/
def all : Array Kind := #[
  { matrix := 0, order := 0 }, { matrix := 1, order := 1 }, { matrix := 2, order := 1 }, { matrix := 3, order := 1 },
  { rows := 16, columns := 16, matrix := 4, order := 2 }, { rows := 32, columns := 32, matrix := 5, order := 3 },
  { rows := 16, columns := 8, matrix := 6, order := 4 }, { rows := 8, columns := 16, matrix := 6, order := 4 },
  { rows := 32, columns := 8, matrix := 7, order := 5 }, { rows := 8, columns := 32, matrix := 7, order := 5 },
  { rows := 32, columns := 16, matrix := 8, order := 6 }, { rows := 16, columns := 32, matrix := 8, order := 6 },
  { matrix := 9, order := 1 }, { matrix := 9, order := 1 },
  { matrix := 10, order := 1 }, { matrix := 10, order := 1 }, { matrix := 10, order := 1 }, { matrix := 10, order := 1 },
  { rows := 64, columns := 64, matrix := 11, order := 7 }, { rows := 64, columns := 32, matrix := 12, order := 8 }, { rows := 32, columns := 64, matrix := 12, order := 8 },
  { rows := 128, columns := 128, matrix := 13, order := 9 }, { rows := 128, columns := 64, matrix := 14, order := 10 }, { rows := 64, columns := 128, matrix := 14, order := 10 },
  { rows := 256, columns := 256, matrix := 15, order := 11 }, { rows := 256, columns := 128, matrix := 16, order := 12 }, { rows := 128, columns := 256, matrix := 16, order := 12 }]

/-- The blocks of 8 × 8 samples that it covers, down and across. -/
def down (own : Kind) : Nat := own.rows / 8
def across (own : Kind) : Nat := own.columns / 8
def blocks (own : Kind) : Nat := own.down * own.across

/-- `bwidth` and `bheight` (I.3.2): how its coefficients stand. -/
def long (own : Kind) : Nat := max own.rows own.columns
def short (own : Kind) : Nat := min own.rows own.columns

end Kind

/-- The sizes in which the coefficients of each order stand, long and short (I.3.2, Table I.7). -/
def orderSizes : Array (Nat × Nat) := (Array.range 13).map fun order => ((Kind.all.find? (·.order = order)).map fun k => (k.long, k.short)).getD (8, 8)

/-- The places of coefficients in the order in which they are coded, the lowest frequencies first (I.3.2). -/
def naturalOrder (long short : Nat) : Array Nat :=
  let (cx, cy) := (long / 8, short / 8)
  let most := max cx cy
  let isLow (p : Nat) : Bool := p % long < cx && p / long < cy
  let key (p : Nat) : Nat × Int :=
    let (x, y) := (p % long * most / cx, p / long * most / cy)
    let two : Int := Int.ofNat x - Int.ofNat y
    (x + y, if (x + y) % 2 = 1 then -two else two)
  let places := Array.range (long * short)
  let high := (places.filter (!isLow ·)).map fun p => (key p, p)
  places.filter isLow ++ (high.qsort fun ((a, b), _) ((c, d), _) => a < c || a = c && b < d).map (·.2)

/-! ## The lowest frequencies (I.8) -/

/-- `ScaleF`, where a line has `size` samples. -/
def scaleOf (frequency size : Nat) : Float :=
  let cos (n : Nat) : Float := Raster.Elementary.cos (Real.pi * Float.ofNat n / Float.ofNat (2 * size))
  1 / (cos frequency * cos (2 * frequency) * cos (4 * frequency))

/-- What is computed once for all blocks. -/
structure Tables where
  cosines : Cosines
  /-- `ScaleF` for each size, by its logarithm less 3. -/
  scales : Array FloatArray
deriving Inhabited

def Tables.new (_ : Unit) : Tables :=
  { cosines := .new (), scales := (Array.range 6).map fun log => (List.range (2 ^ log)).foldl (init := .empty) fun all c => all.push (scaleOf c (8 * 2 ^ log)) }

/-- Puts the coefficients that the low image gives in front of the others. `low` has a sample for each block of 8 × 8 that the transform covers. -/
def Tables.withLow (own : Tables) (kind : Kind) (low : FloatArray) (c : FloatArray) : FloatArray :=
  if kind.blocks = 1 then c.put 0 (low.at_ 0) else
  let (cx, cy) := (kind.long / 8, kind.short / 8)
  let dc := own.cosines.coefficients kind.down kind.across low
  let across := own.scales.getD (Nat.log2 cx) default
  let down := own.scales.getD (Nat.log2 cy) default
  cy.fold (init := c) fun y _ c => cx.fold (init := c) fun x _ c => c.put (y * kind.long + x) (dc.at_ (y * cx + x) * down.at_ y * across.at_ x)

/-! ## The small ones (I.9.3 to I.9.8) -/

/-- An 8 × 8 matrix by a function of its column and row. -/
@[inline] def eight (f : Nat → Nat → Float) : FloatArray := (8 : Nat).fold (init := FloatArray.emptyWithCapacity 64) fun y _ all => (8 : Nat).fold (init := all) fun x _ all => all.push (f x y)

/-- `AuxIDCT2x2` -/
def twos (block : FloatArray) (size : Nat) : FloatArray :=
  let half := size / 2
  let c (x y : Nat) : Float := block.at_ (8 * y + x)
  eight fun x y => if x < size && y < size then
      let (i, j) := (x / 2, y / 2)
      let (a, b, d, e) := (c i j, c (half + i) j, c i (j + half), c (half + i) (j + half))
      match x % 2, y % 2 with
      | 0, 0 => a + b + d + e
      | 1, 0 => a + b - d - e
      | 0, _ => a - b + d - e
      | _, _ => a - b - d + e
    else c x y

/-- A part of the coefficients in rows of `width`, the first of which is another number. -/
def picked (height width : Nat) (first : Float) (of : Nat → Nat → Float) : FloatArray :=
  height.fold (init := .emptyWithCapacity (height * width)) fun y _ all => width.fold (init := all) fun x _ all => all.push (if x = 0 && y = 0 then first else of x y)

/-- I.9.4 -/
def fours (t : Cosines) (block : FloatArray) : FloatArray :=
  let low := twos block 2
  let part (x y : Nat) : FloatArray := t.samples 4 4 (picked 4 4 (low.at_ (8 * y + x)) fun ix iy => block.at_ (8 * (y + iy * 2) + x + ix * 2))
  let all := #[part 0 0, part 1 0, part 0 1, part 1 1]
  eight fun x y => (all.getD (y / 4 * 2 + x / 4) default).at_ (y % 4 * 4 + x % 4)

/-- I.9.5 -/
def hornuss (block : FloatArray) : FloatArray :=
  let low := twos block 2
  let c (x y ix iy : Nat) : Float := block.at_ (8 * (y + iy * 2) + x + ix * 2)
  let center (x y : Nat) : Float :=
    let sum := (List.range 15).foldl (init := (0 : Float)) fun sum k => sum + c x y ((k + 1) % 4) ((k + 1) / 4)
    low.at_ (8 * y + x) - sum / 16
  let centers := #[center 0 0, center 1 0, center 0 1, center 1 1]
  eight fun x y =>
    let (i, j) := (x / 4, y / 4)
    let own := centers.getD (2 * j + i) 0
    match x % 4, y % 4 with
    | 1, 1 => own
    | 0, 0 => c i j 1 1 + own
    | ix, iy => c i j ix iy + own

/-- I.9.6 and I.9.7: two halves, beside each other or one below the other. -/
def halves (t : Cosines) (isBeside : Bool) (block : FloatArray) : FloatArray :=
  let (a, b) := (block.at_ 0, block.at_ 8)
  let part (k : Nat) : FloatArray :=
    let c := picked 4 8 (if k = 0 then a + b else a - b) fun ix iy => block.at_ (8 * (k + iy * 2) + ix)
    if isBeside then t.samples 8 4 c else t.samples 4 8 c
  let (one, two) := (part 0, part 1)
  if isBeside then eight fun x y => (if x < 4 then one else two).at_ (y * 4 + x % 4) else eight fun x y => (if y < 4 then one else two).at_ (y % 4 * 8 + x)

/-- I.9.8. `flipX` and `flipY` say in which corner the part with a basis of its own is. -/
def afv (t : Cosines) (flipX flipY : Bool) (block : FloatArray) : FloatArray :=
  let c (x y : Nat) : Float := block.at_ (8 * y + x)
  let own (j : Nat) : Float := if j = 0 then (c 0 0 + c 0 1 + c 1 0) * 4 else c (j % 4 * 2) (j / 4 * 2)
  let corner : FloatArray := (List.range 16).foldl (init := .emptyWithCapacity 16) fun all k =>
    all.push ((List.range 16).foldl (init := (0 : Float)) fun sum j => sum + own j * (Gen.afvBasis.getD j #[]).getD k 0)
  let beside := t.samples 4 4 (picked 4 4 (c 0 0 - c 1 0 + c 0 1) fun ix iy => c (ix * 2 + 1) (iy * 2))
  let below := t.samples 4 8 (picked 4 8 (c 0 0 - c 0 1) fun ix iy => c ix (1 + iy * 2))
  eight fun x y =>
    if (y < 4) = flipY then below.at_ (y % 4 * 8 + x) else
    if (x < 4) = flipX then beside.at_ (y % 4 * 4 + x % 4) else
    corner.at_ ((if flipY then 3 - y % 4 else y % 4) * 4 + if flipX then 3 - x % 4 else x % 4)

/-- The samples of a block, row by row, from its coefficients (I.9). -/
def Tables.samples (own : Tables) (type : Nat) (c : FloatArray) : FloatArray := match type with
  | 1 => hornuss c
  | 2 => twos (twos (twos c 2) 4) 8
  | 3 => fours own.cosines c
  | 12 => halves own.cosines false c
  | 13 => halves own.cosines true c
  | 14 => afv own.cosines false false c
  | 15 => afv own.cosines true false c
  | 16 => afv own.cosines false true c
  | 17 => afv own.cosines true true c
  | type =>
    let kind := Kind.all.getD type default
    own.cosines.samples kind.rows kind.columns c

end JpegXl
