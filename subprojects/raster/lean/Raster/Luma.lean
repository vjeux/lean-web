import Raster.Space

/-!
# Luma and chroma (ITU-T H.273, 8.3)

What a picture has in the place of red, green and blue, by the number of its matrix. The numbers of a color go from 0 for black to 1 for white, as its transfer function gives them. All is exact, and rounded only where
the text has `Round`. The matrices 10, 11, 13, 14 and 15 need the transfer function itself, and are in `Raster.Signals`, which goes from light to samples.
-/

namespace Raster

/-- The nearest whole number, and of two that are as near the one farther from zero (equation 8). [H.273: 5.4/11, 12] -/
def roundAway (x : Rat) : Int := if x < 0 then -(-x + 1/2).floor else (x + 1/2).floor

namespace Luma

/-- How much of red and of blue is in luma for some primaries (equations 39 to 44). [H.264: E.2.1/120 to 128] -/
def weightsOf (p : Primaries) : Rat × Rat :=
  -- [H.273: 8.3/77 to 81]
  let z (c : Chromaticity) : Rat := 1 - (c.x + c.y)
  let (r, g, b, w) := (p.red, p.green, p.blue, p.white)
  let below := w.y * (r.x * (g.y * z b - b.y * z g) + g.x * (b.y * z r - r.y * z b) + b.x * (r.y * z g - g.y * z r))
  -- [H.273: 8.3/73, 74]
  (r.y * (w.x * (g.y * z b - b.y * z g) + w.y * (b.x * z g - g.x * z b) + z w * (g.x * b.y - b.x * g.y)) / below,
   -- [H.273: 8.3/75, 76]
   b.y * (w.x * (r.y * z g - g.y * z r) + w.y * (g.x * z r - r.x * z g) + z w * (r.x * g.y - g.x * r.y)) / below)

/-- `KR` and `KB` of Table 4, and for 12 and 13 those of the primaries. [H.273: 8.3/71, 154, 155; H.264: E.2.1/118, 119; E.2.1/202/1 to 8] -/
def weights? (number : Nat) (primaries : Option Primaries := none) : Option (Rat × Rat) := match number with
  | 1 => some (2126 / 10000, 722 / 10000)
  | 4 => some (30 / 100, 11 / 100)
  | 5 | 6 => some (299 / 1000, 114 / 1000)
  | 7 => some (212 / 1000, 87 / 1000)
  | 9 | 10 => some (2627 / 10000, 593 / 10000)
  -- [H.273: 8.3/72]
  | 12 | 13 => primaries.map weightsOf
  -- [H.273: 8.3/56, 57, 68, 69]
  | _ => none

/-- Luma and the two of chroma from a color (equations 45 to 47): 0 to 1, and -1/2 to 1/2. -/
def ofColor (weights : Rat × Rat) (r g b : Rat) : Rat × Rat × Rat :=
  let (kr, kb) := weights
  -- [H.273: 8.3/84]
  let y := kr * r + (1 - kr - kb) * g + kb * b
  -- [H.273: 8.3/85, 86]
  (y, (b - y) / (2 * (1 - kb)), (r - y) / (2 * (1 - kr)))

/-- The color back from them. -/
def toColor (weights : Rat × Rat) (y pb pr : Rat) : Rat × Rat × Rat :=
  let (kr, kb) := weights
  -- [H.273: 8.3/86]
  let r := y + 2 * (1 - kr) * pr
  -- [H.273: 8.3/85]
  let b := y + 2 * (1 - kb) * pb
  -- [H.273: 8.3/84]
  (r, (y - kr * r - kb * b) / (1 - kr - kb), b)

/-- spec 065 FR5: a color comes back from its luma and chroma, for all weights that are not the whole of it. -/
theorem toColor_ofColor {kr kb : Rat} (hr : 1 - kr ≠ 0) (hb : 1 - kb ≠ 0) (hg : 1 - kr - kb ≠ 0) (r g b : Rat) :
    toColor (kr, kb) (ofColor (kr, kb) r g b).1 (ofColor (kr, kb) r g b).2.1 (ofColor (kr, kb) r g b).2.2 = (r, g, b) := by
  have back (c y k : Rat) (hk : 1 - k ≠ 0) : y + 2 * (1 - k) * ((c - y) / (2 * (1 - k))) = c := by
    have h2 : (2 : Rat) * (1 - k) ≠ 0 := by grind
    rw [Rat.mul_comm (2 * (1 - k)), Rat.div_mul_cancel h2]
    grind
  simp only [ofColor, toColor, back _ _ _ hr, back _ _ _ hb, Prod.mk.injEq, true_and, and_true]
  have h : kr * r + (1 - kr - kb) * g + kb * b - kr * r - kb * b = g * (1 - kr - kb) := by grind
  rw [h, Rat.mul_div_cancel hg]

/-! ## As samples -/

/-- [H.273: 5.4/3, 5, 7] -/
def clip (bits : Nat) (n : Int) : Nat := (max 0 (min n ((2 ^ bits : Nat) - 1))).toNat

/-- A number of a color as a sample (equations 27 to 29 and 33 to 35), not rounded yet. -/
def scaled (bits : Nat) (isFull : Bool) (e : Rat) : Rat :=
  -- [H.273: 8.3/43, 44]
  let most : Rat := (2 ^ bits : Nat) - 1
  -- [H.273: 8.3/3, 4, 48 to 50, 61 to 63]
  max 0 (min most (if isFull then most * e else (2 ^ (bits - 8) : Nat) * (219 * e + 16)))

/-- The number that such a sample stands for. -/
def unscaled (bits : Nat) (isFull : Bool) (n : Rat) : Rat :=
  -- [H.273: 8.3/3, 4]
  if isFull then n / ((2 ^ bits : Nat) - 1) else (n / (2 ^ (bits - 8) : Nat) - 16) / 219

/-- How many bits the colors have with matrix 0, 8, 16 and 17, where luma has `bits` (equations 23 to 25). [H.273: 8.3/36 to 42; H.264: E.2.1/84, 86, 88] -/
def colorBits (number bits : Nat) : Nat := if number = 16 then bits - 2 else if number = 17 then bits - 1 else bits

/-- The three samples of a color, all of so many bits; none for a matrix that is not here, such as 10 and 13, for which the numbers of a color say too little. -/
def samples? (number : Nat) (weights : Option (Rat × Rat)) (bits : Nat) (isFull : Bool) (r g b : Rat) : Option (Nat × Nat × Nat) :=
  let half : Int := (2 ^ (bits - 1) : Nat)
  let own := scaled (colorBits number bits) isFull
  match number with
  -- Equations 48 to 50.
  -- [H.273: 8.3/10, 93 to 95]
  | 0 => some (clip bits (roundAway (own g)), clip bits (roundAway (own b)), clip bits (roundAway (own r)))
  -- Equations 51 to 53. By their third note a value can be one too large.
  | 8 =>
    let (r, g, b) := (own r, own g, own b)
    -- [H.273: 8.3/97 to 99]
    some (clip bits (roundAway (g / 2 + (r + b) / 4)), clip bits (roundAway (g / 2 - (r + b) / 4) + half), clip bits (roundAway ((r - b) / 2) + half))
  -- Equations 58 to 61.
  | 16 | 17 =>
    let (r, g, b) := (roundAway (own r), roundAway (own g), roundAway (own b))
    -- [H.273: 8.3/109]
    let co := r - b
    -- [H.273: 8.3/110]
    let t := b + co / 2
    -- [H.273: 8.3/111]
    let cg := g - t
    -- [H.273: 8.3/112]
    some (clip bits (t + cg / 2), clip bits (cg + half), clip bits (co + half))
  | 10 | 13 => none
  | _ => weights.map fun weights =>
    let (y, pb, pr) := ofColor weights r g b
    let step : Rat := (2 ^ (bits - 8) : Nat)
    let most : Rat := (2 ^ bits : Nat) - 1
    -- Equations 36 to 38, and 30 to 32.
    -- [H.273: 8.3/65 to 67]
    if isFull then (clip bits (roundAway (most * y)), clip bits (roundAway (most * pb + half)), clip bits (roundAway (most * pr + half)))
    -- [H.273: 8.3/53 to 55]
    else (clip bits (roundAway (step * (219 * y + 16))), clip bits (roundAway (step * (224 * pb + 128))), clip bits (roundAway (step * (224 * pr + 128))))

/-- The color of three samples: red, green and blue. Some samples stand for less than black or more than white, and it's said here as it is. -/
def color? (number : Nat) (weights : Option (Rat × Rat)) (bits : Nat) (isFull : Bool) (y cb cr : Nat) : Option (Rat × Rat × Rat) :=
  let half : Int := (2 ^ (bits - 1) : Nat)
  let deep := colorBits number bits
  let own (n : Int) : Rat := unscaled deep isFull (clip deep n)
  match number with
  -- [H.273: 8.3/10]
  | 0 => some (own cr, own y, own cb)
  -- Equations 54 to 57.
  | 8 =>
    let (cg, co) := ((cb : Int) - half, (cr : Int) - half)
    -- [H.273: 8.3/104]
    let t := (y : Int) - cg
    -- [H.273: 8.3/105 to 107]
    some (own (t + co), own (y + cg), own (t - co))
  -- Equations 62 to 65.
  | 16 | 17 =>
    let (cg, co) := ((cb : Int) - half, (cr : Int) - half)
    -- [H.273: 8.3/115]
    let t := (y : Int) - cg / 2
    -- [H.273: 8.3/117]
    let b : Int := clip deep (t - co / 2)
    -- [H.273: 8.3/116, 118]
    some (own (b + co), own (t + cg), own b)
  | 10 | 13 => none
  | _ => weights.map fun weights =>
    let step : Rat := (2 ^ (bits - 8) : Nat)
    let most : Rat := (2 ^ bits : Nat) - 1
    if isFull then toColor weights (y / most) (((cb : Rat) - half) / most) (((cr : Rat) - half) / most)
    else toColor weights ((y / step - 16) / 219) ((cb / step - 128) / 224) ((cr / step - 128) / 224)

end Luma

end Raster
