/- Ported from libjpeg-turbo 3.2.2, and under its licenses, which are in `spec-data/libjpeg-turbo/3.2.2/LICENSE.md` with what is changed. This software is based in part on the work of the Independent JPEG Group. -/
import Images.Jpeg.Libjpeg.Scans

/-!
# What browsers show of a JPEG file

T.81 says what a decoder makes of a right file, and leaves two things open: how exact the inverse transform is, and what comes of a file that breaks the rules. Browsers have libjpeg-turbo for both, and so `show_` is a decoder
of its own, by what libjpeg-turbo 3.2.2 does. `Images.Jpeg.decode` stays the one of the text: it ends where a file is damaged, and says where. Files that are right have the same coefficients in both, and samples that are by 1
other ones at most.

Here the coefficients become samples, small components become as large as the image, and the colors become red, green and blue. For a progressive file that ends early the coefficients that no scan had are guessed first, from the
DC coefficients of the 24 blocks around each one.

An image is made in strips: one for each row of units. Its lines stand by themselves, and those of strips for which no data came are one line that is there many times.
-/

namespace Images.Jpeg.Libjpeg

open Images.Gen.Jpeg

/-! ## Blocks of which not everything is known -/

-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdcoefct.c#L385-L393
/-- Of the coefficients 0 to 9 of the zig-zag sequence, but in another order, the place in a block. -/
def guessed : List Nat := [0, 1, 8, 16, 9, 2, 3, 10, 17, 24]

-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdcoefct.c#L657-L829
/-- What the DC coefficients around a block count for each of these, row by row: when nothing but DC coefficients is known, … -/
def farWeights : List (List Int64) := [
  [-2, -6, -8, -6, -2, -6, 6, 42, 6, -6, -8, 42, 152, 42, -8, -6, 6, 42, 6, -6, -2, -6, -8, -6, -2],
  [-1, -1, 0, 1, 1, -3, 13, 0, -13, 3, -3, 38, 0, -38, 3, -3, 13, 0, -13, 3, -1, -1, 0, 1, 1],
  [-1, -3, -3, -3, -1, -1, 13, 38, 13, -1, 0, 0, 0, 0, 0, 1, -13, -38, -13, 1, 1, 3, 3, 3, 1],
  [0, 0, 1, 0, 0, 0, 2, 7, 2, 0, 0, -5, -14, -5, 0, 0, 2, 7, 2, 0, 0, 0, 1, 0, 0],
  [-1, 0, 0, 0, 1, 0, 9, 0, -9, 0, 0, 0, 0, 0, 0, 0, -9, 0, 9, 0, 1, 0, 0, 0, -1],
  [0, 0, 0, 0, 0, 0, 2, -5, 2, 0, 1, 7, -14, 7, 1, 0, 2, -5, 2, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 2, 0, -2, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 1, -3, 1, 0, 0, 0, 0, 0, 0, 0, -1, 3, -1, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, -3, 0, 3, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 1, 2, 1, 0, 0, 0, 0, 0, 0, 0, -1, -2, -1, 0, 0, 0, 0, 0, 0]]

-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdcoefct.c#L657-L739
/-- … and when more is known, for the first six; the DC coefficient stays then. -/
def nearWeights : List (List Int64) := [
  [],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -7, 50, 0, -50, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, -7, 0, 0, 0, 0, 50, 0, 0, 0, 0, 0, 0, 0, 0, 0, -50, 0, 0, 0, 0, 7, 0, 0],
  [0, 0, -1, 0, 0, 0, 0, 13, 0, 0, 0, 0, -24, 0, 0, 0, 0, 13, 0, 0, 0, 0, -1, 0, 0],
  [0, -1, 0, 1, 0, -1, 10, 0, -10, 1, 0, 0, 0, 0, 0, 1, -10, 0, 10, -1, 0, 1, 0, -1, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 13, -24, 13, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdcoefct.c#L403-L465
/-- Whether an image has blocks to guess in: a progressive one whose first coefficients are not all known to their last bit, though each component has its DC coefficients, and no step for them is 0. -/
def isGuessed (r : Reader) : Bool :=
  r.isProgressive && r.parts.all (fun p => p.steps.any (fun steps => guessed.all fun k => numberAt steps k ≠ 0) && 0 ≤ p.known[0]!) && r.parts.any fun p => (List.range 9).any fun k => p.known[k + 1]! ≠ 0

-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdcoefct.c#L556-L829
/-- The coefficients of the block in column `x` and row `y` of a component, with guesses where the first ones are 0 and not known to be. Rows behind the last good one go by what was known before the last scan. -/
def guess (r : Reader) (p : Part) (steps : ByteArray) (rows : Array ByteArray) (x y : Nat) : ByteArray :=
  let own := rows[y]!
  let own : ByteArray := if own.isEmpty then ⟨.replicate 128 0⟩ else own.extract (128 * x) (128 * (x + 1))
  let known := if r.lastWhole < y / p.header.V then (if 1 < r.scans then p.before else .replicate 64 (-1)) else p.known
  let isFar := (List.range 9).all fun k => known[k + 1]! = -1
  -- How many rows this row of units has, and how many rows the image has if all have so many: past them the last one stands for the others.
  let image := y / p.header.V
  let inUnit := if image + 1 < r.down then p.header.V else if p.rows % p.header.V = 0 then p.header.V else p.rows % p.header.V
  let number := image * inUnit + y % p.header.V
  let below := inUnit * r.down
  let own_ := y % p.header.V
  let row (k : Nat) : Nat := if r.manner.isOld then match k with
    | 0 => if 1 < own_ || 1 < image then y - 2 else if 0 < number then y - 1 else y
    | 1 => if 0 < number then y - 1 else y
    | 2 => y
    | 3 => if own_ + 1 < inUnit || image + 1 < r.down then y + 1 else y
    | _ => if own_ + 2 < inUnit || image + 2 < r.down then y + 2 else if own_ + 1 < inUnit || image + 1 < r.down then y + 1 else y
  else match k with
    | 0 => if 1 < number then y - 2 else if 0 < number then y - 1 else y
    | 1 => if 0 < number then y - 1 else y
    | 2 => y
    | 3 => if number + 1 < below then y + 1 else y
    | _ => if number + 2 < below then y + 2 else if number + 1 < below then y + 1 else y
  let column (k : Nat) : Nat := if r.manner.isOld && p.columns = 2 && 4 ≤ x + k then 0 else min (x + k - 2) (p.columns - 1)
  let around : Array Int64 := .ofFn fun k : Fin 25 =>
    let own := rows[row (k.val / 5)]!
    if own.isEmpty then 0 else (numberAt own (64 * column (k.val % 5))).toInt16.toInt64
  let step (k : Nat) : Int64 := (numberAt steps k).toUInt64.toInt64
  let sum (weights : List Int64) : Int64 := (weights.foldl (init := ((0 : Int64), 0)) fun (sum, k) w => (sum + w * around[k]!, k + 1)).1 * step 0
  let nearest (num step : Int64) (Al : Int) : UInt16 :=
    let size := (step * 128 + if num < 0 then -num else num) / (step * 256)
    let most : Int64 := 1 <<< Al.toInt64
    let size := if 0 < Al && most ≤ size then most - 1 else size
    (if num < 0 then -size else size).toUInt64.toUInt16
  let all := (if isFar then farWeights else nearWeights).zip guessed |>.zipIdx
  let ac := all.foldl (init := own) fun out ((weights, k), n) => if n ≠ 0 && known[n]! ≠ 0 && numberAt out k = 0 then setNumber out k (nearest (sum weights) (step k) known[n]!) else out
  if isFar then setNumber ac 0 (nearest (sum (farWeights.headD [])) (step 0) 0) else ac

/-! ## Strips -/

/-- How long a line of a component is in a strip. -/
def Reader.length (r : Reader) (p : Part) : Nat := r.side * p.across

/-- A strip for which no data came. -/
def Reader.blank (r : Reader) : Strip where
  bands := r.parts.map fun p =>
    let sample : Nat := if r.isLossless then p.start * 2 ^ p.shift % 2 ^ (if r.precision ≤ 8 then 8 else 16) else 2 ^ (r.precision - 1)
    .replicate (r.length p * (r.side * p.header.V)) sample.toUInt32
  isBlank := true

/-- Whether no data came for a strip. Where coefficients are guessed, those two rows of blocks around it count, too. -/
def Reader.isBlankAt (r : Reader) (image : Nat) : Bool :=
  let around := if isGuessed r then 2 else 0
  (r.parts.zip r.numbers.rows).all fun (p, rows) =>
    let first := image * p.header.V - around
    (List.range (p.header.V + 2 * around)).all fun k => (rows.getD (first + k) .empty).isEmpty

-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdcoefct.c#L302-L370
-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdlossls.c#L218-L225
-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jddiffct.c#L294-L337
/-- The samples of a strip. -/
def Reader.strip (r : Reader) (blank : Strip) (isGuessed : Bool) (image : Nat) : Strip :=
  let of (p : Part) (rows : Array ByteArray) (band : Band) : Band :=
    let length := r.length p
    let steps := p.steps.getD ⟨.replicate 128 0⟩
    let samples := if r.precision = 8 then samples8 else samples12
    Nat.fold p.header.V (init := band) fun k _ band =>
      let y := image * p.header.V + k
      let row := rows.getD y .empty
      if r.isLossless then
        if row.isEmpty then band
        else
          let shift := p.shift.toUInt32
          let most : UInt32 := if r.precision ≤ 8 then 0xFF else 0xFFFF
          Nat.fold p.columns (init := band) fun x _ band => band.set! (k * length + x) (((numberAt row x).toUInt32 <<< shift) &&& most)
      else if p.rows ≤ y then band
      else if isGuessed then Nat.fold p.columns (init := band) fun x _ band => samples steps (guess r p steps rows x y) 0 band (8 * (k * length + x)) length
      else if row.isEmpty then band
      else Nat.fold p.columns (init := band) fun x _ band => samples steps row (64 * x) band (8 * (k * length + x)) length
  { bands := (r.parts.zip r.numbers.rows).zipWith (fun (p, rows) band => of p rows band) blank.bands, isBlank := false }

/-- What libjpeg-turbo gives for a file. -/
structure Shown where
  width : Nat
  height : Nat
  /-- How many bits a sample has. -/
  precision : Nat
  colors : Colors
  /-- The lines of the image, those that are the same one behind the other only once with how many they are. A pixel has its samples beside each other: gray, red, green and blue, or cyan, magenta, yellow and black, each with one
  byte, or with two and the higher one first when it has more than 8 bits. -/
  runs : Array (Nat × ByteArray)
deriving Inhabited

/-- All lines of the image. -/
def Shown.lines (s : Shown) : Array ByteArray := s.runs.flatMap fun (count, line) => .replicate count line

/-- How many samples of each component a line of the image has, and how many lines there are. -/
def Reader.sizes (r : Reader) : Array (Nat × Nat) := let headers := r.headers; r.parts.map fun p => (columns headers r.width p.header, lines headers r.height p.header)

-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdsample.c#L65-L132
/-- Line `y` of the image, which is in strip `image`. It looks for the neighbors of a sample in the two lines around it, which can be in the strip before or behind. -/
def Reader.line (r : Reader) (sizes : Array (Nat × Nat)) (before here after : Strip) (image y : Nat) : ByteArray :=
  let headers := r.headers
  let (h, v) := (mostH headers, mostV headers)
  let ofPart (p : Part) (i : Nat) : Line :=
    let (count, lines) := sizes[i]!
    let length := r.length p
    let inStrip := r.side * p.header.V
    let at_ (l : Nat) : Line :=
      let strip := if l / inStrip < image then before else if l / inStrip = image then here else after
      ⟨strip.bands[i]!, l % inStrip * length⟩
    let v := v / p.header.V
    larger r.width (h / p.header.H) v count y (!r.isLossless) (at_ (y / v)) (at_ (neighbor lines y))
  converted r.colors r.precision r.width (r.parts.mapIdx fun i p => ofPart p i) .empty

-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdapistd.c#L325-L373
/-- The pixels of what has been read. -/
def Reader.shown (r : Reader) : Shown :=
  let isGuessed := isGuessed r
  let blank := r.blank
  let stripOf (image : Nat) : Strip := if r.down ≤ image || r.isBlankAt image then blank else r.strip blank isGuessed image
  let line := r.line r.sizes
  let inStrip := r.side * mostV r.headers
  -- Whether the strip before this one had no data around it either, so that its lines are the same.
  let isPlain (image : Nat) : Bool := 0 < image && (image = 1 || r.isBlankAt (image - 2))
  let step (image : Nat) (all : Array (Nat × ByteArray) × Strip × Strip) : Array (Nat × ByteArray) × Strip × Strip :=
    let (out, before, here) := all
    let after := stripOf (image + 1)
    let count := min (r.height - image * inStrip) inStrip
    let out :=
      if before.isBlank && here.isBlank && after.isBlank then
        match out.back? with
        -- A strip like the one before it.
        | some (many, own) => if isPlain image then out.set! (out.size - 1) (many + count, own) else out.push (count, line before here after image (image * inStrip))
        | none => out.push (count, line before here after image 0)
      else Nat.fold count (init := out) fun k _ out => out.push (1, line before here after image (image * inStrip + k))
    (out, here, after)
  let (runs, _) := Nat.fold r.down (init := (#[], blank, stripOf 0)) fun image _ all => step image all
  { width := r.width, height := r.height, precision := r.precision, colors := r.colors, runs }

/-- What libjpeg-turbo 3.2.2 shows of a file, or why it refuses it. -/
def show_ (data : ByteArray) (limits : Limits := {}) : Except Refusal Shown :=
  match readImage.run { data, limits } with
  | .error why _ => .error why
  | .ok _ r => .ok r.shown

end Images.Jpeg.Libjpeg
