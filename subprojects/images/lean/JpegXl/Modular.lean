import JpegXl.Entropy

/-!
# Modular images (ISO/IEC 18181-1, annex H)

Whole numbers in channels. Each is a difference from what the samples around it make one expect, and what the context of this difference is, and how one expects, a tree of
decisions says by the same samples. Before that the channels were transformed: colors were mixed, or put into a palette, or halved into an average and a rest.
-/

namespace JpegXl

/-- A channel, with by how many halvings it has fewer samples than the image across and down, or -1 for one that isn't part of the image (H.1). -/
structure Channel where
  width : Nat
  height : Nat
  hshift : Int := 0
  vshift : Int := 0
  /-- Row by row, and none before they are decoded. -/
  samples : Array Int := #[]
deriving Repr, Inhabited

namespace Channel

@[inline] def at_ (own : Channel) (x y : Nat) : Int := own.samples.getD (y * own.width + x) 0

def make (own : Channel) (sample : Nat → Nat → Int) : Channel :=
  { own with samples := own.height.fold (init := Array.emptyWithCapacity (own.width * own.height)) fun y _ all =>
      own.width.fold (init := all) fun x _ all => all.push (sample x y) }

/-- A part of a channel, as large as there is of it. -/
def part (own : Channel) (left top width height : Nat) : Channel :=
  let width := min width (own.width - left)
  let height := min height (own.height - top)
  make { own with width, height } fun x y => own.at_ (left + x) (top + y)

/-- Puts samples at a place. -/
def paste (own : Channel) (left top : Nat) (piece : Channel) : Channel :=
  { own with samples := piece.height.fold (init := own.samples) fun y _ all =>
      piece.width.fold (init := all) fun x _ all => all.setIfInBounds ((top + y) * own.width + left + x) (piece.at_ x y) }

def isSameSize (a b : Channel) : Bool := a.width = b.width && a.height = b.height

end Channel

/-- A number as 32 bits have it (4.2). -/
@[inline] def narrow (n : Int) : Int := if -2147483648 ≤ n && n ≤ 2147483647 then n else (n + 2 ^ 31) % 2 ^ 32 - 2 ^ 31

/-! ## The tree of contexts (H.4.2) -/

structure Leaf where
  context : Nat
  predictor : Nat
  offset : Int
  factor : Int
deriving Repr, Inhabited

inductive Tree where
  | leaf (own : Leaf)
  /-- The first branch is taken where the property is more than the value. -/
  | node (property : Nat) (value : Int) (more less : Tree)
deriving Repr, Inhabited

/-- A tree with the distributions of its contexts. -/
structure Contexts where
  tree : Tree
  coder : Coder
  /-- How many properties it asks for, and whether for those of the self-correcting predictor. -/
  properties : Nat
  usesWeights : Bool
deriving Inhabited

inductive Row where
  | leaf (own : Leaf)
  | node (property : Nat) (value : Int)
deriving Inhabited

/-- Puts rows together to a tree, from the last one on: those below a row come after it, in their order. -/
def assembled (rows : Array Row) : Option Tree :=
  let (all, _) := rows.foldr (init := ((#[] : Array Tree), 0)) fun row (waiting, first) => match row with
    | .leaf own => (waiting.push (.leaf own), first)
    | .node property value =>
      -- The two that are waiting longest are its own.
      let more := waiting.getD (first + 1) (.leaf default)
      let less := waiting.getD first (.leaf default)
      (waiting.push (.node property value more less), first + 2)
  all.back?

/-- How deep a tree is, how many properties it asks for, and whether one asks for the errors of the self-correcting predictor or for itself. -/
def Tree.asks : Tree → Nat × Nat × Bool
  | leaf own => (0, 0, own.predictor = 6)
  | node property _ a b =>
    let (d, n, w) := a.asks
    let (e, m, v) := b.asks
    (max d e + 1, max (property + 1) (max n m), property = 15 || w || v)

/-- Reads a tree with the distributions of its leaves (H.4.2). It has no more rows than are allowed. -/
def readTree (most : Nat) : M Contexts := do
  let own ← readCoder 6
  own.start
  let mut rows : Array Row := #[]
  let mut left := 1
  let mut leaves := 0
  for _ in [0:most + 1] do
    if left = 0 then break
    if most ≤ rows.size + left - 1 then throw (.limit "tree")
    left := left - 1
    let property ← own.uint 1
    if 0 < property then
      rows := rows.push (.node (property - 1) (signed (← own.uint 0)))
      left := left + 2
    else
      let predictor ← own.uint 2
      must "H.3" (predictor ≤ 13)
      let offset := signed (← own.uint 3)
      let log ← own.uint 4
      must "H.4.2" (log ≤ 30)
      let bits ← own.uint 5
      must "H.4.2" (bits ≤ 1 <<< (31 - log) - 2)
      rows := rows.push (.leaf { context := leaves, predictor, offset, factor := Int.ofNat ((bits + 1) <<< log) })
      leaves := leaves + 1
  own.finish
  let some tree := assembled rows | wrong "H.4.2"
  let (depth, properties, usesWeights) := tree.asks
  within_ (depth ≤ ·.depth)
  return { tree, coder := ← readCoder leaves, properties, usesWeights }

/-! ## The self-correcting predictor (H.5) -/

/-- `WPHeader` (Table H.5). -/
structure Weighted where
  p1 : Int := 16
  p2 : Int := 10
  p3 : Array Int := #[7, 7, 7, 0, 0]
  w : Array Nat := #[13, 12, 12, 12]
deriving Repr, Inhabited

def Weighted.read : M Weighted := do
  if ← bool then return {}
  let five : M Int := return Int.ofNat (← u 5)
  return { p1 := ← five, p2 := ← five, p3 := ← many 5 five, w := ← many 4 (u 4) }

/-- What the predictor keeps of each sample of a row: how far it was off, and how far each of its four parts was. -/
structure Errors where
  whole : Array Int
  parts : Array Nat
deriving Inhabited

/-- What it says of a sample: eight times what it expects, its four parts, and the greatest error around it. -/
structure Guess where
  value : Int := 0
  a : Int := 0
  b : Int := 0
  c : Int := 0
  d : Int := 0
  most : Int := 0
deriving Inhabited

/-- `error2weight` -/
@[inline] def weightOf (sum most : Nat) : Nat :=
  let shift := Nat.log2 (sum + 1) - 5
  4 + ((most * (2 ^ 24 / ((sum >>> shift) + 1))) >>> shift)

/-- Expects a sample by those around it and by the errors there (H.5.2). `above` and `own` are of the row above and of this one. -/
@[inline] def Weighted.guess (h : Weighted) (above own : Errors) (x width : Nat) (hasAbove : Bool) (n nw ne w nn : Int) : Guess :=
  let isFirst := x = 0
  let isLast := x + 1 = width
  let eN := if hasAbove then above.whole.getD x 0 else 0
  let eW := if isFirst then 0 else own.whole.getD (x - 1) 0
  let eNW := if hasAbove && !isFirst then above.whole.getD (x - 1) 0 else eN
  let eNE := if hasAbove && !isLast then above.whole.getD (x + 1) 0 else eN
  let (n, nw, ne, w, nn) := (n * 8, nw * 8, ne * 8, w * 8, nn * 8)
  let a := w + ne - n
  let b := n - (((eW + eN + eNE) * h.p1) >>> 5)
  let c := w - (((eW + eN + eNW) * h.p2) >>> 5)
  let p (i : Nat) : Int := h.p3.getD i 0
  let d := n - ((eNW * p 0 + eN * p 1 + eNE * p 2 + (nn - n) * p 3 + (nw - w) * p 4) >>> 5)
  let weight (i : Nat) : Nat :=
    let up (x : Nat) : Nat := above.parts.getD (4 * x + i) 0
    let back (x : Nat) : Nat := own.parts.getD (4 * x + i) 0
    let eN := if hasAbove then up x else 0
    let eW := if isFirst then 0 else back (x - 1)
    let eNW := if hasAbove && !isFirst then up (x - 1) else eN
    let eNE := if hasAbove && !isLast then up (x + 1) else eN
    let eWW := if x < 2 then 0 else back (x - 2)
    -- The text takes the remainder before it adds the last one at the right edge; its own suite has a file for which that is too early.
    let sum := eN + eW + eNW + eWW + eNE + if isLast then eW else 0
    weightOf (sum % 2 ^ 32) (h.w.getD i 0)
  let (wa, wb, wc, wd) := (weight 0, weight 1, weight 2, weight 3)
  let log := Nat.log2 (wa + wb + wc + wd) + 1
  let (wa, wb, wc, wd) := (wa >>> (log - 5), wb >>> (log - 5), wc >>> (log - 5), wd >>> (log - 5))
  let all := wa + wb + wc + wd
  let sum : Int := Int.ofNat (all >>> 1) - 1 + a * Int.ofNat wa + b * Int.ofNat wb + c * Int.ofNat wc + d * Int.ofNat wd
  let value := (sum * Int.ofNat (2 ^ 24 / all)) >>> 24
  -- Where the three errors don't all have the same sign.
  let differs (a b : Int) : Bool := (a < 0) != (b < 0)
  let isWithin := differs eN eW || differs eN eNW || (eN = eW && eN = eNW)
  let value := if isWithin then max (min w (min n ne)) (min value (max w (max n ne))) else value
  let greater (a b : Int) : Int := if b.natAbs > a.natAbs then b else a
  { value, a, b, c, d, most := greater (greater (greater eW eN) eNW) eNE }

/-- What is kept of a sample once it is known (H.5.1). -/
@[inline] def Errors.push (own : Errors) (g : Guess) (value : Int) : Errors :=
  let v := value * 8
  let off (part : Int) : Nat := ((part - v).natAbs + 3) >>> 3
  { whole := own.whole.push (narrow (g.value - v)), parts := (((own.parts.push (off g.a)).push (off g.b)).push (off g.c)).push (off g.d) }

/-! ## Decoding a channel (H.3) -/

/-- The samples around one (Table H.2). -/
structure Around where
  n : Int
  nw : Int
  ne : Int
  w : Int
  nn : Int
  nee : Int
  ww : Int
deriving Inhabited

/-- What stands around a sample, also at the edges (H.3). -/
@[inline] def around (samples : Array Int) (width x y : Nat) : Around :=
  let at_ (back up : Nat) (ahead : Nat := 0) : Int := samples.getD ((y - up) * width + x + ahead - back) 0
  let w := if 0 < x then at_ 1 0 else if 0 < y then at_ 0 1 else 0
  let n := if 0 < y then at_ 0 1 else w
  let nw := if 0 < x && 0 < y then at_ 1 1 else w
  let ne := if x + 1 < width && 0 < y then at_ 0 1 1 else n
  let nn := if 1 < y then at_ 0 2 else n
  let nee := if x + 2 < width && 0 < y then at_ 0 1 2 else ne
  let ww := if 1 < x then at_ 2 0 else w
  { n, nw, ne, w, nn, nee, ww }

/-- Table H.3 -/
@[inline] def predicted (a : Around) (g : Int) (predictor : Nat) : Int := match predictor with
  | 0 => 0
  | 1 => a.w
  | 2 => a.n
  | 3 => (a.w + a.n).tdiv 2
  | 4 => if (a.n - a.nw).natAbs < (a.w - a.nw).natAbs then a.w else a.n
  | 5 => max (min a.w a.n) (min (a.w + a.n - a.nw) (max a.w a.n))
  | 6 => (g + 3) >>> 3
  | 7 => a.ne
  | 8 => a.nw
  | 9 => a.ww
  | 10 => (a.w + a.nw).tdiv 2
  | 11 => (a.n + a.nw).tdiv 2
  | 12 => (a.n + a.ne).tdiv 2
  | _ => (6 * a.n - 2 * a.nn + 7 * a.w + a.ww + a.nee + 3 * a.ne + 8).tdiv 16

/-- The leaf for the properties of a sample (H.4.1). -/
@[specialize] def Tree.find (property : Nat → Int) : Tree → Leaf
  | leaf own => own
  | node k value more less => if property k > value then more.find property else less.find property

/-- Decodes the samples of a channel. `before` are the channels before it that have its size, the nearest one first (H.4.1). -/
def readChannel (own : Contexts) (h : Weighted) (index stream widest : Nat) (before : List Channel) (channel : Channel) : M Channel := do
  let width := channel.width
  let before := before.toArray
  let mut samples : Array Int := Array.emptyWithCapacity (width * channel.height)
  let mut above : Errors := { whole := #[], parts := #[] }
  for y in [0:channel.height] do
    let mut row : Errors := { whole := Array.emptyWithCapacity width, parts := Array.emptyWithCapacity (4 * width) }
    let mut gradient : Int := 0
    for x in [0:width] do
      let a := around samples width x y
      let g := if own.usesWeights then h.guess above row x width (0 < y) a.n a.nw a.ne a.w a.nn else {}
      let nine := a.w + a.n - a.nw
      let property (k : Nat) : Int := narrow <| match k with
        | 0 => Int.ofNat index
        | 1 => Int.ofNat stream
        | 2 => Int.ofNat y
        | 3 => Int.ofNat x
        | 4 => Int.ofNat a.n.natAbs
        | 5 => Int.ofNat a.w.natAbs
        | 6 => a.n
        | 7 => a.w
        | 8 => if 0 < x then a.w - gradient else a.w
        | 9 => nine
        | 10 => a.w - a.nw
        | 11 => a.nw - a.n
        | 12 => a.n - a.ne
        | 13 => a.n - a.nn
        | 14 => a.w - a.ww
        | 15 => g.most
        | k => match before[(k - 16) / 4]? with
          | none => 0
          | some other =>
            let c := other.at_ x y
            let w := if 0 < x then other.at_ (x - 1) y else 0
            let n := if 0 < y then other.at_ x (y - 1) else w
            let nw := if 0 < x && 0 < y then other.at_ (x - 1) (y - 1) else w
            let e := max (min w n) (min (w + n - nw) (max w n))
            match (k - 16) % 4 with
            | 0 => Int.ofNat c.natAbs
            | 1 => c
            | 2 => Int.ofNat (c - e).natAbs
            | _ => c - e
      let leaf := own.tree.find property
      let difference := signed (← own.coder.uint leaf.context widest)
      -- A sample is kept in 32 bits, also where the encoder went beyond them (4.4).
      let value := narrow (difference * leaf.factor + leaf.offset + predicted a g.value leaf.predictor)
      samples := samples.push value
      if own.usesWeights then row := row.push g value
      gradient := narrow nine
    above := row
  return { channel with samples }

/-! ## Transforms (H.6) -/

/-- `SqueezeParams` (Table H.9). -/
structure Squeeze where
  isHorizontal : Bool
  isInPlace : Bool
  begin_ : Nat
  count : Nat
deriving Repr, Inhabited

/-- `TransformInfo` (Table H.7). -/
inductive Transform where
  | rct (begin_ type : Nat)
  | palette (begin_ count colors deltas predictor : Nat)
  | squeeze (steps : Array Squeeze)
deriving Repr, Inhabited

def Transform.read : M Transform := do
  let begin_ := u32 (.bits 3) (.bits 6 8) (.bits 10 72) (.bits 13 1096)
  match ← u 2 with
  | 0 =>
    let first ← begin_
    let type ← u32 (.value 6) (.bits 2) (.bits 4 2) (.bits 6 10)
    must "H.6.3" (type < 42)
    return .rct first type
  | 1 =>
    let first ← begin_
    let count ← u32 (.value 1) (.value 3) (.value 4) (.bits 13 1)
    let colors ← u32 (.bits 8) (.bits 10 256) (.bits 12 1280) (.bits 16 5376)
    let deltas ← u32 (.value 0) (.bits 8 1) (.bits 10 257) (.bits 16 1281)
    let predictor ← u 4
    must "H.6.4" (predictor ≤ 13)
    return .palette first count colors deltas predictor
  | 2 =>
    let count ← u32 (.value 0) (.bits 4 1) (.bits 6 9) (.bits 8 41)
    return .squeeze (← many count do
      let (isHorizontal, isInPlace) := (← bool, ← bool)
      return { isHorizontal, isInPlace, begin_ := ← begin_, count := ← u32 (.value 1) (.value 2) (.value 3) (.bits 4 4) })
  | _ => wrong "H.6.1"

/-- Channels, the first of which say what the others mean (H.1). -/
structure Channels where
  all : Array Channel
  meta_ : Nat := 0
deriving Inhabited

/-- How many of the channels come before the first one that is too large for a group. -/
def Channels.first (own : Channels) (group : Nat) : Nat :=
  ((List.range own.all.size).find? fun i => own.meta_ ≤ i && (group < (own.all.getD i default).width || group < (own.all.getD i default).height)).getD own.all.size

/-- The steps of a squeeze that says none (H.6.2.1). -/
def defaultSteps (own : Channels) : Array Squeeze :=
  let first := own.meta_
  let count := own.all.size - first
  let one := own.all.getD first default
  let two := own.all.getD (first + 1) default
  let chroma : Array Squeeze := if 2 < count && one.isSameSize two then
      #[{ isHorizontal := true, isInPlace := false, begin_ := first + 1, count := 2 }, { isHorizontal := false, isInPlace := false, begin_ := first + 1, count := 2 }]
    else #[]
  let step (isHorizontal : Bool) : Squeeze := { isHorizontal, isInPlace := true, begin_ := first, count }
  let half (n : Nat) : Nat := (n + 1) / 2
  let (w, h) := (one.width, one.height)
  let (steps, h) := if w ≤ h && 8 < h then (chroma.push (step false), half h) else (chroma, h)
  (List.range 64).foldl (init := (steps, w, h)) (fun (steps, w, h) _ =>
    let (steps, w) := if 8 < w then (steps.push (step true), half w) else (steps, w)
    let (steps, h) := if 8 < h then (steps.push (step false), half h) else (steps, h)
    (steps, w, h)) |>.1

/-- Puts some channels where others begin. -/
def inserted (all : Array Channel) (place : Nat) (more : Array Channel) : Array Channel := all.extract 0 place ++ more ++ all.extract place all.size

/-- What channels there are after a transform, before anything of them is decoded, and the transform with all that it doesn't say itself. -/
def Transform.shape (own : Transform) (c : Channels) : M (Channels × Transform) := do
  match own with
  | .rct first _ =>
    let one := c.all.getD first default
    must "H.6.3" ((c.meta_ ≤ first && first + 3 ≤ c.all.size || first + 3 ≤ c.meta_) &&
      one.isSameSize (c.all.getD (first + 1) default) && one.isSameSize (c.all.getD (first + 2) default))
    return (c, own)
  | .palette first count colors _ _ =>
    let one := c.all.getD first default
    must "H.6.4" (0 < count && first + count ≤ c.all.size && (c.meta_ ≤ first || first + count ≤ c.meta_) && (c.all.extract first (first + count)).all one.isSameSize)
    let meta_ := if first < c.meta_ then c.meta_ + 2 - count else c.meta_ + 1
    let table : Channel := { width := colors, height := count, hshift := -1, vshift := -1 }
    return ({ all := #[table] ++ c.all.extract 0 (first + 1) ++ c.all.extract (first + count) c.all.size, meta_ }, own)
  | .squeeze steps =>
    let steps := if steps.isEmpty then defaultSteps c else steps
    let mut c := c
    for step in steps do
      let last := step.begin_ + step.count
      must "H.6.2.1" (last ≤ c.all.size && (c.meta_ ≤ step.begin_ || step.isInPlace && last ≤ c.meta_))
      let place := if step.isInPlace then last else c.all.size
      let mut rest := #[]
      for i in [step.begin_:last] do
        let one := c.all.getD i default
        must "H.6.2.1" (0 < one.width && 0 < one.height)
        let up (n : Int) : Int := if 0 ≤ n then n + 1 else n
        let (kept, residue) : Channel × Channel := if step.isHorizontal then
            let kept := { one with width := (one.width + 1) / 2, hshift := up one.hshift }
            (kept, { kept with width := one.width / 2 })
          else
            let kept := { one with height := (one.height + 1) / 2, vshift := up one.vshift }
            (kept, { kept with height := one.height / 2 })
        c := { c with all := c.all.setIfInBounds i kept }
        rest := rest.push residue
      c := { all := inserted c.all place rest, meta_ := if step.begin_ < c.meta_ then c.meta_ + step.count else c.meta_ }
    return (c, .squeeze steps)

/-- `tendency` (H.6.2.2) -/
def tendency (a b c : Int) : Int :=
  if b ≤ a && c ≤ b then
    let x := (4 * a - 3 * c - b + 6).tdiv 12
    let x := if x - x % 2 > 2 * (a - b) then 2 * (a - b) + 1 else x
    if x + x % 2 > 2 * (b - c) then 2 * (b - c) else x
  else if a ≤ b && b ≤ c then
    let x := (4 * a - 3 * c - b - 6).tdiv 12
    let x := if x + x % 2 < 2 * (a - b) then 2 * (a - b) - 1 else x
    if x - x % 2 < 2 * (b - c) then 2 * (b - c) else x
  else 0

/-- Two samples from an average and a rest, by the sample before them and the average behind. -/
@[inline] def unsqueezed (average residue before next : Int) : Int × Int :=
  let difference := residue + tendency before average next
  let first := average + difference.tdiv 2
  (first, first - difference)

/-- `horiz_isqueeze` and `vert_isqueeze` (H.6.2.2, H.6.2.3): a line of averages and one of rests are one of samples. -/
def unsqueeze (isHorizontal : Bool) (one two : Channel) : Channel :=
  let out : Channel := if isHorizontal then { one with width := one.width + two.width, hshift := one.hshift - 1 } else { one with height := one.height + two.height, vshift := one.vshift - 1 }
  let (lines, averages, rests) := if isHorizontal then (one.height, one.width, two.width) else (one.width, one.height, two.height)
  let of (c : Channel) (line i : Nat) : Int := if isHorizontal then c.at_ i line else c.at_ line i
  let place (line i : Nat) : Nat := if isHorizontal then line * out.width + i else i * out.width + line
  { out with samples := lines.fold (init := Array.replicate (out.width * out.height) 0) fun line _ all =>
      let (all, _) := rests.fold (init := (all, (0 : Int))) fun i _ (all, before) =>
        let average := of one line i
        let (a, b) := unsqueezed average (of two line i) (if i = 0 then average else before) (if i + 1 < averages then of one line (i + 1) else average)
        ((all.setIfInBounds (place line (2 * i)) a).setIfInBounds (place line (2 * i + 1)) b, b)
      if rests < averages then all.setIfInBounds (place line (2 * rests)) (of one line rests) else all }

/-- The colors of a pixel before they were mixed (H.6.3). -/
@[inline] def unmixed (type : Nat) (a b c : Int) : Int × Int × Int :=
  let kind := type % 7
  let (d, e, f) := if kind = 6 then
      let t := a - (c >>> 1)
      let e := c + t
      let f := t - (b >>> 1)
      (f + b, e, f)
    else
      let c := if kind % 2 = 1 then c + a else c
      let b := match kind / 2 with | 1 => b + a | 2 => b + ((a + c) >>> 1) | _ => b
      (a, b, c)
  match type / 7 with
  | 0 => (d, e, f)
  | 1 => (f, d, e)
  | 2 => (e, f, d)
  | 3 => (d, f, e)
  | 4 => (e, d, f)
  | _ => (f, e, d)

-- From https://github.com/libjxl/jxl-rs/blob/v0.8.0/jxl/src/frame/modular/transforms/palette.rs#L194-L222
-- From https://github.com/libjxl/libjxl/blob/v0.13.0/lib/jxl/modular/encoding/encoding.cc#L554-L684
/-- The color of an index that stands in no palette, or in the one that is known without being told (H.6.4). In browsers a fourth channel is 0 wherever the palette has no number for it. -/
def paletteColor (table : Channel) (depth : Nat) (index : Int) (channel : Nat) (isBrowser : Bool := false) : Int :=
  let top : Int := 2 ^ depth - 1
  if 0 ≤ index then
    if index < table.width then table.at_ index.toNat channel else
    if isBrowser && 3 ≤ channel then 0 else
    let index := index.toNat - table.width
    if index < 64 then (Int.ofNat ((index >>> (2 * channel)) % 4) * top) / 4 + 2 ^ (depth - 3)
    else (Int.ofNat ((index - 64) / 5 ^ channel % 5) * top) / 4
  else if channel < 3 then
    let index := (-index - 1).toNat % 143
    let (r, g, b) := Gen.kDeltaPalette.getD ((index + 1) / 2) (0, 0, 0)
    let value := match channel with | 0 => r | 1 => g | _ => b
    let value := if index % 2 = 0 then -value else value
    if 8 < depth then value * 2 ^ (min depth 24 - 8) else value
  else 0

/-- One channel of an image with a palette. A color that is a difference is added to what a predictor expects. -/
def paletted (h : Weighted) (table indices : Channel) (deltas predictor depth : Nat) (isBrowser : Bool) (channel : Nat) : Channel :=
  let width := indices.width
  let usesWeights := predictor = 6
  let (samples, _) := indices.height.fold (init := ((Array.emptyWithCapacity (width * indices.height) : Array Int), ({ whole := #[], parts := #[] } : Errors)))
    fun y _ (samples, above) =>
      width.fold (init := (samples, ({ whole := #[], parts := #[] } : Errors))) fun x _ (samples, row) =>
        let index := indices.at_ x y
        let color := paletteColor table depth index channel isBrowser
        if index < deltas || usesWeights then
          let a := around samples width x y
          let g := if usesWeights then h.guess above row x width (0 < y) a.n a.nw a.ne a.w a.nn else {}
          let value := narrow (if index < deltas then color + predicted a g.value predictor else color)
          (samples.push value, if usesWeights then row.push g value else row)
        else (samples.push color, row)
  { indices with samples }

/-- Undoes a transform (H.6), where samples of colors have so many bits. -/
def Transform.undo (own : Transform) (h : Weighted) (depth : Nat) (isBrowser : Bool) (all : Array Channel) : Array Channel := match own with
  | .rct first type =>
    let one := all.getD first default
    let two := all.getD (first + 1) default
    let three := all.getD (first + 2) default
    let (a, b, c) := one.samples.size.fold (init := (one.samples, two.samples, three.samples)) fun i _ (a, b, c) =>
      let (x, y, z) := unmixed type (a.getD i 0) (b.getD i 0) (c.getD i 0)
      (a.setIfInBounds i (narrow x), b.setIfInBounds i (narrow y), c.setIfInBounds i (narrow z))
    ((all.setIfInBounds first { one with samples := a }).setIfInBounds (first + 1) { two with samples := b }).setIfInBounds (first + 2) { three with samples := c }
  | .palette first count _ deltas predictor =>
    let table := all.getD 0 default
    let indices := all.getD (first + 1) default
    all.extract 1 (first + 1) ++ (Array.range count).map (paletted h table indices deltas predictor depth isBrowser) ++ all.extract (first + 2) all.size
  | .squeeze steps => steps.foldr (init := all) fun step all =>
    let last := step.begin_ + step.count
    let place := if step.isInPlace then last else all.size - step.count
    let joined := (Array.range step.count).map fun i => unsqueeze step.isHorizontal (all.getD (step.begin_ + i) default) (all.getD (place + i) default)
    all.extract 0 step.begin_ ++ joined ++ all.extract last place ++ all.extract (place + step.count) all.size

/-! ## An image (H.2) -/

/-- What stands before the channels (Table H.1), and what the channels are then. -/
structure Coded where
  channels : Channels
  weighted : Weighted
  transforms : Array Transform
  contexts? : Option Contexts
deriving Inhabited

/-- Reads the header, and the tree if the image has one of its own. -/
def readCoded (channels : Array Channel) (global? : Option Contexts) (group? : Option Nat := none) : M Coded := do
  if channels.isEmpty then return { channels := { all := #[] }, weighted := {}, transforms := #[], contexts? := none }
  let usesGlobal ← bool
  let weighted ← Weighted.read
  let count ← u32 (.value 0) (.value 1) (.bits 4 2) (.bits 8 18)
  within_ (count ≤ ·.transforms)
  let read ← many count Transform.read
  let mut own : Channels := { all := channels }
  let mut transforms := #[]
  for one in read do
    let (next, one) ← one.shape own
    within_ (next.all.size ≤ ·.channels)
    own := next
    transforms := transforms.push one
  if usesGlobal then
    must "H.2" global?.isSome
    return { channels := own, weighted, transforms, contexts? := global? }
  -- Those that are to be decoded with it: what the transforms have made of the channels, as far as it is for this part of the frame (annex M).
  let samples := (own.all.extract 0 ((group?.map own.first).getD own.all.size)).foldl (fun n one => n + one.width * one.height) 0
  return { channels := own, weighted, transforms, contexts? := some (← readTree (min (2 ^ 20) (1024 + samples))) }

/-- Decodes those channels that are to be decoded here, and leaves the others as they are. -/
def Coded.read (own : Coded) (stream : Nat) (isHere : Nat → Channel → Bool) : M Coded := do
  let some contexts := own.contexts? | return own
  let here := (List.range own.channels.all.size).filter fun i =>
    let one := own.channels.all.getD i default
    isHere i one && 0 < one.width && 0 < one.height
  -- A stream begins and ends also where nothing is in it.
  let widest := here.foldl (fun most i => max most (own.channels.all.getD i default).width) 0
  contexts.coder.start
  let mut all := own.channels.all
  for i in here do
    let one := all.getD i default
    let before := if contexts.properties ≤ 16 then [] else (List.range i).reverse.filterMap fun j => do
      let other ← all[j]?
      if other.isSameSize one && other.hshift = one.hshift && other.vshift = one.vshift then some other else none
    all := all.setIfInBounds i (← readChannel contexts own.weighted i stream widest before one)
  contexts.coder.finish
  return { own with channels := { own.channels with all } }

/-- The channels as they were before the transforms. -/
def Coded.undone (own : Coded) (depth : Nat) (isBrowser : Bool) : Array Channel := own.transforms.foldr (init := own.channels.all) fun one all => one.undo own.weighted depth isBrowser all

/-- A whole image that stands by itself (H.2). `depth` is how many bits the samples of the image have that is decoded, whatever these channels are for: a palette goes by it behind its end (H.6.4). -/
def readModular (depth : Nat) (channels : Array Channel) (stream : Nat) (global? : Option Contexts) : M (Array Channel) := do
  let own ← readCoded channels global?
  return (← own.read stream fun _ _ => true).undone depth (← read).isBrowser

end JpegXl
