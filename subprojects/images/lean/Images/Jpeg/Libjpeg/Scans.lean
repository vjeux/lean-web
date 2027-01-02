/- Ported from libjpeg-turbo 3.2.2, and under its licenses, which are in `spec-data/libjpeg-turbo/3.2.2/LICENSE.md` with what is changed. This software is based in part on the work of the Independent JPEG Group. -/
import Images.Jpeg.Libjpeg.Coders

/-!
# How libjpeg-turbo goes through the scans of a file

The first scan says how the whole file is decoded: when it has all components of a sequential frame, it is the only one. Otherwise all scans are read up to the end of the image, and each may write over what the ones before
it have left.
-/

namespace Images.Jpeg.Libjpeg

open Images.Gen.Jpeg

/-! ## The beginning of a scan -/

-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdinput.c#L54-L92
/-- What the frame has to be for this decoder when its header is read, … -/
def checkFrame : R Unit := do
  let r ← get
  if 65500 < r.width || 65500 < r.height || 10 < r.parts.size then throw .size
  if let some which := r.limits.beyond? r.width r.height then throw (.limit which)
  if if r.isLossless then r.precision < 2 || 16 < r.precision else r.precision ≠ 8 && r.precision ≠ 12 then throw .precision
  if r.parts.any fun p => p.header.H = 0 || 4 < p.header.H || p.header.V = 0 || 4 < p.header.V then throw .sampling

-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdinput.c#L110-L157
-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdmaster.c#L539-L677
-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdsample.c#L550-L557
-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdcolor.c#L716-L717
/-- … and when it begins to decode, and the room for its components. -/
def beginFrame : R Unit := do
  let r ← get
  let (h, v) := (mostH r.headers, mostV r.headers)
  if r.parts.any fun p => h % p.header.H ≠ 0 || v % p.header.V ≠ 0 then throw .sampling
  let colors := r.colorsNow
  if r.frame = 0xCB || r.isLossless && (colors = .ycc || colors = .ycck) then throw .lossless
  let parts := r.parts.map fun p =>
    { p with
      columns := overUp (r.width * p.header.H) (h * r.side), rows := overUp (r.height * p.header.V) (v * r.side)
      across := r.across * p.header.H, down := r.down * p.header.V }
  let numbers : Numbers := { rows := parts.map fun p => .replicate p.down .empty, blank := parts.map fun p => ⟨.replicate (2 * p.across * r.side ^ 2) 0⟩ }
  let states : ByteArray := ⟨.replicate 5121 0⟩
  modify fun r => { r with colors, parts, numbers, states := Compression.setByte states fixed 113 }

-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdphuff.c#L126-L144
/-- The bits that a scan of a progressive frame gives, and which ones were there before it. -/
def noteBand (r : Reader) (p : Part) : Part :=
  let before := (List.range (max r.Se 9 + 1)).foldl (init := p.before) fun before k => if min r.Ss 1 ≤ k then before.set! k (if 1 < r.scans then p.known[k]! else 0) else before
  { p with before, known := (List.range (r.Se + 1)).foldl (init := p.known) fun known k => if r.Ss ≤ k then known.set! k r.Al else known }

/-- The tables that a scan decodes with, for each of its components. -/
abbrev Tables := Array (Codes × Codes)

-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdarith.c#L209-L226
/-- The contexts of the tables of a scan as they are at its beginning, and at that of each restart interval. -/
def clearContexts (r : Reader) : Reader :=
  let clear (states : ByteArray) (first count : Nat) : ByteArray := (List.range count).foldl (init := states) fun states i => Compression.setByte states (first + i) 0
  let hasDc := !r.isProgressive || r.Ss = 0 && r.Ah = 0
  let hasAc := !r.isProgressive || r.Ss ≠ 0
  let states := r.members.foldl (init := r.states) fun states (_, dc, ac) =>
    let states := if hasDc then clear states (dcAt dc) 64 else states
    if hasAc then clear states (acAt ac) 256 else states
  let zeros := .replicate r.members.size 0
  { r with states, C := 0, A := 0, CT := -16, last := if hasDc then zeros.map Int.ofNat else r.last, contexts := if hasDc then zeros else r.contexts }

-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdinput.c#L160-L237
-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdinput.c#L261-L285
-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdhuff.c#L78-L132
-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdphuff.c#L81-L191
-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdlossls.c#L241-L272
-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdlhuff.c#L82-L125
-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jddiffct.c#L92-L116
-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jstdhuff.c#L53-L144
/-- The beginning of a scan: whether it can be one, its quantization tables, which stay for all later scans of a component, and its codes. -/
def beginScan : R Tables := do
  modify fun r => { r with finished := 0 }
  let r ← get
  let headerOf (i : Nat) : FrameComponent := (r.parts[i]!).header
  if 1 < r.members.size && 10 < r.members.foldl (init := 0) (fun sum (i, _) => sum + (headerOf i).H * (headerOf i).V) then throw .sampling
  if !r.isLossless then
    for (i, _) in r.members do
      if (r.parts[i]!).steps.isNone then
        let some steps := (r.quantization[(headerOf i).Tq]?).join | throw .table
        modify fun r => { r with parts := r.parts.modify i fun p => { p with steps := some steps } }
  if r.isProgressive then
    let isBand := if r.Ss = 0 then r.Se = 0 else r.Ss ≤ r.Se && r.Se < 64 && r.members.size = 1
    if !isBand || r.Ah ≠ 0 && r.Al ≠ r.Ah - 1 || 13 < r.Al then throw .scan
    modify fun r => { r with parts := r.members.foldl (init := r.parts) fun parts (i, _) => parts.modify i (noteBand r) }
  if r.isLossless && (r.Ss = 0 || 7 < r.Ss || r.Se ≠ 0 || r.Ah ≠ 0 || r.precision ≤ r.Al) then throw .scan
  let units := if let #[(i, _)] := r.members then (r.parts[i]!).columns else r.across
  if r.isLossless && r.interval % units ≠ 0 then throw .scan
  modify fun r => { r with bits := 0, left := 0, isShort := false, run := 0, toRestart := r.interval, last := .replicate r.members.size 0, contexts := .replicate r.members.size 0 }
  if r.isArithmetic then
    modify clearContexts
    return #[]
  -- A sequential frame has the tables of annex K where a file has none.
  let hasTypical := !r.isLossless && !r.isProgressive
  let tableOf (all : Array (Option Huffman)) (typical : Array Huffman) (place highest : Nat) : R Codes :=
    match (all[place]?).join.orElse fun _ => if hasTypical then typical[place]? else none with
    | none => throw .table
    | some table => match codesOf table highest with
      | none => throw .table
      | some codes => pure codes
  r.members.mapM fun (_, dc, ac) => do
    let hasDc := !r.isProgressive || r.Ss = 0 && r.Ah = 0
    let hasAc := !r.isLossless && !r.isProgressive || r.isProgressive && r.Ss ≠ 0
    let own ← if hasDc then tableOf r.dc #[luminanceDc, chrominanceDc] dc (if r.isLossless then 16 else 15) else pure default
    return (own, ← if hasAc then tableOf r.ac #[luminanceAc, chrominanceAc] ac 255 else pure default)

/-! ## Units of blocks -/

-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdhuff.c#L511-L542
-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdarith.c#L198-L230
/-- Behind so many units there's a restart marker. The bits that are left don't count. -/
def restartNow : R Unit := do
  modify fun r => { r with hasPassed := r.hasPassed || 8 ≤ r.left, left := 0 }
  nextRestart
  modify fun r =>
    let r := { r with last := r.last.map fun _ => 0, run := 0, toRestart := r.interval, isShort := r.isShort && r.unread ≠ 0 }
    if r.isArithmetic then clearContexts r else r

/-- Whether a scan whose bits have run out gets no other ones: there are no restarts, or a marker stands there that none of them passes over. The arithmetic coder begins again at each of them, with zeros. -/
def Reader.isStuck (r : Reader) : Bool := r.interval = 0 || !r.isArithmetic && 0xC0 ≤ r.unread && !(0xD0 ≤ r.unread && r.unread ≤ 0xD7)

/-- The units of a group, each with where it is in the first one. -/
def placesOf (order : Order) : Array DataUnit := (Array.range order.size).map (order.unit 0)

-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdhuff.c#L551-L653
-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdphuff.c#L289-L357
-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdphuff.c#L451-L494
-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdarith.c#L402-L428
-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdarith.c#L461-L463
-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdarith.c#L504-L624
/-- The next block of component `c` of the scan. The answer is whether the data go on. -/
def block (tables : Tables) (c : Nat) : R Bool := do
  let r ← get
  let (_, dc, ac) := r.members[c]!
  let one : Int64 := 1 <<< r.Al.toUInt64.toInt64
  if r.isArithmetic then
    if !r.isProgressive then
      if !(← dcDecision c dc) then return false
      put 0 (← get).last[c]!.toInt64
      bandDecisions 63 ac 1 64 1
    else if r.Ss = 0 then
      if r.Ah = 0 then
        if !(← dcDecision c dc) then return false
        put 0 ((← get).last[c]!.toInt64 * one)
      else if ← decide fixed then addBit one
      return true
    else if r.Ah = 0 then bandDecisions r.Se ac one 64 r.Ss
    else laterDecisions r.Se ac (lastOf r r.Se) one 64 r.Ss
  else
    let (dc, ac) := tables[c]!
    if !r.isProgressive then
      put 0 (← dcNumber c dc)
      sequentialBand ac 64 1
    else if r.Ss = 0 then
      if r.Ah = 0 then
        let v ← dcNumber c dc
        if v < -0x80000000 || 0x80000000 ≤ v then throw .coefficient
        put 0 (v * one)
      else if (← take 1) = 1 then addBit one
    else if r.Ah = 0 then
      if 0 < r.run then modify fun r => { r with run := r.run - 1 } else firstBand r.Se one ac 64 r.Ss
    else laterBand r.Se one ac 65 r.Ss
    return true
where
  addBit (one : Int64) : R Unit := do
    let value ← coefficient 0
    if value &&& one = 0 then put 0 (value + one)
  /-- The last coefficient up to this one that is not 0, but for the first. -/
  lastOf (r : Reader) : Nat → Nat
    | 0 => 0
    | k + 1 => if r.numbers.get (place (k + 1)) ≠ 0 then k + 1 else lastOf r k

-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdcoefct.c#L216-L291
-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdhuff.c#L769-L806
/-- A scan of a frame with a transform. `after` is done behind each row of units of the image. -/
def scanOfBlocks (tables : Tables) (after : Reader → Reader := id) : R Unit := do
  let r ← get
  let headers := r.members.map fun (i, _) => (r.parts[i]!).header
  let order : Order := .of r.headers .sequential r.width r.height headers
  let places := placesOf order
  -- In how many rows of units an image has so many blocks: one component alone has `V` rows of blocks in each.
  let rowsOf := match headers.toList with
    | [c] => c.V
    | _ => 1
  let isRefined := r.isProgressive && r.Ss = 0 && r.Ah ≠ 0
  modify fun r => { r with finished := 0 }
  for y in [0:order.down] do
    for x in [0:order.across] do
      if !(← get).isShort then modify fun r => { r with lastWhole := y / rowsOf }
      if r.interval ≠ 0 then
        if (← get).toRestart = 0 then restartNow
        modify fun r => { r with toRestart := r.toRestart - 1 }
      let r ← get
      let isOver := if r.isArithmetic then r.CT = -1 && !isRefined else r.isShort
      if isOver && r.isStuck then
        -- Nothing comes any more. For the arithmetic coder all rows are good ones.
        if !r.isShort then modify fun r => { r with lastWhole := (order.down - 1) / rowsOf }
        modify fun r => after { r with finished := r.down }
        return
      -- The bits that a later scan of DC coefficients adds are zeros behind a marker, so that it goes on.
      if !isOver || isRefined then
        let isFast := r.manner.waits && !r.isProgressive && !r.isArithmetic && r.interval = 0 && r.unread = 0 && r.next + 512 * places.size ≤ r.data.size
        let (bits, left, next, last) := (r.bits, r.left, r.next, r.last)
        if isFast then
          modify fun r => { r with isFast }
          unit order places x y
          -- In front of a marker the other decoder begins this unit again.
          if (← get).unread ≠ 0 then
            modify fun r => { r with isFast := false, bits, left, next, last, unread := 0 }
            unit order places x y
        else
          modify fun r => { r with isFast }
          unit order places x y
        if r.isArithmetic && (← get).isCut then throw .cutInside
    if y + 1 = order.down then modify fun r => after { r with finished := r.down }
    else if (y + 1) % rowsOf = 0 then modify fun r => after { r with finished := (y + 1) / rowsOf }
where
  /-- The blocks of the unit in column `x` and row `y`. -/
  unit (order : Order) (places : Array DataUnit) (x y : Nat) : R Unit := do
    for own in places do
      let (h, v) := order.factors[own.component]!
      let i := ((← get).members[own.component]!).1
      let (column, row) := (x * h + own.x, y * v + own.y)
      modify fun r => { r with numbers := r.numbers.begin i row (64 * column), fresh := [] }
      let goesOn ← block tables own.component
      modify fun r => { r with numbers := r.numbers.finish }
      if !goesOn then break

/-! ## Lossless frames -/

-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdlossls.c#L58-L67
-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdlossls.c#L85-L97
-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jlossls.h#L37-L43
/-- The samples of a row from its differences, by the predictor `kind`, or from the left `alone`. Each one keeps 16 bits. A row above that has no room has `start` everywhere. -/
def undone (kind : Nat) (alone : Bool) (start : UInt16) (above row : ByteArray) (count : Nat) : ByteArray :=
  let number (v : UInt16) : Int64 := v.toUInt64.toInt64
  let up (x : Nat) : Int64 := number (if above.isEmpty then start else numberAt above x)
  let sample (x : Nat) (prediction : Int64) : UInt16 := numberAt row x + prediction.toUInt64.toUInt16
  let first := sample 0 (if alone then number start else up 0)
  let step (x : Nat) (left : UInt16) : UInt16 :=
    let Ra := number left
    sample x <|
      if alone then Ra
      else
        let (Rb, Rc) := (up x, up (x - 1))
        match kind with
        | 1 => Ra
        | 2 => Rb
        | 3 => Rc
        | 4 => Ra + Rb - Rc
        | 5 => Ra + (Rb - Rc) >>> 1
        | 6 => Rb + (Ra - Rc) >>> 1
        | _ => (Ra + Rb) >>> 1
  (Nat.fold count (init := (ByteArray.emptyWithCapacity row.size, first)) fun x _ (out, last) =>
    let v := if x = 0 then first else step x last
    ((out.push v.toUInt8).push (v >>> 8).toUInt8, v)).1

-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jddiffct.c#L124-L138
-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jddiffct.c#L162-L241
-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdlhuff.c#L206-L275
/-- A scan of a lossless frame. Each row of units is decoded whole, and then the samples of it are made from the differences. The first row, and the one behind each restart marker, is predicted from the left alone. So is each one
behind the end of the data, where all differences are 0: it has the same number everywhere, and gets no room. -/
def scanOfSamples (tables : Tables) : R Unit := do
  let r ← get
  let members := r.members.map (·.1)
  let headers := members.map fun i => (r.parts[i]!).header
  let order : Order := .of r.headers .lossless r.width r.height headers
  let units := if order.across = 0 then 0 else r.interval / order.across
  let rowsOf := match headers.toList with
    | [c] => c.V
    | _ => 1
  -- For each unit of a group which of the rows it goes to that are read together, and its component.
  let above (c : Nat) : Nat := (order.factors.extract 0 c).foldl (fun sum (_, v) => sum + v) 0
  let places := (placesOf order).map fun own => (above own.component + own.y, own)
  -- Every row is one of this scan now.
  modify fun r => { r with
    parts := members.foldl (init := r.parts) fun parts i => parts.modify i fun p => { p with start := 2 ^ (r.precision - r.Al - 1), shift := r.Al }
    numbers := { r.numbers with rows := members.foldl (init := r.numbers.rows) fun rows i => rows.modify i (·.map fun _ => .empty) }
    finished := 0 }
  let mut toRestart := units
  -- Of each component of the frame whether its next row is one without a row above it.
  let mut isFirst : Array Bool := .replicate r.parts.size true
  for image in [0:r.down] do
    let mut hasData := false
    for y in [image * rowsOf:min ((image + 1) * rowsOf) order.down] do
      if r.interval ≠ 0 then
        if toRestart = 0 then
          restartNow
          isFirst := isFirst.map fun _ => true
          toRestart := units
        toRestart := toRestart - 1
      if (← get).isShort then isFirst := isFirst.map fun _ => true
      else
        hasData := true
        let mut rows : Array ByteArray := order.factors.flatMap fun (h, v) => .replicate v ⟨.replicate (2 * h * order.across) 0⟩
        for x in [0:order.across] do
          for (k, own) in places do
            let s ← symbol (tables[own.component]!).1
            let difference ← if s = 16 then pure 32768 else number s
            rows := rows.modify k fun row => setNumber row (x * (order.factors[own.component]!).1 + own.x) difference.toUInt64.toUInt16
        for (i, c) in members.zipIdx do
          let v := (order.factors[c]!).2
          for k in [0:v] do
            let row := rows[above c + k]!
            modify fun r => { r with numbers := { r.numbers with rows := r.numbers.rows.modify i (·.set! (y * v + k) row) } }
    if !hasData && (← get).isStuck then
      modify fun r => { r with finished := r.down }
      return
    -- The differences of these rows become samples.
    for i in members do
      let p := (← get).parts[i]!
      for y in [image * p.header.V:min ((image + 1) * p.header.V) p.rows] do
        let alone := isFirst[i]!
        isFirst := isFirst.set! i false
        if hasData then modify fun r =>
          let all := r.numbers.rows[i]!
          let row := let own := all[y]!; if own.isEmpty then r.numbers.blank[i]! else own
          let own := undone r.Ss alone p.start.toUInt16 (if y = 0 then .empty else all[y - 1]!) row p.columns
          { r with numbers := { r.numbers with rows := r.numbers.rows.modify i (·.set! y own) } }
    modify fun r => { r with finished := image + 1 }

/-! ## The whole file -/

/-- One scan, from its tables to its last unit. What came of a block when the data end stays, but for what has become more than 0 in it: whoever waits for more begins that block again. `after` is done behind its header and behind
each row of units. -/
def scan (after : Reader → Reader := id) : R Unit := do
  let tables ← beginScan
  modify after
  if (← get).isLossless then scanOfSamples tables else
    try scanOfBlocks tables after
    catch why =>
      if why = .cut then
        if (← get).isArithmetic then throw .cutInside
        modify fun r => { r with numbers := (r.fresh.foldl (fun own k => own.set (place k) 0) r.numbers).finish, fresh := [] }
      throw why

/-- Whether a component of a lossless frame had no scan. Nothing was made for it then, and nothing can be shown. -/
def Reader.lacks (r : Reader) : Bool := r.isLossless && r.parts.any (·.start = 0)

-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdapistd.c#L69-L81
-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdinput.c#L330-L374
/-- Read a file up to its last scan. -/
def readImage : R Unit := do
  if !(← toScan) then throw .noScan
  checkFrame
  beginFrame
  let first := (← get).members.size
  let hasMany := (← get).hasManyScans first
  scan
  if hasMany then
    for _ in [0:(← get).data.size + 4] do
      if !(← toScan) then
        if (← get).lacks then throw .missing
        return
      scan
  else if ← toScan then throw (.marker 0xDA)

end Images.Jpeg.Libjpeg
