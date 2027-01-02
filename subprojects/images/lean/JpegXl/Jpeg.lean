import JpegXl.Container
import JpegXl.Decode

/-!
# JPEG files made again (ISO/IEC 18181-2, 9.12 and annex A)

A JPEG file can be packed into a codestream without a loss: its coefficients are those of a frame of 8 × 8 transforms, and the box `jbrd` has all else, down to the order of
its segments and to the bits that fill its bytes. What comes out here is the file, byte by byte.
-/

namespace JpegXl.Jpeg

/-! ## The box (9.12) -/

/-- `HuffmanCode`: how many codes there are of each length, 0 with them, and their values. The last code of a table, which none may use, is counted. -/
structure Codes where
  isAc : Bool
  id : Nat
  isLast : Bool
  counts : Array Nat
  values : Array Nat
deriving Repr, DecidableEq, Inhabited

def Codes.read : M Codes := do
  let isAc ← bool
  let id ← u 2
  let isLast ← bool
  let counts ← many 17 (u32 (.value 0) (.value 1) (.bits 3 2) (.bits 8))
  let count := counts.foldl (· + ·) 0
  must "9.12" (count ≤ 257)
  return { isAc, id, isLast, counts, values := ← many count (u32 (.bits 2) (.bits 2 4) (.bits 4 8) (.bits 8 1)) }

/-- `QuantTable` -/
structure Quantization where
  precision : Nat
  index : Nat
  isLast : Bool
deriving Repr, DecidableEq, Inhabited

/-- `ScanComponentInfo` -/
structure Member where
  component : Nat
  ac : Nat
  dc : Nat
deriving Repr, DecidableEq, Inhabited

/-- Whether a table has no code at all, not even the one that none may use. So a segment without any table is said here (A.3, docs/spec-issues). -/
def Codes.isEmpty (own : Codes) : Bool := own.counts.all (· = 0)

/-- `ScanInfo` with `ScanMoreInfo`: the blocks before which a run of blocks without coefficients ends, and those with more runs of sixteen zeros at their end than they need. -/
structure Scan where
  first : Nat
  last : Nat
  low : Nat
  high : Nat
  members : Array Member
  resets : Array Nat := #[]
  runs : Array (Nat × Nat) := #[]
deriving Repr, DecidableEq, Inhabited

/-- What the box has (Table 12). -/
structure Data where
  isGray : Bool
  markers : Array Nat
  /-- Of each segment for an application: 0 if its bytes are here, 1 for a profile, 2 for Exif, 3 for XMP; and its length. -/
  apps : Array (Nat × Nat)
  quantization : Array Quantization
  /-- Of each component its name and its table. -/
  components : Array (Nat × Nat)
  codes : Array Codes
  scans : Array Scan
  interval : Nat
  /-- The bits that fill the last byte of a piece of a scan. Without them they are 1. -/
  padding? : Option (Array Bool)
  /-- The bytes of the segments that are here, of the comments, of what stands between segments, and behind the end. -/
  known : Array ByteArray
  comments : Array ByteArray
  between : Array ByteArray
  tail : ByteArray
deriving Inhabited

-- From https://github.com/libjxl/libjxl/blob/v0.13.0/lib/jxl/jpeg/jpeg_data.cc#L310-L360
/-- Indices of blocks that each say how far they are from the one behind the one before. The text has them from the one before itself, by which the files of `libjxl` that have more than one
don't come back (docs/spec-issues). -/
def sums (all : Array Nat) : Array Nat := (all.foldl (init := (#[], 0)) fun (out, next) n => (out.push (next + n), next + n + 1)).1

/-- The markers up to the end of the image. -/
def readMarkers : (fuel : Nat) → Array Nat → M (Array Nat)
  | 0, _ => throw (.limit "markers")
  | fuel + 1, all => do
    let m := 0xC0 + (← u 6)
    if m = 0xD9 then return all.push m else readMarkers fuel (all.push m)

/-- Cuts pieces of these lengths off some bytes, and gives what is left. -/
def pieces (data : ByteArray) (lengths : Array Nat) (from_ : Nat) : Array ByteArray × Nat :=
  lengths.foldl (init := (#[], from_)) fun (all, i) n => (all.push (data.extract i (i + n)), i + n)

/-- Table 12. `most` is how many bytes the packed part may have. -/
def readData (most : Nat) : M Data := do
  let isGray ← bool
  let markers ← readMarkers (2 ^ 14) #[]
  let count (m : Nat) : Nat := (markers.filter (· = m)).size
  let apps ← many (markers.filter fun m => 0xE0 ≤ m && m < 0xF0).size do
    let type ← u32 (.value 0) (.value 1) (.bits 1 2) (.bits 2 4)
    must "A.9" (type ≤ 3)
    return (type, 1 + (← u 16))
  let comments ← many (count 0xFE) do return 1 + (← u 16)
  let quantization ← many (1 + (← u 2)) do return { precision := ← u 1, index := ← u 2, isLast := ← bool : Quantization }
  let type ← u 2
  let size ← if type = 3 then (1 + ·) <$> u 2 else pure (if type = 0 then 1 else 3)
  let names ← if type = 3 then many size (u 8) else pure (match type with | 0 => #[1] | 1 => #[1, 2, 3] | _ => #[0x52, 0x47, 0x42])
  let tables ← many size (u 2)
  let codes ← many (← u32 (.value 4) (.bits 3 2) (.bits 4 10) (.bits 6 26)) Codes.read
  let scans ← many (count 0xDA) do
    let members := 1 + (← u 2)
    let first ← u 6
    let last ← u 6
    let low ← u 4
    let high ← u 4
    let members ← many members do return { component := ← u 2, ac := ← u 2, dc := ← u 2 : Member }
    let _ ← u32 (.value 0) (.value 1) (.value 2) (.bits 3 3)
    must "9.12" (first ≤ last && members.all (·.component < size))
    return { first, last, low, high, members : Scan }
  let interval ← if markers.contains 0xDD then u 16 else pure 0
  let many_ {α : Type} (one : M α) : M (Array α) := do
    let n ← u32 (.value 0) (.bits 2 1) (.bits 4 4) (.bits 16 20)
    many n one
  let step := u32 (.value 0) (.bits 3 1) (.bits 5 9) (.bits 28 41)
  let scans ← scans.mapM fun scan => do
    let resets ← many_ step
    let runs ← many_ do return (← u32 (.value 1) (.bits 2 2) (.bits 4 5) (.bits 8 20), ← step)
    return { scan with resets := sums resets, runs := (sums (runs.map (·.2))).zip (runs.map (·.1)) }
  let between ← many (count 0xFF) (u 16)
  let tail ← u32 (.value 0) (.bits 8 1) (.bits 16 257) (.bits 22 65793)
  let padding? ← if ← bool then some <$> (do many (← u 24) bool) else pure none
  toByte
  -- All bytes that are here are packed together.
  let own ← read
  let packed := Compression.Brotli.decode (own.data.extract ((← get).pos / 8) (own.limit / 8)) { output := some most }
  let all := packed.output
  let (known, i) := pieces all ((apps.filter (·.1 = 0)).map (·.2)) 0
  let (comments, i) := pieces all comments i
  let (between, i) := pieces all between i
  must "9.12" (packed.ended = .done && all.size = i + tail)
  return {
    isGray, markers, apps, quantization, components := names.zip tables, codes, scans, interval, padding?, known, comments, between, tail := all.extract i all.size }

/-! ## Coded data (A.6, by ISO/IEC 10918-1, annexes F and G) -/

/-- What a scan has written, and what its coder keeps. -/
structure Writer where
  out : ByteArray
  /-- Bits that don't fill a byte yet, and how many. -/
  bits : UInt64 := 0
  count : Nat := 0
  padding? : Option (Array Bool)
  /-- How many of the padding bits are used. -/
  used : Nat := 0
  /-- The value before of each component. -/
  before : Array Int := .replicate 4 0
  /-- `EOBRUN`, and the bits that wait behind it. -/
  run : Nat := 0
  waiting : Array Bool := #[]
  /-- The codes for the coefficients of the component whose run it is: for each value the code and its length. -/
  codes : Array (Nat × Nat) := #[]
deriving Inhabited

abbrev W := EStateM Stop Writer

/-- Puts up to 32 bits down, the highest first. A byte of ones is followed by one of zeros. -/
def put (code length : Nat) : W Unit := modify fun w =>
  let bits := (w.bits <<< length.toUInt64) ||| (code.toUInt64 &&& ((1 <<< length.toUInt64) - 1))
  let count := w.count + length
  let (out, count) := (count / 8).fold (init := (w.out, count)) fun _ _ (out, count) =>
    let b := (bits >>> (count - 8).toUInt64).toUInt8
    (if b = 0xFF then (out.push b).push 0 else out.push b, count - 8)
  { w with out, bits, count }

/-- Fills the last byte (A.6). -/
def fill : W Unit := do
  let w ← get
  if w.count = 0 then return
  let missing := 8 - w.count
  match w.padding? with
  | none => put (2 ^ missing - 1) missing
  | some all =>
    if all.size < w.used + missing then throw (.wrong "A.6")
    set { w with used := w.used + missing }
    put ((List.range missing).foldl (init := 0) fun n i => 2 * n + if all.getD (w.used + i) false then 1 else 0) missing

/-- The code of a value. -/
def symbol (codes : Array (Nat × Nat)) (value : Nat) : W Unit := do
  let (code, length) := codes.getD value (0, 0)
  if length = 0 then throw (.wrong "A.6")
  put code length

/-- How many bits a number has, without its sign. -/
def sizeOf_ (n : Int) : Nat := if n = 0 then 0 else Nat.log2 n.natAbs + 1

/-- The low bits of a number, of one less where it is negative (F.1.2.1). -/
def low (n : Int) (size : Nat) : Nat := ((if n < 0 then n - 1 else n) % (2 ^ size : Nat)).toNat

/-- `Encode_EOBRUN` (G.1.2.2) -/
def endRun : W Unit := do
  let w ← get
  if w.run = 0 then return
  let size := Nat.log2 w.run
  symbol w.codes (16 * size)
  put (w.run % 2 ^ size) size
  for b in w.waiting do put (if b then 1 else 0) 1
  modify fun w => { w with run := 0, waiting := #[] }

/-- The codes of a table by their values (C.2), without the code that none may use. -/
def codesOf (own : Codes) : Array (Nat × Nat) :=
  let last := ((List.range 17).filter fun i => own.counts.getD i 0 ≠ 0).getLast?.getD 0
  let lengths := (List.range 17).flatMap fun i => List.replicate (own.counts.getD i 0 - if i = last then 1 else 0) i
  let (all, _, _) := (lengths.zip own.values.toList).foldl (init := (Array.replicate 256 (0, 0), 0, 0)) fun (all, code, before) (length, value) =>
    let code := code <<< (length - before)
    (all.setIfInBounds value (code, length), code + 1, length)
  all

/-- The zeros before the next number and it, over the places of a band; what is left at the end are the zeros behind the last one. -/
def zerosBefore (numbers : Nat → Int) (first last : Nat) : List (Nat × Nat × Int) × Nat :=
  let (all, zeros) := (List.range (last + 1 - first)).foldl (init := (([] : List (Nat × Nat × Int)), 0)) fun (all, zeros) i =>
    let v := numbers (first + i)
    if v = 0 then (all, zeros + 1) else ((first + i, zeros, v) :: all, 0)
  (all.reverse, zeros)

-- From https://github.com/libjxl/libjxl/blob/v0.13.0/lib/jxl/jpeg/dec_jpeg_data_writer.cc#L242-L278
-- From https://github.com/libjxl/libjxl/blob/v0.13.0/lib/jxl/jpeg/dec_jpeg_data_writer.cc#L594-L667
/-- Ends a block of a progressive scan that has nothing but zeros left, or bits that wait.

ISO/IEC 10918-1 has no band with the first coefficient and others. Files have it, and then no run goes on to the next block. -/
def endOfBand (scan : Scan) (codes : Array (Nat × Nat)) (bits : Array Bool := #[]) : W Unit := do
  modify fun w => { w with run := w.run + 1, codes := if w.run = 0 then codes else w.codes, waiting := w.waiting ++ bits }
  if (← get).run = 0x7FFF || scan.first = 0 then endRun

/-- One block of a scan. `at_` gives its coefficients in the order of a file, and `more` how many runs of sixteen zeros it has at its end that it doesn't need. -/
def block (scan : Scan) (isProgressive : Bool) (component : Nat) (dc ac : Array (Nat × Nat)) (at_ : Nat → Int) (reset : Bool) (more : Nat) : W Unit := do
  if reset then endRun
  let shift := 2 ^ scan.low
  let mut first := scan.first
  if first = 0 then
    -- The first coefficient (F.1.2.1, G.1.2.1). Of a negative one all bits below are cut off.
    if scan.high = 0 then
      let v := at_ 0 / (shift : Int)
      let w ← get
      let difference := v - w.before.getD component 0
      set { w with before := w.before.setIfInBounds component v }
      let size := sizeOf_ difference
      symbol dc size
      put (low difference size) size
    else put ((at_ 0 / (shift : Int)) % 2).toNat 1
    first := 1
  if scan.last < first then return
  -- The others lose bits towards 0.
  let v (k : Nat) : Int := (at_ k).tdiv shift
  if scan.high = 0 then
    let (all, left) := zerosBefore v first scan.last
    for (_, zeros, n) in all do
      endRun
      for _ in [0:zeros / 16] do symbol ac 0xF0
      let size := sizeOf_ n
      symbol ac (zeros % 16 * 16 + size)
      put (low n size) size
    let mut left := left
    for _ in [0:more] do
      endRun
      symbol ac 0xF0
      left := left - 16
    if 0 < left then
      if isProgressive then endOfBand scan ac else symbol ac 0
  else
    -- One more bit of each (G.1.2.3): numbers that are known already only get their bit.
    let isNew (k : Nat) : Bool := (v k).natAbs = 1
    let lastNew := (List.range (scan.last + 1 - first)).foldl (init := 0) fun last i => if isNew (first + i) then first + i else last
    let mut zeros := 0
    let mut bits : Array Bool := #[]
    for i in [0:scan.last + 1 - first] do
      let k := first + i
      let n := v k
      if n = 0 then zeros := zeros + 1
      else
        for _ in [0:zeros / 16] do
          if k ≤ lastNew && 16 ≤ zeros then
            endRun
            symbol ac 0xF0
            for b in bits do put (if b then 1 else 0) 1
            bits := #[]
            zeros := zeros - 16
        if 1 < n.natAbs then bits := bits.push (n.natAbs % 2 = 1)
        else
          endRun
          symbol ac (16 * zeros + 1)
          put (if n < 0 then 0 else 1) 1
          for b in bits do put (if b then 1 else 0) 1
          bits := #[]
          zeros := 0
    for _ in [0:more] do
      endRun
      symbol ac 0xF0
      for b in bits do put (if b then 1 else 0) 1
      bits := #[]
      zeros := zeros - 16
    -- How many bits can wait has no bound here; a writer that ends its runs for it says so by the blocks where it does (`reset_point`).
    if 0 < zeros || !bits.isEmpty then endOfBand scan ac bits

/-- The coefficients of a component, 64 numbers for each block in the order of a file, and how many blocks there are across and down, with those that only fill. -/
structure Component where
  /-- `H` and `V`: how many blocks of it stand in a unit. -/
  h : Nat := 1
  v : Nat := 1
  across : Nat := 0
  down : Nat := 0
  numbers : Array Int := #[]
deriving Inhabited

/-- All data of a scan, with the marks between its pieces (A.6). -/
def scanData (width height : Nat) (components : Array Component) (scan : Scan) (isProgressive : Bool) (interval : Nat) (dc ac : Nat → Array (Nat × Nat)) : W Unit := do
  let most := components.foldl (init := (1, 1)) fun (h, v) c => (max h c.h, max v c.v)
  let of (m : Member) : Component := components.getD m.component default
  let isAlone := scan.members.size = 1
  -- A component alone goes over the blocks that it needs itself, and several over whole units (A.2).
  let (across, down) : Nat × Nat :=
    if isAlone then
      let c := of (scan.members.getD 0 default)
      (ceilDiv (width * c.h) (8 * most.1), ceilDiv (height * c.v) (8 * most.2))
    else (ceilDiv width (8 * most.1), ceilDiv height (8 * most.2))
  let mut index := 0
  let mut nextReset := 0
  let mut nextRun := 0
  let mut mark := 0
  for unit in [0:across * down] do
    if 0 < interval && 0 < unit && unit % interval = 0 then
      endRun
      fill
      modify fun w => { w with out := (w.out.push 0xFF).push (0xD0 + mark).toUInt8, bits := 0, count := 0, before := .replicate 4 0 }
      mark := (mark + 1) % 8
    for m in scan.members do
      let c := of m
      let (h, v) := if isAlone then (1, 1) else (c.h, c.v)
      for j in [0:v] do
        for i in [0:h] do
          let place := 64 * ((unit / across * v + j) * c.across + unit % across * h + i)
          let reset := scan.resets[nextReset]? = some index
          if reset then nextReset := nextReset + 1
          let more := match scan.runs[nextRun]? with | some (at_, n) => if at_ = index then n else 0 | none => 0
          if 0 < more then nextRun := nextRun + 1
          block scan isProgressive m.component (dc m.dc) (ac m.ac) (fun k => c.numbers.getD (place + k) 0) reset more
          index := index + 1
  endRun
  fill
  modify fun w => { w with bits := 0, count := 0, before := .replicate 4 0 }

/-! ## The segments (A.2 to A.11) -/

/-- What a file is made of. -/
structure Parts where
  width : Nat
  height : Nat
  components : Array Component
  /-- For each table of the box its 64 numbers in the order of a file, if the codestream has them. -/
  quantization : Array (Option (Array Nat))
  icc : ByteArray := .empty
  exif : Array ByteArray := #[]
  xmp : Array ByteArray := #[]
deriving Inhabited

def two (n : Nat) : ByteArray := ⟨#[(n / 256).toUInt8, n.toUInt8]⟩

/-- A segment with its length. -/
def segment (marker : Nat) (content : ByteArray) : ByteArray := ByteArray.mk #[0xFF, marker.toUInt8] ++ two (2 + content.size) ++ content

/-- The elements up to the one that is the last of its segment. -/
def group {α : Type} (all : List α) (isLast : α → Bool) : Option (List α × List α) :=
  let (some_, more) := all.span (!isLast ·)
  match more with
  | own :: rest => some (some_ ++ [own], rest)
  | [] => none

def bytesOf (all : List Nat) : ByteArray := ⟨(all.map (·.toUInt8)).toArray⟩

/-- The names that a segment with a profile, with Exif and with XMP begins with (A.9). -/
def iccName : ByteArray := "ICC_PROFILE".toUTF8.push 0
def exifName : ByteArray := ("Exif".toUTF8.push 0).push 0
def xmpName : ByteArray := "http://ns.adobe.com/xap/1.0/".toUTF8.push 0

/-- What is taken in turn from the lists of the box while the segments are written. -/
structure Turn where
  apps : List (Nat × Nat)
  known : List ByteArray
  comments : List ByteArray
  between : List ByteArray
  codes : List Codes
  quantization : List (Quantization × Option (Array Nat))
  scans : List Scan
  exif : List ByteArray
  xmp : List ByteArray
  /-- How many segments with a part of a profile there were, and how much of it they had. -/
  profiles : Nat := 0
  iccAt : Nat := 0
  /-- The tables that are in effect, by 4 for each class. -/
  tables : Array (Array (Nat × Nat)) := .replicate 8 #[]
  factors : Array Nat := .replicate 64 0
  interval : Nat := 0
  isProgressive : Bool := false
  used : Nat := 0
  out : ByteArray

-- From https://github.com/libjxl/libjxl/blob/v0.13.0/lib/jxl/jpeg/dec_jpeg_data_writer.cc#L733-L898
/-- Writes one segment (A.2 to A.11). -/
def Turn.write (own : Turn) (data : Data) (parts : Parts) (marker : Nat) : Except Stop Turn := do
  let some_ {α : Type} (clause : String) (a : Option α) : Except Stop α := match a with | some a => .ok a | none => .error (.wrong clause)
  if marker = 0xFF then
    match own.between with
    | b :: between => return { own with between, out := own.out ++ b }
    | [] => throw (.wrong "A.11")
  if marker = 0xFE then
    match own.comments with
    -- The text puts the whole marker in front, but the bytes that a file has begin with its second one (docs/spec-issues).
    | c :: comments => return { own with comments, out := own.out.push 0xFF ++ c }
    | [] => throw (.wrong "A.10")
  if marker = 0xD9 then return { own with out := own.out ++ ByteArray.mk #[0xFF, 0xD9] ++ data.tail }
  if 0xD0 ≤ marker && marker < 0xD8 then return { own with out := own.out ++ ByteArray.mk #[0xFF, marker.toUInt8] }
  if marker = 0xDD then return { own with interval := data.interval, out := own.out ++ segment 0xDD (two data.interval) }
  if 0xE0 ≤ marker && marker < 0xF0 then
    let (type, length) ← some_ "A.9" own.apps.head?
    let apps := own.apps.tail
    match type with
    | 0 =>
      match own.known with
      | b :: known => return { own with apps, known, out := own.out.push 0xFF ++ b }
      | [] => throw (.wrong "A.9")
    | 1 =>
      if length < 17 then throw (.wrong "A.9")
      let count := (data.apps.filter (·.1 = 1)).size
      let piece := parts.icc.extract own.iccAt (own.iccAt + (length - 17))
      if piece.size ≠ length - 17 then throw (.wrong "A.9")
      let content := (iccName.push (own.profiles + 1).toUInt8).push count.toUInt8 ++ piece
      return { own with apps, profiles := own.profiles + 1, iccAt := own.iccAt + piece.size, out := own.out ++ segment 0xE2 content }
    | 2 =>
      let content := exifName ++ (← some_ "A.9" own.exif.head?)
      if content.size + 3 ≠ length then throw (.wrong "A.9")
      return { own with apps, exif := own.exif.tail, out := own.out ++ segment 0xE1 content }
    | _ =>
      let content := xmpName ++ (← some_ "A.9" own.xmp.head?)
      if content.size + 3 ≠ length then throw (.wrong "A.9")
      return { own with apps, xmp := own.xmp.tail, out := own.out ++ segment 0xE1 content }
  if marker = 0xDB then
    let (here, quantization) ← some_ "A.7" (group own.quantization (·.1.isLast))
    let (content, factors) := here.foldl (init := (ByteArray.empty, own.factors)) fun (out, factors) (q, own?) =>
      let factors := own?.getD factors
      let numbers := factors.foldl (init := ByteArray.empty) fun out n => if q.precision = 0 then out.push n.toUInt8 else out ++ two n
      ((out.push (16 * q.precision + q.index).toUInt8) ++ numbers, factors)
    return { own with quantization, factors, out := own.out ++ segment 0xDB content }
  if marker = 0xC4 then
    let (here, codes) ← some_ "A.3" (group own.codes (·.isLast))
    -- One without a code stands for a segment that has no more tables.
    let here := here.takeWhile (!·.isEmpty)
    let content := here.foldl (init := ByteArray.empty) fun out c =>
      let last := ((List.range 17).filter fun i => c.counts.getD i 0 ≠ 0).getLast?.getD 0
      let lengths := (List.range 16).map fun i => c.counts.getD (i + 1) 0 - if i + 1 = last then 1 else 0
      out ++ bytesOf ((if c.isAc then 16 + c.id else c.id) :: lengths ++ c.values.toList.take (lengths.foldl (· + ·) 0))
    let tables := here.foldl (init := own.tables) fun all c => all.setIfInBounds ((if c.isAc then 4 else 0) + c.id) (codesOf c)
    return { own with codes, tables, out := own.out ++ segment 0xC4 content }
  -- These say that the data behind them have an arithmetic coding, which the box has nothing for (docs/spec-issues).
  if marker = 0xC9 || marker = 0xCA then throw (.wrong "A.2")
  if [0xC0, 0xC1, 0xC2].contains marker then
    -- The box has the place of a table among its own, and a file the number that it has (docs/spec-issues).
    let components := (data.components.zip parts.components).toList.flatMap fun ((name, table), c) => [name, 16 * c.h + c.v, (data.quantization.getD table default).index]
    let content := (ByteArray.empty.push 8) ++ two parts.height ++ two parts.width ++ bytesOf (data.components.size :: components)
    return { own with isProgressive := marker = 0xC2, out := own.out ++ segment marker content }
  if marker = 0xDA then
    let said ← some_ "A.6" own.scans.head?
    let members := said.members.toList.flatMap fun m => [(data.components.getD m.component default).1, 16 * m.dc + m.ac]
    let head := segment 0xDA (bytesOf (said.members.size :: members ++ [said.first, said.last, 16 * said.high + said.low]))
    -- A scan that isn't progressive has whole blocks, whatever its header says (docs/spec-issues).
    let scan := if own.isProgressive then said else { said with first := 0, last := 63, low := 0, high := 0 }
    let table (i : Nat) : Array (Nat × Nat) := own.tables.getD i #[]
    match (scanData parts.width parts.height parts.components scan own.isProgressive own.interval (fun i => table i) (fun i => table (4 + i))).run
        { out := own.out ++ head, padding? := data.padding?, used := own.used } with
    | .ok _ w => return { own with scans := own.scans.tail, out := w.out, used := w.used }
    | .error e _ => throw e
  throw (.wrong "A.1")

/-- The whole file (A.1). -/
def written (data : Data) (parts : Parts) : Except Stop ByteArray := do
  let start : Turn := {
    apps := data.apps.toList, known := data.known.toList, comments := data.comments.toList, between := data.between.toList, codes := data.codes.toList
    quantization := (data.quantization.zip parts.quantization).toList, scans := data.scans.toList, exif := parts.exif.toList, xmp := parts.xmp.toList, out := ⟨#[0xFF, 0xD8]⟩ }
  let own ← data.markers.toList.foldlM (init := start) fun own marker => own.write data parts marker
  return own.out

/-! ## The coefficients of a codestream -/

/-- The places of a block in the order of a file: the zig-zag order of ISO/IEC 10918-1, which goes down first where that of JPEG XL goes across. -/
def zigzag : Array Nat := (naturalOrder 8 8).map fun p => p / 8 + 8 * (p % 8)

/-- The 16 bits that the numbers of a frame are to be multiplied by, 1 / (255 · 8) as they have it (A.7). -/
def denominator : Float := binary16 0x1004

/-- How many bits stand behind the point where a part of the luma is taken from another channel. -/
def places : Nat := 11

-- From https://github.com/libjxl/libjxl/blob/v0.13.0/lib/jxl/dec_group.cc#L229-L260
-- From https://github.com/libjxl/libjxl/blob/v0.13.0/lib/jxl/dec_group.cc#L401-L416
-- From https://github.com/libjxl/libjxl/blob/v0.13.0/lib/jxl/chroma_from_luma.h#L70-L72
/-- How much of a coefficient of the luma is in that of another channel, in whole numbers. Annex A leaves this open, and what comes out has to be what the encoder took away: this is what `libjxl` does (`spec-data/libjxl/0.13.0/LICENSE.md`).
`own` and `luma` are what the two channels are divided by at this place, and `factor` is what `XFromY` or `BFromY` have. -/
def share (factor : Int) (own luma : Nat) (n : Int) : Int :=
  let half : Int := 2 ^ (places - 1)
  let ratio : Int := (2 ^ places * Int.ofNat luma).tdiv (Int.ofNat (max 1 own))
  let part := (ratio * (factor * 2 ^ places).tdiv 84 + half) >>> places
  (n * part + half) >>> places

/-- What a file is made of, from a frame that has the coefficients of one. -/
def partsOf (known : Known) (image : Image) (data : Data) : M Parts := do
  toByte
  let header ← Header.read image
  must "A.1" (!header.isModular && !image.isXyb && header.isLast && header.upsampling = 1 && header.width = image.size.width && header.height = image.size.height)
  let size := data.components.size
  must "A.1" (size = 3 || size = 1)
  let start (blocks : Blocks) : Array (Array Int) := (Array.range 3).map fun c =>
    let (h, v) := header.chromaShift c
    .replicate (64 * ((blocks.width >>> h) * (blocks.height >>> v))) 0
  let raw (own? : Option (Array Encoding)) (c k : Nat) : Nat := (((own?.getD #[]).getD 0 default).raw.getD c default).samples.getD k 0 |>.toNat
  let own ← readSections known image header {} start fun shop blocks _ block numbers all => do
    if block.type ≠ 0 then throw (.wrong "A.1")
    return (List.range 3).foldl (init := all) fun all c =>
      let (h, v) := header.chromaShift c
      if block.x % (1 <<< h) ≠ 0 || block.y % (1 <<< v) ≠ 0 then all else
      let first := 64 * ((block.y >>> v) * (blocks.width >>> h) + (block.x >>> h))
      let from_ := numbers.getD c #[]
      let luma := numbers.getD 1 #[]
      let place := block.y / 8 * blocks.tiles + block.x / 8
      let factor : Int := if header.isSubsampled then 0 else match c with | 0 => blocks.xFromY.getD place 0 | 2 => blocks.bFromY.getD place 0 | _ => 0
      let low := (blocks.lowQuants.getD c default).at_ (block.x >>> h) (block.y >>> v)
      all.modify c fun out => (64 : Nat).fold (init := out) fun k _ out => out.setIfInBounds (first + k) (if k = 0 then low else
        let place := zigzag.getD k 0
        let n := from_.getD (block.first + place) 0
        if factor = 0 then n else n + share factor (raw shop.own? c place) (raw shop.own? 1 place) (luma.getD (block.first + place) 0))
  -- The channels of a frame are Cb, Y and Cr, or R, G and B, and X, Y and B in their places.
  let channel (i : Nat) : Nat := if size = 1 then 1 else if header.isYcbcr then #[1, 0, 2].getD i 0 else i
  let some encodings := own.own? | wrong "A.7"
  let raw := encodings.getD 0 default
  must "A.7" (raw.mode = 7 && raw.denominator == denominator)
  let factors (c : Nat) : Array Nat := let one := raw.raw.getD c default; (Array.range 64).map fun k => (one.samples.getD (zigzag.getD k 0) 0).toNat
  let components := (Array.range size).map fun i =>
    let c := channel i
    let (h, v) := header.chromaShift c
    let numbers := own.made.getD c #[]
    -- Without YCbCr the first coefficient has the 128 in it that JPEG takes away from each sample (A.6).
    let less := 1024 / (Int.ofNat (max 1 ((factors c).getD 0 1)))
    let numbers := if header.isYcbcr then numbers else (numbers.size / 64).fold (init := numbers) fun b _ all => all.modify (64 * b) (· - less)
    ({ h := 1 <<< (header.chromaFactor c).1, v := 1 <<< (header.chromaFactor c).2, across := own.blocks.width >>> h, down := own.blocks.height >>> v, numbers } : Component)
  must "A.7" (data.components.all (·.2 < data.quantization.size))
  let quantization := (Array.range data.quantization.size).map fun q => ((List.range size).find? fun i => (data.components.getD i default).2 = q).map fun i => factors (channel i)
  return { width := header.width, height := header.height, components, quantization }

/-- The JPEG file that a file of JPEG XL has in it, if it has one. -/
def of (file : File) (limits : Limits := {}) : Except Stop (Option ByteArray) := do
  let some box := file.jpeg? | return none
  let (data, _) ← (readData limits.samples).on box 0
  let parts ← ((do
    let image ← Image.read
    if limits.samples < image.size.width * image.size.height * (3 + image.extra.size) then throw (.limit "samples")
    let icc ← if image.colors.hasIcc then readIcc limits.icc else pure .empty
    if let some size := image.preview? then skipPreview image size
    return { (← partsOf (.new ()) image data) with icc } : M Parts).on file.codestream 0)
  some <$> written data { parts.1 with exif := file.exif.map (·.2), xmp := file.xml }

end JpegXl.Jpeg
