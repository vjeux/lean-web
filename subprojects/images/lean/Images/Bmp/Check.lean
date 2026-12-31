import Images.Bmp.Decode

/-!
# What Microsoft's pages ask of a bitmap beyond what a reader needs

`problems` says which rules a file breaks. A reader takes such a file all the same. What makes one unreadable is `Unreadable`.
-/

namespace Images.Bmp

open Images.Gen.Bmp

/-- A rule that a bitmap breaks. The page that has it stands behind it. -/
inductive Problem where
  /-- A reserved member is not 0 (*BITMAPFILEHEADER*, *BITMAPV5HEADER*, *RGBQUAD*). -/
  | reserved
  /-- The number of planes is not 1 (*BITMAPINFOHEADER* and the others). -/
  | planes (count : Nat)
  /-- The file has not as many bytes as its header says (*BITMAPFILEHEADER*). -/
  | fileSize (says has : Nat)
  /-- The pixels begin before the headers end, or behind the end of the file (*BITMAPFILEHEADER*). -/
  | start (at_ : Nat)
  /-- A `BITMAPCOREHEADER` has a number of bits that is only for the others (*BITMAPCOREHEADER*). -/
  | bitCount (bits : Nat)
  /-- The first row of a compressed bitmap is the topmost one: "Top-down DIBs cannot be compressed" (*BITMAPINFOHEADER*). -/
  | topDown
  /-- The table has more colors than so many bits can name (*Bitmap Header Types*). -/
  | tooManyColors (count : Nat)
  /-- The table is shorter than the header says. -/
  | shortTable (says has : Nat)
  /-- An index has no color in the table. -/
  | index (index : Nat)
  /-- The bits of a mask are not beside one another, or two masks have one together, or a mask has bits that no pixel has (*BITMAPINFOHEADER*, on 16 and 32 bits). -/
  | masks
  /-- The size of the pixels is not that of the rows (*BITMAPINFOHEADER*, remarks) or of the JPEG or PNG file, compressed pixels go beyond it, or it is 0, which it may be "for `BI_RGB` bitmaps" only. -/
  | imageSize (says : Nat)
  /-- What fills up a row is not 0: "each scan line must be padded with zeros to end on a LONG data-type boundary" (*BITMAPINFO*), and with `BI_RLE8` "each run must be zero-padded to end on a 16-bit word boundary" (*Bitmap Compression*). -/
  | padding
  /-- Pixels are missing at the end. -/
  | cut
  /-- Compressed pixels go beyond the picture or have no end (*Bitmap Compression*). -/
  | runs
  /-- The JPEG or PNG file in the place of the pixels has another size than the header says, or no picture (*BITMAPINFOHEADER*). -/
  | inside
  /-- The number for the colors is none that a page has, or their profile is not there (*BITMAPV5HEADER*). -/
  | colors (type : Nat)
  /-- The way to show colors that a screen does not have is none that a page has (*BITMAPV5HEADER*). -/
  | intent (number : Nat)
deriving Repr, DecidableEq

/-- Whether the bits of a mask are beside one another. -/
def isRun (mask : Nat) : Bool := let own := mask >>> shiftOf mask; own &&& (own + 1) = 0

/-- Whether masks are right for so many bits. -/
def Masks.areRight (m : Masks) (bits : Nat) : Bool :=
  let all := [m.red, m.green, m.blue, m.alpha]
  all.all isRun && (all.foldl (fun (seen, isRight) mask => (seen ||| mask, isRight && seen &&& mask = 0)) (0, true)).2 && all.all (· < 2 ^ bits)

/-- Where steps go beyond the picture, or whether they have no end. -/
def runsAreRight (width height : Nat) (steps : Array Step × Bool) : Bool :=
  let (_, _, isRight) := steps.1.foldl (init := (0, 0, true)) fun (x, y, isRight) step => match step with
    | .pixels indices => (x + indices.length, y, isRight && x + indices.length ≤ width && y < height)
    | .move right up => (x + right, y + up, isRight && x + right ≤ width && y + up ≤ height)
    | .endOfLine => (0, y + 1, isRight && y < height)
    | .endOfBitmap => (x, y, isRight)
  isRight && steps.2

/-- Whether what stands behind the last pixel of each row is 0, as far as the file has rows. -/
def rowsAreFilled (data : ByteArray) (width height bits : Nat) : Bool :=
  let (used, stride) := (width * bits, strideOf width bits)
  let byte (i : Nat) : Nat := (data[i]?.getD 0).toNat
  (List.range (min height (data.size / stride + 1))).all fun y =>
    let stop := y * stride + (used + 7) / 8
    (used % 8 = 0 || byte (stop - 1) % 2 ^ (8 - used % 8) = 0) && (List.range (stride - (used + 7) / 8)).all fun k => byte (stop + k) = 0

/-- Whether the byte behind each row of an odd number of indices that stand as they are with `BI_RLE8` is 0. -/
def runsAreFilled (data : ByteArray) : (fuel i : Nat) → Bool
  | 0, _ => true
  | fuel + 1, i => match step? .eight data i with
    | none | some (.endOfBitmap, _) => true
    | some (_, next) =>
      let count := (data[i + 1]?.getD 0).toNat
      (data[i]! ≠ 0 || count < 3 || count % 2 = 0 || data[next - 1]?.getD 0 = 0) && runsAreFilled data fuel next

/-- Which indices the pixels have, each once. A file of a few bytes can say that it has 2^62 pixels, so this looks only at those that are there. -/
def Bitmap.used (b : Bitmap) (runs : Option Depth) : List Nat :=
  let none_ : Array Bool := .replicate 256 false
  let seen := match runs with
    | some depth => ((steps depth b.bits (b.bits.size + 1) 0 #[]).1.foldl (init := (0, 0, none_)) fun (x, y, seen) (step : Step) => match step with
      | .pixels indices => (x + indices.length, y, if b.height ≤ y then seen else (indices.take (b.width - x)).foldl (fun (seen : Array Bool) index => seen.set! index true) seen)
      | .move right up => (x + right, y + up, seen)
      | .endOfLine => (0, y + 1, seen)
      | .endOfBitmap => (x, y, seen)).2.2
    | none =>
      let (bits, stride) := (b.header.bitCount, strideOf b.width b.header.bitCount)
      Nat.fold (min b.height (b.bits.size / stride + 1)) (init := none_) fun y _ seen => Nat.fold (min b.width ((b.bits.size - y * stride) * 8 / bits)) (init := seen) fun x _ seen =>
        (pixelAt? b.bits (y * stride) bits x).elim seen fun index => seen.set! index true
  (List.range 256).filter (seen[·]!)

/-- What is wrong with a bitmap, but for the header of its file. -/
def Bitmap.problems (b : Bitmap) : List Problem :=
  let ask (isRight : Bool) (p : Problem) : List Problem := if isRight then [] else [p]
  let h := b.header
  let (width, height, bits) := (b.width, b.height, h.bitCount)
  let runs : Option Depth := match h.compression? with
    | some .BI_RLE8 => some .eight
    | some .BI_RLE4 => some .four
    | _ => none
  let isInside := h.compression? = some .BI_JPEG || h.compression? = some .BI_PNG
  let count := h.tableSize
  let used : List Nat := if 8 < bits || isInside then [] else b.used runs
  let whole := strideOf width bits * height
  let (planes, reserved, type, intent) : Nat × Nat × Option Nat × Option Nat := match h with
    | .core own => (own.bcPlanes, 0, none, none)
    | .info own => (own.biPlanes, 0, none, none)
    | .v4 own => (own.bV4Planes, 0, some own.bV4CSType, none)
    | .v5 own => (own.bV5Planes, own.bV5Reserved, some own.bV5CSType, some own.bV5Intent)
  ask (reserved = 0 && b.table.all (·.rgbReserved = 0)) .reserved ++ ask (planes = 1) (.planes planes) ++ ask (match h with | .core _ => coreBitCounts.contains bits | _ => true) (.bitCount bits) ++
    ask (h.compression? = some .BI_RGB || h.compression? = some .BI_BITFIELDS || !b.isTopDown) .topDown ++ ask (8 < bits || isInside || count ≤ 2 ^ bits) (.tooManyColors count) ++
    ask (b.table.size = count) (.shortTable count b.table.size) ++ (used.filter (b.table.size ≤ ·)).map .index ++ ask (b.masks.all (·.areRight bits)) .masks ++
    ask (match h with
      | .core _ => true
      | _ => if runs.isSome then h.imageSize ≠ 0 && b.bits.size ≤ h.imageSize else if isInside then h.imageSize ≠ 0 && h.imageSize = b.bits.size
        else h.compression? = some .BI_RGB && h.imageSize = 0 || h.imageSize = whole) (.imageSize h.imageSize) ++
    ask (match runs with | some .eight => runsAreFilled b.bits (b.bits.size + 1) 0 | some .four => true | none => isInside || rowsAreFilled b.bits width height bits) .padding ++
    (match runs with
    | some depth => ask (runsAreRight width height (steps depth b.bits (b.bits.size + 1) 0 #[])) .runs
    | none => if isInside then ask (match b.picture with | .ok p => p.width = width && p.height = height | .error _ => false) .inside else ask (whole ≤ b.bits.size) .cut) ++
    (match b.colors with | .unknown type => [.colors type] | _ => []) ++ (match type, intent with | some _, some number => ask (Intent.of? number).isSome (.intent number) | _, _ => [])

/-- Everything in which a file breaks a rule. -/
def problems (data : ByteArray) : Except Unreadable (List Problem) := do
  let b ← read data
  let some (file, _) := BITMAPFILEHEADER.layout.read data 0 data.size | throw .short
  let ask (isRight : Bool) (p : Problem) : List Problem := if isRight then [] else [p]
  let least := BITMAPFILEHEADER.size + b.header.size + (if b.header.hasMasksBehind then 12 else 0)
  return ask (file.bfReserved1 = 0 && file.bfReserved2 = 0) .reserved ++ ask (file.bfSize = data.size) (.fileSize file.bfSize data.size) ++
    ask (least ≤ file.bfOffBits && file.bfOffBits ≤ data.size) (.start file.bfOffBits) ++ b.problems

end Images.Bmp
