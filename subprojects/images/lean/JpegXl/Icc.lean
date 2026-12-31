import JpegXl.Entropy

/-!
# The ICC profile (ISO/IEC 18181-1, E.4)

A profile is written as commands and data. Its header and the list of its tags are told by how they differ from what a usual one has, and the numbers after them by what the
numbers before make of them.
-/

namespace JpegXl

/-- `IccContext` (E.4.1) -/
def iccContext (i last before : Nat) : Nat :=
  if i ≤ 128 then 0 else
  let isLetter (b : Nat) : Bool := 97 ≤ b && b ≤ 122 || 65 ≤ b && b ≤ 90
  let isDigit (b : Nat) : Bool := 48 ≤ b && b ≤ 57 || b = 46 || b = 44
  let a := if isLetter last then 0 else if isDigit last then 1 else if last ≤ 1 then 2 + last else if last < 16 then 4 else if 240 < last && last < 255 then 5
    else if last = 255 then 6 else 7
  let b := if isLetter before then 0 else if isDigit before then 1 else if before < 16 then 2 else if 240 < before then 3 else 4
  1 + a + b * 8

namespace Icc

/-- The commands and the data that are left. -/
structure Rest where
  commands : List UInt8
  data : List UInt8

abbrev R := StateT Rest (Except String)

def command : R Nat := do
  match (← get).commands with
  | b :: more => modify fun s => { s with commands := more }; return b.toNat
  | [] => throw "E.4.2"

def data (count : Nat) : R (List UInt8) := do
  let all := (← get).data.take count
  if all.length < count then throw "E.4.2"
  modify fun s => { s with data := s.data.drop count }
  return all

/-- `Varint` (E.4.2), of nine bytes at most. -/
def varint : (fuel shift : Nat) → R Nat
  | 0, _ => throw "E.4.2"
  | fuel + 1, shift => do
    let b ← command
    let low := (b % 128) <<< shift
    if b < 128 then return low else return low + (← varint fuel (shift + 7))

def number : R Nat := varint 9 0

/-- A number in four bytes, the highest one first. -/
def four (n : Nat) : List UInt8 := [24, 16, 8, 0].map fun shift => (n >>> shift).toUInt8

def ascii (s : String) : List UInt8 := s.toList.map (·.toNat.toUInt8)

/-- Some bytes with others behind them. -/
def add (out : ByteArray) (more : List UInt8) : ByteArray := more.foldl (·.push ·) out

/-- What the header has at a place, by what stands before it (E.4.3). -/
def expected (size : Nat) (before : ByteArray) (i : Nat) : UInt8 :=
  let at_ (j : Nat) : UInt8 := before[j]?.getD 0
  let is (j : Nat) (c : Char) : Bool := (at_ j).toNat = c.toNat
  let letter (c : Char) : UInt8 := c.toNat.toUInt8
  if i < 4 then (four size).getD i 0
  else if i = 8 then 4
  else if 12 ≤ i && i ≤ 23 then (ascii "mntrRGB XYZ ").getD (i - 12) 0
  else if 36 ≤ i && i ≤ 39 then (ascii "acsp").getD (i - 36) 0
  else if (i = 41 || i = 42) && is 40 'A' then letter 'P'
  else if i = 43 && is 40 'A' then letter 'L'
  else if i = 41 && is 40 'M' then letter 'S'
  else if i = 42 && is 40 'M' then letter 'F'
  else if i = 43 && is 40 'M' then letter 'T'
  else if i = 42 && is 40 'S' && is 41 'G' then letter 'I'
  else if i = 43 && is 40 'S' && is 41 'G' then 32
  else if i = 42 && is 40 'S' && is 41 'U' then letter 'N'
  else if i = 43 && is 40 'S' && is 41 'U' then letter 'W'
  else if i = 70 then 246
  else if i = 71 then 214
  else if i = 73 then 1
  else if i = 78 then 211
  else if i = 79 then 45
  else if 80 ≤ i && i < 84 then at_ (4 + i - 80)
  else 0

/-- The names of tags that a number stands for (E.4.4), from 4 on. -/
def names : List String :=
  ["cprt", "wtpt", "bkpt", "rXYZ", "gXYZ", "bXYZ", "kXYZ", "rTRC", "gTRC", "bTRC", "kTRC", "chad", "desc", "chrm", "dmnd", "dmdd", "lumi"]

/-- The tags whose content has 20 bytes. -/
def short : List String := ["rXYZ", "gXYZ", "bXYZ", "kXYZ", "wtpt", "bkpt", "lumi"]

/-- The list of tags, up to a command that ends it or the end of the commands (E.4.4). -/
def tags : (fuel start size : Nat) → ByteArray → R ByteArray
  | 0, _, _, out => return out
  | fuel + 1, start, size, out => do
    if (← get).commands.isEmpty then return out
    let own ← command
    let code := own % 64
    if code = 0 then return out
    let tag ← match code with
      | 1 => data 4
      | 2 => pure (ascii "rTRC")
      | 3 => pure (ascii "rXYZ")
      | _ => match names[code - 4]? with
        | some name => pure (ascii name)
        | none => throw "E.4.4"
    let start ← if own.testBit 6 then number else pure (start + size)
    let size ← if own.testBit 7 then number else pure (if short.any (ascii · = tag) then 20 else size)
    let more := match code with
      | 2 => [ascii "gTRC", four start, four size, ascii "bTRC", four start, four size]
      | 3 => [ascii "gXYZ", four (start + size), four size, ascii "bXYZ", four (start + 2 * size), four size]
      | _ => []
    tags fuel start size (add out ([tag, four start, four size] ++ more).flatten)

/-- `Shuffle` (E.4.5): bytes stand in so many rows, and are taken by columns. -/
def shuffled (bytes : List UInt8) (width : Nat) : List UInt8 :=
  let all := bytes.toArray
  let columns := (all.size + width - 1) / width
  -- The rows behind the last whole one lack an element.
  let whole := if all.size % width = 0 then width else all.size % width
  let first (row : Nat) : Nat := if row ≤ whole then row * columns else whole * columns + (row - whole) * (columns - 1)
  (List.range all.size).map fun i => all.getD (first (i % width) + i / width) 0

/-- Numbers of `width` bytes, by how they differ from what the ones `stride` bytes before make of them (E.4.5). -/
def predicted (out : ByteArray) (bytes : List UInt8) (width order stride : Nat) : ByteArray :=
  let all := bytes.toArray
  (List.range ((all.size + width - 1) / width)).foldl (init := out) fun out k =>
    let before (j : Nat) : Nat := (List.range width).foldl (init := 0) fun n b => 256 * n + (out[out.size - stride * (j + 1) + b]?.getD 0).toNat
    let p : Int := match order with
      | 0 => before 0
      | 1 => 2 * (before 0 : Int) - before 1
      | _ => 3 * (before 0 : Int) - 3 * (before 1 : Int) + before 2
    (List.range width).foldl (init := out) fun out j => match all[k * width + j]? with
      | some b => out.push ((b.toNat : Int) + (p >>> (8 * (width - 1 - j))) % 256).toNat.toUInt8
      | none => out

/-- What a sort of tag begins with (E.4.5), from the command 16 on. -/
def sorts : List String := ["XYZ ", "desc", "text", "mluc", "para", "curv", "sf32", "gbd "]

/-- The rest of a profile, by commands up to their end (E.4.5). -/
def content : (fuel : Nat) → ByteArray → R ByteArray
  | 0, out => return out
  | fuel + 1, out => do
    if (← get).commands.isEmpty then return out
    let counted : R (List UInt8) := do
      let count ← number
      if count = 0 then throw "E.4.5"
      data count
    let own ← command
    let out ← match own with
      | 1 => pure (add out (← counted))
      | 2 => pure (add out (shuffled (← counted) 2))
      | 3 => pure (add out (shuffled (← counted) 4))
      | 4 =>
        let flags ← command
        let width := flags % 4 + 1
        let order := flags / 4 % 4
        let stride ← if flags.testBit 4 then number else pure width
        if width = 3 || order = 3 || stride < width || out.size ≤ stride * 4 then throw "E.4.5"
        let bytes ← counted
        pure (predicted out (if width = 1 then bytes else shuffled bytes width) width order stride)
      | 10 => pure (add out (ascii "XYZ " ++ [0, 0, 0, 0] ++ (← data 12)))
      | _ => match (if own < 16 then none else sorts[own - 16]?) with
        | some sort => pure (add out (ascii sort ++ [0, 0, 0, 0]))
        | none => throw "E.4.5"
    content fuel out

/-- The profile that some commands and data make, of so many bytes (E.4.2). -/
def profile (size : Nat) : R ByteArray := do
  let header ← data (min 128 size)
  let out := header.foldl (init := ByteArray.empty) fun out e => out.push (expected size out out.size + e)
  if size ≤ 128 then return out
  if (← get).commands.isEmpty then return out
  let count ← number
  let out ← if count = 0 then pure out else
    tags (← get).commands.length ((count - 1) * 12 + 128) 0 (add out (four (count - 1)))
  content (← get).commands.length out

/-- A profile from the bytes that a codestream has for it (E.4.2). It takes all of them, and has as many as it says. -/
def decode (all : ByteArray) : Except String ByteArray := do
  let sizes : R (Nat × Nat) := do return (← number, ← number)
  let ((size, commands), rest) ← sizes.run { commands := all.data.toList, data := [] }
  if rest.commands.length < commands then throw "E.4.2"
  let (out, rest) ← (profile size).run { commands := rest.commands.take commands, data := rest.commands.drop commands }
  if !rest.commands.isEmpty || !rest.data.isEmpty || out.size ≠ size then throw "E.4.2"
  return out

end Icc

/-- The profile of a codestream (E.4.1), with no more than so many bytes for it. -/
def readIcc (most : Nat) : M ByteArray := do
  let size ← u64
  if most < size then throw (.limit "icc")
  let own ← readCoder 41
  own.start
  let mut all := ByteArray.empty
  let mut last := 0
  let mut before := 0
  for i in [0:size] do
    let b ← own.uint (iccContext i last before)
    must "E.4.1" (b < 256)
    all := all.push b.toUInt8
    (last, before) := (b, last)
  own.finish
  match Icc.decode all with
  | .ok out => return out
  | .error clause => wrong clause

end JpegXl
