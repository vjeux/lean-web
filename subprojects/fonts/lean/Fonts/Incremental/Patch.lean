import Fonts.Incremental.Map
import Fonts.TrueType.Glyph
import Fonts.Variations.Tuple
import Fonts.Cff.Table
import Compression.Brotli.Stream

/-!
# Patches

The two formats of patches of an incremental font, and what applying them does (Incremental Font Transfer §6): one changes whole tables by what a compressor made
of them and the old ones, the other brings the data of single glyphs.
-/

namespace Fonts.Incremental

/-! ## A font that is changed -/

/-- The tables of a font, each once. -/
def tablesOf (f : Font) : Read (List (Tag × ByteArray)) := do
  let all ← f.tables.toList.mapM fun r => return (r.tableTag, (← f.file.sub r.offset r.length).toByteArray)
  return all.foldl (fun kept t => if kept.any (·.1 = t.1) then kept else kept ++ [t]) []

/-- A font file of some tables. Its directory has a checksum for each (§6.2.1, step 4; §6.3.1, step 7). The tables themselves stay as they are, `head` with its checksum of the
whole font too: the next patch is made for these bytes, and the text asks for nothing else. -/
def fontWith (version : Nat) (tables : List (Tag × ByteArray)) : ByteArray :=
  Woff.fontOf version (tables.map fun (tag, data) => { tag, data, checksum := Woff.checksumOf tag data })

/-- The font of some tables as a client leaves it after a patch: with them in their order and as they are, or written as a new one (`Client.writesAnew`). -/
def Client.fontOf (client : Client) (version : Nat) (tables : List (Tag × ByteArray)) : ByteArray :=
  if !client.writesAnew then fontWith version tables
  else
    let hasCff := tables.any (·.1 = .of "CFF ")
    let ordered := tables.mergeSort fun a b => optimizedPlace hasCff a.1 ≤ optimizedPlace hasCff b.1
    -- the four bytes of `head` that make up for the checksum of the rest
    let with_ (sum : Nat) := ordered.map fun (tag, data) =>
      if tag = .of "head" && 12 ≤ data.size then (tag, data.extract 0 8 ++ Woff.put32 .empty sum ++ data.extract 12 data.size) else (tag, data)
    fontWith version (with_ (checksumAdjustment (.ofFile (fontWith version (with_ 0)))))

/-- What a Brotli stream decodes to, no more than so many bytes, with the bytes that both sides know. Of a patch of tables nothing may be behind the stream (§6.2.1,
step 5), which the text doesn't ask of a patch of glyphs (§6.3.1, step 3). -/
def decodeStream (stream : Bytes) (most : Nat) (known : ByteArray := .empty) (isWhole : Bool := true) : Read ByteArray := do
  let data := stream.toByteArray
  let r := Compression.Brotli.decode data { output := some most } .standard known
  match r.ended with
  | .done => if isWhole && r.used ≠ data.size then throw "bytes behind the stream of a patch" else return r.output
  | .needsInput => throw "a patch whose stream ends too early"
  | .limit _ => throw "a patch that is longer than it says"
  | .error _ => throw "a patch that is no Brotli stream"

/-- Whether numbers are in ascending order; `isStrict` says that no two are the same. -/
def isAscending (isStrict : Bool) : List Nat → Bool
  | a :: b :: rest => (if isStrict then a < b else a ≤ b) && isAscending isStrict (b :: rest)
  | _ => true

/-! ## Patches of tables (§6.2) -/

/-- "TablePatch encoding" (§6.2). -/
structure TablePatch where
  tag : Tag
  /-- The old table is not used, or the table is taken away. -/
  replaces : Bool
  removes : Bool
  maxUncompressedLength : Nat
  stream : Bytes
deriving Inhabited

/-- "Table keyed patch encoding" (§6.2). The `Offset32` of a patch are at least in order, and each patch is in the file (§6.2.1, step 2). -/
def readTableKeyed (b : Bytes) : Read (Nat × List TablePatch) := do
  if (← tagAt b 0) ≠ .of "iftk" then throw "no patch of tables"
  let id ← compatibilityIdAt b 8
  let count ← b.u16 24
  let offsets ← (List.range (count + 1)).mapM fun k => b.u32 (26 + 4 * k)
  unless isAscending false offsets do throw "the places of a patch's parts are not in order"
  let patches ← (offsets.zip offsets.tail).mapM fun (first, last) => do
    let own ← b.sub first (last - first)
    let flags ← own.u8 4
    return { tag := ← tagAt own 0, replaces := flags.testBit 0, removes := flags.testBit 1, maxUncompressedLength := ← own.u32 5, stream := ← own.drop 9 }
  return (id, patches)

/-- Whether a font has a patch map with an identifier that is the one of the patch (§6.2.1, step 3; §6.3.1, step 2). -/
def checkCompatibility (tables : List (Tag × ByteArray)) (own listed : Nat) : Read Unit := do
  if own ≠ listed then throw "a patch for another font"
  unless tables.any fun t => t.1 = .of "IFT " || t.1 = .of "IFTX" do throw "a patch for a font that is not incremental"

/-- "Apply table keyed patch" (§6.2.1). `listed` is the identifier of the patch map that listed the patch. -/
def applyTableKeyed (font : ByteArray) (patch : ByteArray) (listed : Nat) (client : Client := {}) : Read ByteArray := do
  let f ← Font.ofFile font
  let old ← tablesOf f
  let (id, patches) ← readTableKeyed (.ofFile patch)
  checkCompatibility old id listed
  -- the first patch for a table counts, and `none` says that the table is no longer there
  let changed ← patches.foldlM (init := ([] : List (Tag × Option ByteArray))) fun done p => do
    if done.any (·.1 = p.tag) then return done
    if p.removes then return done ++ [(p.tag, none)]
    let known ← if p.replaces then pure .empty else match old.find? (·.1 = p.tag) with
      | some t => pure t.2
      | none => throw "a patch for a table that is not there"
    return done ++ [(p.tag, some (← decodeStream p.stream p.maxUncompressedLength known))]
  let kept := old.filter fun t => !changed.any (·.1 = t.1)
  return client.fontOf f.sfntVersion (changed.filterMap (fun (tag, data?) => data?.map ((tag, ·))) ++ kept)

/-! ## Patches of glyphs (§6.3) -/

/-- "GlyphPatches encoding" (§6.3): which glyphs, for which tables, and the data of each. -/
structure GlyphPatches where
  glyphIds : List Nat
  tables : List Tag
  /-- For each table, the data of the glyphs in their order. -/
  data : List (List ByteArray)
deriving Inhabited

/-- What is behind the stream of a patch. `isWide` says that the numbers of glyphs have three bytes. -/
def GlyphPatches.read (b : Bytes) (isWide : Bool) : Read GlyphPatches := do
  let glyphs ← b.u32 0
  let tableCount ← b.u8 4
  let size := if isWide then 3 else 2
  let glyphIds ← (List.range glyphs).mapM fun k => if isWide then b.u24 (5 + 3 * k) else b.u16 (5 + 2 * k)
  unless isAscending true glyphIds do throw "the glyphs of a patch are not in order"
  let at_ := 5 + size * glyphs
  let tables ← (List.range tableCount).mapM fun k => tagAt b (at_ + 4 * k)
  unless isAscending true (tables.map (·.code)) do throw "the tables of a patch are not in order"
  let at_ := at_ + 4 * tableCount
  let offsets ← (List.range (glyphs * tableCount + 1)).mapM fun k => b.u32 (at_ + 4 * k)
  unless isAscending false offsets do throw "the places of the data of glyphs are not in order"
  let all ← (offsets.zip offsets.tail).mapM fun (first, last) => return (← b.sub first (last - first)).toByteArray
  return { glyphIds, tables, data := (List.range tableCount).map fun i => (all.drop (glyphs * i)).take glyphs }

/-- "Glyph keyed patch encoding" (§6.3): the identifier, and the patch in its stream. The text asks here only for the size of what comes out. -/
def readGlyphKeyed (b : Bytes) : Read (Nat × GlyphPatches) := do
  if (← tagAt b 0) ≠ .of "ifgk" then throw "no patch of glyphs"
  let flags ← b.u8 8
  let id ← compatibilityIdAt b 9
  let most ← b.u32 25
  return (id, ← GlyphPatches.read (.ofFile (← decodeStream (← b.drop 29) most .empty false)) (flags.testBit 0))

/-- The data that each glyph of a table has after a patch: the new one, or the old one. -/
def dataAfter (count : Nat) (old : Nat → Read ByteArray) (glyphIds : List Nat) (data : List ByteArray) : Read (List ByteArray) := do
  let new := glyphIds.zip data
  if glyphIds.any (count ≤ ·) then throw "a patch for a glyph that the font does not have"
  (List.range count).mapM fun k => match new.lookup k with
    | some d => pure d
    | none => old k

/-- Numbers with so many bytes each. -/
def putOffsets (size : Nat) (out : ByteArray) (offsets : List Nat) : ByteArray :=
  offsets.foldl (init := out) fun out n => (List.range size).foldl (init := out) fun out k => out.push (UInt8.ofNat (n / 256 ^ (size - 1 - k)))

/-- Where each of some parts begins, and where the last one ends. -/
def placesOf (parts : List ByteArray) : List Nat := (parts.foldl (fun (all, at_) p => ((at_ + p.size) :: all, at_ + p.size)) ([0], 0)).1.reverse

/-- `glyf` and `loca` with the data of some glyphs (§6.3.1, step 4). The size of the offsets is that of `head`, so that they can be too large; short ones are even. -/
def newGlyf (f : Font) (glyphIds : List Nat) (data : List ByteArray) : Read (List (Tag × ByteArray)) := do
  let some g ← f.glyphs? | throw "a patch for a table that is not there"
  let all ← dataAfter g.numGlyphs (fun k => return (← g.bytes k).toByteArray) glyphIds data
  let all := if g.long then all else all.map fun d => if d.size % 2 = 0 then d else d.push 0
  let places := placesOf all
  let last := places.getLastD 0
  if last ≥ (if g.long then 0x100000000 else 0x20000) then throw "the offsets of the glyphs become too large"
  let loca := if g.long then putOffsets 4 .empty places else putOffsets 2 .empty (places.map (· / 2))
  return [(.of "glyf", all.foldl (· ++ ·) .empty), (.of "loca", loca)]

/-- `gvar` with the data of some glyphs. What is before the data of the glyphs and what is behind it stays; its offsets can become longer ones (§6.3.1, step 4). -/
def newGvar (f : Font) (glyphIds : List Nat) (data : List ByteArray) : Read (List (Tag × ByteArray)) := do
  let some b ← f.table? (.of "gvar") | throw "a patch for a table that is not there"
  let sharedTupleCount ← b.u16 6
  let axisCount ← b.u16 4
  let shared ← b.u32 8
  let count ← b.u16 12
  let isLong := (← b.u16 14) % 2 = 1
  let start ← b.u32 16
  let offset (k : Nat) : Read Nat := if isLong then b.u32 (20 + 4 * k) else return 2 * (← b.u16 (20 + 2 * k))
  let all ← dataAfter count (fun k => do
    let first ← offset k
    let last ← offset (k + 1)
    if last < first then throw "the variations of glyphs are not in order"
    return (← b.sub (start + first) (last - first)).toByteArray) glyphIds data
  -- short offsets count in pairs of bytes
  let isShort := !isLong && all.all (·.size % 2 = 0) && (placesOf all).getLastD 0 < 0x20000
  let places := placesOf all
  if places.getLastD 0 ≥ 0x100000000 then throw "the offsets of the variations become too large"
  let tuples := (← b.sub shared (2 * axisCount * sharedTupleCount)).toByteArray
  let sharedAt := 20 + (if isShort then 2 else 4) * (count + 1)
  let out := Woff.put32 ((← b.sub 0 8).toByteArray) sharedAt
  let flags := (← b.u16 14) / 2 * 2 + if isShort then 0 else 1
  let out := Woff.put32 (Woff.put16 (Woff.put16 out count) flags) (sharedAt + tuples.size)
  let out := if isShort then putOffsets 2 out (places.map (· / 2)) else putOffsets 4 out places
  return [(.of "gvar", all.foldl (· ++ ·) (out ++ tuples))]

/-- `CFF ` or `CFF2` with the data of some glyphs. Its INDEX of charstrings is at the end of the table and nothing overlaps it (§5.2), so all else stays where it
is. The offsets of the INDEX can become longer ones, up to four bytes (§6.3.1, step 4). -/
def newCharStrings (f : Font) (cff2 : Bool) (charStrings? : Option Nat) (glyphIds : List Nat) (data : List ByteArray) : Read (List (Tag × ByteArray)) := do
  let tag : Tag := .of (if cff2 then "CFF2" else "CFF ")
  let some b ← f.table? tag | throw "a patch for a table that is not there"
  let some at_ := charStrings? | throw "a patch map that does not say where the charstrings are"
  let (index, _) ← Cff.Index.read cff2 b at_
  let all ← dataAfter index.count (fun k => return (← index.get k).toByteArray) glyphIds data
  let places := (placesOf all).map (· + 1)
  let last := places.getLastD 1
  if last ≥ 0x100000000 then throw "the offsets of the charstrings become too large"
  let needed := if last < 0x100 then 1 else if last < 0x10000 then 2 else if last < 0x1000000 then 3 else 4
  let size := max index.offsetSize needed
  let out := (← b.sub 0 at_).toByteArray
  let out := if cff2 then Woff.put32 out index.count else Woff.put16 out index.count
  if index.count = 0 then return [(tag, out)]
  return [(tag, all.foldl (· ++ ·) (putOffsets size (Woff.put8 out size) places))]

/-- "Apply glyph keyed patch" (§6.3.1). `url` is where the patch was, by which the entries for it are removed from the map that listed it. -/
def applyGlyphKeyed (font : ByteArray) (patch : ByteArray) (url : ByteArray) (listed : Nat) (client : Client := {}) : Read ByteArray := do
  let f ← Font.ofFile font
  let old ← tablesOf f
  let (id, patches) ← readGlyphKeyed (.ofFile patch)
  checkCompatibility old id listed
  let maps ← [Tag.of "IFT ", Tag.of "IFTX"].filterMapM fun tag => (old.find? (·.1 = tag)).mapM fun t => return (tag, t.2, (← MapHeader.read (.ofFile t.2)).map)
  -- where the charstrings are is in `IFT ` (§5.2)
  let places := maps.find? (·.1 = .of "IFT ")
  let changed ← (patches.tables.zip patches.data).foldlM (init := ([] : List (Tag × ByteArray))) fun done (tag, data) => do
    let new ← if tag = .of "glyf" then newGlyf f patches.glyphIds data
      else if tag = .of "gvar" then newGvar f patches.glyphIds data
      else if tag = .of "CFF " then newCharStrings f false (places.bind (·.2.2.cffCharStringsOffset)) patches.glyphIds data
      else if tag = .of "CFF2" then newCharStrings f true (places.bind (·.2.2.cff2CharStringsOffset)) patches.glyphIds data
      -- all others are ignored
      else pure []
    return done ++ new
  let some (tag, table, _) := maps.find? (·.2.2.compatibilityId = listed) | throw "a patch that no map lists"
  let changed := changed ++ [(tag, ← removeEntries table url client)]
  return client.fontOf f.sfntVersion (changed ++ old.filter fun t => !changed.any (·.1 = t.1))

/-- The patch of an entry, applied (§4.3, step 10). -/
def apply (font patch url : ByteArray) (format : PatchFormat) (listed : Nat) (client : Client := {}) : Read ByteArray :=
  match format with
  | .tableKeyed _ => applyTableKeyed font patch listed client
  | .glyphKeyed => applyGlyphKeyed font patch url listed client

/-! ## Making them -/

open Woff in
/-- A patch of tables, each by its tag, its flags, how long it is and its stream (§6.2). -/
def writeTableKeyed (compatibilityId : Nat) (patches : List (Tag × Nat × Nat × ByteArray)) : ByteArray :=
  let bodies := patches.map fun (tag, flags, most, stream) => put32 (put8 (put32 .empty tag.code) flags) most ++ stream
  let start := 26 + 4 * (bodies.length + 1)
  let out := put32 (put32 .empty (Tag.of "iftk").code) 0
  let out := (List.range 4).foldl (init := out) fun out k => put32 out (compatibilityId / 2 ^ (96 - 32 * k) % 2 ^ 32)
  let out := putOffsets 4 (put16 out bodies.length) ((placesOf bodies).map (· + start))
  bodies.foldl (· ++ ·) out

open Woff in
/-- A patch of glyphs (§6.3). `compress` makes a Brotli stream. -/
def writeGlyphKeyed (compress : ByteArray → ByteArray) (compatibilityId : Nat) (p : GlyphPatches) : ByteArray :=
  let isWide := p.glyphIds.any (0x10000 ≤ ·)
  let all := p.data.flatten
  let start := 5 + (if isWide then 3 else 2) * p.glyphIds.length + 4 * p.tables.length + 4 * (all.length + 1)
  let body := put8 (put32 .empty p.glyphIds.length) p.tables.length
  let body := putOffsets (if isWide then 3 else 2) body p.glyphIds
  let body := putOffsets 4 (p.tables.foldl putTag body) ((placesOf all).map (· + start))
  let body := all.foldl (· ++ ·) body
  let out := put8 (put32 (put32 .empty (Tag.of "ifgk").code) 0) (if isWide then 1 else 0)
  let out := (List.range 4).foldl (init := out) fun out k => put32 out (compatibilityId / 2 ^ (96 - 32 * k) % 2 ^ 32)
  put32 out body.size ++ compress body

end Fonts.Incremental
