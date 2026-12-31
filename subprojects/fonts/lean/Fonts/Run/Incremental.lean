import Compression.Brotli.Compress
import Compression.Crc32
import Fonts.Incremental.Encode
import Fonts.Run.Metrics

/-!
# Incremental fonts that nobody made

`{"incremental": 17}`: a small font in patches, made from a number, and what is wanted of it: its glyphs, its tables and its two patch maps in any of the ways that Incremental Font Transfer leaves to an encoder, among them many that
no encoder would choose, and some that are wrong. The answer has the font, its patches with their addresses, the characters, features and parts of the design space with their ends in 1/65536, which patches the library asks for, in their
order, and the font that it ends with, also by its CRC-32; with `client` as in `extended` it does so as that client. `{"incremental": {"font": "<digits>", "patches": [["<address>", "<digits>"]], "characters": [65], "features": [],
"space": []}}` does it for a font that is given. `cargo xtask differential fonts/ift` asks the client of Chromium the same (`crates/fonts-check/src/ift.rs`).
-/

namespace Fonts.Run

open Protocol Fonts.Incremental

/-- Numbers from a number: each is the one before it, multiplied and added to (Knuth's `MMIX`), of which the upper half counts. -/
abbrev Dice := StateM Nat

private def dice (sides : Nat) : Dice Nat := modifyGet fun s =>
  let s := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
  (s / 2 ^ 33 % max 1 sides, s)

private def chance (percent : Nat) : Dice Bool := return (← dice 100) < percent

private def oneOf {α : Type} [Inhabited α] (all : List α) : Dice α := return all.getD (← dice all.length) default

/-- Some of a list, each with this chance. -/
private def some_ {α : Type} (percent : Nat) (all : List α) : Dice (List α) := all.filterM fun _ => chance percent

private def times {α : Type} (n : Nat) (one : Dice α) : Dice (List α) := (List.range n).mapM fun _ => one

private def someBytes (most : Nat) : Dice ByteArray := return ((← times (← dice (most + 1)) (return UInt8.ofNat (← dice 256))).toByteArray)

private def features : List Tag := ["smcp", "c2sc", "ss01", "liga"].map .of
private def axes : List Tag := ["wght", "wdth"].map .of

/-- The characters are the letters from A on, and one far above them. -/
private def letterOf (k : Nat) : Nat := if k = 11 then 0x1F600 else 0x41 + k

private def someSpace : Dice (List Segment) := do
  (← some_ 60 axes).flatMapM fun tag => do
    let count := 1 + (← dice 2)
    times count do
      let half ← chance 20
      let first := 0x10000 * (100 * ((← dice 9) : Int)) + if half then 0x8000 else 0
      return { tag, first, last := first + 0x10000 * (100 * ((← dice 4) : Int)) }

private def someDefinition (points tags space : Nat) : Dice Definition := do
  let own ← some_ (← oneOf [10, 30, 60]) (List.range 12)
  let codePoints := if ← chance points then Numbers.of (own.map letterOf) else []
  let own ← if ← chance tags then some_ 50 features else pure []
  return { codePoints, features := own, space := ← if ← chance space then someSpace else pure [] }

/-- A font of twelve glyphs, whose data have even lengths, with the tables that a patch of glyphs changes. -/
private def glyphs : Nat := 12

/-- `gvar` for the glyphs (`gvar#gvar-header`), whose data are nothing that anybody reads here. -/
private def gvarOf (long : Bool) (data : List ByteArray) : ByteArray :=
  let places := placesOf data
  let from_ := 20 + (if long then 4 else 2) * places.length
  let head := Woff.put32 (Woff.put16 (Woff.put16 (Woff.put32 (Woff.put16 (Woff.put16 (Woff.put16 (Woff.put16 .empty 1) 0) 1) 0) from_) data.length) (if long then 1 else 0)) from_
  data.foldl (· ++ ·) (if long then putOffsets 4 head places else putOffsets 2 head (places.map (· / 2)))

private def even (b : ByteArray) : ByteArray := if b.size % 2 = 1 then b.push 0 else b

/-- One of the two maps with its patches: the entries, the format of the most of them, and what is behind each address. -/
structure Encoded where
  font : ByteArray
  patches : List (ByteArray × ByteArray)
  wanted : Definition

/-- The four numbers of an identifier. -/
private def someId : Dice Nat := return (← times 4 (dice 0x100000000)).foldl (fun n k => n * 2 ^ 32 + k) 0

/-- Entries for a map, each with what it covers, the entries before it that it needs, its addresses by their numbers or bytes, a format of its own, and whether it is ignored. -/
private def someEntries (areBytes : Bool) (formats : List Nat) : Dice (List NewEntry) := do
  let count := 1 + (← dice 6)
  let mut last := 0
  let mut all : List NewEntry := []
  for k in [0:count] do
    let definition ← someDefinition 75 25 25
    let children ← if ← chance 25 then some_ 40 (List.range k) else pure []
    let isConjunctive ← chance 50
    let more ← dice 2
    let most := last + 6
    let count := if ← chance 25 then 2 + more else 1
    let ids ← if ← chance 45 then pure [] else times count do
      if areBytes then return EntryId.bytes (← someBytes 3) else return EntryId.number (← dice most)
    last := match ids.getLast? with
      | some (.number n) => n
      | _ => last + 1
    let own ← oneOf formats
    let format := if ← chance 30 then some own else none
    all := all ++ [{ definition, children, isConjunctive, ids, format, isIgnored := ← chance 8 }]
  return all

/-- A font with its patches. Each address of a map gets a patch of the format that its entry says, for the state that the font has in the beginning, so patches of tables that come one after the other fit only when they don't refer to
the table that they change; and those of a map that a patch replaces get another map, whose addresses have patches too. -/
private def encoded : Dice Encoded := do
  let data ← times glyphs (return even (← someBytes 6))
  let variations ← times glyphs (return even (← someBytes 4))
  let hasGvar ← chance 60
  let (longLoca, longGvar) := (← chance 50, ← chance 50)
  let head := (List.range 54).foldl (fun b k => b.push (if k = 1 then 1 else if k = 18 then 3 else if k = 19 then 0xE8 else if k = 51 && longLoca then 1 else 0)) ByteArray.empty
  let maxp := Woff.put16 (Woff.put32 .empty 0x00005000) glyphs
  -- at first only some of the glyphs have data
  let known ← some_ 30 (List.range glyphs)
  let at_ (all : List ByteArray) (k : Nat) : ByteArray := all.getD k .empty
  let first := (List.range glyphs).map fun k => if known.contains k then at_ data k else .empty
  let loca (all : List ByteArray) : ByteArray := let places := placesOf all; if longLoca then putOffsets 4 .empty places else putOffsets 2 .empty (places.map (· / 2))
  let whole (all : List ByteArray) : ByteArray := all.foldl (· ++ ·) .empty
  let extra ← someBytes 60
  let plain : List (Tag × ByteArray) := [(.of "head", head), (.of "maxp", maxp), (.of "glyf", whole first), (.of "loca", loca first), (.of "XTRA", extra)] ++
    if hasGvar then [(.of "gvar", gvarOf longGvar ((List.range glyphs).map fun k => if known.contains k then at_ variations k else .empty))] else []
  let hasSecond ← chance 60
  let ids ← times 2 someId
  -- a map after the ones of the beginning, which a patch of tables brings
  let mapOf (id : Nat) (isSecond : Bool) : Dice (ByteArray × List (ByteArray × Nat)) := do
    let areBytes ← chance 20
    let standard ← oneOf [1, 2, 3, 3]
    let entries ← someEntries areBytes [1, 2, 3]
    let template := templateOf (if isSecond then "x" else "i") (← oneOf [128, 128, 129, 130, 133])
    let bytes := writeMap id standard template entries
    let read := (PatchMap.read (.ofFile bytes) chromium).toOption
    let clean := (PatchMap.read (.ofFile bytes)).toOption
    let all := [read, clean].flatMap fun m? => (m?.map (·.entries)).getD [] |>.flatMap fun e => e.urls.map fun u => (u, match e.format with | .tableKeyed .full => 1 | .tableKeyed _ => 2 | .glyphKeyed => 3)
    return (bytes, all)
  let (one, firstUrls) ← mapOf (ids.getD 0 0) false
  let (two, secondUrls) ← mapOf (if ← chance 3 then ids.getD 0 0 else ids.getD 1 1) true
  let mut patches : List (ByteArray × ByteArray) := []
  let mut todo := (firstUrls.map fun (u, f) => (u, f, false, ids.getD 0 0)) ++ if hasSecond then secondUrls.map fun (u, f) => (u, f, true, ids.getD 1 1) else []
  for _ in [0:60] do
    let (url, format, isSecond, id) :: rest := todo | break
    todo := rest
    if patches.any (·.1 = url) || (← chance 2) then continue
    let id := if ← chance 2 then id + 1 else id
    if format = 3 then
      let own ← some_ 40 (List.range glyphs)
      let tables := [Tag.of "glyf"] ++ (if (← chance 60) && hasGvar then [.of "gvar"] else []) ++ if ← chance 10 then [.of "zzzz"] else []
      -- sometimes a glyph has other data in this patch than in the whole font
      let other ← chance 15
      let ownData ← if other then times glyphs (return even (← someBytes 6)) else pure data
      let bytes := tables.map fun t => own.map (at_ (if t = .of "gvar" then variations else ownData))
      patches := patches ++ [(url, writeGlyphKeyed Compression.Brotli.trivialStream id { glyphIds := own, tables, data := bytes })]
    else
      let new ← someId
      let mine := Tag.of (if isSecond then "IFTX" else "IFT ")
      let (map, urls) ← mapOf new isSecond
      let after ← chance 70
      let more ← someBytes 40
      -- the maps of the font as they have to change, by what the format says that the patch does to them; and one of the other tables
      let changes : List (Tag × Nat × Nat × ByteArray) :=
        (if after then [(mine, 1, map.size, Compression.Brotli.trivialStream map)] else [(mine, 2, 0, .empty)]) ++
        [(.of "XTRA", 1, more.size, Compression.Brotli.trivialStream more)]
      let changes ← if (← chance 50) && format = 1 && hasSecond then pure (changes ++ [(Tag.of (if isSecond then "IFT " else "IFTX"), 2, 0, .empty)]) else pure changes
      patches := patches ++ [(url, writeTableKeyed id changes)]
      if after && patches.length < 40 then todo := todo ++ urls.map fun (u, f) => (u, f, isSecond, new)
  let wanted ← someDefinition 90 40 40
  let maps := [(Tag.of "IFT ", one)] ++ if hasSecond then [(.of "IFTX", two)] else []
  return { font := fontWith 0x00010000 (plain ++ maps), patches, wanted }

/-- A font with its patches and what is wanted, as the answers have it. -/
private def given? (j : Json) : Option Encoded := do
  let list (name : String) : List Json := ((j.field? name).bind Json.arr?).getD []
  let font ← (← j.field? "font").hex?
  let patches ← (list "patches").mapM fun
    | .arr [.str url, data] => return (url.toUTF8, ← data.hex?)
    | _ => none
  let space ← (list "space").mapM fun
    | .arr [.str tag, .num first, .num last] => some ({ tag := .of tag, first, last } : Segment)
    | _ => none
  return { font, patches, wanted := { codePoints := .of ((list "characters").filterMap Json.nat?), features := (list "features").filterMap fun | .str s => some (.of s) | _ => none, space } }

/-- The answer to the request, for a font that is made from a number or given. -/
def incrementalOf (request : Json) (client : Client) : Except String Json := do
  let made ← match request.nat?, given? request with
    | some seed, _ => pure (encoded.run (seed * 0x9E3779B97F4A7C15 % 2 ^ 64)).1
    | none, some given => pure given
    | none, none => throw "neither a number nor a font with its patches"
  let load (url : ByteArray) : Loaded := (made.patches.find? (·.1 = url)).map (·.2)
  let (p, outcome) := extend load (.some made.wanted) mostRounds { font := made.font, client }
  let name (url : ByteArray) : Json := .str ((String.fromUTF8? url).getD "?")
  return .obj [("font", Json.ofHex made.font), ("patches", .arr (made.patches.map fun (url, data) => .arr [name url, Json.ofHex data])),
    ("characters", .arr (made.wanted.codePoints.flatMap fun i => (List.range' i.first (i.last + 1 - i.first)).map fun (k : Nat) => .num (k : Int))),
    ("features", .arr (made.wanted.features.map fun t => .str t.toString)), ("space", .arr (made.wanted.space.map fun s => .arr [.str s.tag.toString, .num s.first, .num s.last])),
    ("applied", .arr (p.applied.reverse.map name)), ("asked", .arr (p.asked.map name)), ("ended", .str (match outcome with | .complete => "complete" | .failed why => words why)), ("result", Json.ofHex p.font), ("crc", .num ((Compression.Crc32.of p.font).toNat : Int))]

end Fonts.Run
