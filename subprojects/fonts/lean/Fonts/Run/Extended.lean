import Compression.Brotli.Compress
import Compression.Crc32
import Fonts.Characters
import Fonts.Incremental.Encode
import Fonts.Layout.Shape
import Fonts.Run.Metrics

/-!
# Fonts that grow by patches

`{"extended": [65, 66], "of": "<path>", "features": ["smcp"], "space": [["wght", 400, 700]], "initial": "https://x/f/font.ift"}`: a font of Incremental Font Transfer for the characters of a text, with some features and parts of the design
space, in whole units of an axis. Its patches are files beside it, or in the folder `beside`, by their addresses; `"extended": "everything"` takes them all. The answer has the addresses whose patches were applied, in their order, as a map
has them and as requests when there is an `initial` address; how it ended; the size of the font and its CRC-32; which entries of its maps the text needs; whether the font shows each character by itself, before and after; whether it is a font
that an encoder may make (Incremental Font Transfer §7), on every way that the text leaves open, whether all of these end with the same font, whether the identifiers of its maps are new ones, and whether the text looks as with the whole font; and
what its maps tell a server (§8).

With `like`, the path of a whole font, it says also whether the font with all patches is equivalent to that; with `anyPadding` a file of WOFF 2.0 may be one whose blocks are filled up with other bytes than null ones, which browsers take; with
`packed` it becomes a file of WOFF 2.0, whose glyphs are rewritten if no patch forbids that, and the answer says whether the font comes back as it was (§5.1). A `discretion` is what a client does so that a server learns nothing of a text (§8.1):
`"everything"`, or the numbers of entries that it asks for though nobody needs them, whose addresses are in the answer then.
-/

namespace Fonts.Run

open Protocol Incremental

/-- The last part of an address, below the folder of a font: patches are files beside it. An address that leads anywhere else has none. -/
private def fileOf (folder : String) (address : ByteArray) : Option String := do
  let text ← String.fromUTF8? address
  if text.contains '/' || text = ".." || text.isEmpty then none else some s!"{folder}/{text}"

/-- What a URL is with an address of its own folder as its base, for addresses that are only a name (URL Standard, "path state"). -/
private def addressOf (input base : String) : Option String :=
  let folder := "/".intercalate ((base.splitOn "/").dropLast)
  if input.isEmpty || input.any fun c => c = '/' || c = ':' || c = '?' || c = '#' || c.val ≤ 0x20 then none else some s!"{folder}/{input}"

/-- What a request for an address brings, as Fetch hands it over: the file that is there, or a failure (§4.3, "Load patch file"). -/
def loadFrom (there : List (ByteArray × ByteArray)) (url : ByteArray) : Loaded :=
  (match there.lookup url with | some data => Body.bytes data | none => .failure).loaded

/-- Every patch that a font can ask for on its way to a target, from the files beside it: what is asked for next is only known when the last one is there. -/
private def collect (folder : String) (font : ByteArray) (target : Target) (client : Client) : (rounds : Nat) → List (ByteArray × ByteArray) → IO (List (ByteArray × ByteArray))
  | 0, there => return there
  | left + 1, there => do
    let (p, _) := extend (loadFrom there) target mostRounds { font, client }
    let missing := p.asked.eraseDups.filter fun url => !there.any (·.1 = url)
    let found ← missing.filterMapM fun url => do
      let some path := fileOf folder url | return none
      try return some (url, ← IO.FS.readBinFile path) catch _ => return none
    if found.isEmpty then return there else collect folder font target client left (there ++ found)

private def words? (request : Json) (name : String) : List String := (((request.field? name).bind Json.arr?).getD []).filterMap fun | .str s => some s | _ => none

/-- What is asked for: the letters of a text, what these need of the font, what a client does to hide that, and what the font is extended to. -/
structure Asked where
  letters : List Letter
  wanted : Definition
  discretion : Discretion := .none
  target : Target

def Asked.of (request : Json) : Asked :=
  let characters := (((request.field? "extended").bind Json.arr?).getD []).filterMap Json.nat?
  let space := (((request.field? "space").bind Json.arr?).getD []).filterMap fun
    | .arr [.str tag, .num first, .num last] => some ({ tag := .of tag, first := first * 0x10000, last := last * 0x10000 } : Segment)
    | _ => none
  let features := (words? request "features").map Tag.of
  let letters : List Letter := characters.map fun c => { character := c, features := featuresOf features }
  let wanted : Definition := { definitionOf letters with space }
  let discretion : Discretion := match request.field? "discretion" with
    | some (.str "everything") => .everything
    | some (.arr all) => .decoys fun c => all.any fun n => n.nat? = some c.index
    | _ => .none
  let target : Target := match request.field? "extended" with
    | some (.str "everything") => .everything
    | _ => discretion.target wanted
  { letters, wanted, discretion, target }

/-- What a text looks like with a font, as far as this library draws it: each glyph with its place and its outline. -/
private def drawn (font : ByteArray) (text : List Letter) : Read (List (PlacedGlyph × Outline Rat)) := do
  let f ← Font.ofFile font
  let instance_ ← f.instance []
  let outlines ← f.outlines instance_
  (← f.layout instance_ (text.map (·.character))).mapM fun g => return (g, ← outlines.get g.glyph)

/-- The answer about a font and the patches that are there. `whole?` is the font that it was made from, with all patches that its own maps name. -/
def extendedWith (font : ByteArray) (there : List (ByteArray × ByteArray)) (client : Client) (request : Json) (whole? : Option (ByteArray × List (ByteArray × ByteArray)) := none) : Json :=
  let { letters, wanted, discretion, target } := Asked.of request
  let load := loadFrom there
  let (p, outcome) := extend load target mostRounds { font, client }
  let name (url : ByteArray) : Json := .str ((String.fromUTF8? url).getD "?")
  let shownWith (font : ByteArray) : Read Json := do
    let f ← Font.ofFile font
    let m ← f.mapping
    return .arr ((← shown f m.glyph (letters.map fun l => [l])).map .bool)
  let spansWith (font : ByteArray) : Read Json := do
    let f ← Font.ofFile font
    let m ← f.mapping
    return .arr ((← supportedSpans f m.glyph letters.toArray).map fun (a, b) => .arr [.num (a : Int), .num (b : Int)])
  let maps : Read (List (Bool × PatchMap)) := return (← mapsOf (← Font.ofFile font) client).getD []
  let of {α : Type} (r : Read α) (json : α → Json) : Json := match r with
    | .ok a => json a
    | .error fault => .str (words fault)
  let has (field : String) : Bool := (request.field? field).isSome
  let requests : List (String × Json) := match request.field? "initial" with
    | some (.str initial) => [("requests", .arr (p.applied.reverse.map fun url => optional (requestFor addressOf initial url) fun r => .str r.url))]
    | _ => []
  let decoys : List (String × Json) := if has "discretion" then [("decoys", of maps fun all => .arr ((discretion.extra all wanted).map (name ·.url)))] else []
  let like : List (String × Json) := match whole? with
    | some (original, all) =>
      let (expanded, ended) := fullyExpanded (loadFrom all) font client
      [("equivalent", if ended = .complete then of (isEquivalent expanded original) .bool else .bool false)]
    | none => []
  let packed : List (String × Json) := if has "packed" then
      let own : Read (Bool × Nat × Bool) := do
        let rewrites ← mayTransformGlyphs ((there.map (·.2)).filter fun data => (readTableKeyed (.ofFile data)).toOption.isSome)
        let file ← Woff.Two.pack Compression.Brotli.trivialStream font (rewrites := rewrites)
        return (rewrites, file.size, ← survives font file)
      [("packed", of own fun (rewrites, size, survives) => .obj [("rewritten", .bool rewrites), ("size", .num (size : Int)), ("survives", .bool survives)])]
    else []
  let preserved : Read Bool := do
    let _ ← drawn (fullyExpanded load font client).1 letters
    return isPreserving load font (fun font text => (drawn font text).toOption) letters
  let ended := ("ended", Json.str (match outcome with | .complete => "complete" | .failed why => words why))
  if has "bare" then .obj [("applied", .arr (p.applied.reverse.map name)), ("asked", .arr (p.asked.map name)), ended, ("crc", .num ((Compression.Crc32.of p.font).toNat : Int))]
  else .obj ([
    ("applied", .arr (p.applied.reverse.map name)), ("failed", .arr (p.failed.reverse.map name)),
    ended,
    ("size", .num (p.font.size : Int)), ("crc", .num ((Compression.Crc32.of p.font).toNat : Int)),
    ("needed", of maps fun all => .arr (all.map fun (_, m) => numbers ((List.range m.entries.length).filter (m.intersects target)))),
    ("before", of (shownWith font) id), ("shown", of (shownWith p.font) id), ("spans", of (spansWith p.font) id),
    ("valid", of (isValid load font [target] 5) .bool), ("consistent", of (isConsistent load font target 5) .bool),
    ("newIdentifiers", of (do (← explored load font target 5).identifiers font) fun all => .bool (areNew all)), ("preserved", of preserved .bool),
    ("tellsTooMuch", of maps fun all => .arr (all.map fun (_, m) => numbers m.tooTelling)), ("groups", of maps fun all => .arr (all.map fun (_, m) => .arr (m.groupSizes.toList.map fun (n : Option Nat) => optional n fun n => .num (n : Int))))]
    ++ requests ++ decoys ++ like ++ packed)

def extendedOf (path : String) (file : ByteArray) (client : Client) (request : Json) : IO Json := do
  let folder := match request.field? "beside" with
    | some (.str folder) => folder
    | _ => "/".intercalate ((path.splitOn "/").dropLast)
  let target := (Asked.of request).target
  match unpacked file (((request.field? "anyPadding").bind Json.bool?).getD false) with
  | .error fault => return .obj [("fault", .str (words fault))]
  | .ok font =>
    let there ← collect folder font target client 200 []
    let whole? ← match request.field? "like" with
      | some (.str path) => pure (some (← IO.FS.readBinFile path, ← collect folder font .everything client 200 there))
      | _ => pure none
    match request.field? "into" with
    | some (.str path) => IO.FS.writeBinFile path (extend (loadFrom there) target mostRounds { font, client }).1.font
    | _ => pure ()
    return extendedWith font there client request whole?

end Fonts.Run
