import Fonts.Layout.Described
import Fonts.Layout.HarfBuzz
import Fonts.Layout.Shape
import Fonts.Names
import Fonts.Run.Metrics

/-!
# Texts for the suite of shaping

`{"shape": [97, 98], "of": "<path>", …}`: a text laid out with a font, each glyph with its number, its name, its cluster and its place. The font itself can be there in hexadecimal digits as `font`. With `"client": "standard"` it is
laid out as the texts say, and else as HarfBuzz does it. A text
without a script or a direction gets them as HarfBuzz's test program gives them (`hb_buffer_guess_segment_properties`): the script of its first character that has
one, and the direction in which that script is written.
-/

namespace Fonts.Run

open Protocol Layout

/-- The scripts that are written from right to left. -/
def rightToLeft : List String := ["Adlm", "Arab", "Armi", "Avst", "Chrs", "Cprt", "Elym", "Gara", "Hatr", "Hebr", "Khar", "Lydi", "Mand", "Mani", "Mend", "Merc", "Mero", "Narb",
  "Nbat", "Nkoo", "Orkh", "Ougr", "Palm", "Phli", "Phlp", "Phnx", "Prti", "Rohg", "Samr", "Sarb", "Sidt", "Sogd", "Sogo", "Syrc", "Thaa", "Yezi"]

/-- The script of a text by its first character that has one. -/
def scriptOf (db : Unicode.Database) (text : List Nat) : String :=
  let name (c : Nat) : String := ((Unicode.Named.names (db.script c)).headD "Zzzz")
  (text.map name |>.find? fun s => !["Zyyy", "Zinh", "Zzzz"].contains s).getD "Zyyy"

/-- The numbers of an array of a request. -/
def numbers? (j : Json) : Option (List Nat) := match j with
  | .arr all => all.mapM Json.nat?
  | _ => none

/-- What HarfBuzz's test program calls a level of clusters: from 0 to 3, and 0 where it says nothing. -/
def clusters? : Option Nat → Clusters
  | some 1 => { isMonotone := true }
  | some 2 => {}
  | some 3 => { isByGrapheme := true }
  | _ => { isByGrapheme := true, isMonotone := true }

/-- `{"described": "Latn", "language": "de", "carets": [5], "of": "<path>"}`: what a font says of its features for a script, those of the text's language; its baselines and how far its glyphs reach; the places of carets in some
ligatures; and which scripts it has by their names. -/
def described (f : Font) (request : Json) : Except String Json := do
  let some (.str script) := request.field? "described" | throw "a script is a name of four letters"
  let language := match request.field? "language" with | some (.str s) => s | _ => ""
  let ligatures := ((request.field? "carets").bind numbers?).getD []
  let result : Read (List (String × Described) × List String × ScriptLines × ScriptLines × List (List Rat)) := do
    let of (choices? : Option Choices) (own : Language) : Read (List (String × Described)) := match choices? with
      | some c => c.described own
      | none => pure []
    let subs ← Shaping.substitutions f {} #[] (scriptTagsOf script) (languageTagsOf language)
    let pos ← Shaping.positions f #[] (scriptTagsOf script) (languageTagsOf language)
    let scripts ← [subs.choices?, pos.choices?].flatMapM fun choices? => match choices? with
      | some c => return (← c.scripts.scriptRecords.toArray).toList.map (·.scriptTag)
      | none => pure []
    let lines (isVertical : Bool) := f.linesOf #[] isVertical (scriptTagsOf script) (languageTagsOf language) []
    return ((← of subs.choices? subs.language) ++ (← of pos.choices? pos.language), scripts.eraseDups.map fun tag => (scriptName? tag).getD tag.toString, ← lines false, ← lines true,
      ← ligatures.mapM (f.caretsOf #[] false))
  match result with
  | .ok (features, scripts, horizontal, vertical, places) =>
    let ofLines (l : ScriptLines) : Json := .obj <| (l.baselines.default?.toList.map fun tag => ("default", .str tag.toString)) ++ (l.baselines.places.map fun (tag, at_) => (tag.toString, fraction at_)) ++
      (l.extent.min?.toList.map (("min", fraction ·))) ++ (l.extent.max?.toList.map (("max", fraction ·)))
    let one : Described → Json
      | .size r => .obj ([("design", .num r.design)] ++ (match r.range? with | some (a, b) => [("from", .num a), ("to", .num b), ("name", .num r.name)] | none => []))
      | .set name => .obj [("name", .num name)]
      | .character name explanation sample forms characters =>
        .obj [("name", .num name), ("explanation", .num explanation), ("sample", .num sample), ("forms", .arr (forms.map fun (n : Nat) => .num n)), ("characters", .arr (characters.map fun (n : Nat) => .num n))]
    return .obj [("features", .obj (features.map fun (tag, own) => (tag, one own))), ("scripts", .arr (scripts.map (.str ·))), ("horizontal", ofLines horizontal), ("vertical", ofLines vertical),
      ("carets", .arr (places.map fun own => .arr (own.map fraction)))]
  | .error fault => return .obj [("fault", .str (words fault))]

/-- The answer to a request about a text. With `"whether": "ends"` it is only whether the program comes to an end. -/
def shape (f : Font) (request : Json) : Except String Json := do
  let some text := (request.field? "shape").bind numbers? | throw "a text is a list of the numbers of its characters"
  let text? (name : String) : Option String := match request.field? name with | some (.str s) => some s | _ => none
  let db := Unicode.reference
  let script := (text? "script").getD (scriptOf db text)
  let direction : Direction := match text? "direction" with
    | some "ltr" => .leftToRight | some "rtl" => .rightToLeft | some "ttb" => .topToBottom | some "btt" => .bottomToTop
    | _ => if rightToLeft.contains script then .rightToLeft else .leftToRight
  let features ← match request.field? "features" with
    | some (.arr all) => all.mapM fun
      | .arr [.str tag, value, first, last] => match value.nat?, first.nat?, last.nat? with
        | some value, some first, last => pure (tag, value, first, last)
        | _, _, _ => throw "a feature has a value and a part of the text"
      | _ => throw "a feature is a tag, a value and a part of the text"
    | _ => pure []
  let axes ← match request.field? "axes" with
    | some (.arr all) => all.mapM fun
      | .arr [.str tag, .num value] => pure (Tag.of tag, value)
      | _ => throw "an axis is a tag and a value in 1/65536"
    | _ => pure []
  -- a feature that is for all of the text is one that somebody asks for, and any other one is for a part
  -- the last word counts: one for all of the text takes back what was said before
  let (whole, parts) := features.foldl (init := (([] : List (String × Nat)), ([] : List (Nat × Nat × String × Nat)))) fun (whole, parts) (tag, value, first, last?) =>
    if first = 0 ∧ last?.isNone then (whole.filter (·.1 ≠ tag) ++ [(tag, value)], parts.filter fun (_, _, own, _) => own ≠ tag) else (whole, parts ++ [(first, last?.getD text.length, tag, value)])
  let around (name : String) : List Nat := ((request.field? name).bind numbers?).getD []
  let points : Option Rat := match request.field? "points" with
    | some (.num n) => some ((n : Rat) / 0x10000)
    | _ => none
  let profile : Profile ← match text? "client" with
    | none | some "harfbuzz" => pure .harfBuzz
    | some "standard" => pure {}
    | some other => throw s!"nobody is called {other}"
  let (whole, parts) := if text? "client" == some "standard" then (whole, parts) else Layout.HarfBuzz.asked (features.map fun (tag, value, first, last?) =>
    (tag, value, if first = 0 ∧ last?.isNone then none else some (first, last?.getD text.length)))
  let options : TextOptions := { isAtStart := request.field? "begins" == some (.bool true), before := around "before", after := around "after", script, language := (text? "language").getD "", direction, features := whole, parts, keepsInvisible := text? "ignorables" == some "keep", removesInvisible := text? "ignorables" == some "remove", clusters := clusters? ((request.field? "clusters").bind Json.nat?), profile, size? := (request.field? "size").bind Json.nat?, points? := points }
  let result : Read (List PlacedGlyph × Nat × List (Option String)) := do
    let instance_ ← f.instance axes
    let glyphs ← f.layout instance_ text options db
    let names ← f.names
    return (glyphs, (← f.head).unitsPerEm, glyphs.map fun g => names g.glyph)
  -- a font can ask for more than anybody can do, and then all that is asked is whether it ends
  if (request.field? "whether").isSome then
    return .obj [("ended", .str (match result with | .ok _ => "with glyphs" | .error fault => words fault))]
  match result with
  | .ok (glyphs, unitsPerEm, names) =>
    return .obj [("direction", .str (match direction with | .leftToRight => "ltr" | .rightToLeft => "rtl" | .topToBottom => "ttb" | .bottomToTop => "btt")), ("script", .str script),
      ("unitsPerEm", .num unitsPerEm), ("glyphs", .arr ((glyphs.zip names).map fun (g, name) => .arr [.num g.glyph, .str (name.getD ""), .num g.cluster, fraction g.x, fraction g.y, fraction g.advance]))]
  | .error (.unsupported what) => return Protocol.unsupported what
  | .error (.limit what) => return Protocol.limit what
  | .error fault => return .obj [("fault", .str (words fault))]

end Fonts.Run
