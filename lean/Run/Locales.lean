import Intl.Behaviour
import Intl.Collation.Tailored
import Intl.Matching
import Intl.Zones.Compiled
import Protocol.Batch
import Run.LocaleData
import Run.LocalesTest
import Run.Profiles

/-!
# The program for the locale data

`lean-web-locales` looks at the answers that an implementation of ECMA-402 gives from the locale data, and says which of the text's laws they break (`Intl.Implementation.is_lawful`, spec 017 FR4). It answers a line of
JSON for each line of JSON. A request has the `"file"` with the data (`cldr data`), which is read once, and `"ask"` says what is asked:

* `all`, with the `"services"` that whoever asks goes through, and the `"documents"` and `"tags"` that they ask about: `{"wrong": […]}`, the laws that do not hold of what is there for all locales, and of the lists of
  locales, `<service>: <law>`. Another list of services than that of the text is an error, and so are documents and tags that leave a locale out, so that all are asked about (`each_is_asked_about`);
* `locale`, with a `"service"` such as `NumberFormat` and a `"document"` of the data such as `de_AT`: `{"wrong": […]}`, those that do not hold of the data of a locale that has this document, `<locale>: <law>`. A locale
  can be there by two tags, with its script and without it;
* `tag`, with a `"service"` and a `"tag"` such as `ku-IQ`: the same for this locale. Some have no document, since §9.1 asks for less narrow tags with those that have one;
* `lists`, with a `"profile"`: `{"wrong": […]}`, what is wrong with the lists of locales that the implementation of this profile has, for it takes those of ICU, and not all that there are data for (`wrongInLists`);
* `collators`, with a number of `"parts"` and a `"part"` from 0 on: the same for the locales of Intl.Collator, which has others than the services with data of their own. It looks at the list of them, and at those whose place in it leaves `part` when it
  is divided by `parts`, so that all parts together have each (`each_is_in_a_part`);
* `collation`, with a `"locale"` of the data and maybe a `"type"`: `{"locale", "type"}` of the collation that it gets, the root without a tailoring where it gets none; `collation types`, with a `"locale"`: `{"types"}`, those that users can choose, in the order
  of their names;
* `chain`, with a `"locale"` of the data: `{"chain"}`, where its data are looked for; `region chain`, with a `"tag"`: the same for what belongs to a region more than to a language;
* `filter`, with a `"range"` between `<` and `>` and `"tags"`: `{"tags"}`, those that it matches by extended filtering (RFC 4647 §3.3.2);
* `compiled`, with a `"file"` of a time zone in hexadecimal digits behind an `x` (RFC 9636) and with instants `"at"`: `{"found"}`, for each the offset in seconds, whether it is daylight saving time, and the name, or null where the file says nothing;
  with `"leap"` in the place of `"at"`, the same instants as the file counts them; and `{"refused"}` for what is no such file;
* `source`, with the `"lines"` of a source of the time zone database, a `"zone"` and instants `"at"`: the same of this zone by these lines, and `{"refused"}` for lines that are wrong and a zone that is not there; `machine`, with the `"files"` that a
  machine has, each by its path as for `compiled`, maybe a `"tz"`, and instants `"at"`: the same of its clock;
* `set`, with the `"pattern"` of a set of characters and with `"strings"` by their code points: `{"has"}`, whether each is in the set, or `{"refused"}`;
* `entries` and `elements`, with a `"version"` of Unicode and `"strings"`: `{"elements"}`, what the table of UTS #10 has for each, null where that is nothing, or the elements that it gives each text; an element is whether it is variable, as 1 or 0,
  and its three weights; `by a table`, with `"entries"`, each a string and its elements, and `"strings"`: `{"relations"}` of each two neighbours by this table;
* `well-formed`, with a `"tag"`: `{"isWellFormed"}`, whether it is a Unicode locale identifier; `parts`, with a `"tag"`: `{"extensions"}`, what each of them means, a key and an attribute once: `-u-` has `"attributes"` and `"fields"`, `-t-` has
  `"fields"` and, where there is one, a `"source"`, and any other has `"subtags"`;
* `compare`, with `"strings"` as lists of code points, and with a collator: that of a `"locale"`, whose tag can have keys for a type and for settings, or that of `"rules"` on top of the root. `"settings"` such as `strength 2`, if there are any, hold after those of the rules.
  `{"relations": […]}` says how each string but the first one stands to the one before it: `=`, or `<` or `>` with the level that makes the difference, where `c` is the one for cases and `i` that of the strings themselves. Rules that are none give
  `{"refused": "<why>"}`.

A request `{"held"}` needs no file: it names something of `Run.LocalesTest`, and the answer is whether it `holds`. What else can be asked, for the tests of the locale data themselves, is in `Run.LocaleData`. A request can have the
data in itself, as the text of such a file under `"release"`, for an example that has some of its own.

The profile is that of test262, with the time zones that it has, and with every locale that there are data for. With `"by": "the text"` the same data are read as UTS #35 says, and not as ICU and every engine does (`DIFFERENCES.md`).
-/

namespace Run.Locales

open Protocol (Json)

def texts (all : List String) : Json := .arr (all.map .str)

/-- Of a list, what stands at the places that leave `part` when they are divided by `parts`. -/
def every {α : Type} (parts part : Nat) (all : List α) : List α := (all.zipIdx.filter fun (_, i) => i % parts == part).map (·.1)

/-- spec 017 FR4: all parts together have each locale. -/
theorem each_is_in_a_part {α : Type} {parts : Nat} (h : 0 < parts) {all : List α} {a : α} (ha : a ∈ all) : ∃ part < parts, a ∈ every parts part all := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
  refine ⟨i % parts, Nat.mod_lt _ h, List.mem_map.2 ⟨(all[i], i), List.mem_filter.2 ⟨?_, by simp⟩, rfl⟩⟩
  exact List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hi)

/-- The locales that have a document. -/
def localesWith (I : Intl.Implementation) (document : String) : List String := (I.locales.filter fun (_, name) => name == document).map (·.1)

/-- The locales that nobody asks about who asks for these documents and these tags. -/
def leftOut (I : Intl.Implementation) (documents tags : List String) : List String := (I.locales.filter fun (tag, name) => !documents.contains name && !tags.contains tag).map (·.1)

/-- spec 017 FR4: where none is left out, each locale has a document that is asked about, or its tag is. -/
theorem each_is_asked_about {I : Intl.Implementation} {documents tags : List String} (h : leftOut I documents tags = []) {tag : String} (ht : tag ∈ I.locales.map (·.1)) :
    (∃ document ∈ documents, tag ∈ localesWith I document) ∨ tag ∈ tags := by
  obtain ⟨⟨tag, name⟩, hm, rfl⟩ := List.mem_map.1 ht
  have := List.filter_eq_nil_iff.1 (List.map_eq_nil_iff.1 h) _ hm
  by_cases hd : name ∈ documents
  · exact .inl ⟨name, hd, List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hm, by simp⟩, rfl⟩⟩
  · exact .inr (by simpa [hd] using this)

/-- Whether a locale has the same name in the data for two implementations, so that what one says of its data holds for the other. -/
def isSame (whole I : Intl.Implementation) (tag : String) : Bool := (I.nameOf tag).isSome && I.nameOf tag == whole.nameOf tag

/-- What is wrong with the lists of locales that the implementation of a profile has: with each list by the laws about it, with a locale for which §9.1 wants a less narrow one that is not there, and with the data of a locale that is not the same one
among all data, as `ars` in V8, which has those of `ar_SA`, and `guw`, which has only plural rules. `whole` has all data, and `I` the lists. -/
def wrongInLists (whole I : Intl.Implementation) : List String :=
  let A := I.behaviour
  ("Collator" :: Intl.services).flatMap fun service =>
    let own := A.available service
    ((A.wrongOfService service).map ("a law about all: " ++ ·) ++ (own.filter (!A.hasFallback service ·)).map ("no less narrow one: " ++ ·) ++
      (own.filter (!isSame whole I ·)).flatMap fun tag => (A.wrongIn Intl.isDecimal service tag).map fun law => s!"{tag}: {law}").map fun wrong => s!"{service}: {wrong}"

/-- spec 017 FR5, FR4: where nothing is wrong with the lists, each locale of a service has a less narrow one where §9.1 wants it, and either the same data that it has among all, which the other cases look at, or data of which each law holds. -/
theorem lists_of {whole I : Intl.Implementation} (h : wrongInLists whole I = []) {service : String} (hs : service ∈ "Collator" :: Intl.services) {tag : String} (ht : tag ∈ I.behaviour.available service) :
    I.behaviour.hasFallback service tag = true ∧ (isSame whole I tag = true ∨ I.behaviour.wrongIn Intl.isDecimal service tag = []) := by
  have h := List.flatMap_eq_nil_iff.1 h service hs
  simp only [List.map_eq_nil_iff, List.append_eq_nil_iff, List.filter_eq_nil_iff, List.flatMap_eq_nil_iff] at h
  obtain ⟨⟨_, hf⟩, hd⟩ := h
  refine ⟨by simpa using hf tag ht, ?_⟩
  cases e : isSame whole I tag
  · exact .inr (hd tag (List.mem_filter.2 ⟨ht, by simp [e]⟩))
  · exact .inl rfl

/-- What is wrong with the data of some locales for a service. -/
def wrongInEach (I : Intl.Implementation) (service : String) (locales : List String) : Except String Json :=
  let A := I.behaviour
  if !("Collator" :: Intl.services).contains service then .error s!"{service} is not Collator and none of the services {Intl.services}"
  else if !locales.all (A.available service).contains then .error s!"{service} does not have all of {locales}"
  else .ok (.obj [("wrong", texts (locales.flatMap fun locale => (A.wrongIn Intl.isDecimal service locale).map (locale ++ ": " ++ ·)))])

/-- The texts of a request under a name. -/
def textsAt (name : String) (request : Json) : Except String (List String) := do
  (← request.get name Json.arr?).mapM fun s => s.str?.elim (.error s!"something in {name} is no text") .ok

/-! ## Comparing by rules -/

open Unicode.Collation

/-- The names of the levels that a collator compares, in their order. -/
def levelsOf (o : Options) : List String :=
  let is (level : Nat) (name : String) : List String := if level ≤ Tailored.rank o.strength then [name] else []
  is 1 "1" ++ is 2 "2" ++ (if o.hasCaseLevel then ["c"] else []) ++ is 3 "3" ++ is 4 "4" ++ is 5 "i"

/-- spec 061 FR5: each level of a key has its name. -/
theorem length_keyLevels (c : TailoredCollator) (text : List Nat) : (c.keyLevels text).length = (levelsOf c.options).length := by
  have one {α : Type} (p : Prop) [Decidable p] (a : α) : (if p then [a] else []).length = if p then 1 else 0 := by split <;> rfl
  simp only [TailoredCollator.keyLevels, levelsOf, List.length_append, one]

/-- How a string stands to the one behind it. -/
def relation (c : TailoredCollator) (a b : List Nat) : String :=
  match ((levelsOf c.options).zip ((c.keyLevels a).zip (c.keyLevels b))).find? fun (_, a, b) => a != b with
  | none => "="
  | some (level, a, b) => (if Ord.compare a b == .lt then "<" else ">") ++ level

/-- What a request wants a collator of: rules on top of the root, or a locale with the keys of its tag. -/
inductive Wanted where
  | rules (text : String)
  | locale (id : Intl.Locale.Id)

/-- The collator that a request asks for, with the ideographs by radical and stroke. Its error is one of the rules or of the settings, and never one of the request, which would look like a refusal. -/
def collatorOf (I : Intl.Implementation) (root : RootData) (wanted : Wanted) (settings : List String) : Except String TailoredCollator :=
  let source := Intl.Collation.Source.of I.data I.aliases.likely I.aliases.keys I.grammars.core
  let rulesOf (db : Unicode.Database) : Except String (List Rule) := match wanted with
    | .rules rules => (Rules.read db rules).mapError fun e => s!"{e.why}, with {e.left} characters left"
    | .locale id => do
      let fields := id.extensions.flatMap fun extension => match extension.meant with
        | .unicode _ fields => fields.map fun (key, value) => (key, Intl.Locale.canonicalValue I.aliases "u" key value)
        | _ => []
      let own ← match source.collation? (Intl.Data.fileName id.language) (fields.lookup "co") with
        | none => .ok []
        | some (_, _, collation) => Intl.Collation.rulesOf db collation
      return own ++ (fields.filter fun (key, _) => Options.isKey key).map fun (key, value) => .key key value
  source.byRules I.grammars.sets root true fun db => return (← rulesOf db) ++ settings.map fun setting => .setting (setting.splitOn " ")

/-- Octets by two hexadecimal digits each. -/
def octetsOf? : List Char → Option (List Nat)
  | [] => some []
  | a :: b :: rest => do return (16 * (← Rules.hexDigit? a.toNat) + (← Rules.hexDigit? b.toNat)) :: (← octetsOf? rest)
  | _ => none

/-- Whole numbers of a request, such as instants in seconds. -/
def timesAt (of : String) (request : Json) : Except String (List Int) := do
  (← request.get of Json.arr?).mapM fun n => n.int?.elim (.error s!"`{of}` has something else than whole numbers") .ok

/-- An extension by its parts. -/
def partsOf (extension : Intl.Locale.Extension) : Json :=
  let pairs (fields : List (String × String)) : Json := .arr (fields.map fun (key, value) => .arr [.str key, .str value])
  match extension.meant with
  | .unicode attributes fields => .obj [("singleton", .str "u"), ("attributes", texts attributes), ("fields", pairs fields)]
  | .transformed language fields => .obj ([("singleton", .str "t")] ++ (language.map fun own => ("source", Json.str own.toString.toLower)).toList ++ [("fields", pairs fields)])
  | .other singleton subtags => .obj [("singleton", .str singleton), ("subtags", texts subtags)]

/-- The answer to a request about an implementation. -/
def answer (I : Intl.Implementation) (request : Json) : Except String Json := do
  let A := I.behaviour
  let collations := Intl.Collation.Source.of I.data I.aliases.likely I.aliases.keys I.grammars.core
  match ← request.get "ask" Json.str? with
  | "collation" =>
    let (locale, type) := match collations.collation? (← request.get "locale" Json.str?) ((request.field? "type").bind (·.str?)) with
      | some (locale, type, _) => (locale, type)
      | none => ("root", "standard")
    return .obj [("locale", .str locale), ("type", .str type)]
  | "collation types" => return .obj [("types", texts ((collations.types (← request.get "locale" Json.str?)).mergeSort fun a b => a ≤ b))]
  | "chain" => return .obj [("chain", texts (Intl.Data.chain (Intl.Data.parentsOf I.data "") I.aliases.likely 16 (← request.get "locale" Json.str?)))]
  | "region chain" =>
    let tag ← request.get "tag" Json.str?
    let some id := Intl.Locale.Id.read I.grammars.core tag | .error s!"`{tag}` is no locale"
    return .obj [("chain", texts (Intl.Data.regionChain I.aliases.likely id.language none))]
  | "all" =>
    let services ← textsAt "services" request
    let left := leftOut I (← textsAt "documents" request) (← textsAt "tags" request)
    if services != Intl.services then .error s!"the services are {Intl.services}"
    else if !left.isEmpty then .error s!"nobody asks about {left}"
    else return .obj [("wrong", texts (A.wrongInAll ++ services.flatMap fun s => (A.wrongOfService s).map (s ++ ": " ++ ·)))]
  | "locale" =>
    let document ← request.get "document" Json.str?
    let locales := localesWith I document
    if locales.isEmpty then .error s!"no locale has the document {document}"
    else wrongInEach I (← request.get "service" Json.str?) locales
  | "tag" => wrongInEach I (← request.get "service" Json.str?) [← request.get "tag" Json.str?]
  | "lists" =>
    let some p := EcmaEngine.Profile.named? (← request.get "profile" Json.str?) | .error "no such profile"
    return .obj [("wrong", texts (wrongInLists I (← Run.implementation p I.data)))]
  | "collators" =>
    let parts ← request.get "parts" Json.nat?
    if parts == 0 then .error "no parts"
    else
      let own := every parts (← request.get "part" Json.nat?) (A.available "Collator")
      if own.isEmpty then .error "no locale is in this part"
      else return .obj [("wrong", texts ((A.wrongOfService "Collator").map ("Collator: " ++ ·) ++ own.flatMap fun locale => (A.wrongIn Intl.isDecimal "Collator" locale).map (locale ++ ": " ++ ·)))]
  | "filter" =>
    let range ← request.get "range" Json.str?
    if !(range.startsWith "<" && range.endsWith ">") then .error "a range stands between `<` and `>`"
    else
      let subtagsOf (s : String) := Intl.Matching.subtags (s.toList.map Char.toNat)
      let wanted := subtagsOf ((range.drop 1).dropEnd 1).toString
      return .obj [("tags", texts ((← textsAt "tags" request).filter fun tag => Intl.Matching.matchesExtended wanted (subtagsOf tag)))]
  | "well-formed" => return .obj [("isWellFormed", .bool (Intl.Locale.isA I.grammars.core n%"unicode_locale_id" (← request.get "tag" Json.str?)))]
  | "compiled" =>
    let some octets := octetsOf? ((← request.get "file" Json.str?).toList.drop 1) | .error "the file is not written in hexadecimal digits behind an `x`"
    match Intl.Zones.Compiled.File.read octets with
    | none => return .obj [("refused", .str "no file of a time zone")]
    | some file =>
      if (request.field? "leap").isSome then return .obj [("found", .arr ((← timesAt "leap" request).map fun t => (file.block.leapTime t).elim .null .num))]
      else return .obj [("found", .arr ((← timesAt "at" request).map fun t => (file.at? t).elim .null fun own => .arr [.num own.offset, .num (if own.isDaylight then 1 else 0), .str own.shownName]))]
  | "source" =>
    let source : Intl.Zones.Source := { version := "", main := ["\n".intercalate (← textsAt "lines" request)], backzone := "", zoneTab := "" }
    let times ← timesAt "at" request
    let zone ← request.get "zone" Json.str?
    let d := Intl.Zones.Database.of source { countryOf := fun _ => none }
    let lines := source.lines
    if !lines.isSound then
      let why := match lines.refused.reverse, lines.isOpen with
        | line :: _, _ => s!"no line is like this: {line}"
        | [], true => "the last zone has an end and no line behind it"
        | [], false => "a name is there twice or leads to nothing, rules are missing, or two changes come together"
      return .obj [("refused", .str why)]
    else if (d.find zone).isNone then return .obj [("refused", .str s!"the lines have no {zone}")]
    else return .obj [("found", .arr (times.map fun t => (d.at? zone t).elim .null fun own => .arr [.num own.offset, .num (if own.isDaylight then 1 else 0), .str own.name]))]
  | "machine" =>
    let some files := request.field? "files" | .error "no `files`"
    let file (path : String) : Option (List Nat) := ((files.field? path).bind (·.str?)).bind fun text => octetsOf? (text.toList.drop 1)
    let tz := (request.field? "tz").bind (·.str?)
    return .obj [("found", .arr ((← timesAt "at" request).map fun t => let own := Intl.Zones.Compiled.onMachine file tz t; .arr [.num own.offset, .num (if own.isDaylight then 1 else 0), .str own.name]))]
  | "set" =>
    let strings ← (← request.get "strings" Json.arr?).mapM fun s => (s.arr?.bind (·.mapM Json.nat?)).elim (.error "something in strings is no list of code points") .ok
    match Intl.Syntax.readSet I.grammars.sets { database := Unicode.reference } ((← request.get "pattern" Json.str?).toList.map (·.toNat)) with
    | none => return .obj [("refused", .str "no set of characters")]
    | some own => return .obj [("has", .arr (strings.map fun s => .bool (own.contains s)))]
  | what@"entries" | what@"elements" | what@"by a table" =>
    let points (own : Json) : Except String (List Nat) := (own.arr?.bind (·.mapM Json.nat?)).elim (.error "something is no list of whole numbers") .ok
    let strings ← (← request.get "strings" Json.arr?).mapM points
    let shown (all : List Unicode.CollationElement) : Json := .arr (all.map fun e => .arr ([if e.isVariable then 1 else 0, e.primary, e.secondary, e.tertiary].map fun (n : Nat) => .num n))
    if what == "by a table" then
      let entries ← (← request.get "entries" Json.arr?).mapM fun own => do
        let some [text, elements] := own.arr? | .error "an entry has the code points and the elements"
        let elements ← (elements.arr?.getD []).mapM fun own => do
          let [v, p, s, t] ← points own | .error "an element has four numbers"
          .ok (⟨v == 1, p, s, t⟩ : Unicode.CollationElement)
        .ok (← points text, elements)
      let table : Unicode.Collation.ElementTable :=
        { db := Unicode.reference, find? := fun text => entries.lookup text, longest := entries.foldl (fun n own => max n own.1.length) 1, implicit := Unicode.Collation.implicitElements Unicode.reference }
      let c : Unicode.Collation.Collator := { table }
      return .obj [("relations", texts ((strings.zip (strings.drop 1)).map fun (a, b) => match c.compare a b with | .lt => "<" | .eq => "=" | .gt => ">"))]
    else
      let version ← request.get "version" Json.str?
      let some db := Unicode.edition? version | .error s!"Unicode {version} is not known"
      let table := Unicode.Collation.ofDatabase db
      return .obj [("elements", .arr (strings.map fun s => if what == "entries" then (table.find? s).elim .null shown else shown (table.elements s)))]
  | "parts" =>
    let tag ← request.get "tag" Json.str?
    let some id := Intl.Locale.Id.read I.grammars.core tag | .error s!"`{tag}` is no locale"
    return .obj [("extensions", .arr (id.extensions.map partsOf))]
  | "compare" =>
    let strings ← (← request.get "strings" Json.arr?).mapM fun s => (s.arr?.bind (·.mapM Json.nat?)).elim (.error "something in strings is no list of code points") .ok
    let settings ← if (request.field? "settings").isSome then textsAt "settings" request else .ok []
    let wanted ← if (request.field? "rules").isSome then Wanted.rules <$> request.get "rules" Json.str? else
      let tag ← request.get "locale" Json.str?
      match Intl.Locale.Id.read I.grammars.core tag with
      | some id => pure (Wanted.locale id)
      | none => .error s!"`{tag}` is no locale"
    let some root := roots.find? (·.release == I.data.version) | .error s!"the root collation of {I.data.version} is not known"
    match collatorOf I root wanted settings with
    | .error why => return .obj [("refused", .str why)]
    | .ok c => return .obj [("relations", texts ((strings.zip (strings.drop 1)).map fun (a, b) => relation c a b))]
  | other => return Protocol.unsupported other

/-- Where the data of a request are: in a file, or in the request itself, as an example of what a text says has them (spec 006 FR17). -/
inductive Place where
  | file (path : String)
  | written (release : String)
deriving DecidableEq

/-- The implementation of the data that were asked about last, and whether it goes by the text. -/
abbrev State := Option ((Place × Bool) × Intl.Implementation)

/-- The answer to a request, with the data of its file. -/
def respond (state : State) (request : Json) : Except String (IO (Json × State)) := do
  if (request.field? "held").isSome then
    let name ← request.get "held" Json.str?
    let some holds := Run.LocalesTest.held.lookup name | .error s!"nothing is held under the name `{name}`"
    return pure (.obj [("holds", .bool (holds ()))], state)
  let place ← match (request.field? "release").bind (·.str?) with
    | some release => pure (Place.written release)
    | none => Place.file <$> request.get "file" Json.str?
  let isByText := (request.field? "by").bind (·.str?) == some "the text"
  return do
    let I ← match state with
      | some (known, I) => if known == (place, isByText) then pure I else load place isByText
      | none => load place isByText
    let own : Except String Json := match Run.LocaleData.answer? I (Intl.Syntax.textsOf? I.data.version) request with
      | .ok (some answer) => .ok answer
      | .ok none => answer I request
      | .error why => .error why
    match own with
    | .ok answer => return (answer, some ((place, isByText), I))
    | .error why => throw (.userError why)
where
  load (place : Place) (isByText : Bool) : IO Intl.Implementation := do
    let data ← match place with
      | .file path => IO.ofExcept (← Run.readLocales path)
      | .written release => IO.ofExcept (Intl.Data.Release.read release.toUTF8)
    IO.ofExcept (if isByText then Run.byTheText data else Run.implementation .test262 data (isWhole := true))

end Run.Locales

def main : IO UInt32 := Protocol.serveFrom none Run.Locales.respond
