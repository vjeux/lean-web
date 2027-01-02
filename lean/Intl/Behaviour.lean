import EcmaEngine.Model
import Intl.Answers.CollatorsOrder
import Intl.Answers.Locale
import Intl.Answers.Segments
import Intl.Answers.Services
import Intl.Laws
import Ecma.Gen.Es2026.AnnexB.Next.Later.Temporal.CalendarTypes

/-!
# The answers of an implementation, held to the text

`Intl.Lawful` says what ECMA-402 asks of the answers of an implementation. Here are those of `Intl.Implementation` as a `Behaviour`: the data of the slots as a run sees them, in a store of the exact model, where a Record
that a run asks for field by field has all fields that it can be asked for; and the answers about names of zones, currencies, weeks, plural categories and letters. `Behaviour.wrongInAll`, `wrongOfService` and `wrongIn`
look at everything that is a question about data, and `lean-web-locales` runs them for every locale of a release (the suite `locales`). What passes keeps to these laws (`Implementation.is_lawful`, spec 017 FR4).

**What is not in it.** A run writes a number, one that is only near, and a range by operations that our corrections add (`PatternPartsInLocale`, `ApproximationInLocale`, `RangeInLocale`), and gets the format for the options
of a program from `BestFitFormatMatcher`. Nothing here is said about what these give, and two sentences of the text do not hold of it, in no engine either: two ranges can have one text
(`docs/spec-issues/intl-ambiguous-ranges.md`), and a unit that says all without a number has no minus sign (`docs/spec-issues/intl-pattern-of-a-number.md`).

Two laws hold of this `behaviour` whatever the data are, so that they pass says nothing of a release: `time_zones`, since the names of the zones are taken from the lines that they are compared with, and `case_mapping`,
whose three languages are a list here; `BehaviourTest` compares that with Unicode's own file. A law about an answer says nothing where a run stops without one, but for a week, which each available locale has to have.
-/

namespace Intl

open Ecma Answers

/-! ## The data of a locale as a run sees them -/

/-- The exact model, in whose store the answers are looked at. -/
abbrev Exact : Ops := EcmaEngine.ops .test262

/-- The texts in the List that an operation of one step gives back. -/
def textsReturnedBy (a : Notation.Alg) : List String := match a.body with
  | .steps [.return_ _ (.list items)] => items.filterMap fun
    | .lit (.string s) => some (String.ofList (s.units.map Char.ofNat))
    | _ => none
  | _ => []

/-- The calendars that every implementation has, with their other names: what the steps of `AvailableCalendars` give, of "Intl era and monthCode", which has a table of them. -/
def tableOfCalendars : List String := textsReturnedBy Ecma.Gen.Es2026.AnnexB.Next.Later.«AvailableCalendars»

/-- The codes that the locale data have a name for in English or in a locale and those that it inherits from: what a locale can be asked for. The English names are nearly complete: a few codes have a name in another language
alone. -/
def codesOf (I : Implementation) (locale group element : String) : List String :=
  let own := ((I.nameOf locale).map fun name => Data.chain I.source.parents I.source.likely 8 name).getD []
  (("en" :: own.filter (· != "en")).flatMap fun name =>
    ((I.data.root s!"main/{name}").path ["localeDisplayNames", group, element]).filterMap fun e => (e.attribute? "type").map Locale.normal).eraseDups

/-- A core unit identifier for each unit, and for each quotient of two (§6.6.1). -/
def unitCodes : List String :=
  let single := column Ecma.Gen.Es2026.AnnexB.Intl.«table-sanctioned-single-unit-identifiers»
  single ++ single.flatMap fun a => single.map fun b => a ++ "-per-" ++ b

/-- The fields that a Record can be asked for of which a run asks one at a time (`Answer.asked`), by the service and by the path below its slot. -/
def fieldsBelow (I : Implementation) (service : String) (path : List String) : List String := match service, path with
  | "%Intl.DateTimeFormat%", [_, "formats"] | "%Intl.DateTimeFormat%", [_, "styles"] => calendarsOfFormatters I.choices
  | "%Intl.DateTimeFormat%", [_, "ranges", _, _, _] => Dates.rangeRows.map (·.1)
  | "%Intl.DateTimeFormat%", _ => Intl.styles
  | "%Intl.DisplayNames%", [locale, type, _, _] => match type with
    | "language" => codesOf I locale "languages" "language"
    | "region" => codesOf I locale "territories" "territory"
    | "script" => codesOf I locale "scripts" "script"
    | "currency" => currencies I
    | "calendar" => tableOfCalendars
    | _ => column Ecma.Gen.Es2026.AnnexB.Intl.«table-validcodefordatetimefield»
  | "%Intl.DurationFormat%", _ => (Numbers.digitSystems I.data).map (·.1)
  | "%Intl.NumberFormat%", [_, "currency"] => "fallback" :: currencies I
  | "%Intl.NumberFormat%", [_, "unit"] => "fallback" :: unitCodes
  | "%Intl.NumberFormat%", _ => (List.range' 1 Numbers.greatestMagnitude).map toString
  | "%Intl.RelativeTimeFormat%", _ => ["future", "past", "-3", "-2", "-1", "0", "1", "2", "3"]
  | _, _ => []

/-- A value with everything that is in it. Fields that begin with `#` are the implementation's own. -/
def datumOf (I : Implementation) : (fuel : Nat) → Exact.Store → Val Exact.toSorts → Option Datum
  | 0, _, _ => none
  | fuel + 1, σ, v => match v with
    | .null => some .null
    | .bool b => some (.bool b)
    | .str _ => (textOf (O := Exact) v).map .text
    | .math (.int n) => if n < 0 then none else some (.number n.toNat)
    | .list r => ((Exact.elems σ r).mapM (datumOf I fuel σ)).map .list
    | .record r => do
      let own ← ((Exact.fields σ r).filter fun (f, _) => !f.toString.startsWith "#").mapM fun (f, v) => (datumOf I fuel σ v).map (f.toString, ·)
      let one (service : String) (path : List String) (f : String) : Option (List (String × Datum)) := match slot (O := Exact) I service path (some f) with
        | none => some []
        | some answer => match answer σ with
          | .error _ => none
          | .ok (.enum _, _) => some []
          | .ok (v, σ) => (datumOf I fuel σ v).map fun d => [(f, d)]
      let asked ← match Exact.field σ r Machine.Prim.askedBy with
        | .enum name => (readToken name).bind fun (service, path) => ((fieldsBelow I service (path.drop 1)).mapM (one service path)).map List.flatten
        | _ => some []
      some (.record (own ++ asked))
    | _ => none

/-- How deep a value is looked into. The deepest ones are the formats of a whole date and time that V8 has for the ranges of each style, with fourteen levels. -/
def depth : Nat := 20

/-- What a slot of a service constructor has for a locale. A value that is none of those that a text has is `null`, and nothing is as it should be then. -/
def dataOf (I : Implementation) (service slotName locale : String) : Datum :=
  match slot (O := Exact) I ("%Intl." ++ service ++ "%") [slotName] (some locale) with
  | none => .null
  | some answer => match answer Exact.empty with
    | .ok (v, σ) => (datumOf I depth σ v).getD .null
    | .error _ => .null

/-! ## The answers -/

/-- The identifier of a tag in its canonical form, by the aliases of UTS #35 or as ICU makes it. -/
def canonicalIn (I : Implementation) (tag : String) : Option Locale.Id := match I.tags? with
  | none => (Locale.Id.read I.grammars.core tag).bind (Locale.canonical I.aliases Locale.fuel)
  | some tags => tags.canonical I.grammars.core Locale.fuel tag

/-- What an implementation answers, as `Lawful` speaks of it. -/
def Implementation.behaviour (I : Implementation) : Behaviour where
  defaultLocale := I.defaultLocale
  -- The identifiers of BCP 47 are those of the grammar without the syntax of older data (`#BCP_47_Conformance`).
  isMatchedBy nonterminal text :=
    if nonterminal == "unicode_bcp47_locale_id" then I.grammars.core.accepts n%"unicode_locale_id" (text.toList.map (·.toNat)) && !Locale.usesOldSyntax I.grammars.core text
    else I.grammars.core.accepts (nameOf nonterminal) (text.toList.map (·.toNat))
  -- One that has no canonical form is not its own.
  canonical tag := (canonicalIn I tag).elim "" (·.toString)
  zoneNames := I.zones.source.lines.zones.map (·.name) ++ I.zones.source.lines.links.map (·.1)
  zones := I.zones.names
  currencies := currencies I
  numberingSystems := systems I
  collations := collations I
  calendars := tableOfCalendars
  calendarAliases := (I.aliases.keys.filter fun k => k.key == "ca").flatMap fun k => (k.preferred ++ k.names).filter fun (old, _) => I.grammars.core.accepts n%"type" (old.toList.map (·.toNat))
  available service := availableLocales I ("%Intl." ++ service ++ "%")
  data := dataOf I
  extension tag := (I.grammars.core.longestPart? n%"unicode_locale_extensions" (tag.toList.map (·.toNat))).bind textOfUnits
  -- None, where a run stops, is an empty list here, which breaks the law.
  categories locale type := (categoriesOf? I locale type).getD []
  plural locale type written display number := categoryOf? I locale type written (if display == "" then "short" else display) number
  pluralOfRange locale _ _ _ first last := (categoryOfRange? I locale first last).getD ""
  week := weekOf? I
  caseLocales := caseLocales
  changeCase := inCase

/-- Whether a character is a decimal digit, by its General Category. -/
def isDecimal (c : Char) : Bool := Unicode.reference.generalCategory c.toNat == .Nd

/-! ## Looking at them -/

/-- The names of those that do not hold. -/
def wrong (laws : List (String × Bool)) : List String := (laws.filter (!·.2)).map (·.1)

theorem holds_of_wrong {laws : List (String × Bool)} (h : wrong laws = []) {law : String} {holds : Bool} (hm : (law, holds) ∈ laws) : holds = true := by
  unfold wrong at h
  rw [List.map_eq_nil_iff, List.filter_eq_nil_iff] at h
  simpa using h _ hm

namespace Behaviour

variable (A : Behaviour)

/-- The laws of what is there for all locales that do not hold. -/
def wrongInAll : List String := wrong [
  ("default_locale", A.isMatchedBy "unicode_bcp47_locale_id" A.defaultLocale && A.canonical A.defaultLocale == A.defaultLocale && (A.extension A.defaultLocale).isNone),
  ("time_zones", A.zones.all A.zoneNames.contains),
  ("currencies", isIncreasing A.currencies && A.currencies.all isCurrency),
  ("numbering_systems", isIncreasing A.numberingSystems && A.numberingSystems.all isPlainName && withDigits.all A.numberingSystems.contains),
  ("collations", isIncreasing A.collations && A.collations.all isName),
  ("calendars", isIncreasing A.calendars && A.calendars.all (fun c => isName c || c == "iso8601") && A.calendars.contains "iso8601" &&
    A.calendarAliases.all fun p => A.calendars.contains p.1 == A.calendars.contains p.2),
  ("case_mapping", ["az", "lt", "tr"].all A.caseLocales.contains)]

/-- Those of the locales of a service. -/
def wrongOfService (service : String) : List String := wrong [
  ("available_locales", decide (A.available service).Nodup && (A.available service).contains A.defaultLocale)]

/-- Whether a less narrow tag than this one is available, too (§9.1). -/
def hasFallback (service tag : String) : Bool := match subtags tag with
  | [] => true
  | language :: more =>
    (more.isEmpty || (A.available service).any fun u => match subtags u with
      | first :: fewer => first == language && fewer.isSublist more && fewer != more
      | [] => false) &&
    match more with
    | script :: region :: _ => !(A.isMatchedBy "unicode_script_subtag" (.ofList script) && A.isMatchedBy "unicode_region_subtag" (.ofList region)) ||
      (A.available service).any fun u => subtags u == [language, region]
    | _ => true

/-- Those of one locale that a service has. The data of a locale take seconds to make, so each slot's are made once. -/
def wrongIn (isDigit : Char → Bool) (service tag : String) : List String :=
  let d := A.data service "LocaleData" tag
  let ofKeys (d : Datum) : Bool := (relevantKeys service).all fun key => d.has key (isListOfTypes A key)
  wrong ([("available_locales", A.isMatchedBy "unicode_bcp47_locale_id" tag && A.canonical tag == tag && (A.extension tag).isNone), ("fallbacks", A.hasFallback service tag),
    ("locale_data", (slotsOf service).all fun slot => ofKeys (if slot = "LocaleData" then d else A.data service slot tag)), ("week_info", (A.week tag).isSome)] ++ match service with
    | "Collator" => [("collator_data", (slotsOf "Collator").all (fun slot => (A.data "Collator" slot tag).has "ignorePunctuation" (·.isBool)) &&
      (A.data "Collator" "SearchLocaleData" tag).has "sensitivity" (·.isOneOf ["base", "accent", "case", "variant"]))]
    | "DateTimeFormat" => [("date_time_data", d.has "hourCycle" (·.isOneOf ["h11", "h12", "h23", "h24"]) && d.has "hourCycle12" (·.isOneOf ["h11", "h12"]) && d.has "hourCycle24" (·.isOneOf ["h23", "h24"])),
      ("formats", d.has "formats" (·.hasAll (calendarsWith A d) isListOfFormats)), ("date_time_styles", d.has "styles" (·.hasAll (calendarsWith A d) isStyles))]
    | "DisplayNames" => [("display_names", isDisplayNamesData A d)]
    | "DurationFormat" => [("duration_data", isDurationData d)]
    | "ListFormat" => [("list_data", isListData d)]
    | "NumberFormat" => [("number_data", isNumberData isDigit d), ("notation_data", isNotationData d)]
    | "PluralRules" => ["cardinal", "ordinal"].map fun type =>
      let all := A.categories tag type
      ("plural_categories, " ++ type, all.isSublist ["zero", "one", "two", "few", "many", "other"] && all.contains "other" && all.all fun x => all.all fun y => all.contains (A.pluralOfRange tag type "" "" x y))
    | "RelativeTimeFormat" => [("relative_time_data", isRelativeTimeData (A.categories tag "cardinal") d)]
    | _ => [])

end Behaviour

/-! ## What passes keeps to the text -/

namespace Behaviour

variable {A : Behaviour}

theorem fallbacks_of_hasFallback {service tag : String} (h : A.hasFallback service tag = true) : ∀ language more, subtags tag = language :: more → more ≠ [] →
    (∃ u ∈ A.available service, ∃ fewer, subtags u = language :: fewer ∧ fewer.Sublist more ∧ fewer ≠ more) ∧
    ∀ script region rest, more = script :: region :: rest → A.isMatchedBy "unicode_script_subtag" (.ofList script) →
      A.isMatchedBy "unicode_region_subtag" (.ofList region) → ∃ u ∈ A.available service, subtags u = [language, region] := by
  intro language more ht hm
  unfold hasFallback at h
  rw [ht] at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.isEmpty_iff, hm, false_or, List.any_eq_true] at h
  obtain ⟨⟨u, hu, hf⟩, hs⟩ := h
  refine ⟨⟨u, hu, ?_⟩, ?_⟩
  · split at hf
    · next first fewer e =>
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, List.isSublist_iff_sublist] at hf
      exact ⟨fewer, by rw [e, hf.1.1], hf.1.2, hf.2⟩
    · cases hf
  · intro script region rest he h₁ h₂
    subst he
    simp only [h₁, h₂, Bool.and_self, Bool.not_true, Bool.false_eq_true, false_or, Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hs
    exact hs

theorem lawfulService_of_checks {isDigit : Char → Bool} {s : String} (all : A.wrongOfService s = [])
    (each : ∀ t ∈ A.available s, A.wrongIn isDigit s t = []) : LawfulService A s where
  available_locales := by
    have h := holds_of_wrong all (List.mem_singleton.2 rfl)
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at h
    refine ⟨h.1, h.2, fun t ht => ?_⟩
    have h := holds_of_wrong (each t ht) (List.mem_append_left _ List.mem_cons_self)
    simpa only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none, and_assoc] using h
  fallbacks t ht := fallbacks_of_hasFallback (holds_of_wrong (each t ht) (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  locale_data slot hslot t ht key hkey := by
    have h := holds_of_wrong (each t ht) (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    have h := List.all_eq_true.1 (List.all_eq_true.1 h slot hslot) key hkey
    split at h
    · next e => exact e ▸ h
    · exact h

/-- spec 017 FR4, FR11 (§10.2.3): what passes has the data of `Intl.Collator` as the text asks for them: the fields `service` and `collator_data` of `LawfulCollator`. -/
theorem collatorData_of_checks {isDigit : Char → Bool} (all : A.wrongOfService "Collator" = []) (each : ∀ t ∈ A.available "Collator", A.wrongIn isDigit "Collator" t = []) :
    LawfulService A "Collator" ∧ ∀ t ∈ A.available "Collator", (∀ slot ∈ slotsOf "Collator", (A.data "Collator" slot t).has "ignorePunctuation" (·.isBool)) ∧
      (A.data "Collator" "SearchLocaleData" t).has "sensitivity" (·.isOneOf ["base", "accent", "case", "variant"]) := by
  refine ⟨lawfulService_of_checks all each, fun t ht => ?_⟩
  have h := holds_of_wrong (each t ht) (List.mem_append_right _ List.mem_cons_self)
  simpa only [Bool.and_eq_true, List.all_eq_true] using h

/-- What the checks do not look at, since it is about every number and every text. -/
structure Holds (A : Behaviour) : Prop where
  week_info : ∀ locale first weekend, A.week locale = some (first, weekend) → first ∈ List.range' 1 7 ∧ weekend ≠ [] ∧ weekend.Sublist (List.range' 1 7)
  plural : ∀ l t n c x category, A.plural l t n c x = some category → category ∈ A.categories l t
  plural_of_range : ∀ l t n c x y, A.pluralOfRange l t n c x y = A.pluralOfRange l t "" "" x y
  case_mapping : ∀ upper l x, l ∉ A.caseLocales → A.changeCase upper l x = A.changeCase upper "und" x

/-- spec 017 FR4: an implementation whose data pass, all of them, and of which the rest holds, keeps to the laws. -/
theorem lawful_of_checks {isDigit : Char → Bool} (rest : A.Holds) (all : A.wrongInAll = [])
    (each : ∀ s ∈ services, A.wrongOfService s = [] ∧ ∀ t ∈ A.available s, A.wrongIn isDigit s t = []) : Lawful A isDigit := by
  have at_ {s : String} (hs : s ∈ services) {t : String} (ht : t ∈ A.available s) {law : String} {holds : Bool} (hm : (law, holds) ∈ _) := holds_of_wrong ((each s hs).2 t ht) (List.mem_append_right _ hm)
  exact {
    default_locale := by
      have h := holds_of_wrong all List.mem_cons_self
      simpa only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none, and_assoc] using h
    time_zones := by
      have h := holds_of_wrong all (.tail _ List.mem_cons_self)
      simpa using h
    currencies := by
      have h := holds_of_wrong all (.tail _ (.tail _ List.mem_cons_self))
      simpa using h
    numbering_systems := by
      have h := holds_of_wrong all (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
      simpa [and_assoc] using h
    collations := by
      have h := holds_of_wrong all (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
      simpa using h
    calendars := by
      have h := holds_of_wrong all (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
      simpa [and_assoc] using h
    each_service := fun s hs => lawfulService_of_checks (each s hs).1 (each s hs).2
    date_time_data := fun t ht => by simpa [and_assoc] using at_ (s := "DateTimeFormat") (by decide) ht List.mem_cons_self
    formats := fun t ht => at_ (s := "DateTimeFormat") (by decide) ht (List.mem_cons_of_mem _ List.mem_cons_self)
    date_time_styles := fun t ht => at_ (s := "DateTimeFormat") (by decide) ht (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    display_names := fun t ht => at_ (s := "DisplayNames") (by decide) ht List.mem_cons_self
    duration_data := fun t ht => at_ (s := "DurationFormat") (by decide) ht List.mem_cons_self
    list_data := fun t ht => at_ (s := "ListFormat") (by decide) ht List.mem_cons_self
    week_info := ⟨rest.week_info, fun s hs t ht => holds_of_wrong ((each s hs).2 t ht) (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))⟩
    number_data := fun t ht => at_ (s := "NumberFormat") (by decide) ht List.mem_cons_self
    notation_data := fun t ht => at_ (s := "NumberFormat") (by decide) ht (List.mem_cons_of_mem _ List.mem_cons_self)
    plural_categories := fun l hl t ht => by
      have h := at_ (s := "PluralRules") (by decide) hl (List.mem_map_of_mem ht)
      simp only [Bool.and_eq_true, List.isSublist_iff_sublist, List.contains_iff_mem, List.all_eq_true] at h
      exact ⟨h.1.1, h.1.2, fun n c => ⟨rest.plural l t n c, fun x hx y hy => by rw [rest.plural_of_range]; exact h.2 x hx y hy⟩⟩
    relative_time_data := fun t ht => at_ (s := "RelativeTimeFormat") (by decide) ht List.mem_cons_self
    case_mapping := by
      have h := holds_of_wrong all (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))))
      exact ⟨by simpa using h, rest.case_mapping⟩ }

end Behaviour

/-! ## The comparison of strings -/

/-- How `Intl.Collator` compares, without numbers by their value. A locale that it doesn't have has no order, and there everything is equal. `joins` says more than it has to: in every locale, and of all strings. -/
def Implementation.comparison (I : Implementation) : Comparison where
  compare o x y := match collatorFor I { locale := o.locale, sensitivity := o.sensitivity.name, ignoresPunctuation := o.ignorePunctuation } with
    | some c => signOf (compareUnits I.choices c x y)
    | none => 0
  joins _ _ _ := true

theorem signOf_eq_zero {o : Ordering} : signOf o = 0 ↔ o = .eq := by cases o <;> decide
theorem signOf_lt {o : Ordering} : signOf o < 0 ↔ o = .lt := by cases o <;> decide
theorem lt_signOf {o : Ordering} : 0 < signOf o ↔ o = .gt := by cases o <;> decide
theorem signOf_le {o : Ordering} : signOf o ≤ 0 ↔ o.isLE := by cases o <;> decide

/-- spec 017 FR4, FR11 (§10.3.3.2; ECMA-262 §23.1.3.30.1): whatever the locale data are, the comparison is a consistent comparator, in every profile: the field `compares_consistently` of `LawfulCollator` without what it says of equivalent strings, which is
`compareUnits_of_areEquivalent`. -/
theorem Implementation.compares_consistently (I : Implementation) (o : CollatorOptions) (x y z : List Nat) :
    I.comparison.compare o x x = 0 ∧ (I.comparison.compare o x y < 0 ↔ 0 < I.comparison.compare o y x) ∧
      (I.comparison.compare o x y ≤ 0 → I.comparison.compare o y z ≤ 0 → I.comparison.compare o x z ≤ 0) := by
  simp only [Implementation.comparison]
  cases h : collatorFor I { locale := o.locale, sensitivity := o.sensitivity.name, ignoresPunctuation := o.ignorePunctuation } with
  | none => exact ⟨rfl, by simp, fun _ _ => Int.le_refl 0⟩
  | some c =>
    have plain : c.options.isNumeric = false ∨ I.choices.longNumbers ≠ .cutBehindEqualDigits := .inl (isNumeric_of_collatorFor h)
    simp only [signOf_eq_zero, signOf_lt, lt_signOf, signOf_le]
    refine ⟨compareUnits_self plain x, ?_, compareUnits_trans plain⟩
    rw [← compareUnits_swap plain y x]
    cases compareUnits I.choices c y x <;> decide

/-! ## The implementation -/

theorem select_mem (rules asked : Numbers.Rules) (h : ∀ r ∈ asked, r ∈ rules) (operand : Nat → Option (Int × Nat)) : asked.selectBy operand ∈ rules.categories := by
  unfold Numbers.Rules.selectBy Numbers.Rules.categories
  split
  · next category condition e => exact List.mem_append_left _ (List.mem_map.2 ⟨_, h _ (List.mem_of_find?_eq_some e), rfl⟩)
  · exact List.mem_append_right _ (List.mem_singleton.2 rfl)

/-- spec 017 FR4: what holds of every implementation, whatever its data are. -/
theorem Implementation.holds (I : Implementation) : I.behaviour.Holds where
  week_info locale first weekend h := by
    simp only [Implementation.behaviour, weekOf?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨id, _, day, hd, days, hw, rfl, rfl⟩ := h
    exact ⟨Regions.firstDayOf_mem hd, Regions.weekend_ne_nil hw, Regions.weekend_sublist hw⟩
  plural l t n c x category h := by
    simp only [Implementation.behaviour, categoryOf?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨name, hn, w, _, rfl⟩ := h
    simp only [Implementation.behaviour, categoriesOf?, hn, Option.map_some, Option.getD_some]
    unfold Locales.categoryOf
    split
    · exact select_mem _ _ (fun r hr => List.mem_mergeSort.1 hr) _
    · exact select_mem _ _ (fun r hr => hr) _
  plural_of_range _ _ _ _ _ _ := rfl
  case_mapping upper l x h := by
    have h' : caseLocales.contains l = false := by simpa [Implementation.behaviour] using h
    have u : caseLocales.contains "und" = false := by decide
    simp only [Implementation.behaviour, inCase, h', u, Bool.false_eq_true, ↓reduceIte]

/-- spec 017 FR4: an implementation whose data pass keeps to the laws of `Lawful`. These are about its data and the answers that `behaviour` has, and not about the texts that a run writes for numbers and ranges, nor about
the comparison of strings, whose laws are `LawfulCollator`: of these, `Behaviour.collatorData_of_checks` and `Implementation.compares_consistently` have three. -/
theorem Implementation.is_lawful (I : Implementation) (all : I.behaviour.wrongInAll = [])
    (each : ∀ s ∈ services, I.behaviour.wrongOfService s = [] ∧ ∀ t ∈ I.behaviour.available s, I.behaviour.wrongIn isDecimal s t = []) :
    Lawful I.behaviour isDecimal := Behaviour.lawful_of_checks I.holds all each

end Intl
