import Ecma.Ops
import EcmaEngine.Callers
import EcmaEngine.LocaleChoices
import EcmaEngine.NativeTexts

/-!
# Profiles

A profile is one implementation's answers where ECMA-262 leaves the choice to implementations (spec 012
FR8). `docs/open-points.md` lists every such place with each engine's answer; a field here is an answer
that something in the semantics reads.
-/

namespace EcmaEngine

open Ecma

/-- How Date.parse reads a String that is not in the standard's format (§21.4.3.2). -/
inductive OtherDates where
  /-- As V8 does (`EcmaEngine.V8.dateOf`). -/
  | v8
  /-- Not known: the run stops. -/
  | unknown
deriving DecidableEq, Repr

/-- How the approximated functions of the Math object are computed (§21.3.2). -/
inductive MathFunctions where
  /-- As V8 does (`EcmaEngine.V8.Fdlibm`, `EcmaEngine.V8.power`). -/
  | v8
  /-- Not known: the run stops. -/
  | unknown
deriving DecidableEq, Repr

/-- How an engine knows that the result of an operator on BigInts is too large (`EcmaEngine.BigIntRoom`). -/
inductive OperatorRoom where
  /-- By the result. -/
  | ofResult
  /-- By the digits that it sets aside, as V8 does. -/
  | v8
  /-- By the digits that it sets aside, as SpiderMonkey does. -/
  | spidermonkey
deriving DecidableEq, Repr

/-- Which time zones an implementation has (§21.4.1.19). The zones themselves are in `Intl.Zones`: this says which. -/
inductive TimeZones where
  /-- UTC alone, as the standard allows. -/
  | utc
  /-- The newest version of the time zone database, with the names that ECMA-402 gives it (§6.5.1). -/
  | published
  /-- Those that the engine brings, and what it makes of their names. -/
  | v8 | spidermonkey | javascriptcore
deriving DecidableEq, Repr

/-- A *RangeError* that a program can catch, at the longest String, the largest BigInt, the deepest call and the most arguments: what V8 and
JavaScriptCore throw at each of their limits (spec 011 FR8). -/
def rangeErrors : List LimitError :=
  [⟨n%"String length", [], n%"RangeError"⟩, ⟨n%"BigInt size", [], n%"RangeError"⟩, ⟨n%"call depth", [], n%"RangeError"⟩,
    ⟨n%"arguments", [], n%"RangeError"⟩]

/-- One engine family's answers. -/
structure Profile where
  /-- The limits of the implementation (spec 011 FR8). -/
  limits : Limits
  /-- How it knows that the result of an operator on BigInts is too large. -/
  operatorRoom : OperatorRoom
  /-- Whether Annex B is on (spec 012 FR9). -/
  annexB : Bool
  /-- The corrections it has, by their names in DIFFERENCES.md: where it does something else than the text says. One that
  every profile has is a part of the program, and not here. -/
  corrections : List Name := []
  /-- How it finds out who called a function, where a function says that (`caller-of-a-function`). -/
  callers : Callers
  /-- The source text of a function that is not written in the program (§20.2.3.5). -/
  nativeTexts : NativeTexts
  /-- How `Math.sin` and its companions are computed (§21.3.2), and powers (§6.1.6.1.3). -/
  mathFunctions : MathFunctions
  /-- What Date.parse makes of other formats than the standard's (§21.4.3.2). -/
  otherDates : OtherDates
  /-- The largest year and month that MakeDay finds a day for (§21.4.1.28). -/
  dayLimits : Option (Nat × Nat)
  /-- What Date.prototype.toString writes after the offset, in UTC (§21.4.4.41.3). -/
  utcName : Utf16
  /-- The time zones that it has. -/
  timeZones : TimeZones
  /-- "the host environment's current time zone" (§21.4.1.24), which a run can choose among them. -/
  timeZone : Utf16 := u%"UTC"
  /-- What it chooses where ECMA-402 leaves the texts of a locale to it (the rows of ECMA-402 in `docs/open-points.md`); ECMA-262 alone reads nothing of it. -/
  locales : LocaleChoices := {}
deriving DecidableEq, Repr

namespace Profile

/-- V8, as Node and Chromium run it. The stack depth is the order of magnitude of its default stack; the
other limits are V8's own. It has no proper tail calls (§15.10.3; DIFFERENCES.md). -/
def v8 : Profile where
  limits := {
    callDepth := 10000, tailCalls := false, stringLength := 536870888, bigIntBits := 1073741824
    arguments := 125430, dataBlockBytes := 140737488355328, errors := rangeErrors }
  operatorRoom := .v8
  annexB := true
  corrections := [n%"atomics-error-after-a-resize", n%"back-reference-inside-a-pair", n%"caller-of-a-function", n%"caller-on-the-prototype", n%"capture-stack-trace-takes-two",
    n%"empty-match-inside-a-pair", n%"intl-direction-by-icu", n%"intl-hijri-by-moon", n%"intl-identifiers-of-icu", n%"intl-locale-of-an-inner-object", n%"intl-names-with-codes", n%"intl-zone-of-a-formatter", n%"intl-zones-in-regions",
    n%"iterators-of-the-draft", n%"legacy-features-of-every-match", n%"legacy-features-of-every-object", n%"legacy-setters-in-v8",
    n%"loaded-modules-of-a-realm", n%"no-buffer-boundaries", n%"no-deferred-imports", n%"no-keyed-promises", n%"no-source-phase-imports", n%"no-stack-on-the-prototype", n%"no-variants-of-a-locale", n%"pair-around-last-index", n%"private-elements-of-a-fixed-object", n%"split-in-v8", n%"split-of-a-v-pattern", n%"stack-trace-accessor", n%"temporal-days-in-v8", n%"temporal-days-out-of-order"]
  callers := .v8
  nativeTexts := .v8
  mathFunctions := .v8
  otherDates := .v8
  dayLimits := some (1000000, 10000000)
  utcName := u%" (Coordinated Universal Time)"
  timeZones := .v8
  locales := {
    hasLocalesByData := true, scriptNames := .beside, hasFixedBrackets := true, currencyNames := .names, oldRegions := .listed, japaneseEras := .own, beforeHijra := .none, beforeMartyrs := .noName
    hasJulianDays := true, monthsByIcu := true, hasHijriByMoon := true, stylesByFields := true, numeralsOfStyles := true, appendElse := "{0} ├{2}: {1}┤", nameOfFraction := some "F14", regionsAsData := true, hasCollationAliases := true, longNumbers := .cut
    languageTags := .byBoth ["in", "iw", "ji", "jw", "mo", "no", "sh", "tl"], keptZones := ["cst6cdt", "est5edt", "mst7mdt", "pst8pdt"], addsByLength := true, hasCurrenciesInUse := true, zoneNames := .byIcu, zonesOfRegionByIcu := true }

/-- SpiderMonkey, as Firefox runs it. It has no proper tail calls either. Where a call does not fit on the stack or a String is too long
it throws an *InternalError*, which the standard does not have (the correction `internal-error`); only repeating and padding throw a *RangeError* for the String. -/
def spidermonkey : Profile where
  limits := {
    callDepth := 10000, tailCalls := false, stringLength := 1073741822, bigIntBits := 1048576
    arguments := 500000, dataBlockBytes := 17179869184
    errors := [⟨n%"String length", [n%"%String.prototype.repeat%", n%"StringPad"], n%"RangeError"⟩, ⟨n%"String length", [], n%"InternalError"⟩,
      ⟨n%"BigInt size", [], n%"RangeError"⟩, ⟨n%"call depth", [], n%"InternalError"⟩, ⟨n%"arguments", [], n%"RangeError"⟩] }
  operatorRoom := .spidermonkey
  annexB := true
  corrections := [n%"caller-of-a-function", n%"caller-on-the-prototype", n%"capture-stack-trace-takes-two", n%"internal-error", n%"intl-zone-of-a-formatter", n%"legacy-features-of-every-match",
    n%"legacy-features-of-every-object", n%"legacy-properties-in-spidermonkey", n%"limit-of-an-iterator", n%"loaded-modules-of-a-realm", n%"no-deferred-imports",
    n%"private-elements-of-a-fixed-object", n%"promise-try-without-a-wrap", n%"replace-one-by-one", n%"stack-in-spidermonkey", n%"temporal-days-in-spidermonkey",
    n%"temporal-days-out-of-order"]
  callers := .spidermonkey
  nativeTexts := .spidermonkey
  mathFunctions := .unknown
  otherDates := .unknown
  dayLimits := none
  utcName := u%" (Coordinated Universal Time)"
  timeZones := .spidermonkey
  locales := {
    scriptNames := .longAlone, hasFixedBrackets := true, currencyNames := .orCode false, oldRegions := .all, japaneseEras := .sinceMeiji, beforeHijra := .none, rangesByRequest := true
    namesOfCanonicalCodes := true, zoneNames := .primary, hasCitiesOfZones := false, stylesByFields := true, keepsWidthOfHours := false, numeralsOfStyles := true, hasThinSpaces := false, signsByNumber := true, moneyDigits := .ofList []
    nameOfFraction := some "Fractional Second"
    sortsHanByCodePoint := true, sortsSurrogatesAsUnknown := true, collatorAlso := ["en-GB"], collatorWithout := ["dz", "sa", "wae"], withoutCollations := ["searchjl"], searchesByOwnRules := true
    collationsByName := ["emoji", "eor"]
    longNumbers := .cutBehindEqualDigits }

/-- JavaScriptCore, as WebKit runs it. -/
def javascriptcore : Profile where
  limits := {
    callDepth := 10000, tailCalls := true, stringLength := 2147483647, bigIntBits := 1048576
    arguments := 638740, dataBlockBytes := 17179869184, errors := rangeErrors }
  operatorRoom := .ofResult
  annexB := true
  corrections := [n%"arguments-of-another-realm", n%"atomics-error-after-a-resize", n%"caller-of-a-function", n%"caller-on-the-prototype", n%"capture-stack-trace-takes-none",
    n%"deferred-imports-in-javascriptcore", n%"empty-match-inside-a-pair", n%"filter-keeps-zero", n%"intl-direction-by-icu", n%"intl-identifiers-of-icu", n%"legacy-features-of-every-match",
    n%"limit-of-an-iterator", n%"loaded-modules-of-a-realm", n%"multiline-in-javascriptcore", n%"name-of-a-bound-function", n%"no-buffer-boundaries", n%"no-keyed-promises",
    n%"no-source-phase-imports", n%"no-stack-on-the-prototype", n%"promise-try-without-a-wrap", n%"replace-one-by-one", n%"replace-one-by-one-in-javascriptcore", n%"split-in-javascriptcore", n%"stack-trace-without-asking", n%"sticky-replace-from-the-start", n%"temporal-days-in-javascriptcore", n%"temporal-days-out-of-order"]
  callers := .javascriptcore
  nativeTexts := .javascriptcore
  mathFunctions := .unknown
  otherDates := .unknown
  dayLimits := none
  utcName := u%" (Coordinated Universal Time)"
  timeZones := .javascriptcore
  locales := {
    namesStandAlone := true, scriptNames := .beside, hasFixedBrackets := true, currencyNames := .orCode true, oldRegions := .listed, japaneseEras := .own, beforeHijra := .inEnglish
    beforeMartyrs := .inEnglish, hasJulianDays := true, monthsByIcu := true, stylesByFields := true, hasThinSpaces := false, regionsAsData := true, signsByNumber := true, moneyDigits := .ofList [("BYR", 0), ("UYW", 2)]
    asksForNoCaseFirst := true, hasCollationAliases := true, longNumbers := .cut, languageTags := .byIcu, hasDirectionOfLayout := true, zonesOfRegionByIcu := true, appendElse := "{0} ├{2}: {1}┤", nameOfFraction := some "F14" }

/-- What test262 asserts: ECMA-262 as it is written, with Annex B (spec 002 FR1). -/
def test262 : Profile where
  limits := { v8.limits with tailCalls := true }
  operatorRoom := .v8
  annexB := true
  corrections := [n%"caller-of-a-function", n%"data-view-out-of-bounds", n%"intl-native-numbering-systems", n%"limit-of-an-iterator", n%"loaded-modules-of-a-realm", n%"no-tests-of-captured-stacks",
    n%"own-caller-of-a-function", n%"promise-try-without-a-wrap"]
  callers := .spidermonkey
  nativeTexts := .standard
  mathFunctions := .v8
  otherDates := .v8
  dayLimits := none
  utcName := u%""
  timeZones := .published

/-- ECMA-262 without its optional parts, for tests that check the core alone (spec 012 FR9). It has no correction of a profile: those
of test262 are what came after the edition. -/
def strictSpec : Profile := { test262 with annexB := false, corrections := [], timeZones := .utc }

/-- The profiles, by the names that commands take. -/
def all : List (String × Profile) :=
  [("v8", v8), ("spidermonkey", spidermonkey), ("javascriptcore", javascriptcore), ("test262", test262),
   ("strict-spec", strictSpec)]

/-- The profile with a name. -/
def named? (name : String) : Option Profile := all.lookup name

end Profile

end EcmaEngine
