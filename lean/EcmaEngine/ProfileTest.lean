import Ecma.Gen.Es2026.Clauses.DateObjects
import Ecma.Gen.Es2026.Clauses.SourceText
import Ecma.Gen.Es2026.Clauses.StringObjects
import Ecma.Gen.Es2026.Clauses.TestingAndComparisonOperations
import Ecma.Gen.Es2026.Clauses.TypeConversion
import Ecma.Gen.Es2026.AnnexB.Next.Corrections
import Ecma.Gen.Es2026.AnnexB.Next.Later.Corrections
import Ecma.Gen.Es2026.Corrections
import EcmaEngine.PrimResult
import EcmaEngine.PrimTest

/-!
# Tests of what depends on the implementation

Steps of the standard, as they are transcribed, whose result is up to the implementation: the kernel runs them with the answers
of a profile (spec 012 FR8).
-/

namespace EcmaEngine.ProfileTest

open Ecma Ecma.Notation Ecma.Machine EcmaEngine.Test
open EcmaEngine.PrimTest (str asks)

/-- V8 with one more correction. -/
def corrected : Profile := { Profile.v8 with corrections := [n%"class-keys-before-heritage", n%"join-of-a-cycle"] }

/-- spec 002 FR1, spec 012 FR8: a profile has the corrections that it lists, by their names in DIFFERENCES.md. -/
theorem corrections_are_profile_parameters :
    PrimResult.holds (M := model corrected) .has [.val (.enum n%"join-of-a-cycle")] = some true ∧
    PrimResult.holds (M := model corrected) .has [.val (.enum n%"with-asks-once")] = some false ∧
    PrimResult.holds (M := model { corrected with corrections := [] }) .has [.val (.enum n%"join-of-a-cycle")] = some false := by
  decide +kernel

/-- The corrections of which some step, function or production asks whether the profile has them: those of the edition, and of the texts that came after it, Temporal among them. -/
def asked : List Name := Ecma.Gen.Es2026.corrections ++ Ecma.Gen.Es2026.AnnexB.Next.corrections ++ Ecma.Gen.Es2026.AnnexB.Next.Later.corrections

/-- Those of which ECMA-402's steps ask, whose library stands on this one: `Intl.CorrectionsTest` holds this list to them. -/
def askedByIntl : List Name := [n%"intl-direction-by-icu", n%"intl-hijri-by-moon", n%"intl-identifiers-of-icu", n%"intl-locale-of-an-inner-object", n%"intl-names-with-codes", n%"intl-native-numbering-systems",
  n%"intl-zone-of-a-formatter", n%"intl-zones-in-regions", n%"no-variants-of-a-locale"]

/-- spec 002 FR1, spec 012 FR8: a profile lists only corrections whose steps ask for it, so a wrong name can not switch one off
without a word, and each that asks is in some profile. What all four have needs no question, but for two: `strict-spec` keeps the text of the
edition there, and `CallerTest` runs the steps of the text that has the other. -/
theorem profiles_list_corrections_that_ask :
    let profiles := [Profile.v8, .spidermonkey, .javascriptcore, .test262]
    profiles.all (fun p => p.corrections.all fun c => asked.contains c || askedByIntl.contains c) = true ∧
    asked.all (fun c => profiles.any (·.corrections.contains c)) = true ∧
    asked.filter (fun c => profiles.all (·.corrections.contains c)) = [n%"loaded-modules-of-a-realm", n%"caller-of-a-function"] ∧
    Profile.strictSpec.corrections = [] := by
  decide +kernel

/-- Three properties: every profile has the first, those with a correction the second, and those without it the third. -/
def someProperties : List PropertyDef :=
  let property (key : Utf16) : PropertyDef := .data (.string key) (.lit .null) true false true
  [property u%"all", .only n%"join-of-a-cycle" true (property u%"with"), .only n%"join-of-a-cycle" false (property u%"without")]

/-- The keys of an intrinsic object with these properties in a new realm, and the numbers of those that the global object gets. -/
def propertiesOf (p : Profile) : Option (List Text × List (Val sorts)) :=
  let M := model p
  let P : Machine.Program := lower {
    intrinsics := .ofEntries [(n%"Thing", { id := n%"Thing", clause := n%"test", prototype := none, properties := someProperties })]
    globals := someProperties } PrimTest.parser
  let (agent, σ) := M.alloc M.empty n%"Agent Record" []
  let (realm, σ) := M.alloc σ n%"Realm Record" []
  let (is, σ) := M.alloc σ n%"Record" []
  let E : Env M := { prog := P, callers := [], context := [], agent }
  match Realm.createIntrinsics E realm is σ with
  | .ok _ σ => match M.field σ is n%"Thing", Prim.globalProperties E [] σ with
    | .obj o, .ok (.list r) σ => some ((M.propKeys σ o).map fun | .str s => s | .sym _ => .ofLiteral u%"a symbol", M.elems σ r)
    | _, _ => none
  | _ => none

/-- spec 012 FR8: a realm has a property that only some profiles have when its profile is one of them. -/
theorem properties_are_profile_parameters :
    propertiesOf corrected = some ([.ofLiteral u%"all", .ofLiteral u%"with"], [.math (.int 0), .math (.int 1)]) ∧
    propertiesOf .v8 = some ([.ofLiteral u%"all", .ofLiteral u%"without"], [.math (.int 0), .math (.int 2)]) := by
  decide +kernel

/-- What a function of String.prototype gives for a *this* value and arguments. -/
def callOn (id behaviour : Name) (this : Utf16) (args : List Expr) (expected : Utf16) : Alg := alg id [] (
  .let_ 1 n%"F" (.prim .newBuiltinFunction [.lit (.algorithm behaviour), .list []]) ::
  .let_ 2 n%"result" (.prim .evaluateBuiltin [var n%"F", str this, .list args, none_]) ::
  asks (.is (.field (var n%"result") n%"Value") (str expected)))

def number (n : Int) : Expr := .prim .toNumber [num n]

def program : Machine.Program :=
  lower { algs := .ofEntries (([Ecma.Gen.Es2026.«MakeDay», Ecma.Gen.Es2026.«MakeTime», Ecma.Gen.Es2026.«MakeDate»,
      Ecma.Gen.Es2026.«Day», Ecma.Gen.Es2026.«GetUTCEpochNanoseconds», Ecma.Gen.Es2026.«ToIntegerOrInfinity»,
      Ecma.Gen.Es2026.«ToNumber», Ecma.Gen.Es2026.«ToString», Ecma.Gen.Es2026.«RequireObjectCoercible»,
      Ecma.Gen.Es2026.«StringToCodePoints», Ecma.Gen.Es2026.«CodePointsToString», Ecma.Gen.Es2026.«CodePointAt»,
      Ecma.Gen.Es2026.«UTF16EncodeCodePoint»,
      Ecma.Gen.Es2026.«%String.prototype.toLowerCase%», Ecma.Gen.Es2026.«%String.prototype.toUpperCase%»,
      Ecma.Gen.Es2026.«%String.prototype.toLocaleLowerCase%», Ecma.Gen.Es2026.«%String.prototype.toLocaleUpperCase%»,
      -- the days from 1970 to a day in the year 2,000,000, or -1 for *NaN*
      alg n%"FarDay" [] [
        .let_ 1 n%"day" (.call n%"MakeDay" [number 2000000, number 0, number 1]),
        .if_ 2 (.is (var n%"day") (.lit (.number .nan))) [.return_ 3 (num (-1))] [],
        .return_ 4 (.prim .toMath [var n%"day"])],
      -- the first of January of that year in nanoseconds, over 10^9
      alg n%"FarEpoch" [] [
        .let_ 1 n%"ns" (.call n%"GetUTCEpochNanoseconds" ([2000000, 1, 1, 0, 0, 0, 0, 0, 0].map num)),
        .return_ 2 (.prim .div [.prim .toMath [var n%"ns"], num 1000000000])],
      callOn n%"Lower" n%"%String.prototype.toLocaleLowerCase%" u%"IÀ" [] u%"ià",
      callOn n%"Upper" n%"%String.prototype.toLocaleUpperCase%" u%"iß" [none_] u%"ISS",
      callOn n%"Turkish" n%"%String.prototype.toLocaleLowerCase%" u%"I" [str u%"tr"] u%"ı"]).map fun (a : Alg) => (a.id, a)) }
    PrimTest.parser

/-- spec 012 FR8 (§21.4.1.28): V8 finds no day in the year 2,000,000, and test262's profile, like the text, finds the one there
is. Where the standard asserts that there is a day, the implementation's limit has no say (§21.4.1.18). -/
theorem limits_of_days_are_a_profile_parameter :
    outcomeOf program 200 n%"FarDay" [] = .returns (-1) 35 0 ∧
    outcomeOf program 200 n%"FarDay" [] (p := .test262) = .returns 729765472 37 0 ∧
    outcomeOf program 200 n%"FarEpoch" [] = .returns 63051736780800 75 0 := by
  decide +kernel

/-- spec 012 FR6, FR8 (§22.1.3.26, §22.1.3.27): in a host whose locale is English, the functions for the locale work exactly
as the others do; what another locale asks for is not known. -/
theorem case_in_the_default_locale :
    outcomeOf program 300 n%"Lower" [] = .returns 1 37 0 ∧ outcomeOf program 300 n%"Upper" [] = .returns 1 44 0 ∧
    outcomeOf program 300 n%"Turkish" [] = .stops (.unsupported n%"locales") := by
  decide +kernel

end EcmaEngine.ProfileTest
