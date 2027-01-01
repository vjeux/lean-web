import EcmaEngine.ComparisonCorrect
import EcmaEngine.ShortcutCorrect
import Run.Later

/-!
# What runs has the steps that comparisons and shortcuts stand for

`gives_compared` and `answers_are_the_steps` speak of programs that have some algorithms as ES2026 has them, and lowering goes by the names of these
algorithms alone. Annex B or a later text can amend one, and a host brings algorithms of its own. So here each program is looked at that the runner makes, as it is
linked and lowered: a text that changes one of these algorithms does not build until something is proved of the new one. The kernel takes seven seconds for each program, so what is proved of them is
in `ShortcutsEs2026Test`, `ShortcutsAnnexBTest`, `ShortcutsLaterTest` and `ShortcutsIntlTest`, and `ShortcutsRunTest` has what follows from these for all that runs.
-/

namespace Run.ShortcutsTest
open Ecma EcmaEngine EcmaEngine.KernelTest
open EcmaEngine.ComparisonCorrect (HasThem)
open EcmaEngine.ShortcutCorrect (HasNames HasShortcuts operations alternatives rulesAt)
open EcmaEngine.ShortcutCorrect.Arguments (HasArguments parameters)
open EcmaEngine.ShortcutCorrect.Dates (HasDates)
open EcmaEngine.ShortcutCorrect.Keys (HasKeys decimals)
open EcmaEngine.ShortcutCorrect.Numbers (HasNumbers)
open EcmaEngine.ShortcutCorrect.Properties (HasProperties)
open EcmaEngine.ShortcutCorrect.Turns (HasTurns)
open EcmaEngine.ShortcutCorrect.Variables (HasVariables kinds methods isBelow schemaMethod_plain isBelow_plain)

/-- What the proofs speak of: the definitions of the algorithms, the rules of the operations, what the methods of the Environment Records are, the internal methods of ordinary objects, and the
early error rules for a number in decimal digits; and for the arguments object of a function the rules of BoundNames for parameters that are names, and the slots of a built-in function. -/
def partsOf (P : Machine.Program) : List (Option Machine.Def) × List (List (Option (Option (List Machine.Rule) × Option Machine.Rule))) × List (List (Option AlgId) × Bool) ×
    Option (List (Name × AlgId)) × List (Option (List Machine.Rule)) × List (Option (Option (List Machine.Rule) × Option Machine.Rule)) × Option (List Name) :=
  (named.map P.def?, operations.map fun op => alternatives.map (rulesAt P op),
    kinds.map fun k => (methods.map fun m => Machine.schemaMethod P m.1 8 k, isBelow P n%"Environment Record" 8 k), P.objects.find? n%"ordinary object", decimals.map (P.earlyErrors.find? ·),
    parameters.map (rulesAt P n%"BoundNames"), P.slots.find? n%"built-in function object")

/-- The definitions of what the texts after ES2026 amend or bring: a new declarative Environment Record, and the algorithms about dates. -/
def amendedOf (P : Machine.Program) : Option Machine.Def × List (Option Machine.Def) := (P.def? n%"NewDeclarativeEnvironment", dating.map P.def?)

/-- The same of what linking and lowering give, whatever the parser, with the test host that a program has. -/
def linkedParts (es : Notation.Program) (parser : ParserOps) (host := Host.Test.program) :=
  (Test262.withHost es parser host).toOption.map fun P => (partsOf P, amendedOf P)

/-- A program has these as the texts after ES2026 do, or it has the Environment Records of ES2026 and no dates. -/
def amendedFit (later : Bool) (amended : Option Machine.Def × List (Option Machine.Def)) : Prop :=
  if later then amended = amendedOf Later else (amended.1, amended.2.head?) = (Es2026.def? n%"NewDeclarativeEnvironment", some none)

/-- What ES2026 has for the methods of the Environment Records is what the proof about variables needs. -/
theorem methods_are : (partsOf Es2026).2.2.1 = kinds.map fun _ => (methods.map fun m => some m.2, true) := by decide +kernel

/-- It has no early errors for a number in decimal digits. -/
theorem no_early_errors : (partsOf Es2026).2.2.2.2.1 = decimals.map fun _ => none := by decide +kernel

theorem of_parts {P : Machine.Program} {later : Bool} (h : partsOf P = partsOf Es2026) (hd : amendedFit later (amendedOf P)) : HasThem P ∧ HasShortcuts P := by
  have steps := List.map_inj_left.1 (show named.map P.def? = named.map Es2026.def? from congrArg Prod.fst h)
  have rules := List.map_inj_left.1 (show operations.map (fun op => alternatives.map (rulesAt P op)) =
    operations.map (fun op => alternatives.map (rulesAt Es2026 op)) from congrArg (·.2.1) h)
  have records := List.map_inj_left.1 (show kinds.map (fun k => (methods.map fun m => Machine.schemaMethod P m.1 8 k, isBelow P n%"Environment Record" 8 k)) =
    kinds.map fun _ => (methods.map fun m => some m.2, true) from (congrArg (·.2.2.1) h).trans methods_are)
  have early := List.map_inj_left.1 (show decimals.map (P.earlyErrors.find? ·) = decimals.map fun _ => none from (congrArg (·.2.2.2.2.1) h).trans no_early_errors)
  have plain {a : AlgId} (ha : a ∈ named) : P.plain.def? a = (Es2026.def? a).map Machine.Def.plain := by rw [ShortcutCorrect.def?_plain, steps a ha]
  have mem {a : AlgId} (h : a ∈ comparing ∨ a ∈ naming ∨ a ∈ tailing ∨ a ∈ referring ∨ a ∈ pointing ∨ a ∈ keying ∨ a ∈ writing ∨ a ∈ calculating ∨ a ∈ turning ∨ a ∈ mapping ∨ a ∈ reviving) : a ∈ named := by
    unfold named
    simp only [List.mem_append, or_assoc]
    exact h
  have names : HasNames P.plain := ⟨fun a ha => plain (mem (.inr (.inl ha))), fun op ho alt ha => List.map_inj_left.1 (rules op ho) alt ha⟩
  have variables : HasVariables P.plain := ⟨fun a ha => plain (mem (.inr (.inr (.inr (.inl ha))))), fun k hk m hm => by
    rw [schemaMethod_plain]
    exact List.map_inj_left.1 (show methods.map (fun m => Machine.schemaMethod P m.1 8 k) = methods.map fun m => some m.2 from congrArg Prod.fst (records k hk)) m hm,
    fun k hk => (isBelow_plain ..).trans (congrArg Prod.snd (records k hk))⟩
  have keys : HasKeys P.plain := ⟨fun a ha => plain (mem (.inr (.inr (.inr (.inr (.inr (.inl ha))))))), names, fun a ha => plain (mem (.inr (.inr (.inr (.inr (.inl ha)))))), early⟩
  have properties : HasProperties P.plain := ⟨fun a ha => plain (mem (.inr (.inr (.inr (.inr (.inr (.inr (.inl ha)))))))), congrArg (·.2.2.2.1) h, keys, variables⟩
  have numbers : HasNumbers P.plain := ⟨fun a ha => plain (mem (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ha))))))))), keys⟩
  have environments : P.plain.def? n%"NewDeclarativeEnvironment" = (Es2026.def? n%"NewDeclarativeEnvironment").map Machine.Def.plain ∨
      P.plain.def? n%"NewDeclarativeEnvironment" = (Later.def? n%"NewDeclarativeEnvironment").map Machine.Def.plain := by
    rw [ShortcutCorrect.def?_plain]
    cases later with
    | true => exact .inr (congrArg (Option.map Machine.Def.plain) (congrArg Prod.fst (show amendedOf P = amendedOf Later from hd)))
    | false => exact .inl (congrArg (Option.map Machine.Def.plain) (congrArg Prod.fst (show ((amendedOf P).1, (amendedOf P).2.head?) = (Es2026.def? n%"NewDeclarativeEnvironment", some none) from hd)))
  have turns : HasTurns P.plain := ⟨fun a ha => plain (mem (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ha)))))))))), environments, variables⟩
  have arguments : HasArguments P.plain := ⟨fun a ha => plain (mem (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ha))))))))))),
    List.map_inj_left.1 (show parameters.map (rulesAt P n%"BoundNames") = parameters.map (rulesAt Es2026 n%"BoundNames") from congrArg (·.2.2.2.2.2.1) h), congrArg (·.2.2.2.2.2.2) h, properties⟩
  refine ⟨fun a ha => steps a (mem (.inl ha)), names, fun a ha => plain (mem (.inr (.inr (.inl ha)))), variables, properties, numbers, turns, arguments,
    fun a ha => plain (mem (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ha))))))))))), fun there => ?_⟩
  cases later with
  | true => exact fun a ha => by rw [ShortcutCorrect.def?_plain, List.map_inj_left.1 (show dating.map P.def? = dating.map Later.def? from congrArg Prod.snd (show amendedOf P = amendedOf Later from hd)) a ha]
  | false => exact absurd (Option.some.inj (show some (P.def? n%"CalendarDateUntil") = some none from congrArg Prod.snd (show ((amendedOf P).1, (amendedOf P).2.head?) = _ from hd))) there

set_option maxRecDepth 100000

open Test262 (inZones)
open Intl.Zones (withZones)

/-- A program is the one of its text, or what an implementation with more time zones than UTC leaves of it. -/
theorem in_zones (es : Notation.Program) (zones : TimeZones) : inZones zones es = es ∨ inZones zones es = withZones es := by
  cases zones <;> simp [inZones]

/-- What is true of the parts of both is true of a program with any time zones. -/
theorem in_all_zones {es host : Notation.Program} {parser : ParserOps} {true_ : Option (_ × _) → Prop} (alone : true_ (linkedParts es parser host))
    (more : true_ (linkedParts (withZones es) parser host)) (zones : TimeZones) : true_ (linkedParts (inZones zones es) parser host) := by
  rcases in_zones es zones with h | h <;> rw [h] <;> assumption

end Run.ShortcutsTest
