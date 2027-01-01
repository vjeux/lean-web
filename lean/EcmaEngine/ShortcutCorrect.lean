import EcmaEngine.ArgumentsCorrect
import EcmaEngine.JsonCorrect
import EcmaEngine.NameCorrect
import EcmaEngine.NumberCorrect
import EcmaEngine.PropertyCorrect
import EcmaEngine.TailCorrect
import EcmaEngine.TurnCorrect
import EcmaEngine.UntilCorrect
import EcmaEngine.VariableCorrect

/-!
# What is known without the steps is what the steps return

A call can have its result from a function in place of the steps of the text (`Ecma.Machine.Shortcut.answer`). `EcmaEngine.NameCorrect`, `EcmaEngine.TailCorrect`,
`EcmaEngine.UntilCorrect`, `EcmaEngine.VariableCorrect`, `EcmaEngine.KeyCorrect`, `EcmaEngine.PropertyCorrect`, `EcmaEngine.NumberCorrect`, `EcmaEngine.PointsCorrect`,
`EcmaEngine.TurnCorrect`, `EcmaEngine.ArgumentsCorrect` and `EcmaEngine.JsonCorrect` run the steps, in every model, with every host and store: they return what the function answers, and what was in the store is afterwards as the function leaves it.
-/

namespace EcmaEngine.ShortcutCorrect

open Ecma Ecma.Machine KernelTest
open Arguments (HasArguments parameters)
open Dates (HasDates dates_are_the_steps)
open Json (HasJson)
open Numbers (HasNumbers)
open Properties (HasProperties)
open Turns (HasTurns)
open Variables (HasVariables)

variable {M : Model} {H : HostOps M}

/-- A program has the steps of the texts for all algorithms that lowering puts a shortcut in, and for what the proofs read of the ones that they call. Those about dates
are in no edition yet, and a program without them has nothing to say here. -/
structure HasShortcuts (P : Machine.Program) : Prop where
  names : HasNames P.plain
  tails : HasTails P.plain
  variables : HasVariables P.plain
  properties : HasProperties P.plain
  numbers : HasNumbers P.plain
  turns : HasTurns P.plain
  arguments : HasArguments P.plain
  json : HasJson P.plain
  dates : P.def? n%"CalendarDateUntil" ≠ none → HasDates P.plain

theorem shortcuts_are {a : AlgId} {s : Shortcut} (h : find? a Lower.shortcuts = some s) : (a, s) ∈ Lower.shortcuts := by
  generalize Lower.shortcuts = all at h ⊢
  induction all with
  | nil => cases h
  | cons p all ih =>
    obtain ⟨b, r⟩ := p
    simp only [find?] at h
    split at h
    · next e => cases h; obtain rfl := Nat.eq_of_beq_eq_true e; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

/-- What `hasResources` asks for is the same without the shortcuts. -/
theorem hasResources_plain (P : Machine.Program) : hasResources P = hasResources P.plain := by
  unfold hasResources
  rw [def?_plain]
  cases P.def? n%"NewDeclarativeEnvironment" with
  | none => rfl
  | some d => cases d <;> rfl

/-- spec 011 FR4, spec 002 FR3: where lowering puts something in place of the steps of an algorithm, and that has an answer, the steps that the standard writes return the
same, in every model, with every host and store, for all arguments. `P` is the program that runs, `P.plain` the same with the steps alone, and `q` the algorithm in it. -/
theorem answers_are_the_steps {P : Machine.Program} (has : HasShortcuts P) {a : AlgId} {s : Shortcut} (h : find? a Lower.shortcuts = some s)
    {q : Proc} (hq : P.def? a = some (.proc q)) {cx : List Ref} {ag : Ref} {vs : List (Value M)} (hv : vs.length = q.params.length) {σ σ' : M.Store} {v : Value M}
    (ha : s.answer P cx ag vs σ = (some v, σ')) :
    StepsGive P.plain H cx ag σ a vs v σ' := by
  -- its parameters are those of the text
  have params {d : Machine.Program} {q' : Proc} (hd : P.plain.def? a = (d.def? a).map Def.plain) (hq' : d.def? a = some (.proc q')) : q.params = q'.params := by
    rw [def?_plain, hq, hq'] at hd
    exact congrArg (fun | some (Def.proc q) => q.params | _ => []) hd
  have which := shortcuts_are h
  unfold Lower.shortcuts at which
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at which
  have names (is : a = n%"StringValue@IdentifierName.1" ∨ a = n%"StringValue@Identifier.1") (hs : s = .identifierName) : StepsGive P.plain H cx ag σ a vs v σ' := by
    subst hs
    obtain ⟨q', hq'⟩ : ∃ q', Es2026.def? a = some (.proc q') := by rcases is with rfl | rfl <;> exact ⟨_, rfl⟩
    have hd : P.plain.def? a = (Es2026.def? a).map Def.plain := by rcases is with rfl | rfl <;> exact has.names.steps _ (by decide)
    exact names_are_the_steps has.names is hq' (by rw [hv, params hd hq']) ha
  rcases which with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact names (.inl rfl) rfl
  · exact names (.inr rfl) rfl
  · rw [params (has.tails n%"IsInTailPosition" (by decide)) rfl] at hv
    exact tails_are_the_steps (reads_plain P) has.tails hv ha
  · exact dates_are_the_steps (has.dates (by rw [hq]; exact nofun)) ha
  · exact Variables.evaluations_are_the_steps has.variables has.names has.tails ha
  · exact Variables.references_are_the_steps has.variables ha
  · exact Variables.values_are_the_steps has.variables ha
  · exact Properties.writes_are_the_steps has.properties rfl ha
  · exact Properties.sets_are_the_steps has.properties rfl ha
  · exact Numbers.less_is_the_steps has.numbers ha
  · exact (Numbers.numeric_is_the_steps has.numbers ha).1
  · exact (Numbers.numeric_is_the_steps has.numbers ha).2
  · exact Numbers.sum_is_the_steps has.numbers ha
  · exact Turns.turns_are_the_steps has.turns (hasResources_plain P) ha
  · exact Keys.index_numbers_are_the_steps has.numbers.keys rfl ha
  · exact Points.points_are_the_steps has.numbers.keys.points ha
  · exact Points.indices_are_the_steps has.numbers.keys.points ha
  · exact Arguments.arguments_are_the_steps has.arguments rfl ha
  · exact hexes_are_the_steps has.names ha
  · exact Json.values_are_the_steps has.json rfl ha

theorem the_standard_has_variables : HasVariables es2026.plain where
  steps a _ := by rw [def?_plain, show es2026 = Es2026 from Es2026.eq_lower]
  methods := by decide +kernel
  above := by decide +kernel

theorem the_standard_has_properties : HasProperties es2026.plain where
  steps a _ := by rw [def?_plain, show es2026 = Es2026 from Es2026.eq_lower]
  objects := congrArg (·.objects.find? n%"ordinary object") (show es2026 = Es2026 from Es2026.eq_lower)
  variables := the_standard_has_variables
  keys := {
    steps := fun a _ => by rw [def?_plain, show es2026 = Es2026 from Es2026.eq_lower]
    names := the_standard_has_names
    points := fun a _ => by rw [def?_plain, show es2026 = Es2026 from Es2026.eq_lower]
    early := by rw [show es2026.plain.earlyErrors = es2026.earlyErrors from rfl, show es2026 = Es2026 from Es2026.eq_lower]; decide +kernel }

/-- A program without its shortcuts has the same rules and the same slots. -/
theorem rules_and_slots {P Q : Machine.Program} (h : P = Q) : (∀ alt, rulesAt P.plain n%"BoundNames" alt = rulesAt Q n%"BoundNames" alt) ∧
    P.plain.slots.find? n%"built-in function object" = Q.slots.find? n%"built-in function object" := by subst h; exact ⟨fun _ => rfl, rfl⟩

set_option maxRecDepth 100000 in
theorem the_standard_has_arguments : HasArguments es2026.plain where
  steps a _ := by rw [def?_plain, show es2026 = Es2026 from Es2026.eq_lower]
  rules := by
    have h := (rules_and_slots (show es2026 = Es2026 from Es2026.eq_lower)).1
    exact fun alt _ => h alt
  slots := (rules_and_slots (show es2026 = Es2026 from Es2026.eq_lower)).2
  properties := the_standard_has_properties

/-- spec 011 FR4, spec 005 FR3: ES2026 as a whole has these steps, as the notation has them and as lowering makes them. What the runner makes of it with a host and
with the later texts has them, too (`Run.ShortcutsTest`). -/
theorem the_standard_has_shortcuts : HasShortcuts es2026 where
  names := the_standard_has_names
  tails a _ := by rw [def?_plain, show es2026 = Es2026 from Es2026.eq_lower]
  variables := the_standard_has_variables
  properties := the_standard_has_properties
  numbers := ⟨fun a _ => by rw [def?_plain, show es2026 = Es2026 from Es2026.eq_lower], the_standard_has_properties.keys⟩
  turns := ⟨fun a _ => by rw [def?_plain, show es2026 = Es2026 from Es2026.eq_lower], .inl (by rw [def?_plain, show es2026 = Es2026 from Es2026.eq_lower]), the_standard_has_variables⟩
  arguments := the_standard_has_arguments
  json a _ := by rw [def?_plain, show es2026 = Es2026 from Es2026.eq_lower]
  dates h := absurd (by rw [show es2026 = Es2026 from Es2026.eq_lower]; decide +kernel) h

/-- spec 011 FR4, spec 005 FR3: the texts after ES2026 have those about dates, too. -/
theorem the_later_texts_have_dates : HasDates later.plain := fun a _ => by rw [def?_plain, show later = Later from Later.eq_lower]

/-- spec 011 FR4, spec 005 FR3: NewDeclarativeEnvironment of these texts has one line more than that of ES2026, and `hasResources` tells them apart. -/
theorem the_later_texts_have_resources : hasResources es2026 = false ∧ hasResources later = true := by
  rw [show es2026 = Es2026 from Es2026.eq_lower, show later = Later from Later.eq_lower]; decide +kernel

end EcmaEngine.ShortcutCorrect
