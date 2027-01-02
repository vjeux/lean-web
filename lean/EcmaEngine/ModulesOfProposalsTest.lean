import EcmaEngine.ProgramOfProposalsTest

/-!
# What the proposals say of modules

Deferred Imports Evaluation and Source Phase Imports (spec 010 FR10) give the Records of modules more fields, and namespaces a slot. The kernel looks at every step of the program that has all proposals
(`EcmaEngine.ProposalsTest` has the others).
-/

namespace EcmaEngine.ProposalsTest

open Ecma Ecma.Notation Everywhere RealmTest

/-! ## Deferred imports -/

/-- The values that an algorithm gives a slot [[Deferred]]. Where it is none of the two, there is nothing here, and `uses` below would have one more. -/
def deferredOnes (a : Alg) : List Bool := found { step := fun
  | .set _ (.field _ n%"Deferred") (.lit (.bool b)) => [b]
  | _ => [] } a

/-- What an algorithm does for the phase ~defer~, and what for the other one: the value that `_namespace_.[[Deferred]]` gets, and the fields of `_module_` that _namespace_ is put into. -/
def byPhase (a : Alg) : List (List Bool × List Name) :=
  let part (ss : List Step) : List Bool × List Name :=
    (ss.filterMap fun | .set _ (.field (.var n%"namespace") n%"Deferred") (.lit (.bool b)) => some b | _ => none,
      ss.filterMap fun | .set _ (.field (.var n%"module") f) (.var n%"namespace") => some f | _ => none)
  found { step := fun
    | .if_ _ (.is (.var n%"phase") (.lit (.enum n%"defer"))) yes no => [part yes, part no]
    | _ => [] } a

theorem setters : ∀ a ∈ algs program, ([n%"Deferred", n%"Namespace", n%"DeferredNamespace"].all fun f =>
    (UsesTest.usesOf a).contains (UsesTest.use .sets f) == [n%"ModuleNamespaceCreate"].contains a.id) = true := by by_parts

/-- spec 010 FR10 (`sec-module-namespace-exotic-objects`, `sec-abstract-module-records` of Deferred Imports Evaluation): a namespace object says in [[Deferred]] whether it comes from
`import defer`. Only ModuleNamespaceCreate sets the slot, once each way, and it puts the object with *true* into [[DeferredNamespace]] of its module and the one with *false*
into [[Namespace]], which nothing else sets. -/
theorem namespaces_say_whether_they_are_deferred :
    ((program.algs.find? n%"ModuleNamespaceCreate").map deferredOnes) = some [true, false] ∧
    ((program.algs.find? n%"ModuleNamespaceCreate").map byPhase) = some [([true], [n%"DeferredNamespace"]), ([false], [n%"Namespace"])] ∧
    ((program.algs.find? n%"ModuleNamespaceCreate").map fun a => ((UsesTest.usesOf a).filter (Nat.beq (UsesTest.use .sets n%"Deferred"))).length) = some 2 ∧
    [n%"Deferred", n%"Namespace", n%"DeferredNamespace"].all (fun f => ((algs program).filter fun a => (UsesTest.usesOf a).contains (UsesTest.use .sets f)).map (·.id) == [n%"ModuleNamespaceCreate"]) = true := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, List.all_eq_true.mpr fun f hf => beq_iff_eq.mpr (ids_eq (fun a ha => ?_) (by decide +kernel))⟩
  exact List.all_eq_true.mp (setters a ha) f hf

/-- What makes a ModuleRequest Record: the [[Phase]] that it gets, an enum or an alias, and `none` where it is something else or missing. -/
def phases (a : Alg) : List (Option Name) := found { expr := fun
  | .record n%"ModuleRequest Record" [n%"Specifier", n%"Attributes", n%"Phase"] [_, _, .lit (.enum p)] => [some p]
  | .record n%"ModuleRequest Record" [n%"Specifier", n%"Attributes", n%"Phase"] [_, _, .var p] => [some p]
  | .record n%"ModuleRequest Record" .. => [none]
  | _ => [] } a

/-- spec 010 FR10 (`sec-modulerequest-record`): "A ModuleRequest Record represents the request to import a module with given import attributes and import phase": each step that makes one gives
it all three fields; `import defer` and `import.defer()` give it ~defer~, `import source` and `import.source()` ~source~ (`sec-static-semantics-modulerequests` of Source Phase Imports), and
nothing else does. -/
theorem requests_have_a_phase :
    ((algs program).flatMap fun a => (phases a).map fun p => (a.id, p)).filter (fun (_, p) => p != some n%"evaluation") =
      [(n%"EvaluateImportCall", some n%"phase"), (n%"ModuleRequests@ImportDeclaration.2-4", some n%"defer"), (n%"ModuleRequests@ImportDeclaration.2+4", some n%"defer"),
        (n%"ModuleRequests@ImportDeclaration.3", some n%"source")] := by
  rw [List.filter_flatMap]
  exact flatMap_eq (·.1) (by by_parts) (by decide +kernel)

/-- What ResolveExport answers with for a namespace: the [[BindingName]] of each ResolvedBinding Record that says no name of a binding. -/
def namespaceBindings (a : Alg) : List Name := found { expr := fun
  | .record n%"ResolvedBinding Record" _ [_, .lit (.enum x)] => [x]
  | _ => [] } a

theorem bindingsOfNamespaces : ((algs program).filter fun a => (namespaceBindings a).length != 0).map (fun a => (a.id, namespaceBindings a)) =
    [(n%"Source Text Module Record.ResolveExport", [n%"source", n%"deferred-namespace", n%"namespace"])] := filter_map_eq (·.1) (by by_parts) (by decide +kernel)

theorem recordsStay : ∀ a ∈ algs program, (FieldTest.keeps a && !(FieldTest.ofAlg a).contains n%"Phase") = true := by by_parts

/-- spec 010 FR10 (`sec-abstract-module-records`, `sec-resolveexport`): "If the export is a Module Namespace Object without a direct binding in any module, [[BindingName]] will be set to
~namespace~ or ~deferred-namespace~", and for "a Module Source Object …, [[BindingName]] will be set to ~source~" (Source Phase Imports). ResolveExport alone makes such an answer, and no step changes a ResolvedBinding Record, an entry of a module or a request, so the same question has the same
answer each time. -/
theorem exports_of_a_namespace :
    ((algs program).filter fun a => (namespaceBindings a).length != 0).map (fun a => (a.id, namespaceBindings a)) =
      [(n%"Source Text Module Record.ResolveExport", [n%"source", n%"deferred-namespace", n%"namespace"])] ∧
    (algs program).all FieldTest.keeps = true ∧ (algs program).all (fun a => !(FieldTest.ofAlg a).contains n%"Phase") = true :=
  ⟨bindingsOfNamespaces, List.all_eq_true.mpr fun a ha => (Bool.and_eq_true _ _ ▸ recordsStay a ha).1, List.all_eq_true.mpr fun a ha => (Bool.and_eq_true _ _ ▸ recordsStay a ha).2⟩

/-- spec 010 FR10 (`sec-abstract-module-records`): "Module Record is an abstract class with both abstract and concrete subclasses", the same as in ES2026, and every Record that a step makes has the
fields of its table: a Module Record [[DeferredNamespace]] as well, a ModuleRequest Record [[Phase]]. -/
theorem classes_and_fields :
    (let is (k : Name) (above : List Name) := (SchemaTest.above program 4 k).drop 1 == above
     is n%"Cyclic Module Record" [n%"Module Record"] && is n%"Synthetic Module Record" [n%"Module Record"] &&
      is n%"Source Text Module Record" [n%"Cyclic Module Record", n%"Module Record"] && (SchemaTest.below program n%"Module Record").length == 3) = true ∧
    (SchemaTest.fieldsOf program n%"Source Text Module Record").any (·.name == n%"DeferredNamespace") = true ∧
    (algs program).all (SchemaTest.makesWhole program) = true :=
  ⟨by decide +kernel, by decide +kernel, List.all_eq_true.mpr (by by_parts)⟩

/-! ## Wrong data -/

/-- spec 005 FR13: a request without a [[Phase]] is found, and so is a step that changes the phase of one. -/
theorem other_steps_are_found :
    phases { id := n%"A", clause := n%"test", body := .steps [.return_ 1 (.record n%"ModuleRequest Record" [n%"Specifier", n%"Attributes"] [.lit .undefined, .lit .undefined])] } = [none] ∧
    (FieldTest.ofAlg { id := n%"A", clause := n%"test", body := .steps [.set 1 (.field (.var n%"request") n%"Phase") (.lit (.enum n%"defer"))] }).contains n%"Phase" = true := by
  decide +kernel

end EcmaEngine.ProposalsTest
