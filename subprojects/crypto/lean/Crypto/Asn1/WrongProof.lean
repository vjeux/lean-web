import Crypto.Asn1.Rules

/-!
# Counterexamples for `not_hasValue_of_isEmptyType` and `samples_are_enough` (spec 063 FR8)

On current `main` (`b48a879e`), both requested theorems in `namespace Crypto.Asn1` are FALSE as
stated because `Crypto.Asn1.numbersInTable` (`Crypto/Asn1/Constraints.lean:286-308`) is
incomplete relative to `Crypto.Asn1.cellHas` (`Crypto/Asn1/Constraints.lean:761-786`):

1. `cellHas` handles `.type`, `.value`, `.valueSet`, `.variableValue`, and `.variableValueSet`,
   while `numbersInTable` only handles `.value` and `.valueSet`, silently returning `some []` for
   `.type`, `.variableValue`, and `.variableValueSet`. `numbersInTable` also calls
   `rowsOf spec spec.fuel [path]`, omitting the governor `link` columns needed for variable fields
   (unlike `chosenRows`, `Constraints.lean:704-733`).
2. For `.valueSet`, `cellHas` calls `inValueSet` (`Constraints.lean:789-794`), which appends
   `(scope, root/more)` to `inner.constraints` and calls `permits`; `numbersInTable` only runs
   `numbersIn` on `root` and `more`, omitting `inner.constraints`.

Note: when `own : Form` is constructed by `Types.form` from an ASN.1 module, `ObjectClassFieldType`
sets `kind := .open_` for `.type`/`.variableValue`/`.variableValueSet` (`Types.lean:886`, so
`samples? = none` and `places? = none`) and copies `inner.constraints` into `own.constraints` for
`.value`/`.valueSet` (`Types.lean:884`, `906`). Neither theorem statement carries a `Types.form`
hypothesis.

This file gives a minimal, self-contained counterexample (`ceSpec`, `ceForm`) using a `.type`
field with a default value `INTEGER (5)` and object-path lookup `d.&c` (so `objectsOf` never
invokes `table.parse`), and proves:

- `Crypto.Asn1.not_samples_are_enough`
- `Crypto.Asn1.not_not_hasValue_of_isEmptyType`
-/

namespace Crypto.Asn1

private def ceTokSign (s : String) : Token := ⟨"", s, .sign s⟩
private def ceTokName (s : String) : Token := ⟨"", s, .name s⟩
private def ceTokNum (s : String) : Token := ⟨"", s, .number s⟩

/-- `INTEGER (5)` as a `Ty`. -/
def ceFiveTy : Ty :=
  .constrained (.integer []) (.mk (.subtype (.one [ceTokNum "5"]) none) none)

/-- Class `C` with a type field `&T` defaulting to `INTEGER (5)`. -/
def ceClassC : ClassDefinition :=
  { fields := [.type "T" (.default ceFiveTy)] }

/-- Class `D` with an object field `&c` of class `C` defaulting to `{ }`. -/
def ceClassD : ClassDefinition :=
  { fields := [.object "c" ⟨none, "C"⟩ (.default [ceTokSign "{", ceTokSign "}"])] }

private def ceAsgnC : Assignment := { name := "C", written := [], meaning := .class (.definition ceClassC) }
private def ceAsgnD : Assignment := { name := "D", written := [], meaning := .class (.definition ceClassD) }
private def ceAsgn_d : Assignment := { name := "d", written := [], meaning := .object ⟨none, "D"⟩ [ceTokSign "{", ceTokSign "}"] }

/-- Module defining classes `C`, `D`, and object `d D ::= { }`. -/
def ceMod : Module :=
  { name := "M", assignments := [ceAsgnC, ceAsgnD, ceAsgn_d] }

/-- Minimal spec for the counterexample (fuel = 10). -/
def ceSpec : Spec := { modules := [ceMod], fuel := 10 }

private def ceScope : Scope := .mk ceMod []
private def ceClassCVal : Class := { key := "M.C", scope := ceScope, own := ceClassC }
private def ceClassDVal : Class := { key := "M.D", scope := ceScope, own := ceClassD }
private def ceSet : Written := [ceTokName "d", ceTokSign ".", ⟨"", "&c", .field "c"⟩]
private def ceRelConstr : Constraint := .mk (.relation ceSet []) none
private def ceAllConstr : Constraint := .mk (.subtype .all none) none
private def ceObjD : Object := { key := "M.d", of := ceClassDVal, settings := [] }
private def ceObjC : Object := { key := "{ }", place := "M.d&c", of := ceClassCVal, settings := [] }
private def ceFiveForm : Form :=
  { kind := .integer []
  , tags := [universal 2]
  , builtin := "IntegerType"
  , base := (ceScope, .integer [])
  , constraints := [(ceScope, .mk (.subtype (.one [ceTokNum "5"]) none) none)] }

/-- A `Form` of kind `.integer []` referencing `C.&T`, constrained by the closed relation `d.&c`
(whose single object defaults `&T` to `INTEGER (5)`) followed by `(ALL)` so `isEmptyType` does not
drop the trailing relation. -/
def ceForm : Form :=
  { kind := .integer []
  , tags := [universal 2]
  , builtin := "ObjectClassFieldType"
  , class_ := some ceClassCVal
  , field := (ceScope, .field ⟨none, "C"⟩ none ["T"])
  , constraints := [(ceScope, ceRelConstr), (ceScope, ceAllConstr)] }

private theorem ce_split : splitFields ceSet = ([ceTokName "d"], ["c"]) := by decide
private theorem ce_ref : referenceOf [ceTokName "d"] = (⟨none, "d"⟩, none) := by decide

private theorem ce_assignedC (f : Nat) : ceSpec.assigned? (f + 1) ceMod "C" = some (ceMod, ceAsgnC) := by
  rw [Spec.assigned?.eq_2]
  have h : ceMod.assigned? "C" = some ceAsgnC := by
    unfold Module.assigned?
    simp [ceMod, ceAsgnC]
  rw [h]

private theorem ce_assignedD (f : Nat) : ceSpec.assigned? (f + 1) ceMod "D" = some (ceMod, ceAsgnD) := by
  rw [Spec.assigned?.eq_2]
  have h : ceMod.assigned? "D" = some ceAsgnD := by
    unfold Module.assigned?
    simp [ceMod, ceAsgnC, ceAsgnD]
  rw [h]

private theorem ce_assigned_d (f : Nat) : ceSpec.assigned? (f + 1) ceMod "d" = some (ceMod, ceAsgn_d) := by
  rw [Spec.assigned?.eq_2]
  have h : ceMod.assigned? "d" = some ceAsgn_d := by
    unfold Module.assigned?
    simp [ceMod, ceAsgnC, ceAsgnD, ceAsgn_d]
  rw [h]

private theorem ce_findC : ceSpec.find? ceScope ⟨none, "C"⟩ = some (.assigned ceMod ceAsgnC) := by
  unfold Spec.find?
  change Option.map (fun x => Found.assigned x.1 x.2) (ceSpec.assigned? (9 + 1) ceMod "C") = _
  rw [ce_assignedC]
  rfl

private theorem ce_findD : ceSpec.find? ceScope ⟨none, "D"⟩ = some (.assigned ceMod ceAsgnD) := by
  unfold Spec.find?
  change Option.map (fun x => Found.assigned x.1 x.2) (ceSpec.assigned? (9 + 1) ceMod "D") = _
  rw [ce_assignedD]
  rfl

private theorem ce_find_d : ceSpec.find? ceScope ⟨none, "d"⟩ = some (.assigned ceMod ceAsgn_d) := by
  unfold Spec.find?
  change Option.map (fun x => Found.assigned x.1 x.2) (ceSpec.assigned? (9 + 1) ceMod "d") = _
  rw [ce_assigned_d]
  rfl

private theorem ce_useful_lookup_none (s : String)
    (h1 : s ≠ "TYPE-IDENTIFIER") (h2 : s ≠ "ABSTRACT-SYNTAX") :
    usefulClasses.lookup s = none := by
  rw [List.lookup_eq_none_iff]
  intro p hp
  unfold usefulClasses at hp
  simp only [Gen.typeIdentifier, Gen.abstractSyntax, List.mem_filterMap, List.mem_cons,
    List.not_mem_nil, or_false] at hp
  obtain ⟨items, rfl | rfl, hmap⟩ := hp <;> dsimp only at hmap
  · cases h : readClass (splitBrackets none (tokensOf _)) <;> rw [h] at hmap
    · cases hmap
    · rename_i v; cases v
      · cases hmap
      · cases hmap; simp only [bne_iff_ne]; exact h1
  · cases h : readClass (splitBrackets none (tokensOf _)) <;> rw [h] at hmap
    · cases hmap
    · rename_i v; cases v
      · cases hmap
      · cases hmap; simp only [bne_iff_ne]; exact h2

private theorem ce_useful_C : usefulClasses.lookup "C" = none :=
  ce_useful_lookup_none "C" (by decide) (by decide)

private theorem ce_useful_D : usefulClasses.lookup "D" = none :=
  ce_useful_lookup_none "D" (by decide) (by decide)

private theorem ce_classNamed_step (spec : Spec) (f : Nat) (scope : Scope)
    (name : Ref) (module : Module) (found : Assignment) (own : ClassDefinition)
    (hu : usefulClasses.lookup name.name = none)
    (hf : spec.find? scope name = some (.assigned module found))
    (hm : found.meaning = .class (.definition own))
    (hp : found.parameters = none) :
    classNamed spec (f + 2) scope name none =
      .ok { key := s!"{module.name}.{found.name}", scope := .mk module [], own := own } := by
  delta classNamed Nat.brecOn Nat.brecOn.go
  dsimp only
  delta classNamed._f
  dsimp only
  rw [hu, hf]
  dsimp only [bind?]
  rw [hp]
  dsimp only [Option.getD, argumentsHere, String.append_empty]
  rw [hm]
  dsimp only
  delta classFor._f
  simp only [List.isEmpty, Pure.pure, Except.pure, String.append_empty]
  refine congrArg (fun d => (Except.ok { key := toString module.name ++ toString "." ++ toString found.name,
                                         scope := Scope.mk module [], own := d } : Result Class)) ?_
  exact ite_eq_left rfl

private theorem ce_classC (f : Nat) : classNamed ceSpec (f + 2) ceScope ⟨none, "C"⟩ none = .ok ceClassCVal :=
  ce_classNamed_step ceSpec f ceScope ⟨none, "C"⟩ ceMod ceAsgnC ceClassC
    ce_useful_C ce_findC rfl rfl

private theorem ce_classD (f : Nat) : classNamed ceSpec (f + 2) ceScope ⟨none, "D"⟩ none = .ok ceClassDVal :=
  ce_classNamed_step ceSpec f ceScope ⟨none, "D"⟩ ceMod ceAsgnD ceClassD
    ce_useful_D ce_findD rfl rfl

private theorem ce_obj_empty (f : Nat) (of : Class) (key k : String)
    (hsyn : of.own.syntax_ = none)
    (hmand : of.own.fields.find? (fun field => field.isMandatory && (List.lookup field.name ([] : List (String × Setting))).isNone) = none)
    (hkey : (if key.isEmpty then "{ }" else key) = k) :
    objectOf ceSpec (f + 1) ceScope of key [ceTokSign "{", ceTokSign "}"] =
      .ok { key := k, of := of, settings := [] } := by
  have hhead : [ceTokSign "{", ceTokSign "}"].head?.any (·.item == .sign "{") = true := by decide
  have hbody : inside [ceTokSign "{", ceTokSign "}"] = [] := by decide
  have hnames : namesHere ceSpec 10 ceScope [ceTokSign "{", ceTokSign "}"] = ["{", "}"] := by
    rw [namesHere.eq_2]; rfl
  have hinterc : " ".intercalate ["{", "}"] = "{ }" := by decide
  rw [objectOf.eq_2, hhead, ite_eq_left rfl, hbody, hsyn]
  simp only [defaultSettings, commas, List.isEmpty, List.filterMap, List.mapM, List.mapM.loop,
    List.filterM, List.filterAuxM, List.reverse_nil, Bind.bind, Except.bind, Pure.pure, Except.pure,
    List.length_nil, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hmand, twice, List.map_nil,
    List.filter_nil, List.eraseDups_nil, Bool.not_true]
  rw [show ceSpec.fuel = 10 from rfl, hnames, hinterc, hkey]

private theorem ce_obj_d : objectOf ceSpec 8 ceScope ceClassDVal "" [ceTokName "d"] = .ok ceObjD := by
  have hhead_d : [ceTokName "d"].head?.any (·.item == .sign "{") = false := by decide
  have hsplit_d : splitFields [ceTokName "d"] = ([ceTokName "d"], []) := by decide
  have hmandD : ceClassDVal.own.fields.find? (fun field => field.isMandatory && (List.lookup field.name ([] : List (String × Setting))).isNone) = none := by
    simp [ceClassDVal, ceClassD, ClassField.isMandatory]
  have hobjD : objectOf ceSpec 7 ceScope ceClassDVal "M.d" [ceTokSign "{", ceTokSign "}"] = .ok ceObjD :=
    ce_obj_empty 6 ceClassDVal "M.d" "M.d" rfl hmandD (by decide)
  rw [objectOf.eq_2, hhead_d, ite_eq_right Bool.false_ne_true, hsplit_d]
  dsimp only [List.isEmpty, List.dropLast, List.getLast?, Option.getD]
  rw [ce_ref, ce_find_d]
  simp only [ceAsgn_d, bind?, Bind.bind, Except.bind, Pure.pure, Except.pure,
    argumentsHere, String.append_empty, show Scope.mk ceMod [] = ceScope from rfl]
  rw [ce_classD 5]
  dsimp only [Bind.bind, Except.bind]
  rw [show (ceClassDVal.key != ceClassDVal.key) = false from by decide, ite_eq_right Bool.false_ne_true]
  rw [show toString ceMod.name ++ toString "." ++ toString "d" = "M.d" from by decide]
  rw [hobjD]

private theorem ce_named_d : objectsNamed ceSpec 9 ceScope [ceTokName "d"] = .ok { root := [ceObjD], isOne := true } := by
  rw [objectsNamed.eq_2, ce_ref]
  dsimp only
  rw [ce_find_d]
  simp only [ceAsgn_d, bind?, Bind.bind, Except.bind, Pure.pure, Except.pure,
    show Scope.mk ceMod [] = ceScope from rfl]
  rw [ce_classD 6]
  dsimp only [Bind.bind, Except.bind]
  rw [ce_obj_d]

private theorem ce_objectsOf_step (f : Nat) :
    objectsOf ceSpec (f + 1) ceScope ceClassCVal ceSet =
      (do
        let from_ ← linked ceSpec f (← objectsNamed ceSpec f ceScope [ceTokName "d"]) []
        ofClass ceSpec f from_ "c" ceClassCVal
        let found ← from_.all.filterMapM (objectsAt ceSpec f · "c")
        let isEmpty := !from_.all.isEmpty && found.isEmpty
        return { root := Objects.distinct (found.flatMap (·.root)), isTaken := true
                 more := if !isEmpty && (found.any (·.more.isSome) || from_.more.isSome) then some (Objects.distinct (found.flatMap (·.more.getD []))) else none }) := by
  have hhead : ceSet.head?.any (·.item == .sign "{") = false := by decide
  delta objectsOf objectsNamed linked objectsAt Nat.brecOn Nat.brecOn.go
  dsimp only
  delta objectsOf._f
  dsimp only
  rw [hhead, ite_eq_right Bool.false_ne_true, ce_split]
  dsimp only [List.isEmpty, List.dropLast, List.getLast?, Option.getD]
  rw [ite_eq_right Bool.false_ne_true]
  rfl

private theorem ce_objectsOf :
    objectsOf ceSpec 10 ceScope ceClassCVal ceSet = .ok { root := [ceObjC], isTaken := true } := by
  have hfieldD : ceClassDVal.field? "c" = some (.object "c" ⟨none, "C"⟩ (.default [ceTokSign "{", ceTokSign "}"])) := by
    simp [ceClassDVal, Class.field?, ceClassD, ClassField.name]
  have hlink : linked ceSpec 9 { root := [ceObjD], isOne := true } [] = .ok { root := [ceObjD], isOne := true } := by
    rw [linked.eq_2]; rfl
  have hofc : ofClass ceSpec 9 { root := [ceObjD], isOne := true } "c" ceClassCVal = .ok () := by
    rw [ofClass.eq_2]
    simp only [ceObjD, Objects.all, Option.getD, List.append_nil, List.head?, Option.map, Option.or]
    rw [hfieldD]
    dsimp only
    rw [show ceClassDVal.scope = ceScope from rfl, ce_classC 6]
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
    rw [show (ceClassCVal.key != ceClassCVal.key) = false from by decide, ite_eq_right Bool.false_ne_true]
  have hat9 : objectsAt ceSpec 9 ceObjD "c" = .ok (some { root := [ceObjC], isOne := true }) := by
    have hmandC : ceClassCVal.own.fields.find? (fun field => field.isMandatory && (List.lookup field.name ([] : List (String × Setting))).isNone) = none := by
      simp [ceClassCVal, ceClassC, ClassField.isMandatory]
    have hobjC8 : objectOf ceSpec 8 ceScope ceClassCVal "" [ceTokSign "{", ceTokSign "}"] =
        .ok { ceObjC with place := "" } :=
      ce_obj_empty 7 ceClassCVal "" "{ }" rfl hmandC (by decide)
    have hsetD : ceObjD.setting? "c" = some (.written ceScope [ceTokSign "{", ceTokSign "}"]) := by
      unfold Object.setting? Class.default?
      rw [show ceObjD.of = ceClassDVal from rfl, hfieldD]
      rfl
    rw [objectsAt.eq_2]
    rw [show ceObjD.of.field? "c" = some (.object "c" ⟨none, "C"⟩ (.default [ceTokSign "{", ceTokSign "}"])) from hfieldD, hsetD]
    dsimp only [Bind.bind, Except.bind]
    rw [show ceObjD.of.scope = ceScope from rfl, ce_classC 6]
    dsimp only [Bind.bind, Except.bind]
    rw [hobjC8]
    dsimp only [Object.at_, Pure.pure, Except.pure]
    rw [show toString ceObjD.key ++ toString ceObjD.place ++ toString "&" ++ toString "c" = "M.d&c" from by decide]
    rw [ite_eq_left (by simp [ceObjC, String.startsWith_string_iff])]
    rfl
  rw [show (10 : Nat) = 9 + 1 from rfl, ce_objectsOf_step 9, ce_named_d]
  dsimp only [Bind.bind, Except.bind]
  rw [hlink]
  dsimp only [Bind.bind, Except.bind]
  rw [hofc]
  dsimp only [Bind.bind, Except.bind]
  simp only [Objects.all, Option.getD, List.append_nil, List.filterMapM, List.filterMapM.loop,
    Bind.bind, Except.bind, Pure.pure, Except.pure, hat9]
  rfl

private theorem ce_rowsOf_T :
    rowsOf ceSpec 10 [["T"]] ceObjC =
      .ok [⟨[(["T"], ceClassCVal, .type ceScope ceFiveTy)]⟩] := by
  rw [show (10 : Nat) = Nat.succ 9 from rfl, rowsOf.eq_2]
  simp only [ceObjC, Object.setting?, Class.default?, ceClassCVal, Class.field?, ceClassC, ceScope,
    List.filterMap, ClassField.name, beq_self_eq_true, Option.or, List.lookup, List.find?,
    List.eraseDups, Pure.pure, Except.pure]
  rfl

private theorem ce_classOf (f : Nat) : ceForm.classOf ceSpec f = .ok ceClassCVal := by
  unfold Form.classOf
  rfl

private theorem ce_numbersBy_rel :
    numbersBy ceSpec 10 ceScope ceForm ceRelConstr = some [] := by
  unfold ceRelConstr
  rw [show (10 : Nat) = Nat.succ 9 from rfl, numbersBy.eq_2]
  delta numbersInTable Nat.brecOn Nat.brecOn.go
  dsimp only
  delta numbersInTable._f
  rw [show (9 : Nat) = Nat.succ 8 from rfl]
  dsimp only
  rw [show ceForm.field? = some (ceScope, ⟨none, "C"⟩, ["T"]) from rfl]
  rw [ce_classOf]
  dsimp only [Bind.bind, Except.bind]
  rw [show ceSpec.fuel = 10 from rfl, ce_objectsOf]
  simp only [Objects.all, Option.getD, List.append_nil, List.mapM_cons, List.mapM_nil,
    Bind.bind, Except.bind, Pure.pure, Except.pure]
  rw [ce_rowsOf_T]
  rfl

private theorem ce_numbersBy_all :
    numbersBy ceSpec 10 ceScope ceForm ceAllConstr = some [0] := by
  rfl

theorem ceForm_kind : ceForm.kind = .integer [] := rfl

theorem ceForm_samples : ceForm.samples? ceSpec = some [.integer 0] := by
  dsimp only [Form.samples?]
  rw [show ceForm.kind = .integer [] from rfl]
  change (do
    let numbers ← List.mapM (fun x : Scope × Constraint => numbersBy ceSpec 10 x.1 ceForm x.2)
      [(ceScope, ceRelConstr), (ceScope, ceAllConstr)]
    pure (List.map Val.integer (0 :: numbers.flatten).eraseDups)) = some [.integer 0]
  rw [List.mapM_cons, List.mapM_cons, List.mapM_nil, ce_numbersBy_rel, ce_numbersBy_all]
  rfl

private theorem ce_isUnsettled_rel : isUnsettled ceSpec 10 ceForm (ceScope, ceRelConstr) = false := by
  unfold ceRelConstr
  rw [show (10 : Nat) = Nat.succ 9 from rfl, isUnsettled.eq_2]
  dsimp only [Bind.bind, Except.bind]
  rw [ce_classOf]
  dsimp only [Bind.bind, Except.bind]
  rw [show ceSpec.fuel = 10 from rfl, ce_objectsOf]
  rfl

private theorem ce_isUnsettled_all : isUnsettled ceSpec 10 ceForm (ceScope, ceAllConstr) = false := by
  unfold ceAllConstr
  rw [show (10 : Nat) = Nat.succ 9 from rfl]
  rw [isUnsettled.eq_4 ceSpec ceForm 9 ceScope none none .all
    (fun _ h => by cases h) (fun _ h => by cases h)]
  rfl

private theorem isOpen_false_empty_actual (f : Nat) (m : Module) (w : Written)
    (h : w ≠ openParameter) : isOpen f (.mk m []) w = false := by
  cases f with
  | zero => rfl
  | succ f =>
    unfold isOpen
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, List.any_eq_false]
    refine ⟨h, fun token _ => ?_⟩
    cases token.item <;> simp [Scope.actual]

private theorem ce_form_five (f : Nat) :
    form ceSpec (f + 2) ceScope ceFiveTy = .ok ceFiveForm := by
  delta form Nat.brecOn Nat.brecOn.go
  dsimp only [ceFiveTy]
  delta form._f
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
  rfl

private theorem ce_valueOf_five :
    valueOf ceSpec 10 ceScope { ceFiveForm with constraints := [] } [ceTokNum "5"] = .ok (.integer 5) := by
  have hdec : decimal? "5" = some 5 := by decide
  rw [show (10 : Nat) = Nat.succ 9 from rfl]
  delta valueOf Nat.brecOn Nat.brecOn.go
  dsimp only
  delta valueOf._f
  dsimp only [ceTokNum, ceFiveForm, Kind.takes]
  rw [show (9 : Nat) = Nat.succ 8 from rfl]
  delta intOf Nat.brecOn Nat.brecOn.go
  dsimp only
  delta intOf._f
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure, List.head?, Option.map]
  rw [hdec]
  rfl

private theorem ce_inSet_one_five (f : Nat) (ty : Form) (isInAlphabet : Bool) (n : Int)
    (hpar : { ty with constraints := [] } = { ceFiveForm with constraints := [] })
    (hkind : ty.kind = .integer [])
    (hallow : ty.allows .value isInAlphabet = true) :
    inSet ceSpec (f + 1) ceScope ty isInAlphabet (.one [ceTokNum "5"]) (.integer n) none =
      .ok (.of ((Val.integer 5).same (.integer n))) := by
  delta inSet Nat.brecOn Nat.brecOn.go
  dsimp only [Nat.rec]
  delta inSet._f
  dsimp only
  have hkind' : { ty with constraints := [] } =
      { kind := .integer [], tags := ty.tags, reference := ty.reference, builtin := ty.builtin,
        instructions := ty.instructions, base := ty.base, field := ty.field, class_ := ty.class_,
        inherited := ty.inherited } := by
    cases ty; dsimp only at hkind; subst hkind; rfl
  rw [hkind, ite_eq_right (by decide), ← hkind', hpar, show ceSpec.fuel = 10 from rfl, ce_valueOf_five]
  cases readType [ceTokNum "5"] <;> (
    dsimp only
    rw [hallow, ite_eq_left rfl]
    rfl)

private theorem ce_permits_five (f : Nat) (n : Int) :
    permits ceSpec (f + 3) [] ceFiveForm (.integer n) =
      .ok ⟨decide ((5 : Int) = n), decide ((5 : Int) = n), false⟩ := by
  have htbl : ceFiveForm.isTable ceSpec ceSpec.fuel ceScope [ceTokNum "5"] = false := by
    unfold Form.isTable; rfl
  have hopen : isOpen ceSpec.fuel ceScope
      ((Constraint.mk (.subtype (.one [ceTokNum "5"]) none) none).written ceSpec.fuel) = false :=
    isOpen_false_empty_actual ceSpec.fuel ceMod _ (by decide)
  rw [show f + 3 = Nat.succ (f + 2) from rfl]
  rw [permits.eq_4 ceSpec [] ceFiveForm (f + 2) (.integer n)
    (fun _ h => by cases h) (fun _ _ _ _ h => by cases h)]
  rw [show f + 2 = Nat.succ (f + 1) from rfl, permitsAs.eq_2]
  rw [show isInOwnRoot ceSpec ceSpec.fuel ceFiveForm.kind (.integer n) = .ok true from by
    unfold isInOwnRoot; rfl]
  rw [show ceFiveForm.constraints = [(ceScope, .mk (.subtype (.one [ceTokNum "5"]) none) none)] from rfl]
  simp only [List.zipIdx, List.foldlM, List.take, Bind.bind, Except.bind, Pure.pure, Except.pure,
    hopen, Bool.false_eq_true, ↓reduceIte, htbl]
  rw [ce_inSet_one_five f { ceFiveForm with constraints := [] } false n rfl rfl rfl]
  simp only [Val.same, Answer.of, Answer.behind, Bool.true_and]
  by_cases h : (5 : Int) = n
  · subst h; simp
  · simp [h]

private theorem ce_fieldAt_T :
    fieldAt ceSpec 10 ceClassCVal ["T"] = .ok (ceClassCVal, .type "T" (.default ceFiveTy)) := by
  rfl

private theorem ce_inTable (f : Nat) (n : Int) :
    inTable ceSpec (f + 6) ceScope [] ceForm ceSet [] (.integer n) =
      .ok ⟨decide ((5 : Int) = n), decide ((5 : Int) = n), false⟩ := by
  rw [show f + 6 = Nat.succ (f + 5) from rfl, inTable.eq_2]
  dsimp only [Bind.bind, Except.bind]
  rw [show f + 5 = Nat.succ (f + 4) from rfl, chosenRows.eq_2]
  rw [show ceForm.field? = some (ceScope, ⟨none, "C"⟩, ["T"]) from rfl]
  rw [ce_classOf]
  dsimp only [Bind.bind, Except.bind]
  rw [show ceSpec.fuel = 10 from rfl, ce_objectsOf]
  simp only [Objects.all, Option.getD, List.append_nil, List.isEmpty,
    List.mapM_nil, List.mapM_cons, List.flatten, List.eraseDups, List.flatMap, List.map,
    List.filterMap, Bind.bind, Except.bind, Pure.pure, Except.pure, List.any_nil,
    Bool.false_eq_true, List.filterM, ↓reduceIte]
  rw [ce_fieldAt_T]
  dsimp only [List.append, List.eraseDupsBy]
  rw [show List.eraseDupsBy.loop (fun x1 x2 => x1 == x2) [["T"]] [] = [["T"]] from by decide]
  rw [ce_rowsOf_T]
  dsimp only [List.flatten, List.append]
  simp only [List.filterAuxM, List.allM, Bind.bind, Except.bind, Pure.pure, Except.pure,
    Bool.cond_true, List.reverse_singleton, List.any_nil, Bool.and_false, Bool.false_eq_true,
    ↓reduceIte, List.anyM, ce_fieldAt_T]
  rw [cellHas.eq_3 ceSpec _ _ (.integer n) (f + 4) (fun _ _ _ h => by cases h)]
  simp only [Row.cell?, List.lookup, List.getLast?, List.getLast, Option.bind, ceClassCVal,
    Class.field?, ceClassC, ClassField.name, beq_self_eq_true, List.find?]
  rw [show f + 4 = Nat.succ (f + 3) from rfl, inType.eq_2]
  rw [show ceSpec.fuel = 8 + 2 from rfl, ce_form_five 8]
  dsimp only [Bind.bind, Except.bind, Kind.takes]
  rw [ce_permits_five f n]
  by_cases h : (5 : Int) = n
  · subst h
    rw [show ceFiveForm.kind = .integer [] from rfl]
    simp only [decide_true, Bool.true_and]
    rfl
  · simp [h]
    rfl

private theorem ce_inSet_all (f : Nat) (ty : Form) (b : Bool) (n : Int) :
    inSet ceSpec (f + 1) ceScope ty b .all (.integer n) none = .ok (.of true) := by
  rfl

private theorem ceForm_permits_aux (f : Nat) (n : Int) :
    permits ceSpec (f + 8) [] ceForm (.integer n) =
      .ok ⟨decide ((5 : Int) = n), decide ((5 : Int) = n), false⟩ := by
  have hopenRel : isOpen ceSpec.fuel ceScope (ceRelConstr.written ceSpec.fuel) = false :=
    isOpen_false_empty_actual ceSpec.fuel ceMod _ (by decide)
  have hopenAll : isOpen ceSpec.fuel ceScope (ceAllConstr.written ceSpec.fuel) = false :=
    isOpen_false_empty_actual ceSpec.fuel ceMod _ (by decide)
  rw [show f + 8 = Nat.succ (f + 7) from rfl]
  rw [permits.eq_4 ceSpec [] ceForm (f + 7) (.integer n)
    (fun _ h => by cases h) (fun _ _ _ _ h => by cases h)]
  rw [show f + 7 = Nat.succ (f + 6) from rfl, permitsAs.eq_2]
  rw [show isInOwnRoot ceSpec ceSpec.fuel ceForm.kind (.integer n) = .ok true from by
    unfold isInOwnRoot; rfl]
  rw [show ceForm.constraints = [(ceScope, ceRelConstr), (ceScope, ceAllConstr)] from rfl]
  simp only [List.zipIdx, List.foldlM, Bind.bind, Except.bind, Pure.pure, Except.pure,
    hopenRel, hopenAll, Bool.false_eq_true, ↓reduceIte]
  dsimp only [ceRelConstr]
  rw [ce_inTable f n]
  dsimp only [Bind.bind, Except.bind, ceAllConstr]
  rw [show f + 6 = Nat.succ (f + 5) from rfl, ce_inSet_all (f + 5) _ false n]
  simp only [Answer.of, Answer.behind, Bool.true_and, Bool.and_true]
  by_cases h : (5 : Int) = n
  · subst h; simp
  · simp [h]

theorem ceForm_permits (n : Int) :
    permits ceSpec ceSpec.fuel [] ceForm (.integer n) =
      .ok ⟨decide ((5 : Int) = n), decide ((5 : Int) = n), false⟩ :=
  ceForm_permits_aux 2 n

theorem ceForm_permits_zero :
    permits ceSpec ceSpec.fuel [] ceForm (.integer 0) = .ok ⟨false, false, false⟩ := by
  simpa using ceForm_permits 0

theorem ceForm_permits_five :
    permits ceSpec ceSpec.fuel [] ceForm (.integer 5) = .ok ⟨true, true, false⟩ := by
  simpa using ceForm_permits 5

theorem ceForm_isEmptyType : isEmptyType ceSpec ceForm = true := by
  unfold isEmptyType
  have hisSetAll : ceForm.isSet ceSpec (ceScope, ceAllConstr) = true := rfl
  have hdrop : (ceForm.constraints.reverse.dropWhile (!ceForm.isSet ceSpec ·)).reverse =
      ceForm.constraints := by
    show ([(ceScope, ceAllConstr), (ceScope, ceRelConstr)].dropWhile (!ceForm.isSet ceSpec ·)).reverse =
      [(ceScope, ceRelConstr), (ceScope, ceAllConstr)]
    rw [List.dropWhile_cons, hisSetAll]
    rfl
  have hsettled : ceForm.settled ceSpec = ceForm := by
    unfold Form.settled
    have hfilt : ceForm.constraints.filter (!isUnsettled ceSpec ceSpec.fuel ceForm ·) =
        ceForm.constraints := by
      show [(ceScope, ceRelConstr), (ceScope, ceAllConstr)].filter
          (!isUnsettled ceSpec 10 ceForm ·) = _
      rw [List.filter_cons, List.filter_cons, List.filter_nil,
        ce_isUnsettled_rel, ce_isUnsettled_all]
      rfl
    rw [hfilt]
  rw [hdrop, hsettled]
  dsimp only [Form.places?, Form.answerAt?]
  rw [show ceForm.kind.empty?.isSome = false from rfl]
  simp only [Bool.false_eq_true, ↓reduceIte, ceForm_samples, Option.map_some, List.map_cons,
    List.map_nil, Option.any_some, List.all_cons, List.all_nil, Bool.and_true, ceForm_permits_zero]
  rfl

theorem ceForm_hasValue : HasValue ceSpec ceForm := by
  refine ⟨.integer 5, ?_⟩
  unfold isInRoot
  rw [show ceSpec.fuel = Nat.succ 9 from rfl]
  rw [belongs.eq_13 ceSpec [] ceForm 9 (.integer 5)
    (by simp [ceForm]) (by simp [ceForm]) (by simp [ceForm])
    (by simp [ceForm]) (by simp [ceForm]) (by simp [ceForm])
    (by simp [ceForm]) (by simp [ceForm]) (by simp [ceForm])
    (by simp [ceForm]) (by simp [ceForm])]
  rw [show ceForm.kind.takes (.integer 5) = true from rfl]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, Pure.pure,
    Except.pure]
  rw [show (9 : Nat) = 1 + 8 from rfl, ceForm_permits_aux 1 5]
  dsimp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, Pure.pure,
    Except.pure]
  have h10 : permits ceSpec (1 + 8).succ [] ceForm (.integer 5) = .ok ⟨true, true, false⟩ :=
    ceForm_permits_aux 2 5
  rw [h10]
  rfl

/-- Counterexample to `Crypto.Asn1.samples_are_enough` on `b48a879e` (missing `.type` field case
in `Crypto.Asn1.numbersInTable`, `Constraints.lean:286-308`). -/
theorem not_samples_are_enough :
    ¬ ∀ (spec : Spec) (own : Form) (named : List (String × Int)) (all : List Val),
        own.kind = .integer named → own.samples? spec = some all →
        ∀ (n : Int) (answer : Answer),
          permits spec spec.fuel [] own (.integer n) = .ok answer →
          ∃ one ∈ all, permits spec spec.fuel [] own one = .ok answer := by
  intro h
  obtain ⟨one, hmem, hperm⟩ := h ceSpec ceForm [] [.integer 0] ceForm_kind ceForm_samples 5
    ⟨true, true, false⟩ ceForm_permits_five
  simp only [List.mem_singleton] at hmem
  subst hmem
  rw [ceForm_permits_zero] at hperm
  cases hperm

/-- Counterexample to `Crypto.Asn1.not_hasValue_of_isEmptyType` on `b48a879e` (same
`Crypto.Asn1.numbersInTable` omission via `Form.samples?`). -/
theorem not_not_hasValue_of_isEmptyType :
    ¬ ∀ (spec : Spec) (own : Form),
        isEmptyType spec own = true → ¬HasValue spec own := by
  intro h
  exact h ceSpec ceForm ceForm_isEmptyType ceForm_hasValue

end Crypto.Asn1
