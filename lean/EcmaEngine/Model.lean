import EcmaEngine.BigIntRoom
import EcmaEngine.Binary64.DigitsCorrect
import EcmaEngine.Binary64.Laws
import EcmaEngine.Binary64.Power
import EcmaEngine.Binary64.Sqrt
import EcmaEngine.Calendars.Dates
import EcmaEngine.Profile
import EcmaEngine.Store
import EcmaEngine.Unicode.Database
import EcmaEngine.Unicode.Collation
import EcmaEngine.V8.Dates
import EcmaEngine.V8.Fdlibm
import EcmaEngine.V8.Power

/-!
# The exact model

The concrete model of L0 (spec 011 FR3, spec 012): exact Numbers, integers for BigInts, packed code units for
Strings, and the store of cells. `EcmaEngine.laws` proves every law of `Ecma.Laws` for it.
-/

namespace EcmaEngine

open Ecma

/-- The carriers and operations of the exact model, for an implementation's answers. -/
@[reducible] def ops (p : Profile) : Ops where
  toSorts := sorts
  numView := Binary64.view
  numIs := Binary64.same
  numNaN := .nan
  numNegZero := .zero true
  numOf := Binary64.ofMath
  numMath := Binary64.toMath
  numNeg := Binary64.neg
  numAdd := Binary64.add
  numMul := Binary64.mul
  numDiv := Binary64.div
  numSqrt := Binary64.sqrt
  numLt := Binary64.lt
  numDigits := Binary64.digits
  bigIs := fun (a b : Int) => decide (a = b)
  bigOf := fun n => n
  bigInt := fun n => n
  strUnits := Text.units
  strOfUnits := Text.ofUnits
  strLit := Text.ofLiteral
  strIs := strSame
  strLength := Text.length
  strUnit := Text.unit?
  strConcat := Text.append
  strSub := Text.sub
  Store := Store
  empty := .of (n := 0) (.of .leaf)
  alloc := Store.alloc
  kind := Store.kind
  field := Store.field
  fields := Store.fields
  setField := Store.setField
  setFields := Store.setFields
  elems := fun σ r => (σ.elems r).toList
  length := fun σ r => (σ.elems r).size
  elem := fun σ r i => (σ.elems r).get? i
  setElems := Store.setElems
  extend := Store.extend
  setElem := Store.setElem
  push := Store.push
  removeFirst := Store.removeFirst
  locate := Store.locate
  characters := Store.characters
  prop := fun σ r k => (σ.props r).get? k
  propKeys := fun σ r => (σ.props r).toList.map Prod.fst
  props := fun σ r => (σ.props r).toList
  setProp := Store.setProp
  setProps := Store.setProps
  removeProp := Store.removeProp
  binding := fun σ r n => (σ.bindings r).get? n
  setBinding := Store.setBinding
  removeBinding := Store.removeBinding
  bindings := fun σ r => (σ.bindings r).toList
  suspended := Store.suspended
  setSuspended := Store.setSuspended
  forget := Store.forget
  unicode := Unicode.database
  limits := p.limits
  hasRoom := fun op x y => match p.operatorRoom, op with
    | .ofResult, _ => true
    | _, .sum => BigIntRoom.sum (p.limits.bigIntBits / 64) x y
    | _, .product => BigIntRoom.product (p.limits.bigIntBits / 64) x.natAbs y.natAbs
    | .v8, .power => BigIntRoom.powerV8 (p.limits.bigIntBits / 64) x.natAbs y.natAbs
    | .spidermonkey, .power => BigIntRoom.powerSpiderMonkey (p.limits.bigIntBits / 64) x.natAbs y.natAbs
  annexB := p.annexB
  has := fun x => p.corrections.any (Nat.beq x)
  seenAsCaller := p.callers.of
  keepsPrefix := p.nativeTexts.keepsPrefix
  nativeText := p.nativeTexts.text
  hasNativeSyntax := p.nativeTexts == .standard
  approximatePower := match p.mathFunctions with
    | .v8 => fun x y => some (V8.power x y)
    | .unknown => Binary64.power
  approximate := fun f given _ => match p.mathFunctions with
    | .v8 => V8.Fdlibm.mathFunction f given
    | .unknown => none
  otherDate := fun s => match p.otherDates with
    | .v8 => some (V8.dateOf Unicode.database.spaceSeparators s.units)
    | .unknown => none
  dayLimits := p.dayLimits
  localeCompare := fun s t => Unicode.compareAscii s.units t.units
  utcName := p.utcName
  implementation := Calendars.answer

/-! ## The laws -/

variable (p : Profile)

/-- What the exact store says about an address, from its cell. -/
def contentsOf : Option Cell → Contents sorts
  | none => .none sorts
  | some c =>
    { kind := some c.kind
      fields := c.fields
      elems := (Row.mk c.before c.last).toList
      prop := fun k => c.props.get? k
      propKeys := c.props.toList.map Prod.fst
      binding := fun n => c.bindings.get? n
      suspended := c.suspended }

theorem contents_eq (σ : Store) (r : Ref) :
    (ops p).contents σ r = contentsOf (σ.cell? r) := by
  unfold Ops.contents
  simp only [Store.kind, Store.fields, Store.elems, Store.props, Store.bindings, Store.suspended]
  cases σ.cell? r <;> rfl

/-- A change of a cell changes the contents of its address only. -/
theorem changed_of_cell {f : Cell → Cell} {σ : Store} {r : Ref} {c' : Contents sorts}
    (hk : (ops p).kind σ r ≠ none)
    (h : ∀ c, σ.cell? r = some c → contentsOf (some (f c)) = c') :
    (ops p).Changed σ (σ.change f r) r c' := by
  intro r'
  rw [contents_eq, contents_eq, Store.cell?_change]
  split
  · next hr =>
    subst hr
    cases hc : σ.cell? r' with
    | none =>
      exfalso
      apply hk
      show Store.kind σ r' = none
      unfold Store.kind
      rw [hc]
    | some c => exact h c hc
  · rfl

/-- There is no cell to change where nothing was created. -/
theorem same_of_none {f : Cell → Cell} {σ : Store} {r : Ref} (h : (ops p).kind σ r = none) : (ops p).Same σ (σ.change f r) := by
  intro r'
  rw [contents_eq, contents_eq, Store.cell?_change]
  split
  · next hr =>
    subst hr
    cases hc : σ.cell? r' with
    | none => rfl
    | some c =>
      have h : (match σ.cell? r' with | some c => some c.kind | none => none) = none := h
      rw [hc] at h; cases h
  · rfl

theorem keyIs_eq : (ops p).keyIs = keySame := by
  funext a b
  cases a <;> cases b <;> rfl

/-- spec 011 FR3, spec 012 FR2: the exact model satisfies every law. -/
theorem laws : Laws (ops p) where
  numView_finite _ _ h := Binary64.numView_finite h
  numIs_iff := Binary64.same_iff
  numView_inj _ _ := Binary64.view_inj
  numView_nan := rfl
  numView_negZero := rfl
  numView_of _ _ h := Binary64.view_ofMath h
  numView_of_inf := ⟨rfl, rfl⟩
  numMath_eq := Binary64.toMath_eq
  numView_neg := Binary64.view_neg
  numView_add := Binary64.view_add
  numView_mul := Binary64.view_mul
  numView_div := Binary64.view_div
  numView_sqrt _ _ := Binary64.view_sqrt
  numLt_iff := Binary64.view_lt
  numDigits_shortest _ _ _ := Binary64.digits_spec
  bigInt_of _ := rfl
  bigIs_iff (a b : Int) := show decide (a = b) = true ↔ a = b from decide_eq_true_iff
  strUnits_lt := Text.units_lt
  strUnits_of := Text.units_ofUnits
  strUnits_lit := Text.units_ofLiteral
  strUnits_inj _ _ := Text.units_inj.1
  strIs_iff s t := (strSame_iff s t).trans Text.units_inj.symm
  strLength_eq s := (Text.length_units s).symm
  strUnit_eq := Text.unit?_eq
  strUnits_concat := Text.units_append
  strUnits_sub := Text.units_sub
  contents_empty r := by
    rw [contents_eq]
    rw [show (ops p).empty.cell? r = none from Memory.get?_none _ (Nat.zero_le _)]
    rfl
  contents_none σ r h := by
    rw [contents_eq]
    have h : (match σ.cell? r with | some c => some c.kind | none => none) = none := h
    cases hc : σ.cell? r with
    | none => rfl
    | some c => rw [hc] at h; cases h
  alloc_new σ k fs := by
    rw [contents_eq]
    show contentsOf (σ.cell? (σ.add _).1) = _
    rw [Store.cell?_new]
    rfl
  alloc_contents σ k fs r := by
    rw [contents_eq, contents_eq]
    show contentsOf ((σ.add { kind := k, fields := present fs }).2.cell? r) =
      if r = σ.size then _ else _
    rw [Store.cell?_add]
    split <;> rfl
  fields_eq σ r f := by
    show Store.field σ r f = (find? f (σ.fields r)).getD .absent
    unfold Store.field
    cases find? f (σ.fields r) <;> rfl
  setField_eq σ r f v hk := changed_of_cell p hk fun c hc => by
    have : (ops p).fields σ r = c.fields := by
      show σ.fields r = _
      unfold Store.fields
      rw [hc]
    rw [contents_eq, hc, this]
    rfl
  setFields_eq := Store.setFields_eq
  length_eq _ _ := (Row.length_toList _).symm
  elem_eq _ _ _ := Row.get?_eq ..
  setElems_eq σ r vs hk := changed_of_cell p hk fun c hc => by
    rw [contents_eq, hc]
    show ({ contentsOf (some c) with elems := (Row.ofList vs).toList } : Contents sorts) = _
    rw [Row.toList_ofList]
  extend_eq σ r other vs hk := changed_of_cell p hk fun c hc => by
    rw [contents_eq, hc]
    show ({ contentsOf (some c) with elems := ((σ.elems other).pushAll vs).toList } : Contents sorts) = _
    rw [Row.toList_pushAll]
  setElem_eq σ r i v hk := changed_of_cell p hk fun c hc => by
    rw [contents_eq, hc]
    have : (ops p).elems σ r = c.elems.toList := by
      show (σ.elems r).toList = _
      unfold Store.elems
      rw [hc]
    rw [this, ← Row.toList_set]; rfl
  push_eq σ r v hk := changed_of_cell p hk fun c hc => by
    rw [contents_eq, hc]
    have : (ops p).elems σ r = c.elems.toList := by
      show (σ.elems r).toList = _
      unfold Store.elems
      rw [hc]
    rw [this, ← Row.toList_push]; rfl
  removeFirst_eq σ r hk := changed_of_cell p hk fun c hc => by
    rw [contents_eq, hc]
    have : (ops p).elems σ r = c.elems.toList := by
      show (σ.elems r).toList = _
      unfold Store.elems
      rw [hc]
    rw [this, ← Row.toList_removeFirst]; rfl
  props_spec σ r k a h := exists_of_lookup (((σ.props r).get?_eq k).symm.trans h)
  prop_isSome σ r k := by
    rw [keyIs_eq]
    exact (congrArg _ ((σ.props r).get?_eq k)).trans (isSome_lookup ..)
  setProp_eq σ r k a hk := changed_of_cell p hk fun c hc => by
    have h : σ.props r = c.props := by unfold Store.props; rw [hc]
    rw [contents_eq, hc, keyIs_eq]
    unfold contentsOf
    simp only [Contents.mk.injEq, true_and, and_true]
    refine ⟨?_, ?_⟩
    · funext k'
      show (c.props.set k a).get? k' = if keySame k' k = true then some a else (σ.props r).get? k'
      rw [h, Pairs.get?_eq, Pairs.get?_eq, Pairs.toList_set]
      exact lookup_write key_lawful ..
    · show (c.props.set k a).toList.map Prod.fst = if ((σ.props r).toList.map Prod.fst).any (keySame k) then (σ.props r).toList.map Prod.fst
        else (σ.props r).toList.map Prod.fst ++ [k]
      rw [h, Pairs.toList_set]
      exact keys_write ..
  setProps_eq := Store.setProps_eq
  removeProp_eq σ r k hk := changed_of_cell p hk fun c hc => by
    have h : σ.props r = c.props := by unfold Store.props; rw [hc]
    rw [contents_eq, hc, keyIs_eq]
    unfold contentsOf
    simp only [Contents.mk.injEq, true_and, and_true]
    refine ⟨?_, ?_⟩
    · funext k'
      show (c.props.remove k).get? k' = if keySame k' k = true then none else (σ.props r).get? k'
      rw [h, Pairs.get?_eq, Pairs.get?_eq, Pairs.toList_remove]
      exact lookup_erase key_lawful ..
    · show (c.props.remove k).toList.map Prod.fst = ((σ.props r).toList.map Prod.fst).filter fun k' => !keySame k' k
      rw [h, Pairs.toList_remove]
      exact keys_erase ..
  setBinding_eq σ r n b hk := changed_of_cell p hk fun c hc => by
    have h : σ.bindings r = c.bindings := by unfold Store.bindings; rw [hc]
    rw [contents_eq, hc]
    unfold contentsOf
    simp only [Contents.mk.injEq, true_and, and_true]
    funext n'
    show (c.bindings.set n b).get? n' = if strSame n' n = true then some b else (σ.bindings r).get? n'
    rw [h, Pairs.get?_eq, Pairs.get?_eq, Pairs.toList_set]
    exact lookup_write str_lawful ..
  removeBinding_eq σ r n hk := changed_of_cell p hk fun c hc => by
    have h : σ.bindings r = c.bindings := by unfold Store.bindings; rw [hc]
    rw [contents_eq, hc]
    unfold contentsOf
    simp only [Contents.mk.injEq, true_and, and_true]
    funext n'
    show (c.bindings.remove n).get? n' = if strSame n' n = true then none else (σ.bindings r).get? n'
    rw [h, Pairs.get?_eq, Pairs.get?_eq, Pairs.toList_remove]
    exact lookup_erase str_lawful ..
  bindings_spec σ r n b h := exists_of_lookup (((σ.bindings r).get?_eq n).symm.trans h)
  setSuspended_eq σ r fs hk := changed_of_cell p hk fun c hc => by
    rw [contents_eq, hc]; rfl
  written_nowhere _ _ h := ⟨fun _ _ => same_of_none p h, fun _ => same_of_none p h, fun _ _ => same_of_none p h, fun _ _ => same_of_none p h, fun _ => same_of_none p h, same_of_none p h,
    fun _ _ => same_of_none p h, fun _ => same_of_none p h, fun _ _ => same_of_none p h, fun _ => same_of_none p h, fun _ => same_of_none p h⟩
  forget_eq _ _ _ _ roots h := Store.forget_eq h roots
  mem_foldSources := Unicode.mem_foldSources
  mem_upperSources _ _ := Unicode.mem_upperSources
  folded_iff := Unicode.folded_iff

/-- The exact model, with an implementation's answers where ECMA-262 leaves a choice. -/
def model (p : Profile) : Model := { ops p with laws := laws p }

/-! Configurations with this model can be compared (spec 011 FR13). -/

instance (p : Profile) : DecidableEq (model p).Number := inferInstanceAs (DecidableEq Binary64)
instance (p : Profile) : DecidableEq (model p).BigInt := inferInstanceAs (DecidableEq Int)
instance (p : Profile) : DecidableEq (model p).Str := inferInstanceAs (DecidableEq Text)
instance (p : Profile) : DecidableEq (model p).Store := inferInstanceAs (DecidableEq Store)

end EcmaEngine
