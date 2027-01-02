import Ecma.Machine.Addresses.Garbage

/-!
# Each primitive goes no further than what it has

`run_gives`: whatever a primitive gives was in its operands, or can be got to from there, or is new (spec 013 FR5).
-/

namespace Ecma.Machine.Addresses.Reach

open Ecma Ecma.Machine

variable {M : Model} {G : Reach M} {σ : M.Store} {E : Env M}

theorem errorWith_gives {ctor : Name} {data : Value M} (hσ : G.Good σ) (hE : G.Around σ E) (hd : G.In σ data) : G.Gives σ (Machine.Prim.errorWith E ctor data σ) := by
  unfold Machine.Prim.errorWith; gives

set_option hygiene false in
/-- A theorem for each of these. -/
local macro "each" ids:ident* : command => do
  let cmds ← ids.mapM fun id => do
    let f := Lean.mkIdentFrom id (`Ecma.Machine.Prim ++ id.getId)
    let name := Lean.mkIdentFrom id (id.getId.appendAfter "_gives")
    `(command| @[grind ←] theorem $name {args : List (Value M)} (hσ : G.Good σ) (hE : G.Around σ E) (ha : G.In σ args) : G.Gives σ ($f E args σ) := by unfold $f; gives)
  return ⟨Lean.mkNullNode cmds⟩

each
  abs activeFunction add agentRecord allButLast allCodePoints allCodeUnits anyEmptyCell approximate approximatePower asciiLowercase attributeValue base64 bitAnd bitOr bitString32
  bitXor boundValue byteCount bytesAt bytesOfBase64 canonicalPropertyValue characterIndex characterRange charactersWithProperty charSet charSetDifference charSetElements
  charSetIntersection charSetUnion childOf children clamp closest closestDigits closestInteger codePoint codePointCount codePointCountExcluding codePoints codeUnitAt codeUnits
  codeUnitsAsCodePoints complement32 convert copy covered currentRealm cycle dateTimeString digits div drop elementsWithProperty emptyNode enclosing escapedPattern
  evaluatedNode executionContexts extraWordCharacters first floatFromBytes floatToBytes floor globalProperties goalSymbol implementationChoice indexOf indirection
  integersFromTo integerToBytes integral intrinsicNamed itemsIn join last leadingOnes leadingZeros legacyFunctionsAndLabelled listConcat listLength listOf listSeparator
  localeCompare longestPrefix lowercaseHex max min modulo monthStart mul nativeFunctionSource neg newCodeContext newContext newDataBlock
  newPrivateName newRecord newSymbol nodesIn normalize numberOf numericValue occurrences ofBitString32 onlyCharacter onlyElement ownArrayIndexKeys ownProperty
  ownStringKeys ownSymbolKeys parent parseDate pi pow propertyDescriptor propertyName radixDigitsEnd radixString realFunction replaceAll replicate reverse roundDownDigits
  roundUpDigits runningContext secondContext seenAsCaller shiftLeft32 shiftLeftBigInt shiftRightSigned32 shiftRightZero32 shortestDecimal shortestDigits signedFromBytes
  simpleCaseFolding singleCharacters slotsOf sortedBy sortedStrings sourceText stringConcat stringLength stringsByLength sub substring substringFrom sumOfSquares symbolRegistry
  tableValue take toBigInt toExtendedMath toLowercase toMath toNumber topScriptContext toString toUppercase trim truncate unfoldedCodePoints unsignedFromBytes uppercaseHex
  utf8Decode utf8Encode yearOfTime

section
variable {args : List (Value M)} (hσ : G.Good σ) (hE : G.Around σ E) (ha : G.In σ args)
include hσ ha

omit ha in
@[grind ←] theorem newError_gives (hE : G.Around σ E) : G.Gives σ (Machine.Prim.newError E args σ) := by
  unfold Machine.Prim.newError
  split
  · exact errorWith_gives hσ hE (by rw [in_undefined]; trivial)
  · exact ⟨hσ, .refl σ⟩

@[grind ←] theorem newObject_gives : G.Gives σ (Machine.Prim.newObject E args σ) := by
  unfold Machine.Prim.newObject
  split
  · split
    · next fs h =>
      have h := alloc_goes (G := G) (k := n%"Object") hσ (slots_in h) (slots_fits h)
      exact ⟨h.1.1, h.1.2, by rw [in_obj]; exact h.2⟩
    · exact ⟨hσ, .refl σ⟩
  · exact ⟨hσ, .refl σ⟩

omit ha in
@[grind ←] theorem integerInRadix_gives : G.Gives σ (Machine.Prim.integerInRadix E args σ) := by
  unfold Machine.Prim.integerInRadix
  split
  · simp only
    split
    · grind
    · exact ⟨hσ, .refl σ⟩
  · exact ⟨hσ, .refl σ⟩

omit ha in
@[grind ←] theorem newSharedDataBlock_gives : G.Gives σ (Machine.Prim.newSharedDataBlock E args σ) := by
  unfold Machine.Prim.newSharedDataBlock
  have h := newBlock_gives (G := G) (kind := n%"Shared Data Block") (args := args) hσ
  split
  · next r τ hb =>
    rw [hb] at h
    obtain ⟨hτ, hl, hr⟩ := h
    rw [in_record] at hr
    have h₁ := alloc_goes (G := G) (k := n%"List") (fs := []) hτ (by rw [in_nil]; trivial)
    have h₂ := setElems_goes (G := G) (vs := List.replicate (M.length (M.alloc τ n%"List" []).2 r) (.rest [])) h₁.1.1 h₁.2
      (in_replicate (by rw [in_rest, in_nil]; trivial))
    have h₃ := setField_goes (G := G) (f := n%"Writes") (v := .list (M.alloc τ n%"List" []).1) h₂.1 (h₂.2.has (h₁.1.2.has hr)) (by rw [in_listRef]; exact h₂.2.has h₁.2)
    have later := (h₁.1.2.trans h₂.2).trans h₃.2
    exact ⟨h₃.1, hl.trans later, by rw [in_record]; exact later.has hr⟩
  · exact h

omit ha in
@[grind ←] theorem timeZoneName_gives : G.Gives σ (Machine.Prim.timeZoneName E args σ) := by
  unfold Machine.Prim.timeZoneName
  split
  · split
    · next v τ h => exact G.answers hσ (by simp [Holds.refs]) h
    · exact ⟨hσ, .refl σ⟩
    · grind
  · exact ⟨hσ, .refl σ⟩

@[grind ←] theorem asked_gives {x : Name} : G.Gives σ (Machine.Prim.asked x E args σ) := by
  unfold Machine.Prim.asked
  split
  · next v τ h => exact G.answers hσ ha h
  · exact ⟨hσ, .refl σ⟩
  · exact ⟨hσ, .refl σ⟩

omit ha in
@[grind ←] theorem notYet_gives {x : Name} : G.Gives σ (Machine.Prim.notYet x E args σ) := ⟨hσ, .refl σ⟩

omit ha in
@[grind ←] theorem lowered_gives : G.Gives σ (Machine.Prim.lowered E args σ) := ⟨hσ, .refl σ⟩

@[grind ←] theorem newBuiltinFunction_gives : G.Gives σ (Machine.Prim.newBuiltinFunction E args σ) := by
  unfold Machine.Prim.newBuiltinFunction
  split
  · next behaviour r =>
    rw [in_cons] at ha
    split
    · next fs h =>
      have method (m : Name) : ∀ is, Machine.Prim.methodOf E n%"built-in function object" m ≠ .record is := fun is hm => by
        unfold Machine.Prim.methodOf at hm; (repeat' split at hm) <;> cases hm
      have hc : ∀ ms : List (Name × Value M), (∀ p ∈ ms, ∃ m, p = (m, Machine.Prim.methodOf E n%"built-in function object" m)) →
          G.Gives σ (match Machine.Prim.createObject (fs ++ (n%"Behaviour", behaviour) :: ms) σ with | (o, σ) => (.ok (.obj o) σ : Res M (Value M))) := fun ms hm => by
        have h := createObject_goes (G := G) (fields := fs ++ (n%"Behaviour", behaviour) :: ms) hσ
          (by rw [in_append, in_cons, in_field]; exact ⟨slots_in h, ha.1, in_list.2 fun p hp => by obtain ⟨m, rfl⟩ := hm p hp; rw [in_field]; exact methodOf_in⟩)
          (by rw [fits_append, fits_cons]; exact ⟨slots_fits h, fun h => absurd h (by decide), fun p hp _ is hv => by obtain ⟨m, rfl⟩ := hm p hp; exact absurd hv (method m is)⟩)
        exact ⟨h.1.1, h.1.2, by rw [in_obj]; exact h.2⟩
      split <;> exact hc _ (by simp)
    · exact ⟨hσ, .refl σ⟩
  · exact ⟨hσ, .refl σ⟩

include hE in
/-- The slot that a wrapper object has its value in is named in the step. -/
theorem newWrapper_gives (hn : ∀ x v, args ≠ [x, .enum n%"Intrinsics", v]) : G.Gives σ (Machine.Prim.newWrapper E args σ) := by
  unfold Machine.Prim.newWrapper
  split
  · next ctor slot v =>
    rw [in_cons, in_cons, in_cons] at ha
    split
    · next proto hp =>
      have h := createObject_goes (G := G) (fields := [(n%"Prototype", proto), (n%"Extensible", .bool true), (slot, v)]) hσ
        (by rw [in_cons, in_cons, in_cons, in_nil, in_field, in_field, in_field, in_bool]; exact ⟨intrinsic_in hσ hE hp, trivial, ha.2.2.1, trivial⟩)
        (by rw [fits_cons, fits_cons, fits_cons, fits_nil]
            exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd (by rw [h]) (hn (.enum ctor) v), trivial⟩)
      exact ⟨h.1.1, h.1.2, by rw [in_obj]; exact h.2⟩
    · exact ⟨hσ, .refl σ⟩
  · exact ⟨hσ, .refl σ⟩

/-- A component of an execution context has a name that is written in the step. -/
theorem component_gives (hn : ∀ r f, args = [.record r, .enum f] → G.V.hides f = false) : G.Gives σ (Machine.Prim.component E args σ) := by
  unfold Machine.Prim.component
  split
  · next c f =>
    rw [in_cons, in_record] at ha
    exact fieldOf_gives hσ ha.1 (hn c f rfl)
  · exact ⟨hσ, .refl σ⟩

/-- Primitives that a step has to be looked at for by itself: they read a field whose name only the run knows, or all of them, or look for garbage. -/
def readsAny : Notation.Prim → Bool
  | .fieldNamed | .entries | .garbage => true
  | _ => false

/-- Those that get the name of a field as an operand. -/
def takesName : Notation.Prim → Bool
  | .component | .newWrapper => true
  | _ => false

/-- What a step may not ask of a primitive that gets the name of a field as an operand. -/
def Names (hides : Name → Bool) (p : Notation.Prim) (args : List (Value M)) : Prop :=
  (p = .component → ∀ r f, args = [.record r, .enum f] → hides f = false) ∧ (p = .newWrapper → ∀ x v, args ≠ [x, .enum n%"Intrinsics", v])

omit hσ ha in
theorem names_of {p : Notation.Prim} {hides : Name → Bool} (h : takesName p = false) : Names hides p args := ⟨fun e => (by rw [e] at h; cases h), fun e => (by rw [e] at h; cases h)⟩

include hE in
/-- spec 013 FR5: what a primitive gives comes from its operands. -/
theorem run_gives (p : Notation.Prim) (hp : readsAny p = false) (hn : Names G.V.hides p args) : G.Gives σ (Machine.Prim.run p E args σ) := by
  cases p <;> first
    | (cases hp; done)
    | (unfold Machine.Prim.run; exact component_gives hσ ha (hn.1 rfl))
    | (unfold Machine.Prim.run; exact newWrapper_gives hσ hE ha (hn.2 rfl))
    | (unfold Machine.Prim.run; grind)

end

end Ecma.Machine.Addresses.Reach
