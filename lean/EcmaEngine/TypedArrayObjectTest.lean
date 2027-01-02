import EcmaEngine.ArrayObjectTest

/-!
# What the calls of a TypedArray return over time (§6.1.7.3, §10.4.5)

The elements of a TypedArray are in its buffer, and they come and go with it. `typed_arrays_keep` is `Setting.program_keeps` for TypedArrays, for ES2026 itself and for it with Annex B. It asks of the
parser what String objects ask of it (`EcmaEngine.StringObjectTest`); `Run.NumericKeysTest` has the theorem for the parser that runs.

It leaves out the TypedArrays on a SharedArrayBuffer that can grow: how long such a buffer is, a read of shared memory says (§25.1.3.2), and that need not see what another agent has written last.

Two programs call each essential internal method of a TypedArray, three times. The first one has a fixed length: it is asked as it is, when it can't be extended any more, and when its buffer is
detached. The second one has the length of its buffer: it can't be made one that can't be extended, and is asked with two elements, with one and with three. What changes the buffer runs while an
element gets its value, for that is an object whose `valueOf` is `ArrayBuffer.prototype.transfer` or `ArrayBuffer.prototype.resize`. `tests/profiles/internal-methods-of-a-typed-array.js` asks three
engines the same. Last come texts with one wrong step (spec 005 FR13).
-/

namespace EcmaEngine.TypedArrayObjectTest

open Ecma Ecma.Machine Ecma.Invariants EcmaEngine.Invariants EcmaEngine.ShortcutCorrect EcmaEngine.ShortcutCorrect.Keys KernelTest Ecma.Terms
open EcmaEngine.OrdinaryTest (M o key one two descriptor call seenIn seen_keeps at' trail brokenBy changed putting asked answers)
open EcmaEngine.StringObjectTest (digitsParser digits_are_read keys_adding)

/-- spec 010 FR12 (§6.1.7.3, §10.4.5): **in every run, the calls of a TypedArray keep the rules for the essential internal methods**, whatever happens to its buffer: that it is detached, and that it
gets longer or shorter. `IsTypedArray` says which ones these are: all that are complete, but for those on a SharedArrayBuffer that can grow. That is so for ES2026 and for it with Annex B, with every
parser that reads decimal digits as their number (`ReadsLiterals`), in every model that has room for the text of an index, and with every host that does nothing to objects that the rules forbid. -/
theorem typed_arrays_keep {text : Notation.Program} (fit : IsFit text) {parser : ParserOps} (reads : ReadsLiterals (lower text parser).plain) {M : Ecma.Model} (bits : 64 ≤ M.limits.bigIntBits)
    (room : 21 ≤ M.limits.stringLength) {H : HostOps M} (ha : Additions.Answers M) (hh : HostKeeps (lower text parser).plain H) {at_ : Nat → Config M H} {last : Nat} {o : Ref} {main : AlgId}
    {args : List (Value M)} {h : H.State} (hs : start (lower text parser).plain H main args h = .ok (at_ 0)) (hn : (isOnlyNamed main || isOfItsObject main) = false) (hr : IsRun (lower text parser).plain H at_ last)
    (calls : List (Seen (lower text parser).plain at_ o)) (order : (calls.map (·.ends)).Pairwise (· < ·)) (hlast : ∀ c ∈ calls, c.ends ≤ last)
    (typed : ∀ c ∈ calls, (∀ c' ∈ calls, c.begins ≤ c'.begins) → IsTypedArray (lower text parser).plain (at_ c.begins).store o) : ∀ r ∈ rules .undefined (fun _ _ => false), keeps r (history calls) = true :=
  (fit.setting ha hh).program_keeps hs hn hr calls order hlast fun c hc h => fit.typed_array reads bits room (typed c hc h)

/-! ## The programs -/

/-- The buffer, and the objects that change it when they are made a Number, in the locals of the main algorithms. -/
def buffer : Exp := .var 3
def zero : Exp := .lit (.number (.rational 0 1))
def true_ : Exp := .lit (.bool true)
def false_ : Exp := .lit (.bool false)

/-- As `EcmaEngine.OrdinaryTest.callEach`, with four keys that are Numbers. -/
def callEach : List Instr := [
  call n%"IsExtensible" [], call n%"GetPrototypeOf" [], call n%"SetPrototypeOf" [.var 2], call n%"GetPrototypeOf" [],
  call n%"GetOwnProperty" [key u%"0"], call n%"GetOwnProperty" [key u%"1"], call n%"GetOwnProperty" [key u%"2"], call n%"GetOwnProperty" [key u%"-0"], call n%"GetOwnProperty" [key u%"constant"],
  call n%"GetOwnProperty" [key u%"variable"], call n%"GetOwnProperty" [key u%"missing"],
  call n%"DefineOwnProperty" [key u%"0", descriptor [n%"Value"] [one]], call n%"DefineOwnProperty" [key u%"0", descriptor [n%"Value", n%"Configurable"] [two, false_]],
  call n%"DefineOwnProperty" [key u%"1", descriptor [n%"Enumerable", n%"Writable"] [true_, true_]], call n%"DefineOwnProperty" [key u%"2", descriptor [n%"Value", n%"Configurable"] [one, true_]],
  call n%"DefineOwnProperty" [key u%"constant", descriptor [n%"Value"] [one]], call n%"DefineOwnProperty" [key u%"constant", descriptor [n%"Value"] [two]],
  call n%"HasProperty" [key u%"1"], call n%"HasProperty" [key u%"2"], call n%"HasProperty" [key u%"constant"],
  call n%"Get" [key u%"0", o], call n%"Get" [key u%"2", o], call n%"Get" [key u%"constant", o], call n%"Get" [key u%"variable", o],
  call n%"Set" [key u%"0", two, o], call n%"Set" [key u%"2", two, o], call n%"Set" [key u%"constant", two, o], call n%"Set" [key u%"variable", two, o], call n%"GetOwnProperty" [key u%"variable"],
  call n%"Delete" [key u%"0"], call n%"Delete" [key u%"2"], call n%"Delete" [key u%"constant"], call n%"Delete" [key u%"missing"], call n%"OwnPropertyKeys" [], call n%"PreventExtensions" []]

/-- What both begin with: a realm, whose intrinsics they call, and an object for a prototype. -/
def begin : List Instr := [.call 1 (.alg n%"InitializeHostDefinedRealm") [], .call 2 (.alg n%"OrdinaryObjectCreate") [.lit .null]]

/-- `new Uint8Array(buffer)` without a prototype, and two properties that it gets, a constant and a variable. -/
def makeArray : List Instr := [
  .mustBeNormal 3 buffer, .call 0 (.alg n%"Construct") [.lit (.intrinsic n%"Uint8Array"), .list [buffer]], .mustBeNormal 0 (.var 0), call n%"SetPrototypeOf" [.lit .null],
  call n%"DefineOwnProperty" [key u%"constant", descriptor [n%"Value", n%"Writable", n%"Enumerable", n%"Configurable"] [one, false_, true_, false_]],
  call n%"DefineOwnProperty" [key u%"variable", descriptor [n%"Value", n%"Writable", n%"Enumerable", n%"Configurable"] [one, true_, true_, false_]]]

/-- The object in the local `x` gets the function `method` of `of` under a name, with its *this* value and its arguments bound (§10.4.1.3). -/
def giveMethod (x : Nat) (name : Utf16) (of : Exp) (method : Utf16) (this : Exp) (args : List Exp) : List Instr := [
  .call 4 (.alg n%"Get") [of, key method], .mustBeNormal 4 (.var 4), .call 4 (.alg n%"BoundFunctionCreate") [.var 4, this, .list args], .mustBeNormal 4 (.var 4),
  .call 1 (.alg n%"CreateDataProperty") [.var x, key name, .var 4]]

def mainOf (id : AlgId) (code : List Instr) : Proc where
  id
  size := 7
  onLimit := .passes
  code := ⟨(code ++ [Instr.ret one]).map fun i => ⟨0, i⟩⟩

/-- A TypedArray on a buffer with two bytes. The value that detaches it is an object whose `valueOf` is `transfer`, which returns another buffer, and whose `toString` returns *true*. -/
def main : Proc := mainOf n%"The main algorithm of a test that calls the internal methods of a TypedArray with a fixed length" (begin ++ [
    .call 3 (.alg n%"Construct") [.lit (.intrinsic n%"ArrayBuffer"), .list [two]]] ++ makeArray ++ [.call 5 (.alg n%"OrdinaryObjectCreate") [.lit .null]] ++
  giveMethod 5 u%"valueOf" (.lit (.intrinsic n%"ArrayBuffer.prototype")) u%"transfer" buffer [] ++ giveMethod 5 u%"toString" (.lit (.intrinsic n%"Reflect")) u%"isExtensible" (.lit .undefined) [.var 2] ++
  callEach ++ callEach ++ [call n%"DefineOwnProperty" [key u%"1", descriptor [n%"Value"] [.var 5]]] ++ callEach)

/-- A TypedArray that is as long as its buffer, which has two bytes of at most four. `resize` returns *undefined*, which is *NaN*. -/
def tracking : Proc := mainOf n%"The main algorithm of a test that calls the internal methods of a TypedArray as long as its buffer" (begin ++ [
    .call 6 (.alg n%"OrdinaryObjectCreate") [.lit .null], .call 1 (.alg n%"CreateDataProperty") [.var 6, key u%"maxByteLength", .lit (.number (.rational 4 1))],
    .call 3 (.alg n%"Construct") [.lit (.intrinsic n%"ArrayBuffer"), .list [two, .var 6]]] ++ makeArray ++
  [.call 5 (.alg n%"OrdinaryObjectCreate") [.lit .null]] ++ giveMethod 5 u%"valueOf" (.lit (.intrinsic n%"ArrayBuffer.prototype")) u%"resize" buffer [one] ++
  [.call 6 (.alg n%"OrdinaryObjectCreate") [.lit .null]] ++ giveMethod 6 u%"valueOf" (.lit (.intrinsic n%"ArrayBuffer.prototype")) u%"resize" buffer [.lit (.number (.rational 3 1))] ++
  callEach ++ [call n%"Set" [key u%"1", .var 5, o]] ++ callEach ++ [call n%"DefineOwnProperty" [key u%"0", descriptor [n%"Value"] [.var 6]]] ++ callEach)

def program (main : Proc) : Machine.Program := adding main (es2026With digitsParser)

/-! ## What the theorem says of these programs -/

/-- The check accepts the main algorithms: they change the TypedArray by its internal methods and the operations of the standard alone. -/
theorem mains_are_checked : ∀ m ∈ [main, tracking], flows m (entriesOf m.id) = true ∧ minds m = true ∧ m.shortcut = none ∧ wantsForeign m.id = false ∧ (isOnlyNamed m.id || isOfItsObject m.id) = false ∧
    ((writing ++ keeping).all fun a => Nat.blt (ownerOf 8 a) m.id) = true ∧ ((naming ++ keying ++ pointing).all fun a => Nat.blt (ownerOf 8 a) m.id) = true := by
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl <;> exact ⟨by decide +kernel, by decide +kernel, rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem setting {m : Proc} (hm : m ∈ [main, tracking]) : Setting M (program m) host :=
  have ⟨h₁, h₂, h₃, h₄, _, h₅, _⟩ := mains_are_checked m hm
  (the_standard answers digitsParser host_keeps).adding host_keeps h₁ h₃ h₂ h₄ h₅

set_option maxRecDepth 100000 in
/-- The steps behind the Numbers of keys are settled in them. -/
theorem programs_are_settled : isSettled (program main) = true ∧ isSettled (program tracking) = true := ⟨by kernel_computes, by kernel_computes⟩

theorem has_keys {m : Proc} (hm : m ∈ [main, tracking]) : HasKeys (program m) := keys_adding (mains_are_checked m hm).2.2.2.2.2.2 the_standard_is_fit.has_keys

theorem reads {m : Proc} (hm : m ∈ [main, tracking]) : ReadsNumbers (program m) ∧ ReadsIndices M (program m) := by
  have h := digits_are_read (P := program m) rfl (has_keys hm).early
  refine ⟨reads_numbers ?_ h (has_keys hm).points, reads_indices h (has_keys hm) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact programs_are_settled.1
  · exact programs_are_settled.2

/-- Whether a key is none of a Number, to be computed: the parser refuses the text, and it is neither *"-0"* nor *"NaN"*. -/
def isOther (P : Machine.Program) (t : M.Str) : Bool := !M.strIs t (M.strLit u%"-0") && !M.strIs t (M.strLit u%"NaN") && (Prim.integerIndex? t).isNone && match parsedNumber P t with
  | .error (.syntaxError _) => true
  | _ => false

theorem isOther_ok {P : Machine.Program} (hr : ReadsNumbers P) (hi : ReadsIndices M P) {t : M.Str} (h : isOther P t = true) : ¬IsNumeric P (.str t) := by
  unfold isOther at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ := h
  rintro ⟨_, e, ⟨x, hc⟩ | ⟨i, hx⟩⟩ <;> cases e
  · split at h₄
    · next hp => exact refused_key hr hi hp h₁ h₂ hc
    · cases h₄
  · rw [hx] at h₃; cases h₃

/-- Whether a buffer has its length in a slot, and when it can be resized, its bytes are its own, to be computed. -/
def isBuffer (σ : M.Store) (u : Ref) : Bool :=
  (M.kind σ u == some n%"Object") && (match M.field σ u n%"ArrayBufferByteLengthData" with | .absent => true | _ => false) &&
  (match M.field σ u n%"ArrayBufferByteLength" with | .math (.int (.ofNat n)) => Nat.ble n Prim.blockCapacity | _ => false) &&
  ((match M.field σ u n%"ArrayBufferMaxByteLength" with | .absent => true | _ => false) || match M.field σ u n%"ArrayBufferData" with
    | .null => true
    | .record r => M.kind σ r == some n%"Data Block"
    | _ => false)

theorem isBuffer_ok {σ : M.Store} {u : Ref} (h : isBuffer σ u = true) : IsObject σ u ∧ M.field σ u n%"ArrayBufferByteLengthData" = .absent ∧ IsSmall (M.field σ u n%"ArrayBufferByteLength") ∧
    (M.field σ u n%"ArrayBufferMaxByteLength" = .absent ∨ IsOwnBlock σ (M.field σ u n%"ArrayBufferData")) := by
  unfold isBuffer at h
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ := h
  refine ⟨LawfulBEq.eq_of_beq h₁, ?_, ?_, h₄.imp (fun h => ?_) fun h => ?_⟩
  · split at h₂
    · next e => exact e
    · cases h₂
  · split at h₃
    · next n e => exact ⟨n, e, Nat.le_of_ble_eq_true h₃⟩
    · cases h₃
  · split at h
    · next e => exact e
    · cases h
  · split at h
    · next e => exact .inl e
    · next r e => exact .inr ⟨r, e, LawfulBEq.eq_of_beq h⟩
    · cases h

/-- Whether an object is a TypedArray that is complete (`IsTypedArray`), to be computed. -/
def isTypedArray (P : Machine.Program) (σ : M.Store) (o : Ref) : Bool :=
  (M.kind σ o == some n%"Object") && [n%"GetPrototypeOf", n%"SetPrototypeOf", n%"IsExtensible"].all (fun m => match M.field σ o m with | .absent => true | _ => false) &&
  typedMethods.all (fun p => match M.field σ o p.1 with | .alg a => a == p.2 | _ => false) && (match M.field σ o n%"Extensible" with | .bool _ => true | _ => false) &&
  (match M.field σ o n%"TypedArrayName" with | .str t => Nat.blt 0 (elementSize P (.str t : Value M)) | _ => false) &&
  (match M.field σ o n%"ArrayLength" with | .enum e => e == n%"auto" | .math (.int (.ofNat _)) => true | _ => false) &&
  (match M.field σ o n%"ByteOffset" with | .math (.int (.ofNat _)) => true | _ => false) &&
  (match M.field σ o n%"ViewedArrayBuffer" with | .obj u => isBuffer σ u | _ => false) &&
  (M.propKeys σ o).all (fun k => match k with | .str t => isOther P t | .sym _ => true) &&
  match M.field σ o n%"Extensible", M.field σ o n%"ArrayLength", M.field σ o n%"ViewedArrayBuffer" with
  | .bool true, _, _ => true
  | _, .math _, .obj u => match M.field σ u n%"ArrayBufferMaxByteLength" with | .absent => true | _ => false
  | _, _, _ => false

theorem isTypedArray_ok {P : Machine.Program} (hr : ReadsNumbers P) (hi : ReadsIndices M P) {σ : M.Store} {o : Ref} (h : isTypedArray P σ o = true) : IsTypedArray P σ o := by
  unfold isTypedArray at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩, h₆⟩, h₇⟩, h₈⟩, h₉⟩, h₁₀⟩ := h
  have buffer : ∃ u, M.field σ o n%"ViewedArrayBuffer" = .obj u ∧ isBuffer σ u = true := by
    split at h₈
    · next u e => exact ⟨u, e, h₈⟩
    · cases h₈
  refine ⟨LawfulBEq.eq_of_beq h₁, fun m hm => ?_, fun p hp => ?_, ?_, ?_, ?_, ?_, buffer.imp fun _ h => ⟨h.1, isBuffer_ok h.2⟩, fun k hn => ?_, fun hc => ?_⟩
  · have := List.all_eq_true.1 h₂ m hm
    split at this
    · next e => exact e
    · cases this
  · have := List.all_eq_true.1 h₃ p hp
    split at this
    · next a e => rw [e, Machine.eq_of_beq this]
    · cases this
  · split at h₄
    · next b e => exact ⟨b, e⟩
    · cases h₄
  · split at h₅
    · next t e => exact ⟨t, e, Nat.lt_of_succ_le (Nat.le_of_ble_eq_true h₅)⟩
    · cases h₅
  · split at h₆
    · next e he => exact .inl (by rw [he, Machine.eq_of_beq h₆])
    · next n e => exact .inr ⟨n, e⟩
    · cases h₆
  · split at h₇
    · next n e => exact ⟨n, e⟩
    · cases h₇
  · cases hp : M.prop σ o k with
    | none => rfl
    | some p =>
      have hs := M.laws.prop_isSome σ o k
      rw [hp] at hs
      obtain ⟨k', hk', e'⟩ := List.any_eq_true.1 hs.symm
      cases Invariants.key_eq e'
      have := List.all_eq_true.1 h₉ _ hk'
      cases k with
      | str t => exact absurd hn (isOther_ok hr hi this)
      | sym _ => obtain ⟨_, e, _⟩ := hn; cases e
  · have hc : M.field σ o n%"Extensible" = .bool false := hc
    split at h₁₀
    · next e => rw [hc] at e; cases e
    · next hl hu _ =>
      refine ⟨by rw [hl]; exact nofun, _, hu, ?_, ?_⟩
      · obtain ⟨v, hv, hb⟩ := buffer
        rw [hu] at hv; cases hv
        exact (isBuffer_ok hb).1
      · split at h₁₀
        · next e => exact e
        · cases h₁₀
    · cases h₁₀

/-- spec 010 FR12 (§6.1.7.3): the theorem speaks of these histories: whatever is computed, they have nothing that breaks a rule, if the object is a complete TypedArray where each call begins. -/
theorem the_programs_keep {m : Proc} (hm : m ∈ [main, tracking]) {c : Config M host} (hs : start (program m) host m.id [] () = .ok c) {cs : Array (Config M host)} (hc : cs = (trail (program m) host 60000 c).toArray) (o : Ref)
    (order : ((seenIn (program m) (at' cs c) (cs.size - 1) o).map (·.ends)).Pairwise (· < ·)) (ends : ∀ x ∈ seenIn (program m) (at' cs c) (cs.size - 1) o, x.ends ≤ cs.size - 1)
    (typed : ∀ x ∈ seenIn (program m) (at' cs c) (cs.size - 1) o, isTypedArray (program m) (at' cs c x.begins).store o = true) :
    ∀ r ∈ rules .undefined (fun _ _ => false), keeps r (history (seenIn (program m) (at' cs c) (cs.size - 1) o)) = true :=
  seen_keeps (setting hm) (mains_are_checked m hm).2.2.2.2.1 hs hc o order ends fun x hx => (isTypedArray_ok (reads hm).1 (reads hm).2 (typed x hx)).faithful (reads hm).1 (reads hm).2

/-- spec 005 FR13: none of it is assumed in vain. -/
def holds : List Bool := [main, tracking].map fun m => asked (program m) m.id (isTypedArray (program m)) 60000 == some true

#guard holds == [true, true]

/-- How many keys each of the calls of [[OwnPropertyKeys]] returns: one for each element, and `constant` and `variable`. The elements of the first TypedArray are gone in the end, and the second one
has two, one and three. -/
def keysSeen (m : Proc) : Option (List Nat) := match start (program m) host m.id [] () with
  | .error _ => none
  | .ok c =>
    let cs := (trail (program m) host 60000 c).toArray
    (EcmaEngine.OrdinaryTest.objectOf cs c).map fun o => (seenIn (program m) (at' cs c) (cs.size - 1) o).filterMap fun x => match x.observation with
      | .ownPropertyKeys ks => some ks.length
      | _ => none

#guard [main, tracking].map keysSeen == [some [4, 4, 2], some [4, 3, 5]]

/-! ## Texts with a wrong step -/

/-- spec 010 FR12, spec 005 FR13: the programs see 158 and 159 calls of their TypedArrays, some of them while another one runs, and break no rule. In each of these texts one step is wrong, and the
same program breaks a rule:
- a TypedArray that gets longer with its buffer is made one that can't be extended (§10.4.5.1, step 2);
- an element is described as not configurable, and goes with the buffer (§10.4.5.2, step 1.b.iii);
- a property is defined for a Number that is no index of an element (§10.4.5.4, step 1.b.i);
- and every other property, without a look at what is there (§10.4.5.4, step 2);
- [[HasProperty]] takes every key for a Number (§10.4.5.3, step 1.b), and [[OwnPropertyKeys]] leaves out the keys that are Strings (§10.4.5.8, step 4). -/
def found : List (Option (Nat × List Nat)) := [
  (main, program main), (tracking, program tracking),
  (tracking, changed (program tracking) n%"TypedArray.[[PreventExtensions]]" (putting 1 (.jump 1))),
  (main, changed (program main) n%"TypedArray.[[GetOwnProperty]]"
    (putting 6 (.ret (.asCompletion (.record n%"Property Descriptor" [n%"Value", n%"Writable", n%"Enumerable", n%"Configurable"] [.var 3, true_, true_, false_]))))),
  (main, changed (program main) n%"TypedArray.[[DefineOwnProperty]]" (putting 4 (.jump 1))),
  (main, changed (program main) n%"TypedArray.[[DefineOwnProperty]]" (putting 19 (.eval 4 (.asCompletion (.lit (.bool true)))))),
  (main, changed (program main) n%"TypedArray.[[HasProperty]]" (putting 2 (.jump 0))),
  (main, changed (program main) n%"TypedArray.[[OwnPropertyKeys]]" (putting 12 (.jump 4)))].map fun (m, P) => brokenBy P m.id (steps := 60000)

#guard found == [some (158, []), some (159, []), some (159, [7, 9, 18]), some (158, [5, 10, 15, 17]), some (158, [9]), some (157, [9]), some (155, [10]), some (158, [17])]

end EcmaEngine.TypedArrayObjectTest
