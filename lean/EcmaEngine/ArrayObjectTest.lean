import EcmaEngine.StringObjectTest

/-!
# What the calls of an array return over time (§6.1.7.3, §10.4.2)

An array has a [[DefineOwnProperty]] of its own, which makes a Number of the value for `length` before it compares it. That can run a program, and the program can do anything to the array.
`arrays_keep` is `Setting.program_keeps` for arrays, for ES2026 itself and for it with Annex B. It asks of the parser what String objects ask of it (`EcmaEngine.StringObjectTest`), for an index is
read as a Number, too; `Run.NumericKeysTest` has the theorem for the parser that runs.

A program makes an array, gives it elements, a constant, an index that stays and a `length` that can't be written any more, and calls each essential internal method of it, before and after it can't be
extended. In one of the calls the value for `length` is an object whose `valueOf` is a closure of the program: it makes the `length` of the same array a constant.
`tests/profiles/internal-methods-of-an-array.js` asks three engines the same. Last come texts with one wrong step (spec 005 FR13).
-/

namespace EcmaEngine.ArrayObjectTest

open Ecma Ecma.Machine Ecma.Invariants EcmaEngine.Invariants EcmaEngine.ShortcutCorrect EcmaEngine.ShortcutCorrect.Keys KernelTest Ecma.Terms
open EcmaEngine.OrdinaryTest (M o key one two descriptor call seenIn seen_keeps at' trail brokenBy changed putting asked answers)
open EcmaEngine.StringObjectTest (digitsParser digits_are_read keys_adding)

/-- spec 010 FR12 (§6.1.7.3, §10.4.2): **in every run, the calls of an array keep the rules for the essential internal methods.** Of a value for `length` that is no Number, or *-0*, only the other
attributes are compared, for the array makes another value of it (`lengthAsNumber`). That is so for ES2026 and for it with Annex B, with every parser that reads decimal digits as their number, in
every model that has room for 2^32, and with every host that does nothing to objects that the rules forbid. -/
theorem arrays_keep {text : Notation.Program} (fit : IsFit text) {parser : ParserOps} (reads : ReadsLiterals (lower text parser).plain) {M : Ecma.Model} (bits : 64 ≤ M.limits.bigIntBits) {H : HostOps M}
    (ha : Additions.Answers M) (hh : HostKeeps (lower text parser).plain H) {at_ : Nat → Config M H} {last : Nat} {o : Ref} {main : AlgId} {args : List (Value M)} {h : H.State}
    (hs : start (lower text parser).plain H main args h = .ok (at_ 0)) (hn : (isOnlyNamed main || isOfItsObject main) = false) (hr : IsRun (lower text parser).plain H at_ last) (calls : List (Seen (lower text parser).plain at_ o))
    (order : (calls.map (·.ends)).Pairwise (· < ·)) (hlast : ∀ c ∈ calls, c.ends ≤ last) (array : ∀ c ∈ calls, (∀ c' ∈ calls, c.begins ≤ c'.begins) → IsArray (at_ c.begins).store o) :
    ∀ r ∈ rules .undefined lengthAsNumber, keeps r (history calls) = true :=
  (fit.setting ha hh).program_keeps hs hn hr calls order hlast fun c hc h => fit.array reads bits (array c hc h)

/-! ## A program -/

/-- The object with a `valueOf`, in the locals of the main algorithm. -/
def other : Exp := .var 5
def lengthOf (fields : List Name) (values : List Exp) : Instr := call n%"DefineOwnProperty" [key u%"length", descriptor fields values]
def zero : Exp := .lit (.number (.rational 0 1))

/-- As `EcmaEngine.OrdinaryTest.callEach`, with two indices and the `length`. The fourth call for `length` has an object as its value, which makes the `length` a constant and then gives *true*, which
is 1. -/
def callEach : List Instr := [
  call n%"IsExtensible" [], call n%"GetPrototypeOf" [], call n%"SetPrototypeOf" [.var 2], call n%"GetPrototypeOf" [],
  call n%"GetOwnProperty" [key u%"length"], call n%"GetOwnProperty" [key u%"0"], call n%"GetOwnProperty" [key u%"1"], call n%"GetOwnProperty" [key u%"constant"], call n%"GetOwnProperty" [key u%"missing"],
  lengthOf [n%"Value"] [one], lengthOf [n%"Value"] [zero], lengthOf [] [], lengthOf [n%"Value"] [other], lengthOf [n%"Value"] [key u%"1"], lengthOf [n%"Value"] [two],
  lengthOf [n%"Value", n%"Enumerable"] [one, .lit (.bool true)], call n%"GetOwnProperty" [key u%"length"],
  call n%"DefineOwnProperty" [key u%"1", descriptor [n%"Value"] [one]], call n%"DefineOwnProperty" [key u%"0", descriptor [n%"Value"] [one]], call n%"DefineOwnProperty" [key u%"0", descriptor [n%"Value"] [two]],
  call n%"DefineOwnProperty" [key u%"constant", descriptor [n%"Value"] [one]], call n%"DefineOwnProperty" [key u%"constant", descriptor [n%"Value"] [two]],
  call n%"HasProperty" [key u%"length"], call n%"HasProperty" [key u%"1"], call n%"Get" [key u%"0", o], call n%"Get" [key u%"length", o],
  call n%"Set" [key u%"0", two, o], call n%"Set" [key u%"length", two, o], call n%"Set" [key u%"variable", two, o],
  call n%"Delete" [key u%"0"], call n%"Delete" [key u%"length"], call n%"Delete" [key u%"missing"], call n%"OwnPropertyKeys" [], call n%"PreventExtensions" []]

/-- It makes a realm, for `Reflect.defineProperty`, and an array by ArrayCreate (§10.4.2.2). `valueOf` of the other object is that function with its arguments bound (§10.4.1.3): the array, `"length"`,
and an object that says that it can't be written. -/
def main : Proc where
  id := n%"The main algorithm of a test that calls the internal methods of an array"
  size := 6
  onLimit := .passes
  code := ⟨(([
    .call 1 (.alg n%"InitializeHostDefinedRealm") [], .call 0 (.alg n%"ArrayCreate") [.lit (.math 0 1), .lit .null], .mustBeNormal 0 (.var 0), .call 2 (.alg n%"OrdinaryObjectCreate") [.lit .null],
    call n%"DefineOwnProperty" [key u%"0", descriptor [n%"Value", n%"Writable", n%"Enumerable", n%"Configurable"] [one, .lit (.bool false), .lit (.bool true), .lit (.bool false)]],
    call n%"DefineOwnProperty" [key u%"1", descriptor [n%"Value", n%"Writable", n%"Enumerable", n%"Configurable"] [one, .lit (.bool true), .lit (.bool true), .lit (.bool true)]],
    call n%"DefineOwnProperty" [key u%"constant", descriptor [n%"Value", n%"Writable", n%"Enumerable", n%"Configurable"] [one, .lit (.bool false), .lit (.bool true), .lit (.bool false)]],
    call n%"DefineOwnProperty" [key u%"variable", descriptor [n%"Value", n%"Writable", n%"Enumerable", n%"Configurable"] [one, .lit (.bool true), .lit (.bool true), .lit (.bool false)]],
    .call 3 (.alg n%"OrdinaryObjectCreate") [.lit .null], .call 1 (.alg n%"CreateDataProperty") [.var 3, key u%"writable", .lit (.bool false)],
    .call 4 (.alg n%"Get") [.lit (.intrinsic n%"Reflect"), key u%"defineProperty"], .mustBeNormal 4 (.var 4),
    .call 4 (.alg n%"BoundFunctionCreate") [.var 4, .lit .undefined, .list [o, key u%"length", .var 3]], .mustBeNormal 4 (.var 4),
    .call 5 (.alg n%"OrdinaryObjectCreate") [.lit .null], .call 1 (.alg n%"CreateDataProperty") [other, key u%"valueOf", .var 4]] : List Instr)
      ++ callEach ++ callEach ++ [Instr.ret one]).map fun i => ⟨0, i⟩⟩

def program : Machine.Program := adding main (es2026With digitsParser)

/-! ## What the theorem says of this program -/

/-- The check accepts the main algorithm: it changes the array by its internal methods alone. -/
theorem main_is_checked : flows main (entriesOf main.id) = true ∧ minds main = true ∧ ((writing ++ keeping).all fun a => Nat.blt (ownerOf 8 a) main.id) = true := by decide +kernel

/-- The algorithms that read a key stand before it, too. -/
theorem keys_are_below : ((naming ++ keying ++ pointing).all fun a => Nat.blt (ownerOf 8 a) main.id) = true := by decide +kernel

theorem setting : Setting M program host := (the_standard answers digitsParser host_keeps).adding host_keeps main_is_checked.1 rfl main_is_checked.2.1 (by decide) main_is_checked.2.2

set_option maxRecDepth 100000 in
/-- The steps behind the Numbers of keys are settled in it. -/
theorem program_is_settled : isSettled program = true := by kernel_computes

theorem reads : ReadsNumbers program := by
  have h := keys_adding keys_are_below the_standard_is_fit.has_keys (parser := digitsParser)
  exact reads_numbers program_is_settled (digits_are_read (P := program) rfl h.early) h.points

/-- Whether an object is an array (`IsArray`), to be computed. -/
def isArray (σ : M.Store) (o : Ref) : Bool :=
  (M.kind σ o == some n%"Object") && [n%"GetPrototypeOf", n%"SetPrototypeOf", n%"IsExtensible", n%"PreventExtensions", n%"GetOwnProperty", n%"HasProperty", n%"Get", n%"Set", n%"Delete",
    n%"OwnPropertyKeys"].all (fun m => match M.field σ o m with | .absent => true | _ => false) &&
  (match M.field σ o n%"DefineOwnProperty" with | .alg a => a == n%"Array exotic object.[[DefineOwnProperty]]" | _ => false) && match M.field σ o n%"Extensible" with | .bool _ => true | _ => false

theorem isArray_ok {σ : M.Store} {o : Ref} (h : isArray σ o = true) : IsArray σ o := by
  unfold isArray at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ := h
  refine ⟨LawfulBEq.eq_of_beq h₁, fun m hm => ?_, ?_, ?_⟩
  · have := List.all_eq_true.1 h₂ m hm
    split at this
    · next e => exact e
    · cases this
  · split at h₃
    · next a e => rw [e, Machine.eq_of_beq h₃]
    · cases h₃
  · split at h₄
    · next b e => exact ⟨b, e⟩
    · cases h₄

/-- spec 010 FR12 (§6.1.7.3): the theorem speaks of this history: whatever is computed, it has nothing that breaks a rule, if the object is an array where each call begins. -/
theorem the_program_keeps {c : Config M host} (hs : start program host main.id [] () = .ok c) {cs : Array (Config M host)} (hc : cs = (trail program host 20000 c).toArray) (o : Ref)
    (order : ((seenIn program (at' cs c) (cs.size - 1) o).map (·.ends)).Pairwise (· < ·)) (ends : ∀ x ∈ seenIn program (at' cs c) (cs.size - 1) o, x.ends ≤ cs.size - 1)
    (array : ∀ x ∈ seenIn program (at' cs c) (cs.size - 1) o, isArray (at' cs c x.begins).store o = true) :
    ∀ r ∈ rules .undefined lengthAsNumber, keeps r (history (seenIn program (at' cs c) (cs.size - 1) o)) = true :=
  seen_keeps setting (by rfl) hs hc o order ends fun x hx => (isArray_ok (array x hx)).faithful reads (Nat.le_of_ble_eq_true rfl)

/-- spec 005 FR13: none of it is assumed in vain. -/
def holds : Bool := asked program main.id isArray == some true

#guard holds

/-- spec 010 FR12 (docs/spec-issues/array-length-as-another-value.md): with the rule as it stands, for the descriptor as it is, the same calls break it: `"1"` is accepted for a `length` of 1, which
can't be written. -/
def strict : Option (Nat × List Nat) := brokenBy program main.id

#guard strict == some (176, [8])

/-! ## Texts with a wrong step -/

/-- spec 010 FR12, spec 005 FR13: the program sees 176 calls of its array, some of them while another one runs, and breaks no rule. In each of these texts one step is wrong, and the same program
breaks a rule:
- the `length` is defined as if it were as it is asked for (§10.4.2.4, step 11.a);
- an index, and any other key, is defined without a look at what is there (§10.4.2.1, steps 2.h and 3);
- and a `length` that can't be written becomes another one, for OrdinaryDefineOwnProperty changes whatever is asked (§10.1.6.3, step 5). -/
def found : List (Option (Nat × List Nat)) := [program,
  changed program n%"ArraySetLength" (putting 19 (.eval 11 (.asCompletion (.lit (.bool true))))),
  changed program n%"Array exotic object.[[DefineOwnProperty]]" (putting 18 (.jump 1)),
  changed program n%"Array exotic object.[[DefineOwnProperty]]" (putting 26 (.eval 7 (.asCompletion (.lit (.bool true))))),
  changed program n%"ValidateAndApplyPropertyDescriptor" (putting 15 (.jump 28))].map (brokenBy · main.id lengthAsNumber)

#guard found == [some (176, []), some (158, [8]), some (176, [8]), some (162, [9]), some (168, [4, 8, 11])]

/-! ## Who may write to a description -/

/-- What the check says of ArraySetLength with another step. -/
noncomputable def setsLength (i : Nat) (x : Instr) : Option Bool := match Es2026.def? n%"ArraySetLength" with
  | some (.proc q) => some (minds { q with code := putting i x q.code })
  | _ => none

/-- spec 010 FR12, spec 005 FR13 (`EcmaEngine.Invariants.minds`): an algorithm that writes to a descriptor that it got is refused, one that puts another one into the local that has its own, and one
that computes the name of a field. So are a CompletePropertyDescriptor that writes where there is a field already, and a program whose tables give an object a field of a descriptor. And ArraySetLength
is, if it takes the descriptor of its caller instead of a copy, or writes to that. -/
theorem refuses_other_writers :
    minds (withSteps n%"Writes" 1 [.setField (.var 0) n%"Writable" (.lit (.bool true))]) = false ∧
    minds (withSteps n%"Writes" 1 [.setField (.var 0) n%"Value" (.lit (.bool true))]) = true ∧
    minds (withSteps n%"Renames" 1 [.act .setFieldNamed [.var 0, .var 0, .lit (.bool true)]]) = false ∧
    minds (withSteps n%"OrdinaryGetOwnProperty" 3 [.eval 2 (.prim .newRecord [.lit (.enum n%"Property Descriptor")]), .jump 0, .jump 0, .setField (.var 2) n%"Writable" (.lit (.bool true))]) = false ∧
    minds (withSteps n%"OrdinaryGetOwnProperty" 3 [.jump 0, .jump 0, .eval 2 (.prim .newRecord [.lit (.enum n%"Property Descriptor")]), .setField (.var 2) n%"Writable" (.lit (.bool true))]) = true ∧
    minds (withSteps n%"OrdinaryGetOwnProperty" 3 [.jump 0, .jump 0, .eval 2 (.prim .newRecord [.lit (.enum n%"Property Descriptor")]), .eval 2 (.var 0), .setField (.var 2) n%"Writable" (.lit (.bool true))]) = false ∧
    minds (withSteps n%"CompletePropertyDescriptor" 1 [.branch (.not (.hasField (.var 0) n%"Writable")) 1, .setField (.var 0) n%"Writable" (.lit (.bool false))]) = true ∧
    minds (withSteps n%"CompletePropertyDescriptor" 1 [.branch (.not (.hasField (.var 0) n%"Value")) 1, .setField (.var 0) n%"Writable" (.lit (.bool false))]) = false ∧
    tablesSpare { program with objects := .node n%"ordinary object" [(n%"Writable", n%"OrdinaryGet")] .leaf .leaf } = false ∧
    setsLength 28 (.setField (.var 2) n%"Writable" (.lit (.bool true))) = some true ∧ setsLength 4 (.eval 2 (.var 1)) = some false ∧
    setsLength 28 (.setField (.var 1) n%"Writable" (.lit (.bool true))) = some false := by decide +kernel

end EcmaEngine.ArrayObjectTest
