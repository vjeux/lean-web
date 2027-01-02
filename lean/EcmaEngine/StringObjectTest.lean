import EcmaEngine.OrdinaryTest

/-!
# What the calls of a String object return over time (§6.1.7.3, §10.4.3)

A String object has a property for each code unit of its String that is in no slot and in no property of the store. `string_objects_keep` is `Setting.program_keeps` for these objects, for ES2026
itself and for it with Annex B.

Which Number a key is is found by parsing it, so the theorem asks two things of the parser (`ReadsLiterals`):
- what it gives for a |StringNumericLiteral| has no production with an early error;
- the decimal digits of an array index are the literal of that number.

`Run.NumericKeysTest` proves them of the parser that runs, and has the theorem for it. `digits_are_read` proves them of `digitsParser`, which reads decimal digits alone.

With `digitsParser` a program makes the String object of `"ab"`, gives it a constant and a property that can be written, calls each essential internal method of it, closes it, and calls them again, as
`EcmaEngine.OrdinaryTest` does with an ordinary object.
`tests/profiles/internal-methods-of-a-string-object.js` asks three engines the same. Last come texts with one wrong step (spec 005 FR13).
-/

namespace EcmaEngine.StringObjectTest

open Ecma Ecma.Machine Ecma.Invariants EcmaEngine.Invariants EcmaEngine.ShortcutCorrect EcmaEngine.ShortcutCorrect.Keys KernelTest Ecma.Terms
open EcmaEngine.OrdinaryTest (M o key one two descriptor call seenIn seen_keeps at' trail brokenBy changed putting asked answers)

/-- spec 010 FR12 (§6.1.7.3, §10.4.3): **in every run, the calls of a String object keep the rules for the essential internal methods.** That is so for ES2026 and for it with Annex B, with every
parser that reads decimal digits as their number (`ReadsLiterals`), in every model that has room for the text of an index, and with every host that does nothing to objects that the rules forbid. -/
theorem string_objects_keep {text : Notation.Program} (fit : IsFit text) {parser : ParserOps} (reads : ReadsLiterals (lower text parser).plain) {M : Ecma.Model} (bits : 64 ≤ M.limits.bigIntBits)
    (room : 21 ≤ M.limits.stringLength) {H : HostOps M} (ha : Additions.Answers M) (hh : HostKeeps (lower text parser).plain H) {at_ : Nat → Config M H} {last : Nat} {o : Ref} {main : AlgId}
    {args : List (Value M)} {h : H.State} (hs : start (lower text parser).plain H main args h = .ok (at_ 0)) (hn : (isOnlyNamed main || isOfItsObject main) = false) (hr : IsRun (lower text parser).plain H at_ last)
    (calls : List (Seen (lower text parser).plain at_ o)) (order : (calls.map (·.ends)).Pairwise (· < ·)) (hlast : ∀ c ∈ calls, c.ends ≤ last)
    (string : ∀ c ∈ calls, (∀ c' ∈ calls, c.begins ≤ c'.begins) → IsStringObject (at_ c.begins).store o) : ∀ r ∈ rules .undefined (fun _ _ => false), keeps r (history calls) = true :=
  (fit.setting ha hh).program_keeps hs hn hr calls order hlast fun c hc h => fit.string_object reads bits room (string c hc h)

/-! ## A parser for decimal digits -/

/-- The alternative of |DecimalDigit| for a code unit. -/
def digitAlternative (u : Nat) : Option Name := (decimalDigits.find? fun d => Nat.beq (d.2 + 0x30) u).map (·.1)

/-- The tree of |DecimalDigits| for code units, behind those that are read already. -/
def digitsOf : List Nat → Option ParseNode → Option ParseNode
  | [], ds => ds
  | u :: us, ds => match digitAlternative u with
    | none => none
    | some a =>
      let digit : ParseNode := .node 1 a 0 false 0 0 [.term 0 0] []
      digitsOf us (some (match ds with
        | none => .node 1 n%"DecimalDigits.1" 0 false 0 0 [digit] []
        | some ds => .node 1 n%"DecimalDigits.2" 0 false 0 0 [ds, digit] []))

/-- The tree of a |StringNumericLiteral| around these digits. -/
def literalOf (ds : ParseNode) : ParseNode :=
  let one (alt : Name) (kids : List ParseNode) : ParseNode := .node 1 alt 0 false 0 0 kids []
  one n%"StringNumericLiteral.2" [.absent, one n%"StrNumericLiteral.1" [one n%"StrDecimalLiteral.1" [one n%"StrUnsignedDecimalLiteral.4" [ds, .absent]]], .absent]

/-- It reads decimal digits alone, and every other text is none to it. That is so of the keys that the program asks for, and not of `1e3` or a text with a space. -/
def digitsParser : ParserOps where
  parse goal _ _ us := match Nat.beq goal n%"StringNumericLiteral", digitsOf us none with
    | true, some ds => .ok (literalOf ds)
    | true, none => .error (.syntaxError 0)
    | false, _ => .error (.unsupported goal)

/-- A node that was parsed once is asked, and the nodes below it. -/
theorem node_asked {i a p x y : Nat} {s : Bool} {ks : List ParseNode} {first : Bool} {rest : List ParseNode} {m : ParseNode} (h : m ∈ (ParseNode.node i a p s x y ks []).earlyErrorNodes first rest) :
    m.alt = a ∨ m ∈ ParseNode.earlyErrorNodesList first ks rest := by
  unfold ParseNode.earlyErrorNodes at h
  simp only at h
  split at h
  · exact .inr h
  · rcases List.mem_cons.1 h with rfl | h
    · exact .inl rfl
    · exact .inr h

/-- The nodes of a tree of decimal digits are of the productions that `decimals` has. -/
theorem decimals_asked : ∀ (n : ParseNode) (v : Nat), decimalOf n = some v → ∀ (first : Bool) (rest : List ParseNode), ∀ m ∈ n.earlyErrorNodes first rest, m.alt ∈ decimals ∨ m ∈ rest
  | .node i a p s x y [d] [], v, h, first, rest, m, hm => by
    unfold decimalOf at h
    split at h
    · next hb =>
      obtain rfl := Nat.eq_of_beq_eq_true hb
      obtain ⟨_, _, _, _, _, _, _, _, rfl, hd⟩ := digit_of h
      rcases node_asked hm with e | hm
      · exact .inl (by rw [e]; decide)
      · rcases node_asked hm with e | hm
        · exact .inl (by rw [e]; exact (decimal_alternative hd).1)
        · exact .inr hm
    · cases h
  | .node i a p s x y [ds, d] [], v, h, first, rest, m, hm => by
    unfold decimalOf at h
    split at h
    · next n m' hb hn hm' =>
      obtain rfl := Nat.eq_of_beq_eq_true hb
      obtain ⟨_, _, _, _, _, _, _, _, rfl, hd⟩ := digit_of hm'
      rcases node_asked hm with e | hm
      · exact .inl (by rw [e]; decide)
      · rcases decimals_asked ds n hn first _ m hm with h | hm
        · exact .inl h
        · rcases node_asked hm with e | hm
          · exact .inl (by rw [e]; exact (decimal_alternative hd).1)
          · exact .inr hm
    · cases h
  | .absent, _, h, _, _, _, _ | .term _ _, _, h, _, _, _, _ | .node _ _ _ _ _ _ [] _, _, h, _, _, _, _ | .node _ _ _ _ _ _ [_] (_ :: _), _, h, _, _, _, _ | .node _ _ _ _ _ _ [_, _] (_ :: _), _, h, _, _, _, _ |
    .node _ _ _ _ _ _ (_ :: _ :: _ :: _) _, _, h, _, _, _, _ => by unfold decimalOf at h; cases h

theorem digit_is {u : Nat} {a : Name} (h : digitAlternative u = some a) : 0x30 ≤ u ∧ u ≤ 0x39 ∧ find? a decimalDigits = some (u - 0x30) := by
  unfold digitAlternative at h
  obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 h
  have hu : d.2 + 0x30 = u := Nat.eq_of_beq_eq_true (List.find?_some (p := fun d : Name × Nat => Nat.beq (d.2 + 0x30) u) hd)
  have hm := List.mem_of_find?_eq_some hd
  subst hu
  have : ∀ d ∈ decimalDigits, d.2 < 10 ∧ find? d.1 decimalDigits = some d.2 := by decide
  obtain ⟨h₁, h₂⟩ := this d hm
  exact ⟨by omega, by omega, by rw [Nat.add_sub_cancel]; exact h₂⟩

theorem digit_has {u : Nat} (h : 0x30 ≤ u ∧ u ≤ 0x39) : ∃ a, digitAlternative u = some a := by
  have : ∀ d, d < 10 → (digitAlternative (d + 0x30)).isSome = true := by decide
  obtain ⟨d, rfl⟩ : ∃ d, u = d + 0x30 := ⟨u - 0x30, by omega⟩
  exact Option.isSome_iff_exists.1 (this d (by omega))

/-- The tree of digits is the number that they spell. -/
theorem digitsOf_is : ∀ (us : List Nat) (ds : Option ParseNode) (n : Nat), (∀ t, ds = some t → decimalOf t = some n) → (ds = none → n = 0) → ∀ {t}, digitsOf us ds = some t →
    decimalOf t = some (us.foldl (fun n u => 10 * n + (u - 0x30)) n)
  | [], ds, n, h, _, t, ht => h t ht
  | u :: us, ds, n, h, h₀, t, ht => by
    unfold digitsOf at ht
    split at ht
    · cases ht
    · next a ha =>
      obtain ⟨_, _, hf⟩ := digit_is ha
      have hd : decimalDigitOf (.node 1 a 0 false 0 0 [.term 0 0] []) = some (u - 0x30) := hf
      cases ds with
      | none =>
        refine digitsOf_is us (some (.node 1 n%"DecimalDigits.1" 0 false 0 0 [.node 1 a 0 false 0 0 [.term 0 0] []] [])) (10 * n + (u - 0x30)) (fun t' ht' => ?_) (fun h => by cases h) ht
        cases ht'
        rw [h₀ rfl]
        show decimalDigitOf (.node 1 a 0 false 0 0 [.term 0 0] []) = _
        rw [hd]; simp
      | some ds =>
        refine digitsOf_is us (some (.node 1 n%"DecimalDigits.2" 0 false 0 0 [ds, .node 1 a 0 false 0 0 [.term 0 0] []] [])) (10 * n + (u - 0x30)) (fun t' ht' => ?_) (fun h => by cases h) ht
        cases ht'
        conv => lhs; unfold decimalOf
        rw [h ds rfl, hd, Nat.mul_comm 10 n]

/-- Every List of digits has a tree. -/
theorem digitsOf_has : ∀ (us : List Nat) (ds : Option ParseNode), (∀ u ∈ us, 0x30 ≤ u ∧ u ≤ 0x39) → (us ≠ [] ∨ ds ≠ none) → ∃ t, digitsOf us ds = some t
  | [], ds, _, h => Option.ne_none_iff_exists'.1 (h.resolve_left fun h => h rfl)
  | u :: us, ds, hu, _ => by
    obtain ⟨a, ha⟩ := digit_has (hu u (.head _))
    unfold digitsOf
    rw [ha]
    exact digitsOf_has us _ (fun v hv => hu v (.tail _ hv)) (.inr nofun)

/-- What `digitsParser` does with a text. -/
theorem digits_parsed (us : List Nat) : digitsParser.parse n%"StringNumericLiteral" 0 false us = match digitsOf us none with
    | some ds => .ok (literalOf ds)
    | none => .error (.syntaxError 0) := by
  show (match true, digitsOf us none with | true, some ds => Except.ok (literalOf ds) | true, none => .error (ParseFailure.syntaxError 0) | false, _ => .error (ParseFailure.unsupported _)) = _
  cases digitsOf us none <;> rfl

/-- What `digitsParser` reads is the number that the digits spell. -/
theorem parses_digits {us : List Nat} {root : ParseNode} (h : digitsParser.parse n%"StringNumericLiteral" 0 false us = .ok root) : ∃ t n, root = literalOf t ∧ decimalOf t = some n ∧ n = us.foldl (fun n u => 10 * n + (u - 0x30)) 0 := by
  rw [digits_parsed] at h
  split at h
  · next ds hds => cases h; exact ⟨ds, _, rfl, digitsOf_is us none 0 nofun (fun _ => rfl) hds, rfl⟩
  · cases h

/-- spec 005 FR13: what is asked of a parser is not too much: one that reads decimal digits alone has it. -/
theorem digits_are_read {P : Machine.Program} (hp : P.parser = digitsParser) (early : ∀ a ∈ decimals, P.earlyErrors.find? a = none) : ReadsLiterals P where
  early us root h n hn := by
    rw [hp] at h
    obtain ⟨t, v, rfl, ht, _⟩ := parses_digits h
    have top {a : Name} (ha : a ∈ [n%"StringNumericLiteral.2", n%"StrNumericLiteral.1", n%"StrDecimalLiteral.1", n%"StrUnsignedDecimalLiteral.4"]) (e : n.alt = a) : P.earlyErrors.find? n.alt = none := by
      rw [e]; exact early a (by simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; rcases ha with rfl | rfl | rfl | rfl <;> decide)
    have absent {first : Bool} {rest : List ParseNode} : ParseNode.absent.earlyErrorNodes first rest = rest := by unfold ParseNode.earlyErrorNodes; rfl
    unfold literalOf at hn
    simp only at hn
    rcases node_asked hn with e | hn
    · exact top (by decide) e
    · simp only [ParseNode.earlyErrorNodesList, absent] at hn
      rcases node_asked hn with e | hn
      · exact top (by decide) e
      · rcases node_asked hn with e | hn
        · exact top (by decide) e
        · rcases node_asked hn with e | hn
          · exact top (by decide) e
          · simp only [ParseNode.earlyErrorNodesList, absent] at hn
            rcases decimals_asked t v ht false [] n hn with h | h
            · exact early _ h
            · cases h
  index us i h _ := by
    rw [hp]
    obtain ⟨t, ht⟩ := digitsOf_has us none h.1 (.inl h.2.1)
    have hr : digitsParser.parse n%"StringNumericLiteral" 0 false us = .ok (literalOf t) := by rw [digits_parsed, ht]
    rw [hr]
    exact (digitsOf_is us none 0 nofun (fun _ => rfl) ht).trans (congrArg some h.2.2.2)

/-! ## A program -/

/-- As `EcmaEngine.OrdinaryTest.callEach`, with two indices of the String more. -/
def callEach : List Instr := [
  call n%"IsExtensible" [], call n%"GetPrototypeOf" [], call n%"SetPrototypeOf" [.var 2], call n%"GetPrototypeOf" [],
  call n%"GetOwnProperty" [key u%"0"], call n%"GetOwnProperty" [key u%"1"], call n%"GetOwnProperty" [key u%"2"], call n%"GetOwnProperty" [key u%"constant"], call n%"GetOwnProperty" [key u%"variable"],
  call n%"GetOwnProperty" [key u%"missing"],
  call n%"DefineOwnProperty" [key u%"0", descriptor [n%"Value"] [key u%"a"]], call n%"DefineOwnProperty" [key u%"0", descriptor [n%"Value"] [key u%"c"]],
  call n%"DefineOwnProperty" [key u%"1", descriptor [n%"Configurable"] [.lit (.bool true)]], call n%"DefineOwnProperty" [key u%"2", descriptor [n%"Value", n%"Configurable"] [one, .lit (.bool true)]],
  call n%"DefineOwnProperty" [key u%"constant", descriptor [n%"Value"] [one]], call n%"DefineOwnProperty" [key u%"constant", descriptor [n%"Value"] [two]],
  call n%"HasProperty" [key u%"1"], call n%"HasProperty" [key u%"constant"], call n%"Get" [key u%"0", o], call n%"Get" [key u%"constant", o], call n%"Get" [key u%"variable", o],
  call n%"Set" [key u%"0", two, o], call n%"Set" [key u%"constant", two, o], call n%"Set" [key u%"variable", two, o], call n%"GetOwnProperty" [key u%"variable"],
  call n%"Delete" [key u%"1"], call n%"Delete" [key u%"2"], call n%"Delete" [key u%"constant"], call n%"OwnPropertyKeys" [], call n%"PreventExtensions" []]

/-- It makes a realm, for ParseText makes *SyntaxError* objects of a key that is no Number, and the String object of `"ab"` by StringCreate (§10.4.3.4). -/
def main : Proc where
  id := n%"The main algorithm of a test that calls the internal methods of a String object"
  size := 3
  onLimit := .passes
  code := ⟨(([
    .call 1 (.alg n%"InitializeHostDefinedRealm") [], .call 0 (.alg n%"StringCreate") [key u%"ab", .lit .null], .call 2 (.alg n%"OrdinaryObjectCreate") [.lit .null],
    call n%"DefineOwnProperty" [key u%"constant", descriptor [n%"Value", n%"Writable", n%"Enumerable", n%"Configurable"] [one, .lit (.bool false), .lit (.bool true), .lit (.bool false)]],
    call n%"DefineOwnProperty" [key u%"variable", descriptor [n%"Value", n%"Writable", n%"Enumerable", n%"Configurable"] [one, .lit (.bool true), .lit (.bool true), .lit (.bool false)]]] : List Instr)
      ++ callEach ++ callEach ++ [Instr.ret one]).map fun i => ⟨0, i⟩⟩

def program : Machine.Program := adding main (es2026With digitsParser)

/-! ## What the theorem says of this program -/

/-- The check accepts the main algorithm: it changes the object by its internal methods alone. -/
theorem main_is_checked : flows main (entriesOf main.id) = true ∧ minds main = true ∧ ((writing ++ keeping).all fun a => Nat.blt (ownerOf 8 a) main.id) = true := by decide +kernel

/-- The algorithms that read a key stand before it, too. -/
theorem keys_are_below : ((naming ++ keying ++ pointing).all fun a => Nat.blt (ownerOf 8 a) main.id) = true := by decide +kernel

theorem setting : Setting M program host := (the_standard answers digitsParser host_keeps).adding host_keeps main_is_checked.1 rfl main_is_checked.2.1 (by decide) main_is_checked.2.2

set_option maxRecDepth 100000 in
/-- The steps behind the Numbers of keys are settled in it. -/
theorem program_is_settled : isSettled program = true := by kernel_computes

theorem rules_adding (q : Proc) (P : Machine.Program) (op alt : Name) : rulesAt (adding q P) op alt = rulesAt P op alt := rfl
theorem early_adding (q : Proc) (P : Machine.Program) (a : Name) : (adding q P).earlyErrors.find? a = P.earlyErrors.find? a := rfl

/-- What the digits of a key need is there, too, when an algorithm stands behind the ones that they need. -/
theorem keys_adding {q : Proc} {parser : ParserOps} (above : ((naming ++ keying ++ pointing).all fun a => Nat.blt (ownerOf 8 a) q.id) = true) (h : HasKeys (es2026With parser)) : HasKeys (adding q (es2026With parser)) := by
  have below {a : AlgId} (ha : a ∈ naming ++ keying ++ pointing) : (adding q (es2026With parser)).def? a = (es2026With parser).def? a :=
    def?_below (Nat.le_of_ble_eq_true (List.all_eq_true.1 above a ha))
  refine ⟨fun a ha => (below ?_).trans (h.steps a ha), ⟨fun a ha => (below ?_).trans (h.names.steps a ha), fun op ho alt ha => (rules_adding _ _ op alt).trans (h.names.rules op ho alt ha)⟩,
    fun a ha => (below ?_).trans (h.points a ha), fun a ha => (early_adding _ _ a).trans (h.early a ha)⟩
  · simp only [List.mem_append]; exact .inl (.inr ha)
  · simp only [List.mem_append]; exact .inl (.inl ha)
  · simp only [List.mem_append]; exact .inr ha

/-- The rest that the digits of a key need is that of ES2026. -/
theorem has_keys : HasKeys program := keys_adding keys_are_below the_standard_is_fit.has_keys

theorem reads : ReadsNumbers program ∧ ReadsIndices M program :=
  have h := digits_are_read (P := program) rfl has_keys.early
  ⟨reads_numbers program_is_settled h has_keys.points, reads_indices h has_keys (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)⟩

/-- Whether an object is a String object (`IsStringObject`), to be computed. -/
def isStringObject (σ : M.Store) (o : Ref) : Bool :=
  (M.kind σ o == some n%"Object") &&
  [n%"GetPrototypeOf", n%"SetPrototypeOf", n%"IsExtensible", n%"PreventExtensions", n%"HasProperty", n%"Get", n%"Set", n%"Delete"].all (fun m => match M.field σ o m with | .absent => true | _ => false) &&
  [(n%"GetOwnProperty", n%"String exotic object.[[GetOwnProperty]]"), (n%"DefineOwnProperty", n%"String exotic object.[[DefineOwnProperty]]"), (n%"OwnPropertyKeys", n%"String exotic object.[[OwnPropertyKeys]]")].all
    (fun (m, g) => match M.field σ o m with | .alg a => a == g | _ => false) &&
  (match M.field σ o n%"Extensible" with | .bool _ => true | _ => false) &&
  match M.field σ o n%"StringData" with
  | .str t => Nat.ble (M.strLength t) 4294967295 && (M.propKeys σ o).all fun k => match k with
    | .str s => match Prim.arrayIndex? s with
      | some i => !Nat.blt i (M.strLength t)
      | none => true
    | .sym _ => true
  | _ => false

theorem isStringObject_ok {σ : M.Store} {o : Ref} (h : isStringObject σ o = true) : IsStringObject σ o := by
  unfold isStringObject at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩ := h
  have field {m g : Name} (hm : (m, g) ∈ [(n%"GetOwnProperty", n%"String exotic object.[[GetOwnProperty]]"), (n%"DefineOwnProperty", n%"String exotic object.[[DefineOwnProperty]]"),
      (n%"OwnPropertyKeys", n%"String exotic object.[[OwnPropertyKeys]]")]) : M.field σ o m = .alg g := by
    have := List.all_eq_true.1 h₃ _ hm
    simp only at this
    split at this
    · next a e => rw [e, Machine.eq_of_beq this]
    · cases this
  refine ⟨LawfulBEq.eq_of_beq h₁, fun m hm => ?_, field (by decide), field (by decide), field (by decide), ?_, ?_⟩
  · have := List.all_eq_true.1 h₂ m hm
    split at this
    · next e => exact e
    · cases this
  · split at h₄
    · next b e => exact ⟨b, e⟩
    · cases h₄
  · split at h₅
    · next t e =>
      rw [Bool.and_eq_true] at h₅
      refine ⟨t, e, Nat.le_of_ble_eq_true h₅.1, fun k i hi hlt => ?_⟩
      cases hp : M.prop σ o (.str k) with
      | none => rfl
      | some p =>
        have hs := M.laws.prop_isSome σ o (.str k)
        rw [hp] at hs
        obtain ⟨k', hk', e'⟩ := List.any_eq_true.1 hs.symm
        cases Invariants.key_eq e'
        have := List.all_eq_true.1 h₅.2 _ hk'
        simp only [hi] at this
        rw [show Nat.blt i (M.strLength t) = true from Nat.ble_eq_true_of_le hlt] at this
        cases this
    · cases h₅

/-- spec 010 FR12 (§6.1.7.3): the theorem speaks of this history: whatever is computed, it has nothing that breaks a rule, if the object is a String object where each call begins. -/
theorem the_program_keeps {c : Config M host} (hs : start program host main.id [] () = .ok c) {cs : Array (Config M host)} (hc : cs = (trail program host 20000 c).toArray) (o : Ref)
    (order : ((seenIn program (at' cs c) (cs.size - 1) o).map (·.ends)).Pairwise (· < ·)) (ends : ∀ x ∈ seenIn program (at' cs c) (cs.size - 1) o, x.ends ≤ cs.size - 1)
    (string : ∀ x ∈ seenIn program (at' cs c) (cs.size - 1) o, isStringObject (at' cs c x.begins).store o = true) :
    ∀ r ∈ rules .undefined (fun _ _ => false), keeps r (history (seenIn program (at' cs c) (cs.size - 1) o)) = true :=
  seen_keeps setting (by rfl) hs hc o order ends fun x hx => (isStringObject_ok (string x hx)).faithful reads.1 reads.2

/-- spec 005 FR13: none of it is assumed in vain. -/
def holds : Bool := asked program main.id isStringObject == some true

#guard holds

/-! ## Texts with a wrong step -/

/-- spec 010 FR12, spec 005 FR13: the program sees 111 calls of its object, some of them while another one runs, and breaks no rule. In each of these texts one step is wrong, and the same program
breaks a rule:
- a code unit becomes another one: a descriptor fits what is there whatever it says (§10.1.6.2), or is not looked at (§10.4.3.2, step 2.b);
- [[GetOwnProperty]] forgets the code units (§10.4.3.1, step 3), or those behind the first one (§10.4.3.5, step 8);
- [[OwnPropertyKeys]] leaves out the code units (§10.4.3.3, step 5), or the properties with other names (step 7). -/
def found : List (Option (Nat × List Nat)) := [program,
  changed program n%"IsCompatiblePropertyDescriptor" (putting 0 (.eval 3 (.lit (.bool true)))),
  changed program n%"String exotic object.[[DefineOwnProperty]]" (putting 4 (.ret (.asCompletion (.lit (.bool true))))),
  changed program n%"String exotic object.[[GetOwnProperty]]" (putting 3 (.eval 3 (.lit .undefined))),
  changed program n%"StringGetOwnProperty" (putting 10 (.branch (.compare .ge (.prim .toMath [.var 2]) (.lit (.math 1 1))) 1)),
  changed program n%"String exotic object.[[OwnPropertyKeys]]" (putting 5 (.jump 4)),
  changed program n%"String exotic object.[[OwnPropertyKeys]]" (putting 19 (.jump 2))].map (brokenBy · main.id)

#guard found == [some (111, []), some (111, [8]), some (111, [8]), some (121, [9, 18]), some (116, [18]), some (111, [17]), some (111, [17])]

end EcmaEngine.StringObjectTest
