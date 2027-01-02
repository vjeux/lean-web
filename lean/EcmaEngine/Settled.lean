import EcmaEngine.Everywhere
import EcmaEngine.Lines
import EcmaEngine.Ordinary

/-!
# What a key that is a Number rests on (§7.1.21)

Which Number a key is can be told by its text alone (`canonical_one`) when the steps that read a |StringNumericLiteral| and write a Number only calculate and call each other, and return Numbers and
Strings. `isSettled` asks that of a program, for the kernel. What the parser makes of a text is asked of the parser (`ReadsLiterals`): its tree for a |StringNumericLiteral| has no production with an
early error, and the decimal digits of an index are the literal of that number. `Run.NumericKeysTest` proves both of the parser that runs (`EcmaParse`), for ES2026 and for it with Annex B.
-/

namespace EcmaEngine.Invariants

open Ecma Ecma.Machine EcmaEngine.ShortcutCorrect EcmaEngine.ShortcutCorrect.Keys EcmaEngine.Additions KernelTest EcmaEngine.Everywhere Ecma.Terms

variable {P : Machine.Program} {op : Name} {t : SdoTable} {r : Rule} {n n' : ParseNode}

/-! ## The rules of an operation -/

/-- What a node finds in a table is a rule of it. -/
def IsRule (t : SdoTable) (r : Rule) : Prop := (∃ alt rs, t.rules.find? alt = some rs ∧ r ∈ rs) ∨ t.otherwise = some r

theorem ruleFor_mem {ks : List ParseNode} {r : Rule} : ∀ {rs : List Rule}, ruleFor ks rs = some r → r ∈ rs
  | [], h => by cases h
  | r' :: rs, h => by
    unfold ruleFor at h
    split at h
    · cases h; exact .head _
    · exact .tail _ (ruleFor_mem h)

mutual
theorem findRule_isRule {t : SdoTable} {r : Rule} {n' : ParseNode} : ∀ {n : ParseNode}, findRule t n = some (r, n') → IsRule t r
  | .node i a p s x y ks cs, h => by
    unfold findRule at h
    split at h
    · next hr =>
      cases h
      unfold ruleOf at hr
      split at hr
      · next rs hrs => exact .inl ⟨a, rs, hrs, ruleFor_mem hr⟩
      · cases hr
    · split at h
      · next ho => cases h; exact .inr ho
      · split at h
        · exact findOnly_isRule h
        · cases h
  | .term .., h | .absent, h => by unfold findRule at h; cases h
theorem findOnly_isRule {t : SdoTable} {r : Rule} {n' : ParseNode} : ∀ {ks : List ParseNode}, findOnly t ks = some (r, n') → IsRule t r
  | [], h => by unfold findOnly at h; cases h
  | k :: ks, h => by
    unfold findOnly at h
    split at h
    · next hk => cases h; exact findRule_isRule hk
    · exact findOnly_isRule h
end

/-- The algorithms of the rules of an operation. -/
def rulesOf (P : Machine.Program) (op : Name) : List AlgId := match P.sdos.find? op with
  | some t => (t.rules.toList.flatMap fun (_, rs) => rs.map (·.proc)) ++ (match t.otherwise with | some r => [r.proc] | none => [])
  | none => []

/-- What a table has under a name is among its entries. -/
theorem find?_toList {α : Type} {m : Notation.NameMap α} {x : Name} {v : α} (h : m.find? x = some v) : ∃ e ∈ m.toList, e.2 = v := by
  refine Classical.byContradiction fun hn => ?_
  have hall : all (fun w => @decide (w ≠ v) (Classical.propDecidable _)) m = true := all_iff.2 fun e he => @decide_eq_true _ (Classical.propDecidable _) fun e' => hn ⟨e, he, e'⟩
  have hv := Lines.find?_all hall h
  exact @of_decide_eq_true (v ≠ v) (Classical.propDecidable _) hv rfl

/-- The rule that a node finds is one of those. -/
theorem rulesOf_mem (ht : P.sdos.find? op = some t) (h : findRule t n = some (r, n')) : r.proc ∈ rulesOf P op := by
  unfold rulesOf
  rw [ht]
  refine List.mem_append.2 ?_
  rcases findRule_isRule h with ⟨alt, rs, hrs, hr⟩ | h
  · obtain ⟨e, he, rfl⟩ := find?_toList hrs
    exact .inl (List.mem_flatMap.2 ⟨e, he, List.mem_map_of_mem hr⟩)
  · refine .inr ?_
    rw [h]; exact .head _

/-! ## The check -/

/-- The algorithms that StringNumericValue and Number::toString come to. -/
def settling (P : Machine.Program) : List AlgId := rulesOf P n%"StringNumericValue" ++ rulesOf P n%"MV" ++ [n%"RoundMVResult", n%"Number::toString"]

/-- Whether an instruction only calculates, or calls an algorithm of the list. -/
def staysIn (all_ : List AlgId) (i : Instr) : Bool := isComparable i && match i with
  | .call _ (.alg g) _ => all_.contains g
  | .call _ (.sdo op) _ => Nat.beq op n%"StringNumericValue" || Nat.beq op n%"MV"
  | _ => true

/-- Whether an algorithm is called by the name that it has in the list, throws no error at a limit, and its steps stay in the list. -/
def isSettling (P : Machine.Program) (all_ : List AlgId) (a : AlgId) : Bool := match P.def? a with
  | some (.proc q) => Nat.beq q.id a && q.params.all (· != .rest) && (match q.onLimit with | .throws => false | _ => true) && q.code.toList.all fun l => staysIn all_ l.instr
  | _ => false

/-- Whether an algorithm is called by its name and returns only Numbers. -/
def givesNumber (P : Machine.Program) (a : AlgId) : Bool := match P.def? a with
  | some (.proc q) => Nat.beq q.id a && returnsNumber q.params.length q.code.toList
  | _ => false

/-- The same of Number::toString and Strings. -/
def givesText (P : Machine.Program) : Bool := match P.def? n%"Number::toString" with
  | some (.proc q) => Nat.beq q.id n%"Number::toString" && returnsText q.code.toList
  | _ => false

/-- All that the kernel asks of a program. -/
def isSettled (P : Machine.Program) : Bool :=
  (settling P).all (isSettling P (settling P)) && (n%"RoundMVResult" :: rulesOf P n%"StringNumericValue").all (givesNumber P) && givesText P

/-- What is asked of a parser for a |StringNumericLiteral|: its tree has no production with an early error, and it doesn't refuse the decimal digits of an index, and has them as the literal of that
number if it has a tree for them. `Run.NumericKeysTest` proves it of the parser that runs. -/
structure ReadsLiterals (P : Machine.Program) : Prop where
  early : ∀ us root, P.parser.parse n%"StringNumericLiteral" 0 false us = .ok root → ∀ n ∈ root.earlyErrorNodes false [], P.earlyErrors.find? n.alt = none
  index : ∀ us i, IsDecimal i us → i < 9007199254740992 → match P.parser.parse n%"StringNumericLiteral" 0 false us with
    | .ok root => wholeOf root = some i
    | .error (.syntaxError _) => False
    | .error _ => True

/-! ## What the check says -/

theorem settling_closed (h : (settling P).all (isSettling P (settling P)) = true) : Closed P (· ∈ settling P) ∧ ∀ a q, a ∈ settling P → P.def? a = some (.proc q) → q.onLimit ≠ .throws := by
  have at_ {a : AlgId} (ha : a ∈ settling P) : ∃ q, P.def? a = some (.proc q) ∧ q.id = a ∧ q.params.all (· != .rest) = true ∧ q.onLimit ≠ .throws ∧ ∀ l ∈ q.code.toList, staysIn (settling P) l.instr = true := by
    have h := List.all_eq_true.1 h a ha
    unfold isSettling at h
    split at h
    · next q hq =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ := h
      exact ⟨q, hq, Nat.eq_of_beq_eq_true h₁, h₂, (fun e => by rw [e] at h₃; cases h₃), List.all_eq_true.1 h₄⟩
    · cases h
  refine ⟨⟨fun a ha => (at_ ha).imp fun _ h => h.1, fun a q ha hq => ?_, fun a pc p i ha hf => ?_⟩, fun a q ha hq => ?_⟩
  · obtain ⟨q', hq', h₁, h₂, _⟩ := at_ ha
    rw [hq] at hq'; cases hq'; exact ⟨h₁, h₂⟩
  · obtain ⟨q, hq, _, _, _, h⟩ := at_ ha
    have h := h _ (List.mem_of_getElem? (fetch_line hq hf))
    unfold staysIn at h
    rw [Bool.and_eq_true] at h
    refine ⟨h.1, ?_⟩
    have h := h.2
    cases i with
    | call d f args =>
      cases f with
      | alg g => exact List.contains_iff_mem.1 h
      | sdo op =>
        rw [Bool.or_eq_true] at h
        have hr {op : Name} (hop : rulesOf P op ⊆ settling P) {table n r n'} (ht : P.sdos.find? op = some table) (hr : findRule table n = some (r, n')) : r.proc ∈ settling P := hop (rulesOf_mem ht hr)
        rcases h with h | h <;> obtain rfl := Nat.eq_of_beq_eq_true h
        · exact ⟨rfl, fun _ _ _ _ => hr fun a ha => by unfold settling; simp only [List.mem_append]; exact .inl (.inl ha)⟩
        · exact ⟨rfl, fun _ _ _ _ => hr fun a ha => by unfold settling; simp only [List.mem_append]; exact .inl (.inr ha)⟩
      | _ => exact trivial
    | _ => exact trivial
  · obtain ⟨q', hq', _, _, h, _⟩ := at_ ha
    rw [hq] at hq'; cases hq'; exact h

theorem no_closures {M : Model} {tree : Ref} : ∀ {ns : List ParseNode}, (∀ n ∈ ns, P.earlyErrors.find? n.alt = none) → earlyErrorClosures (M := M) P tree ns = []
  | [], _ => rfl
  | n :: ns, h => by
    unfold earlyErrorClosures
    rw [h n (.head _)]
    exact no_closures fun n' hn => h n' (.tail _ hn)

/-- spec 010 FR12 (§7.1.21): a program that the check accepts reads Numbers in keys in a way that is settled, with a parser that has no early errors in a |StringNumericLiteral|. -/
theorem reads_numbers (h : isSettled P = true) (hp : ReadsLiterals P) (points : Points.HasPoints P) : ReadsNumbers P := by
  unfold isSettled at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := h
  obtain ⟨closed, calm⟩ := settling_closed h₁
  have toString_ : n%"Number::toString" ∈ settling P := by unfold settling; simp
  have round : n%"RoundMVResult" ∈ settling P := by unfold settling; simp
  have rules {table n r n'} (ht : P.sdos.find? n%"StringNumericValue" = some table) (hr : findRule table n = some (r, n')) : r.proc ∈ rulesOf P n%"StringNumericValue" := rulesOf_mem ht hr
  have into {a : AlgId} (ha : a ∈ rulesOf P n%"StringNumericValue") : a ∈ settling P := by unfold settling; simp only [List.mem_append]; exact .inl (.inl ha)
  refine ⟨fun g hg => ⟨_, closed, ?_, calm⟩, fun table n r n' ht hr => ⟨_, closed, into (rules ht hr), calm⟩, ⟨⟨_, closed, toString_, fun table n r n' ht hr => into (rules ht hr)⟩, fun g q hq hg => ?_, fun q hq => ?_⟩, ?_, points⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact toString_
    · exact round
  · have hm : g ∈ n%"RoundMVResult" :: rulesOf P n%"StringNumericValue" := by
      rcases hg with rfl | ⟨table, n, r, n', ht, hr, rfl⟩
      · exact .head _
      · exact .tail _ (rules ht hr)
    have h := List.all_eq_true.1 h₂ g hm
    unfold givesNumber at h
    rw [hq] at h
    simp only [Bool.and_eq_true] at h
    exact ⟨Nat.eq_of_beq_eq_true h.1, h.2⟩
  · unfold givesText at h₃
    rw [hq] at h₃
    simp only [Bool.and_eq_true] at h₃
    exact ⟨Nat.eq_of_beq_eq_true h₃.1, h₃.2⟩
  · intro M t root tree hr
    exact no_closures (hp.early _ _ hr)

/-- The same of the texts of indices, in a model that has room for them (spec 004 FR1). -/
theorem reads_indices {M : Model} (hp : ReadsLiterals P) (keys : HasKeys P) (bits : 64 ≤ M.limits.bigIntBits) (room : 21 ≤ M.limits.stringLength) : ReadsIndices M P where
  keys := keys
  bits := bits
  room := room
  index t i h := by
    obtain ⟨hd, hi⟩ := integerIndex_iff.1 h
    obtain ⟨e₁, e₂⟩ := Keys.encode_digits _ (Keys.digits_below h)
    have hs : sourceOf t = t := M.laws.strUnits_inj _ _ (by unfold sourceOf; rw [e₂, e₁, M.laws.strUnits_of _ (M.laws.strUnits_lt t)])
    unfold parsedNumber
    rw [hs]
    exact hp.index _ i hd hi

end EcmaEngine.Invariants
