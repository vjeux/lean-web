import EcmaEngine.ArrayObjectTest
import EcmaEngine.TypedArrayObjectTest
import EcmaParse.Es2026.AnnexB.Parser
import EcmaParse.Es2026.Parser

/-!
# What the parser makes of a key that is a Number (§7.1.4.1, §7.1.21)

Which Number a key of a String object is is found by parsing it as a |StringNumericLiteral|. Two things of the parser are asked for that (`Invariants.ReadsLiterals`), and here they are proved of the
one that runs, from what is proved of it for every grammar (`Lexer.whole_spec`): the productions that such a text can be parsed by have no early errors, and the grammar derives decimal digits as the
literal of their number. So nothing is assumed of a parser in `string_objects_keep`, `arrays_keep` and `typed_arrays_keep` below (spec 010 FR12).
-/

namespace Run.NumericKeysTest

open Ecma Ecma.Machine Ecma.Notation Ecma.Terms EcmaParse EcmaEngine EcmaEngine.Invariants EcmaEngine.ShortcutCorrect

/-! ## The alternatives in a tree -/

/-- Every node of a tree has one of these alternatives; a run of code points has none. -/
inductive AllIn (S : List Name) : Raw → Prop
  | absent : AllIn S .absent
  | leaf {s e c} : AllIn S (.leaf s e c)
  | node {a m ks} (h : a = 0 ∨ a ∈ S) (hk : ∀ k ∈ ks, AllIn S k) : AllIn S (.node a m ks)

/-- Whether a part refers to none but these nonterminals. -/
def staysIn (N : List Name) : Part → Bool
  | .inst nt _ => N.any (Nat.beq nt)
  | .opt p => staysIn N p
  | _ => true

/-- Whether the alternatives of these nonterminals are in `S` and refer to none but these. -/
def isClosed (G : Prods) (N S : List Name) : Bool := N.all fun nt => match G.find? nt with
  | none => true
  | some p => p.alternatives.all fun a => S.any (Nat.beq a.id) && match readSymbols G .codePoints a.symbols with
    | none => true
    | some qs => qs.all (staysIn N)

theorem mem_of_any {x : Nat} {xs : List Nat} (h : xs.any (Nat.beq x) = true) : x ∈ xs := by
  obtain ⟨y, hy, he⟩ := List.any_eq_true.1 h
  rw [Nat.eq_of_beq_eq_true he]; exact hy

theorem staysIn_mark {N : List Name} {s : Semi} : ∀ {p : Part}, staysIn N (p.mark s) = staysIn N p
  | .elem e => by unfold Part.mark; split <;> first | rfl | (next h => cases h; rfl) | (next h => cases h)
  | .text _ | .inst _ _ | .check _ => rfl
  | .opt p => staysIn_mark (p := p)

theorem staysIn_at {N : List Name} {lv : Level} {m : Nat} {p : Part} : staysIn N (p.at lv m) = staysIn N p := by
  unfold Part.at; split <;> rfl

/-- The parts of an alternative of a closed set stay in it, in every instance. -/
theorem parts_stay {G : Prods} {N S : List Name} (hc : isClosed G N S = true) {nt : Name} (hn : nt ∈ N) {p : Production} (hp : G.find? nt = some p) {a : Alternative} (ha : a ∈ p.alternatives) :
    a.id ∈ S ∧ ∀ {m qs}, readAlternative G .codePoints p m a = some qs → ∀ q ∈ qs, staysIn N q = true := by
  have h := List.all_eq_true.1 hc nt hn
  rw [hp] at h
  have h := List.all_eq_true.1 h a ha
  rw [Bool.and_eq_true] at h
  refine ⟨mem_of_any h.1, fun {m qs} hr q hq => ?_⟩
  unfold readAlternative at hr
  simp only at hr
  split at hr
  · cases hs : readSymbols G .codePoints a.symbols with
    | none => rw [hs] at hr; cases hr
    | some rs =>
      rw [hs] at hr h
      cases hr
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq
      rw [staysIn_at, staysIn_mark]
      exact List.all_eq_true.1 h.2 r hr
  · cases hr

/-- What is derived from a nonterminal of a closed set has alternatives of it alone. -/
theorem parts_in {G : Prods} {R : Reading} {N S : List Name} (hc : isClosed G N S = true) (leaves : ∀ j e r, R.elem j e r → AllIn S r) {env : Name → Bool} {ps : List Part} {j i : Nat} {ks ks' : List Raw}
    (h : Parts G .codePoints R env ps j i ks ks') : (∀ p ∈ ps, staysIn N p = true) → (∀ k ∈ ks, AllIn S k) → ∀ k ∈ ks', AllIn S k := by
  have texts : ∀ {cs : List Nat} {j : Nat} {rs : List Raw}, ReadsText R cs j rs → ∀ r ∈ rs, AllIn S r := by
    intro cs
    induction cs with
    | nil => intro j rs h r hr; cases h; cases hr
    | cons c cs ih =>
      rintro j rs ⟨r, rs', h₁, h₂, rfl⟩ r' hr
      rcases List.mem_cons.1 hr with rfl | hr
      · exact leaves _ _ _ h₁
      · exact ih h₂ _ hr
  induction h with
  | nil => exact fun _ hk => hk
  | elem hr _ ih => exact fun hp hk => ih (fun p h => hp p (.tail _ h)) (List.forall_mem_cons.2 ⟨leaves _ _ _ hr, hk⟩)
  | text hr _ ih => exact fun hp hk => ih (fun p h => hp p (.tail _ h)) (List.forall_mem_cons.2 ⟨.node (.inl rfl) (texts hr), hk⟩)
  | inst hg ha hr _ _ ih₁ ih₂ =>
    intro hp hk
    obtain ⟨hs, hq⟩ := parts_stay hc (mem_of_any (hp _ (.head _))) hg ha
    refine ih₂ (fun p h => hp p (.tail _ h)) (List.forall_mem_cons.2 ⟨.node (.inr hs) fun k h => ?_, hk⟩)
    exact ih₁ (hq hr) nofun k (List.mem_reverse.1 h)
  | check _ _ ih => exact fun hp hk => ih (fun p h => hp p (.tail _ h)) hk
  | absent _ ih => exact fun hp hk => ih (fun p h => hp p (.tail _ h)) (List.forall_mem_cons.2 ⟨.absent, hk⟩)
  | @present _ q _ _ _ _ _ _ ih => exact fun hp hk => ih (List.forall_mem_cons.2 ⟨hp (.opt q) (.head _), fun p h => hp p (.tail _ h)⟩) hk

theorem derives_in {G : Prods} {U : EcmaParse.Unicode} {cs : List Ch} {N S : List Name} (hc : isClosed G N S = true) {nt : Name} (hn : nt ∈ N) {m j i : Nat} {t : Raw}
    (h : Derives G .codePoints (lexReading U cs) nt m j i t) : AllIn S t := by
  obtain ⟨p, a, qs, ks, hg, ha, hr, hp, rfl⟩ := h
  obtain ⟨hs, hq⟩ := parts_stay hc hn hg ha
  refine .node (.inr hs) fun k hk => parts_in hc ?_ hp (hq hr) nofun k (List.mem_reverse.1 hk)
  rintro j e r ⟨c, _, _, rfl⟩; exact .leaf

mutual
/-- The Parse Node of such a tree asks for the early errors of these alternatives alone. -/
theorem node_asks {S : List Name} {strict first : Bool} {pos : Nat} : ∀ (t : Raw) (id : Nat) (rest : List ParseNode), AllIn S t →
    ∀ n ∈ (Finish.lexNode strict pos t id).1.earlyErrorNodes first rest, n.alt ∈ S ∨ n ∈ rest
  | .absent, id, rest, _, n, hn => by rw [Finish.lexNode, ParseNode.earlyErrorNodes] at hn <;> first | exact .inr hn | nofun
  | .leaf _ _ _, id, rest, _, n, hn => by rw [Finish.lexNode, ParseNode.earlyErrorNodes] at hn <;> first | exact .inr hn | nofun
  | .node a m ks, id, rest, h, n, hn => by
    cases h with | node ha hk =>
    rw [Finish.lexNode] at hn
    split at hn
    · rw [ParseNode.earlyErrorNodes] at hn <;> first | exact .inr hn | nofun
    · next h0 =>
      have ha : a ∈ S := ha.resolve_left fun h => h0 (by rw [h]; rfl)
      rw [ParseNode.earlyErrorNodes] at hn
      simp only at hn
      have below (hn : n ∈ ParseNode.earlyErrorNodesList first (Finish.lexNodes strict pos ks (id + 1)).1 rest) := nodes_ask ks (id + 1) rest hk n hn
      split at hn
      · exact below hn
      · rcases List.mem_cons.1 hn with rfl | hn
        · exact .inl ha
        · exact below hn
theorem nodes_ask {S : List Name} {strict first : Bool} {pos : Nat} : ∀ (ks : List Raw) (id : Nat) (rest : List ParseNode), (∀ k ∈ ks, AllIn S k) →
    ∀ n ∈ ParseNode.earlyErrorNodesList first (Finish.lexNodes strict pos ks id).1 rest, n.alt ∈ S ∨ n ∈ rest
  | [], id, rest, _, n, hn => by rw [Finish.lexNodes, ParseNode.earlyErrorNodesList] at hn; exact .inr hn
  | k :: ks, id, rest, h, n, hn => by
    rw [Finish.lexNodes, ParseNode.earlyErrorNodesList] at hn
    rcases node_asks k id _ (h k (.head _)) n hn with hn | hn
    · exact .inl hn
    · exact nodes_ask ks _ rest (fun k hk => h k (.tail _ hk)) n hn
end

/-! ## Decimal digits -/

deriving instance DecidableEq for Part

/-- Whether a nonterminal has these parameters, and this alternative with these parts where none of them is set. -/
def hasAlternative (G : Prods) (nt : Name) (params : List Name) (alt : Name) (qs : List Part) : Bool := match G.find? nt with
  | none => false
  | some p => decide (p.params = params) && p.alternatives.any fun a => Nat.beq a.id alt && decide (readAlternative G .codePoints p 0 a = some qs)

/-- The alternatives that decimal digits are parsed by. -/
def digitAlternatives : List (Name × List Name × Name × List Part) := [
    (n%"StringNumericLiteral", [], n%"StringNumericLiteral.2", [.opt (.inst n%"StrWhiteSpace" []), .inst n%"StrNumericLiteral" [], .opt (.inst n%"StrWhiteSpace" [])]),
    (n%"StrNumericLiteral", [], n%"StrNumericLiteral.1", [.inst n%"StrDecimalLiteral" []]),
    (n%"StrDecimalLiteral", [], n%"StrDecimalLiteral.1", [.inst n%"StrUnsignedDecimalLiteral" []]),
    (n%"StrUnsignedDecimalLiteral", [], n%"StrUnsignedDecimalLiteral.4", [.inst n%"DecimalDigits" [⟨n%"Sep", .unset⟩], .opt (.inst n%"ExponentPart" [⟨n%"Sep", .unset⟩])]),
    (n%"DecimalDigits", [n%"Sep"], n%"DecimalDigits.1", [.inst n%"DecimalDigit" []]),
    (n%"DecimalDigits", [n%"Sep"], n%"DecimalDigits.2", [.inst n%"DecimalDigits" [⟨n%"Sep", .same⟩], .inst n%"DecimalDigit" []])] ++
  decimalDigits.map fun (alt, d) => (n%"DecimalDigit", [], alt, [.elem (.char (0x30 + d))])

def readsDigits (G : Prods) : Bool := digitAlternatives.all fun (nt, params, alt, qs) => hasAlternative G nt params alt qs

section
variable {G : Prods} {R : Reading} (hd : readsDigits G = true)
include hd

/-- One of them, as the beginning of a derivation. -/
theorem derives_by {nt alt : Name} {params : List Name} {qs : List Part} (hm : (nt, params, alt, qs) ∈ digitAlternatives) {j i : Nat} {ks : List Raw}
    (h : Parts G .codePoints R (isSet params 0) qs j i [] ks) : Derives G .codePoints R nt 0 j i (.node alt 0 ks.reverse) := by
  have := List.all_eq_true.1 hd _ hm
  simp only [hasAlternative] at this
  split at this
  · cases this
  · next p hp =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at this
    obtain ⟨hps, a, ha, hid, hr⟩ := this
    subst hps
    exact ⟨p, a, qs, ks, hp, ha, hr, h, by rw [Nat.eq_of_beq_eq_true hid]⟩

/-- The parameters that it is referred to with. -/
theorem params_of {nt alt : Name} {params : List Name} {qs : List Part} (hm : (nt, params, alt, qs) ∈ digitAlternatives) {p : Production} (hp : G.find? nt = some p) : p.params = params := by
  have := List.all_eq_true.1 hd _ hm
  simp only [hasAlternative, hp, Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.1

omit hd in
/-- What a nonterminal derives, where a part refers to it. -/
theorem inst_part {nt : Name} {args : List Arg} {env : Name → Bool} {ps : List Part} {j m i : Nat} {t : Raw} {ks ks' : List Raw} (h : Derives G .codePoints R nt 0 j m t)
    (hz : ∀ p, G.find? nt = some p → argMask env args p.params = 0) (rest : Parts G .codePoints R env ps m i (t :: ks) ks') : Parts G .codePoints R env (.inst nt args :: ps) j i ks ks' := by
  obtain ⟨p, a, qs, ks₁, hp, ha, hr, h, rfl⟩ := h
  have hz := hz p hp
  have := rest
  rw [← hz] at hr h this
  exact .inst hp ha hr h this

/-- One digit. -/
theorem digit_derives {u j : Nat} {r : Raw} (hu : 0x30 ≤ u ∧ u ≤ 0x39) (hr : R.elem j (.char u) r) : ∃ alt, find? alt decimalDigits = some (u - 0x30) ∧ Derives G .codePoints R n%"DecimalDigit" 0 j (j + 1) (.node alt 0 [r]) := by
  obtain ⟨d, hd', rfl⟩ : ∃ d, d < 10 ∧ u = 0x30 + d := ⟨u - 0x30, by omega, by omega⟩
  have one {alt : Name} (hm : (n%"DecimalDigit", [], alt, [Part.elem (.char (0x30 + d))]) ∈ digitAlternatives) : Derives G .codePoints R n%"DecimalDigit" 0 j (j + 1) (.node alt 0 [r]) := derives_by hd hm (.elem hr .nil)
  have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨n%"DecimalDigit.1", rfl, one (by decide)⟩
  · exact ⟨n%"DecimalDigit.2", rfl, one (by decide)⟩
  · exact ⟨n%"DecimalDigit.3", rfl, one (by decide)⟩
  · exact ⟨n%"DecimalDigit.4", rfl, one (by decide)⟩
  · exact ⟨n%"DecimalDigit.5", rfl, one (by decide)⟩
  · exact ⟨n%"DecimalDigit.6", rfl, one (by decide)⟩
  · exact ⟨n%"DecimalDigit.7", rfl, one (by decide)⟩
  · exact ⟨n%"DecimalDigit.8", rfl, one (by decide)⟩
  · exact ⟨n%"DecimalDigit.9", rfl, one (by decide)⟩
  · exact ⟨n%"DecimalDigit.10", rfl, one (by decide)⟩

/-- What is said of the trees of digits: their Parse Node has the value that the digits spell. -/
def Spells (t : Raw) (v : Nat) : Prop := ∀ strict pos id, decimalOf (Finish.lexNode strict pos t id).1 = some v

omit hd in
/-- The Parse Node of an alternative with its children. -/
theorem lexNode_eq' {strict : Bool} {pos alt args : Nat} {ks : List Raw} {id : Nat} (h : Nat.beq alt 0 = false) :
    (Finish.lexNode strict pos (.node alt args ks) id).1 = .node id alt args strict (Finish.startOf pos (Finish.lexNodes strict pos ks (id + 1)).1) (Finish.stopOf pos (Finish.lexNodes strict pos ks (id + 1)).1)
      (Finish.lexNodes strict pos ks (id + 1)).1 [] := by
  rw [Finish.lexNode, h]; rfl

omit hd in
/-- A digit's node. -/
theorem digit_node {alt d s e c : Nat} (h : find? alt decimalDigits = some d) (strict : Bool) (pos id : Nat) : decimalDigitOf (Finish.lexNode strict pos (.node alt 0 [.leaf s e c]) id).1 = some d := by
  have hne : Nat.beq alt 0 = false := by
    rw [← Bool.not_eq_true]
    intro hb
    rw [Nat.eq_of_beq_eq_true hb] at h
    cases h
  rw [lexNode_eq' hne]
  simp only [Finish.lexNodes, Finish.lexNode]
  exact h

end

/-- The code units `us` as digits from `j` on: each has a leaf. -/
def Digits (R : Reading) : Nat → List Nat → Prop
  | _, [] => True
  | j, u :: us => (0x30 ≤ u ∧ u ≤ 0x39) ∧ (∃ s e c, R.elem j (.char u) (.leaf s e c)) ∧ Digits R (j + 1) us

section
variable {G : Prods} {R : Reading} (hd : readsDigits G = true)
include hd

/-- More digits behind a tree of some. -/
theorem more_digits : ∀ (us : List Nat) (j i v : Nat) (t : Raw), Derives G .codePoints R n%"DecimalDigits" 0 j i t → Spells t v → Digits R i us →
    ∃ t', Derives G .codePoints R n%"DecimalDigits" 0 j (i + us.length) t' ∧ Spells t' (us.foldl (fun n u => 10 * n + (u - 0x30)) v)
  | [], j, i, v, t, h, hs, _ => ⟨t, h, hs⟩
  | u :: us, j, i, v, t, h, hs, ⟨hu, ⟨s, e, c, hr⟩, hus⟩ => by
    obtain ⟨alt, hf, h₁⟩ := digit_derives hd hu hr
    have both : Derives G .codePoints R n%"DecimalDigits" 0 j (i + 1) (.node n%"DecimalDigits.2" 0 [t, .node alt 0 [.leaf s e c]]) := by
      refine derives_by hd (params := [n%"Sep"]) (qs := [.inst n%"DecimalDigits" [⟨n%"Sep", .same⟩], .inst n%"DecimalDigit" []]) (by decide) (ks := [.node alt 0 [.leaf s e c], t]) ?_
      refine inst_part h (fun p hp => ?_) (inst_part h₁ (fun p hp => ?_) .nil)
      · rw [params_of hd (params := [n%"Sep"]) (alt := n%"DecimalDigits.1") (qs := [.inst n%"DecimalDigit" []]) (by decide) hp]; rfl
      · rw [params_of hd (params := []) (alt := n%"DecimalDigit.1") (qs := [.elem (.char 0x30)]) (by decide) hp]; rfl
    have spells : Spells (.node n%"DecimalDigits.2" 0 [t, .node alt 0 [.leaf s e c]]) (10 * v + (u - 0x30)) := fun strict pos id => by
      rw [lexNode_eq' (by decide)]
      simp only [Finish.lexNodes]
      unfold decimalOf
      rw [hs strict pos _, digit_node hf, Nat.mul_comm 10 v]
    obtain ⟨t', h', hs'⟩ := more_digits us j (i + 1) (10 * v + (u - 0x30)) _ both spells hus
    exact ⟨t', by rw [List.length_cons, show i + (us.length + 1) = i + 1 + us.length by omega]; exact h', hs'⟩

/-- A text of decimal digits is a |StringNumericLiteral|, and its Parse Node is the literal of their number. -/
theorem digits_derive {us : List Nat} (hne : us ≠ []) (h : Digits R 0 us) : ∃ t, Derives G .codePoints R n%"StringNumericLiteral" 0 0 us.length t ∧
    ∀ strict pos id, wholeOf (Finish.lexNode strict pos t id).1 = some (us.foldl (fun n u => 10 * n + (u - 0x30)) 0) := by
  cases us with
  | nil => exact absurd rfl hne
  | cons u us =>
    obtain ⟨hu, ⟨s, e, c, hr⟩, hus⟩ := h
    obtain ⟨alt, hf, h₁⟩ := digit_derives hd hu hr
    have first : Derives G .codePoints R n%"DecimalDigits" 0 0 1 (.node n%"DecimalDigits.1" 0 [.node alt 0 [.leaf s e c]]) := by
      refine derives_by hd (params := [n%"Sep"]) (qs := [.inst n%"DecimalDigit" []]) (by decide) (ks := [.node alt 0 [.leaf s e c]]) (inst_part h₁ (fun p hp => ?_) .nil)
      rw [params_of hd (params := []) (alt := n%"DecimalDigit.1") (qs := [.elem (.char 0x30)]) (by decide) hp]; rfl
    obtain ⟨t, h₂, hs⟩ := more_digits hd us 0 1 (10 * 0 + (u - 0x30)) _ first (fun strict pos id => by
      rw [lexNode_eq' (by decide)]
      simp only [Finish.lexNodes]
      unfold decimalOf
      simp only
      rw [digit_node hf, Nat.mul_zero, Nat.zero_add]) hus
    rw [Nat.add_comm] at h₂
    have h₃ : Derives G .codePoints R n%"StrUnsignedDecimalLiteral" 0 0 (us.length + 1) (.node n%"StrUnsignedDecimalLiteral.4" 0 [t, .absent]) := by
      refine derives_by hd (params := []) (qs := [.inst n%"DecimalDigits" [⟨n%"Sep", .unset⟩], .opt (.inst n%"ExponentPart" [⟨n%"Sep", .unset⟩])]) (by decide) (ks := [.absent, t]) (inst_part h₂ (fun p hp => ?_) (.absent .nil))
      rw [params_of hd (params := [n%"Sep"]) (alt := n%"DecimalDigits.1") (qs := [.inst n%"DecimalDigit" []]) (by decide) hp]; rfl
    have h₄ : Derives G .codePoints R n%"StrDecimalLiteral" 0 0 (us.length + 1) (.node n%"StrDecimalLiteral.1" 0 [.node n%"StrUnsignedDecimalLiteral.4" 0 [t, .absent]]) := by
      refine derives_by hd (params := []) (qs := [.inst n%"StrUnsignedDecimalLiteral" []]) (by decide) (ks := [.node n%"StrUnsignedDecimalLiteral.4" 0 [t, .absent]]) (inst_part h₃ (fun p hp => ?_) .nil)
      rw [params_of hd (params := []) (alt := n%"StrUnsignedDecimalLiteral.4") (qs := [.inst n%"DecimalDigits" [⟨n%"Sep", .unset⟩], .opt (.inst n%"ExponentPart" [⟨n%"Sep", .unset⟩])]) (by decide) hp]; rfl
    have h₅ : Derives G .codePoints R n%"StrNumericLiteral" 0 0 (us.length + 1) (.node n%"StrNumericLiteral.1" 0 [.node n%"StrDecimalLiteral.1" 0 [.node n%"StrUnsignedDecimalLiteral.4" 0 [t, .absent]]]) := by
      refine derives_by hd (params := []) (qs := [.inst n%"StrDecimalLiteral" []]) (by decide) (ks := [.node n%"StrDecimalLiteral.1" 0 [.node n%"StrUnsignedDecimalLiteral.4" 0 [t, .absent]]]) (inst_part h₄ (fun p hp => ?_) .nil)
      rw [params_of hd (params := []) (alt := n%"StrDecimalLiteral.1") (qs := [.inst n%"StrUnsignedDecimalLiteral" []]) (by decide) hp]; rfl
    refine ⟨.node n%"StringNumericLiteral.2" 0 [.absent, .node n%"StrNumericLiteral.1" 0 [.node n%"StrDecimalLiteral.1" 0 [.node n%"StrUnsignedDecimalLiteral.4" 0 [t, .absent]]], .absent], ?_, fun strict pos id => ?_⟩
    · refine derives_by hd (params := []) (qs := [.opt (.inst n%"StrWhiteSpace" []), .inst n%"StrNumericLiteral" [], .opt (.inst n%"StrWhiteSpace" [])]) (by decide)
        (ks := [.absent, .node n%"StrNumericLiteral.1" 0 [.node n%"StrDecimalLiteral.1" 0 [.node n%"StrUnsignedDecimalLiteral.4" 0 [t, .absent]]], .absent]) (.absent (inst_part h₅ (fun p hp => ?_) (.absent .nil)))
      rw [params_of hd (params := []) (alt := n%"StrNumericLiteral.1") (qs := [.inst n%"StrDecimalLiteral" []]) (by decide) hp]; rfl
    · rw [lexNode_eq' (by decide)]
      simp only [Finish.lexNodes]
      rw [lexNode_eq' (by decide)]
      simp only [Finish.lexNodes]
      rw [lexNode_eq' (by decide)]
      simp only [Finish.lexNodes]
      rw [lexNode_eq' (by decide)]
      simp only [Finish.lexNodes]
      simp only [Finish.lexNode]
      unfold wholeOf
      exact (hs _ _ _)

end

/-! ## The parser of the texts that algorithms parse -/

/-- The text of decimal digits, as the parser gets it. -/
theorem decode_digits : ∀ (us : List Nat) (pos : Nat), (∀ u ∈ us, 0x30 ≤ u ∧ u ≤ 0x39) → (decode pos us).length = us.length ∧ ∀ (j u : Nat), us[j]? = some u → ∃ c : Ch, (decode pos us)[j]? = some c ∧ c.cp = u
  | [], pos, _ => ⟨rfl, fun j u h => by cases h⟩
  | [u], pos, _ => ⟨rfl, fun j v h => by
      cases j with
      | zero => cases h; exact ⟨_, rfl, rfl⟩
      | succ j => cases h⟩
  | u :: v :: us, pos, h => by
    have hu := h u (.head _)
    have hl : (isLeading u && isTrailing v) = false := by
      have : isLeading u = false := by
        rw [← Bool.not_eq_true]
        intro hl
        unfold isLeading at hl
        rw [Bool.and_eq_true] at hl
        have := Nat.le_of_ble_eq_true hl.1
        omega
      rw [this]; rfl
    obtain ⟨h₁, h₂⟩ := decode_digits (v :: us) (pos + 1) fun w hw => h w (.tail _ hw)
    have he : decode pos (u :: v :: us) = ⟨pos, pos + 1, u, []⟩ :: decode (pos + 1) (v :: us) := by rw [decode, hl]; rfl
    rw [he]
    refine ⟨congrArg (· + 1) h₁, fun j w hw => ?_⟩
    cases j with
    | zero => cases hw; exact ⟨_, rfl, rfl⟩
    | succ j => exact h₂ j w hw

theorem digits_read {U : EcmaParse.Unicode} {cs : List Ch} : ∀ (us : List Nat) (j : Nat), (∀ u ∈ us, 0x30 ≤ u ∧ u ≤ 0x39) → (∀ (i u : Nat), us[i]? = some u → ∃ c : Ch, cs[j + i]? = some c ∧ c.cp = u) →
    Digits (lexReading U cs) j us
  | [], _, _, _ => trivial
  | u :: us, j, h, hc => by
    obtain ⟨c, hg, rfl⟩ := hc 0 u rfl
    refine ⟨h _ (.head _), ⟨_, _, _, c, hg, Nat.beq_refl _, rfl⟩, digits_read us (j + 1) (fun u hu => h u (.tail _ hu)) fun i u hi => ?_⟩
    obtain ⟨c', hg', e⟩ := hc (i + 1) u hi
    exact ⟨c', by rw [show j + 1 + i = j + (i + 1) by omega]; exact hg', e⟩

/-- The goal symbol |StringNumericLiteral| leads to no production with an early error: these are the nonterminals that it leads to, and their alternatives. -/
def hasNone (G : Prods) (early : Name → Bool) : Bool :=
  let N := reached G (2 ^ 16) [n%"StringNumericLiteral"] []
  let S := N.flatMap fun nt => match G.find? nt with | some p => p.alternatives.map (·.id) | none => []
  N.any (Nat.beq n%"StringNumericLiteral") && isClosed G N S && S.all fun a => !early a

/-- spec 010 FR12, spec 015 FR2: a parser that follows the grammar for texts has what is asked of it for the keys of String objects. -/
theorem reads_literals {P : Machine.Program} {E : Edition} (hp : P.parser = E.ops) {G : Prods} (ok : E.texts.Ok G) (known : (E.texts.X.instId n%"StringNumericLiteral" 0).isSome = true)
    (digits : readsDigits G = true) (noErrors : hasNone G (fun a => (P.earlyErrors.find? a).isSome) = true) : ReadsLiterals P := by
  -- a |StringNumericLiteral| is read by the grammar of texts
  have parse (us : List Nat) : ∃ answer, E.texts.whole n%"StringNumericLiteral" 0 (decode 0 us) = some answer ∧ P.parser.parse n%"StringNumericLiteral" 0 false us = Edition.textNode false answer := by
    obtain ⟨A, hA⟩ := Option.isSome_iff_exists.1 known
    cases hw : E.texts.whole n%"StringNumericLiteral" 0 (decode 0 us) with
    | none => unfold Lexer.whole at hw; rw [hA] at hw; cases hw
    | some answer =>
      refine ⟨answer, rfl, ?_⟩
      rw [hp]
      show (match E.texts.whole n%"StringNumericLiteral" 0 (decode 0 us) with | some answer => Edition.textNode false answer | none => _) = _
      rw [hw]
  constructor
  · intro us root hr n hn
    obtain ⟨answer, hw, hp⟩ := parse us
    rw [hp] at hr
    unfold Edition.textNode at hr
    split at hr
    · next t =>
      cases hr
      have hd := (Lexer.whole_spec ok hw t).1 rfl
      unfold hasNone at noErrors
      simp only [Bool.and_eq_true] at noErrors
      obtain ⟨⟨h₁, h₂⟩, h₃⟩ := noErrors
      rcases node_asks t 0 [] (derives_in h₂ (mem_of_any h₁) hd) n hn with h | h
      · have := List.all_eq_true.1 h₃ _ h
        cases he : P.earlyErrors.find? n.alt with
        | none => rfl
        | some _ => rw [he] at this; cases this
      · cases h
    all_goals cases hr
  · intro us i hd _
    obtain ⟨answer, hw, hp⟩ := parse us
    obtain ⟨hl, hc⟩ := decode_digits us 0 hd.1
    obtain ⟨t, ht, hs⟩ := digits_derive digits hd.2.1 (digits_read (U := E.texts.U) (cs := decode 0 us) us 0 hd.1 fun i u hi => by rw [Nat.zero_add]; exact hc i u hi)
    rw [← hl] at ht
    rw [hp]
    cases answer with
    | ok r =>
      obtain rfl := (Lexer.whole_spec ok hw t).2 ht
      exact (hs false 0 0).trans (congrArg some hd.2.2.2)
    | ambiguous => trivial
    | limit => trivial

/-! ## ES2026 and its Annex B -/

/-- ES2026 as the machine runs it, with the parser that reads its texts. -/
abbrev es2026 : Machine.Program := es2026With Es2026.edition.ops

/-- The same with Annex B. -/
abbrev annexB : Machine.Program := annexBWith Es2026.AnnexB.edition.ops

/-- spec 010 FR12, spec 015 FR2: **the parser that runs has what is asked of it for the keys of String objects**, for ES2026 and for it with Annex B. What it gives for a |StringNumericLiteral| has no
production with an early error, and the decimal digits of an array index are the literal of that number. -/
theorem our_parser_reads_literals : ReadsLiterals es2026 ∧ ReadsLiterals annexB :=
  ⟨reads_literals rfl Es2026.edition_ok.texts (by decide +kernel) (by decide +kernel) (by decide +kernel),
    reads_literals rfl Es2026.AnnexB.edition_ok.texts (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

/-- spec 010 FR12 (§6.1.7.3, §10.4.3): **in every run of the machine, for ES2026 and for it with Annex B, the calls of a String object keep the rules for the essential internal methods.** The parser
is the one that runs. It is so in every model that has room for the text of an index, and with every host that does nothing to objects that the rules forbid. -/
theorem string_objects_keep {P : Machine.Program} (hP : P = es2026 ∨ P = annexB) {M : Ecma.Model} (bits : 64 ≤ M.limits.bigIntBits) (room : 21 ≤ M.limits.stringLength) {H : HostOps M}
    (ha : Additions.Answers M) (hh : HostKeeps P H) {at_ : Nat → Config M H} {last : Nat} {o : Ref} {main : AlgId} {args : List (Value M)} {h : H.State} (hs : start P H main args h = .ok (at_ 0))
    (hn : (isOnlyNamed main || isOfItsObject main) = false) (hr : IsRun P H at_ last) (calls : List (Seen P at_ o)) (order : (calls.map (·.ends)).Pairwise (· < ·)) (hlast : ∀ c ∈ calls, c.ends ≤ last)
    (string : ∀ c ∈ calls, (∀ c' ∈ calls, c.begins ≤ c'.begins) → IsStringObject (at_ c.begins).store o) : ∀ r ∈ Ecma.Invariants.rules .undefined (fun _ _ => false), Ecma.Invariants.keeps r (history calls) = true := by
  rcases hP with rfl | rfl
  · exact StringObjectTest.string_objects_keep the_standard_is_fit our_parser_reads_literals.1 bits room ha hh hs hn hr calls order hlast string
  · exact StringObjectTest.string_objects_keep annexB_is_fit our_parser_reads_literals.2 bits room ha hh hs hn hr calls order hlast string

/-- spec 010 FR12 (§6.1.7.3, §10.4.2): **so do the calls of an array.** Of a value for `length` that is no Number, or *-0*, only the other attributes are compared, for the array makes another value of
it (`lengthAsNumber`). -/
theorem arrays_keep {P : Machine.Program} (hP : P = es2026 ∨ P = annexB) {M : Ecma.Model} (bits : 64 ≤ M.limits.bigIntBits) {H : HostOps M} (ha : Additions.Answers M) (hh : HostKeeps P H)
    {at_ : Nat → Config M H} {last : Nat} {o : Ref} {main : AlgId} {args : List (Value M)} {h : H.State} (hs : start P H main args h = .ok (at_ 0)) (hn : (isOnlyNamed main || isOfItsObject main) = false) (hr : IsRun P H at_ last)
    (calls : List (Seen P at_ o)) (order : (calls.map (·.ends)).Pairwise (· < ·)) (hlast : ∀ c ∈ calls, c.ends ≤ last) (array : ∀ c ∈ calls, (∀ c' ∈ calls, c.begins ≤ c'.begins) → IsArray (at_ c.begins).store o) :
    ∀ r ∈ Ecma.Invariants.rules .undefined lengthAsNumber, Ecma.Invariants.keeps r (history calls) = true := by
  rcases hP with rfl | rfl
  · exact ArrayObjectTest.arrays_keep the_standard_is_fit our_parser_reads_literals.1 bits ha hh hs hn hr calls order hlast array
  · exact ArrayObjectTest.arrays_keep annexB_is_fit our_parser_reads_literals.2 bits ha hh hs hn hr calls order hlast array

/-- spec 010 FR12 (§6.1.7.3, §10.4.5): **so do the calls of a TypedArray**, whatever happens to its buffer. It is one that is complete, and its buffer is no SharedArrayBuffer that can grow
(`IsTypedArray`). -/
theorem typed_arrays_keep {P : Machine.Program} (hP : P = es2026 ∨ P = annexB) {M : Ecma.Model} (bits : 64 ≤ M.limits.bigIntBits) (room : 21 ≤ M.limits.stringLength) {H : HostOps M}
    (ha : Additions.Answers M) (hh : HostKeeps P H) {at_ : Nat → Config M H} {last : Nat} {o : Ref} {main : AlgId} {args : List (Value M)} {h : H.State} (hs : start P H main args h = .ok (at_ 0))
    (hn : (isOnlyNamed main || isOfItsObject main) = false) (hr : IsRun P H at_ last) (calls : List (Seen P at_ o)) (order : (calls.map (·.ends)).Pairwise (· < ·)) (hlast : ∀ c ∈ calls, c.ends ≤ last)
    (typed : ∀ c ∈ calls, (∀ c' ∈ calls, c.begins ≤ c'.begins) → IsTypedArray P (at_ c.begins).store o) : ∀ r ∈ Ecma.Invariants.rules .undefined (fun _ _ => false), Ecma.Invariants.keeps r (history calls) = true := by
  rcases hP with rfl | rfl
  · exact TypedArrayObjectTest.typed_arrays_keep the_standard_is_fit our_parser_reads_literals.1 bits room ha hh hs hn hr calls order hlast typed
  · exact TypedArrayObjectTest.typed_arrays_keep annexB_is_fit our_parser_reads_literals.2 bits room ha hh hs hn hr calls order hlast typed

/-! ## What the checks refuse -/

/-- A grammar in which the digit in front is the last one of its List, as `12` would be 21 with it. -/
def mirrored : Prods := .ofEntries (Gen.Es2026.productions.toList.map fun (nt, p) => if Nat.beq nt n%"DecimalDigits" then (nt, { p with alternatives := p.alternatives.map fun a => { a with symbols := a.symbols.reverse } }) else (nt, p))

/-- spec 010 FR12, spec 005 FR13: a grammar that reads digits in another order is refused, and one without |DecimalDigit|, and a program with an early error for a production that a key can be parsed
by. -/
theorem others_are_refused : readsDigits mirrored = false ∧ readsDigits (.ofEntries (Gen.Es2026.productions.toList.filter fun x => !Nat.beq x.1 n%"DecimalDigit")) = false ∧
    hasNone Gen.Es2026.productions (Nat.beq n%"StrWhiteSpaceChar.1") = false ∧ hasNone Gen.Es2026.productions (Nat.beq n%"StringNumericLiteral.1") = false ∧
    hasNone Gen.Es2026.productions (Nat.beq n%"Script.1") = true := by
  decide +kernel

end Run.NumericKeysTest
