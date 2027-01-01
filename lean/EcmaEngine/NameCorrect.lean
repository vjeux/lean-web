import EcmaEngine.Returns

/-!
# The name of an identifier is what the steps return

`Ecma.Machine.nameOf` has the name of an identifier in one go (§13.1.2). Here the steps are run, as ES2026 has them, and return the same.
-/

namespace EcmaEngine.ShortcutCorrect

open Ecma Ecma.Machine KernelTest
open EcmaEngine.ListCorrect (MakesList makesList_of concatenates)

variable {M : Model} {H : HostOps M} {P : Machine.Program} {σ σ' σ'' : M.Store}

/-! ## The program -/

/-- The alternatives of the grammar that a name is made of, and a |StringNumericLiteral| of decimal digits. -/
def alternatives : List Name := [n%"Identifier.1", n%"IdentifierName.1", n%"IdentifierName.2", n%"IdentifierStart.1", n%"IdentifierStart.2", n%"IdentifierPart.1",
  n%"IdentifierPart.2", n%"UnicodeEscapeSequence.1", n%"UnicodeEscapeSequence.2", n%"Hex4Digits.1", n%"HexDigits.1", n%"HexDigits.2", n%"CodePoint.1",
  n%"HexDigit.1", n%"HexDigit.2", n%"HexDigit.3", n%"HexDigit.4", n%"HexDigit.5", n%"HexDigit.6", n%"HexDigit.7", n%"HexDigit.8", n%"HexDigit.9",
  n%"HexDigit.10", n%"HexDigit.11", n%"HexDigit.12", n%"HexDigit.13", n%"HexDigit.14", n%"HexDigit.15", n%"HexDigit.16", n%"HexDigit.17", n%"HexDigit.18",
  n%"HexDigit.19", n%"HexDigit.20", n%"HexDigit.21", n%"HexDigit.22", n%"StringNumericLiteral.2", n%"StrNumericLiteral.1", n%"StrDecimalLiteral.1",
  n%"StrUnsignedDecimalLiteral.4", n%"DecimalDigits.1", n%"DecimalDigits.2", n%"DecimalDigit.1", n%"DecimalDigit.2", n%"DecimalDigit.3", n%"DecimalDigit.4", n%"DecimalDigit.5",
  n%"DecimalDigit.6", n%"DecimalDigit.7", n%"DecimalDigit.8", n%"DecimalDigit.9", n%"DecimalDigit.10"]

def operations : List Name := [n%"StringValue", n%"IdentifierCodePoints", n%"IdentifierCodePoint", n%"MV", n%"StringNumericValue"]

/-- The rules of an operation for an alternative, and its definition for alternatives without one. -/
def rulesAt (P : Machine.Program) (op alt : Name) : Option (Option (List Rule) × Option Rule) := (P.sdos.find? op).map fun t => (t.rules.find? alt, t.otherwise)

/-- A program has the steps of ES2026 that find the name of an identifier, and no shortcut for them. What else is in it makes no difference. -/
structure HasNames (P : Machine.Program) : Prop where
  steps : ∀ a ∈ naming, P.def? a = (Es2026.def? a).map Def.plain
  rules : ∀ op ∈ operations, ∀ alt ∈ alternatives, rulesAt P op alt = rulesAt Es2026 op alt

section
variable (has : HasNames P)
include has

theorem HasNames.fetch {a : AlgId} (ha : a ∈ naming) (pc : Nat) : Machine.fetch P a pc = Machine.fetch Es2026 a pc := fetch_same (has.steps a ha) pc

theorem HasNames.rule {op alt : Name} {found : Option (List Rule) × Option Rule} (ho : op ∈ operations) (ha : alt ∈ alternatives)
    (h : rulesAt Es2026 op alt = some found) : ∃ table, P.sdos.find? op = some table ∧ table.rules.find? alt = found.1 ∧ table.otherwise = found.2 := by
  have := (has.rules op ho alt ha).trans h
  unfold rulesAt at this
  cases ht : P.sdos.find? op with
  | none => rw [ht] at this; cases this
  | some table => rw [ht] at this; cases this; exact ⟨table, rfl, rfl, rfl⟩
end

/-! ## Digits (§12.9.3.1)

MV of a digit, of |HexDigits| and of |Hex4Digits|. What the grammar has no place for has no answer (`hexOnto`). -/

/-- The answer of an operation: this value, and nothing in the store is another one. -/
def Gives (P : Machine.Program) (H : HostOps M) (op : Name) (n : ParseNode) (v : Value M) : Prop :=
  ∀ (σ : M.Store) (t : Ref), Does P H σ op t n fun w _ => w = v

/-- Whether these are the steps "Return `n`", and look at no child. -/
def isNumber (id : AlgId) (n : Nat) : Option Def → Bool
  | some (.proc q) => match q.params, q.code.toList with
    | [.required], [⟨_, .ret (.lit (.math (.ofNat m) 1))⟩] => Nat.beq m n && Nat.beq q.id id
    | _, _ => false
  | _ => false

/-- Whether MV has one rule for an alternative, and that returns this number. -/
noncomputable def saysNumber (alt : Name) (n : Nat) : Bool :=
  alternatives.contains alt && match rulesAt Es2026 n%"MV" alt with
    | some (some [⟨[], proc, []⟩], _) => naming.contains proc && isNumber proc n (Es2026.def? proc)
    | _ => false

theorem digits_say : (digits.all fun (alt, n) => saysNumber alt n) = true := by decide +kernel
theorem decimals_say : (decimalDigits.all fun (alt, n) => saysNumber alt n) = true := by decide +kernel

section
variable (has : HasNames P)
include has

theorem digit_gives {table : List (Name × Nat)} (say : (table.all fun (alt, n) => saysNumber alt n) = true) {i a p x y d : Nat} {s : Bool} {ks cs : List ParseNode}
    (h : find? a table = some d) : Gives P H n%"MV" (.node i a p s x y ks cs) (Prim.nat d) := by
  have say := List.all_eq_true.1 say _ (mem_of_find? h)
  simp only [saysNumber, Bool.and_eq_true, List.contains_iff_mem] at say
  obtain ⟨ha, say⟩ := say
  split at say
  case h_2 => cases say
  next proc o hr =>
  simp only [Bool.and_eq_true, List.contains_iff_mem] at say
  obtain ⟨hp, say⟩ := say
  unfold isNumber at say
  split at say
  case h_2 => cases say
  next q hq =>
  split at say
  case h_2 => cases say
  next st m hparams hcode =>
  simp only [Bool.and_eq_true, Nat.beq_eq] at say
  obtain ⟨rfl, hid⟩ := say
  obtain ⟨table, ht, hf, _⟩ := has.rule (by decide) ha hr
  have hd : P.def? proc = some (.proc { q with shortcut := none }) := by rw [has.steps proc hp, hq]; rfl
  intro σ t
  refine ⟨rfl, table, _, _, _, [.node t (.node i a p s x y ks cs)], ht, findRule_own hf rfl, hd, ?_, rfl, ?_⟩
  · show bindArgs false q.params _ σ = _; rw [hparams]; rfl
  · show Returns P H σ q.id 0 _ _
    rw [hid]
    refine .ret (p := st) (e := .lit (.math (.ofNat m) 1)) ?_ (fun _ => rfl) (.refl _) rfl
    unfold Machine.fetch
    rw [hd]
    show nth? q.code.toList 0 = _
    rw [hcode]; rfl
end

/-! ## A rule that is known -/

section
variable (has : HasNames P)
include has

/-- An operation has one rule for an alternative, and its steps are those of `q`: what they return is what the operation does. -/
theorem does_rule {op alt : Name} {proc : AlgId} {kids : List Nat} {o : Option Rule} {q : Proc}
    (ho : op ∈ operations) (ha : alt ∈ alternatives) (hp : proc ∈ naming) (hr : rulesAt Es2026 op alt = some (some [⟨[], proc, kids⟩], o))
    (hq : Es2026.def? proc = some (.proc q)) (hid : q.id = proc) (he : Nat.beq op n%"Evaluation" = false) {σ : M.Store} {t : Ref} {i p x y : Nat}
    {s : Bool} {ks cs : List ParseNode} {vs : List (Value M)} {Q : Value M → M.Store → Prop}
    (hb : bindArgs false q.params (.node t (.node i alt p s x y ks cs) :: kidArgs t ks kids ++ []) σ = .ok vs σ)
    (h : Returns P H σ proc 0 (initialLocals vs q.size) Q) : Does P H σ op t (.node i alt p s x y ks cs) Q := by
  obtain ⟨table, ht, hf, _⟩ := has.rule ho ha hr
  have hd : P.def? proc = some (.proc { q with shortcut := none }) := by rw [has.steps proc hp, hq]; rfl
  exact ⟨he, table, _, _, _, vs, ht, findRule_own hf rfl, hd, hb, rfl, by show Returns P H σ q.id 0 _ _; rw [hid]; exact h⟩
end


section
variable (has : HasNames P)
include has

/-- A production whose only nonterminal is `k`, which the operation has no rule for: it does what it does for `k` (§5.2.3). -/
theorem does_only {op alt : Name} (ho : op ∈ operations) (ha : alt ∈ alternatives) (hr : rulesAt Es2026 op alt = some (none, none)) {σ : M.Store}
    {t : Ref} {i p x y : Nat} {s : Bool} {k : ParseNode} {ks cs : List ParseNode} {Q : Value M → M.Store → Prop}
    (hk : ks = [k] ∨ ∃ u v, ks = [.term u v, k]) (h : Does P H σ op t k Q) : Does P H σ op t (.node i alt p s x y ks cs) Q := by
  obtain ⟨he, table, r, n', q, vs, ht, hf, hd, hb, hs⟩ := h
  obtain ⟨table', ht', hn, hno⟩ := has.rule ho ha hr
  rw [ht] at ht'; cases ht'
  refine ⟨he, table, r, n', q, vs, ht, ?_, hd, hb, hs⟩
  have hc : countNodes [k] = 1 := by
    cases k with
    | node => rfl
    | _ => unfold findRule at hf; cases hf
  rcases hk with rfl | ⟨u, v, rfl⟩
  · rw [findRule_only hn hno hc]; exact findOnly_first hf
  · rw [findRule_only hn hno (show countNodes [.term u v, k] = 1 from hc), findOnly_term]; exact findOnly_first hf

/-- §12.9.3.1: MV of a |HexDigit|. -/
theorem digit_of {n : ParseNode} {d : Nat} (h : digitOf n = some d) :
    (∃ i a p s x y ks cs, n = .node i a p s x y ks cs) ∧ Gives P H n%"MV" n (Prim.nat d) := by
  unfold digitOf at h
  split at h
  · exact ⟨⟨_, _, _, _, _, _, _, _, rfl⟩, digit_gives has digits_say h⟩
  · cases h

/-- §12.9.3.1: "The MV of |HexDigits| is (the MV of |HexDigits| × 16) plus the MV of |HexDigit|", for the values of these two. -/
theorem two_give {σ : M.Store} {v : Value M} {t t' : Ref} {k d : ParseNode} {m e : Nat} (hk : Does P H σ n%"MV" t k fun w _ => w = Prim.nat m) (hd : ∀ σ₁, Does P H σ₁ n%"MV" t' d fun w _ => w = Prim.nat e) :
    Returns P H σ n%"MV@HexDigits.2" 0 (initialLocals [v, .node t k, .node t' d] 6) fun w _ => w = Prim.nat (m * 16 + e) := by
  have at_ := has.fetch (a := n%"MV@HexDigits.2") (by decide)
  refine .sdo (at_ 0) rfl hk fun v σ₁ _ h₁ => ?_
  subst h₁
  refine .eval (at_ 1) (fun E => rfl) (.refl _) ?_
  refine .sdo (at_ 2) rfl (hd σ₁) fun v σ₂ _ h₂ => ?_
  subst h₂
  exact .ret (at_ 3) (fun E => rfl) (.refl _) rfl

/-- §12.9.3.1: MV of |HexDigits| and |CodePoint| is what `hexOnto` says. -/
theorem hex_gives : ∀ (n : ParseNode) (unit rest v : Nat), hexOnto unit rest n = some v →
    (∃ i a p s x y ks cs, n = .node i a p s x y ks cs) ∧ ∃ m, v = m * unit + rest ∧ Gives P H n%"MV" n (Prim.nat m)
  | .node i a p s x y [k] cs, unit, rest, v, h => by
    refine ⟨⟨_, _, _, _, _, _, _, _, rfl⟩, ?_⟩
    unfold hexOnto at h
    split at h
    · next hb =>
      obtain ⟨_, m, hv, ih⟩ := hex_gives k unit rest v h
      obtain rfl := Nat.eq_of_beq_eq_true hb
      exact ⟨m, hv, fun σ t => does_only has (by decide) (by decide) rfl (.inl rfl) (ih σ t)⟩
    · split at h
      · next d hb hd =>
        cases h
        obtain rfl := Nat.eq_of_beq_eq_true hb
        exact ⟨d, rfl, fun σ t => does_only has (by decide) (by decide) rfl (.inl rfl) ((digit_of has hd).2 σ t)⟩
      · cases h
  | .node i a p s x y [k, d] cs, unit, rest, v, h => by
    refine ⟨⟨_, _, _, _, _, _, _, _, rfl⟩, ?_⟩
    unfold hexOnto at h
    split at h
    · next e hb hd =>
      obtain rfl := Nat.eq_of_beq_eq_true hb
      obtain ⟨⟨_, _, _, _, _, _, _, _, rfl⟩, m, hv, ih₁⟩ := hex_gives k _ _ v h
      obtain ⟨⟨_, _, _, _, _, _, _, _, rfl⟩, ih₂⟩ := digit_of (H := H) has hd
      refine ⟨m * 16 + e, by rw [hv, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm 16 unit, Nat.add_assoc], fun σ t => ?_⟩
      exact does_rule has (proc := n%"MV@HexDigits.2") (kids := [0, 1]) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl (two_give has (ih₁ _ _) fun σ₁ => ih₂ σ₁ _)
    · cases h
  | .absent, _, _, _, h | .term _ _, _, _, _, h | .node _ _ _ _ _ _ [] _, _, _, _, h | .node _ _ _ _ _ _ (_ :: _ :: _ :: _) _, _, _, _, h => by
    unfold hexOnto at h; cases h

/-- §12.9.3.1: MV of |Hex4Digits|. -/
theorem four_gives {n : ParseNode} {v : Nat} (h : fourOf n = some v) : Gives P H n%"MV" n (Prim.nat v) := by
  unfold fourOf at h
  split at h
  · split at h
    · next hb h₁ h₂ h₃ h₄ =>
      cases h
      obtain ⟨⟨_, _, _, _, _, _, _, _, rfl⟩, ih₁⟩ := digit_of (H := H) has h₁
      obtain ⟨⟨_, _, _, _, _, _, _, _, rfl⟩, ih₂⟩ := digit_of (H := H) has h₂
      obtain ⟨⟨_, _, _, _, _, _, _, _, rfl⟩, ih₃⟩ := digit_of (H := H) has h₃
      obtain ⟨⟨_, _, _, _, _, _, _, _, rfl⟩, ih₄⟩ := digit_of (H := H) has h₄
      obtain rfl := Nat.eq_of_beq_eq_true hb
      intro σ t
      have at_ := has.fetch (a := n%"MV@Hex4Digits.1") (by decide)
      refine does_rule has (proc := n%"MV@Hex4Digits.1") (kids := [0, 1, 2, 3]) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl ?_
      refine .sdo (at_ 0) rfl (ih₁ σ t) fun v σ₁ _ e₁ => ?_
      subst e₁
      refine .eval (at_ 1) (fun E => rfl) (.refl _) (.sdo (at_ 2) rfl (ih₂ σ₁ t) fun v σ₂ _ e₂ => ?_)
      subst e₂
      refine .eval (at_ 3) (fun E => rfl) (.refl _) (.sdo (at_ 4) rfl (ih₃ σ₂ t) fun v σ₃ _ e₃ => ?_)
      subst e₃
      refine .eval (at_ 5) (fun E => rfl) (.refl _) (.sdo (at_ 6) rfl (ih₄ σ₃ t) fun v σ₄ _ e₄ => ?_)
      subst e₄
      exact .ret (at_ 7) (fun E => rfl) (.refl _) rfl
    · cases h
  · cases h

/-- spec 011 FR4, spec 002 FR3 (§12.9.3.1): MV of |HexDigits| that are more than one is the number that `hexOf` finds, for every tree and in every store. -/
theorem hexes_are_the_steps {P' : Machine.Program} {cx : List Ref} {ag : Ref} {vs : List (Value M)} {σ σ' : M.Store} {v : Value M} (ha : Shortcut.hexDigits.answer P' cx ag vs σ = (some v, σ')) :
    StepsGive P H cx ag σ n%"MV@HexDigits.2" vs v σ' := by
  unfold Shortcut.answer at ha
  simp only at ha
  split at ha
  case h_2 => cases ha
  next w t k t' d =>
  split at ha
  case h_2 => cases ha
  next n hn =>
  cases ha
  unfold hexOf at hn
  split at hn
  case h_2 => cases hn
  next e he =>
  split at hn
  case h_2 => cases hn
  next ds hds =>
  rcases hexOnto_digits k [e] 1 0 with ⟨h, _⟩ | ⟨ds', h₁, h₂⟩
  · rw [h] at hds; cases hds
  rw [h₁] at hds
  cases hds
  obtain ⟨_, m, hm, hk⟩ := hex_gives (H := H) has k 1 0 _ h₂
  have number : n = m * 16 + e := by rw [hexNumberOf_eq hn, hexNumber_last, show hexNumber 0 ds' = m by omega]
  subst number
  exact ⟨_, has.steps n%"MV@HexDigits.2" (by decide), rfl, .imp ((two_give has (hk σ t) fun σ₁ => (digit_of has he).2 σ₁ t').ends _ _ _) fun w _ ⟨k, e⟩ => by rw [e]; exact .alone rfl k⟩

/-- §12.7.1.3: the code point of `\u0061` and of `\u{61}`. -/
theorem escape_gives {n : ParseNode} {cp : Nat} (h : escapeOf n = some cp) : Gives P H n%"IdentifierCodePoint" n (Prim.nat cp) := by
  intro σ t
  unfold escapeOf at h
  split at h
  · split at h
    · next hb =>
      obtain rfl := Nat.eq_of_beq_eq_true hb
      have at_ := has.fetch (a := n%"IdentifierCodePoint@UnicodeEscapeSequence.1") (by decide)
      refine does_rule has (proc := n%"IdentifierCodePoint@UnicodeEscapeSequence.1") (kids := [1]) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl ?_
      refine .sdo (at_ 0) rfl (four_gives has h σ t) fun v σ₁ _ e => ?_
      subst e
      exact .ret (at_ 1) (fun E => rfl) (.refl _) rfl
    · cases h
  · split at h
    · next hb =>
      obtain rfl := Nat.eq_of_beq_eq_true hb
      obtain ⟨_, m, rfl, inner⟩ := hex_gives (H := H) has _ _ _ _ h
      have at_ := has.fetch (a := n%"IdentifierCodePoint@UnicodeEscapeSequence.2") (by decide)
      refine does_rule has (proc := n%"IdentifierCodePoint@UnicodeEscapeSequence.2") (kids := [1]) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl ?_
      refine .sdo (at_ 0) rfl (inner σ t) fun v σ₁ _ e => ?_
      subst e
      exact .ret (at_ 1) (fun E => rfl) (.refl _) (by rw [Nat.mul_one, Nat.add_zero])
    · cases h
  · cases h
end

/-! ## The code points of a name (§12.7.1.2) -/

/-- The record of a text has that text. -/
def TextOf (σ : M.Store) (t : Ref) (text : M.Str) : Prop := M.field σ t n%"Text" = .text text

theorem TextOf.keeps {t : Ref} {text : M.Str} (h : TextOf σ t text) (hk : Keeps σ σ') : TextOf σ' t text := hk.field h nofun

/-- What lowering the primitive `#codePoint` reads of a node. -/
theorem codePointsOf_unit {u : Nat} : Prim.codePointsOf [u] = [u] := rfl

theorem pointAt_eq {text : M.Str} {start stop cp : Nat} (h : pointAt text start stop = some cp) :
    Prim.codePointsOf (M.strUnits (M.strSub text start stop)) = [cp] := by
  unfold pointAt at h
  split at h
  · next hb =>
    obtain rfl := Nat.eq_of_beq_eq_true hb
    rw [M.laws.strUnit_eq] at h
    rw [M.laws.strUnits_sub]
    have : ((M.strUnits text).take (start + 1)).drop start = [cp] := by
      rw [List.drop_take, Nat.add_sub_cancel_left]
      have : (M.strUnits text).drop start = cp :: (M.strUnits text).drop (start + 1) := by
        rw [List.drop_eq_getElem?_toList_append, h]; rfl
      rw [this]; rfl
    rw [this]; rfl
  · split at h
    · next he => cases h; exact he
    · cases h

section
variable (has : HasNames P)
include has

/-- §12.7.1.3: IdentifierCodePoint of a part of a name. -/
theorem point_gives {text : M.Str} {n : ParseNode} {cp : Nat} (h : pointOf text n = some cp) {σ : M.Store} {t : Ref} (ht : TextOf σ t text) :
    Does P H σ n%"IdentifierCodePoint" t n fun v _ => v = Prim.nat cp := by
  unfold pointOf at h
  split at h
  · next alt _ _ _ _ i a p s start stop ks cs _ =>
    split at h
    · next hb =>
      have text_is : Prim.textOf σ t (.node i a p s start stop ks cs) = some (M.strSub text start stop) := by
        unfold Prim.textOf; rw [show M.field σ t n%"Text" = .text text from ht]; rfl
      have points : Prim.codePointsVal σ (.node t (.node i a p s start stop ks cs)) = some [cp] := by
        show (match Prim.textOf σ t (.node i a p s start stop ks cs) with | some s => some (Prim.codePointsOf (M.strUnits s)) | none => none) = _
        rw [text_is]; exact congrArg some (pointAt_eq h)
      have run (E : Env M) : Prim.codePoint E [.node t (.node i a p s start stop ks cs)] σ = .ok (Prim.nat cp) σ := by
        show (match Prim.codePointsVal σ (.node t (.node i a p s start stop ks cs)) with | some [cp] => Prim.pure (Prim.nat cp) σ | _ => _) = _
        rw [points]; rfl
      rw [Bool.or_eq_true, Nat.beq_eq, Nat.beq_eq] at hb
      rcases hb with rfl | rfl
      · have at_ := has.fetch (a := n%"IdentifierCodePoint@IdentifierPart.1") (by decide)
        exact does_rule has (proc := n%"IdentifierCodePoint@IdentifierPart.1") (kids := [0]) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl
          (.ret (at_ 0) (fun E => run E) (.refl _) rfl)
      · have at_ := has.fetch (a := n%"IdentifierCodePoint@IdentifierStart.1") (by decide)
        exact does_rule has (proc := n%"IdentifierCodePoint@IdentifierStart.1") (kids := [0]) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl
          (.ret (at_ 0) (fun E => run E) (.refl _) rfl)
    · cases h
  · split at h
    · next hb =>
      rw [Bool.or_eq_true, Nat.beq_eq, Nat.beq_eq] at hb
      rcases hb with rfl | rfl
      · exact does_only has (by decide) (by decide) rfl (.inr ⟨_, _, rfl⟩) (escape_gives has h σ t)
      · exact does_only has (by decide) (by decide) rfl (.inr ⟨_, _, rfl⟩) (escape_gives has h σ t)
    · cases h
  · cases h

omit has in
theorem node_of_point {text : M.Str} {n : ParseNode} {cp : Nat} (h : pointOf text n = some cp) : ∃ i a p s x y ks cs, n = .node i a p s x y ks cs := by
  cases n with
  | node => exact ⟨_, _, _, _, _, _, _, _, rfl⟩
  | _ => unfold pointOf at h; cases h

omit has in
theorem node_of_points {text : M.Str} {n : ParseNode} {rest cps : List Nat} (h : pointsOnto text rest n = some cps) :
    ∃ i a p s x y ks cs, n = .node i a p s x y ks cs := by
  cases n with
  | node => exact ⟨_, _, _, _, _, _, _, _, rfl⟩
  | _ => unfold pointsOnto at h; cases h

omit has in
/-- What a List of one new element has. -/
theorem list_of (E : Env M) (L : Locals M) (x : Nat) (v : Value M) (hx : local? L x = v) (hv : v ≠ .absent) (σ : M.Store) :
    ∃ r σ', Machine.eval E L (.list [.var x]) σ = .ok (.list r) σ' ∧ MakesList σ σ' r [v] := by
  obtain ⟨r, σ', h, hl⟩ := newList_makes σ [v]
  refine ⟨r, σ', ?_, hl⟩
  show makeList (andThen (.ok []) (readLocal (local? L x) σ)) = _
  have : readLocal v σ = .ok v σ := by cases v <;> first | rfl | exact absurd rfl hv
  rw [hx, this]
  exact h

/-- §12.7.1.2: IdentifierCodePoints of a name is a List of the code points that `pointsOnto` finds. -/
theorem points_give {text : M.Str} : ∀ (n : ParseNode) (rest cps : List Nat), pointsOnto text rest n = some cps → ∀ {σ : M.Store} {t : Ref},
    TextOf σ t text → ∃ own, cps = own ++ rest ∧ Does P H σ n%"IdentifierCodePoints" t n fun v σ' => ∃ r, v = .list r ∧ IsList σ' r (own.map Prim.nat)
  | .node i a p s x y [c] cs, rest, cps, h, σ, t, ht => by
    unfold pointsOnto at h
    split at h
    · next cp hb hc =>
      cases h
      obtain rfl := Nat.eq_of_beq_eq_true hb
      have inner := point_gives (H := H) has hc ht
      obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := node_of_point hc
      have at_ := has.fetch (a := n%"IdentifierCodePoints@IdentifierName.1") (by decide)
      refine ⟨[cp], rfl, does_rule has (proc := n%"IdentifierCodePoints@IdentifierName.1") (kids := [0]) (by decide) (by decide) (by decide) rfl rfl rfl rfl
        rfl (.sdo (at_ 0) rfl inner fun v σ₁ hk e => ?_)⟩
      subst e
      refine .ret' (at_ 1) fun E => ?_
      obtain ⟨r, σ', he, hl⟩ := list_of E (setLocal (initialLocals [.node t (.node i n%"IdentifierName.1" p s x y [_] cs), .node t _] 4) 2 (Prim.nat cp)) 2
        (Prim.nat cp) rfl nofun σ₁
      exact ⟨_, σ', he, .list hl, r, rfl, .of hl⟩
    · cases h
  | .node i a p s x y [n, c] cs, rest, cps, h, σ, t, ht => by
    unfold pointsOnto at h
    split at h
    · next cp hb hc =>
      obtain rfl := Nat.eq_of_beq_eq_true hb
      obtain ⟨own, rfl, first⟩ := points_give n (cp :: rest) cps h ht
      obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := node_of_points h
      have second := fun σ₁ (ht : TextOf σ₁ t text) => point_gives (H := H) has hc ht
      obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := node_of_point hc
      have at_ := has.fetch (a := n%"IdentifierCodePoints@IdentifierName.2") (by decide)
      refine ⟨own ++ [cp], by simp, does_rule has (proc := n%"IdentifierCodePoints@IdentifierName.2") (kids := [0, 1]) (by decide) (by decide) (by decide)
        rfl rfl rfl rfl rfl (.sdo (at_ 0) rfl first fun v σ₁ hk ⟨r, e, hr⟩ => ?_)⟩
      subst e
      refine .sdo (at_ 1) rfl (second σ₁ (ht.keeps hk)) fun v σ₂ hk₂ e => ?_
      subst e
      refine .ret' (at_ 2) fun E => ?_
      obtain ⟨r₁, σ₃, h₁, hl₁⟩ := newList_makes σ₂ [Prim.nat cp]
      obtain ⟨r₂, σ₄, h₂, hl₂⟩ := concatenates E σ₃ [r, r₁]
      refine ⟨.list r₂, σ₄, ?_, (Keeps.list hl₁).trans (.list hl₂), r₂, rfl, ?_⟩
      · show runPrim .listConcat E (prependTo (.list r) (andThen (.ok []) (makeList (.ok [Prim.nat cp] σ₂)))) = _
        rw [show makeList (.ok [Prim.nat cp] σ₂) = .ok (.list r₁) σ₃ from h₁]
        exact h₂
      · have hr' := (hr.keeps hk₂).keeps (.list hl₁)
        have := IsList.of hl₂
        rw [show [r, r₁].flatMap (M.elems σ₃) = M.elems σ₃ r ++ (M.elems σ₃ r₁ ++ []) from rfl, hr'.2, (IsList.of hl₁).2] at this
        rw [List.map_append]
        exact this
    · cases h
  | .absent, _, _, h, _, _, _ | .term _ _, _, _, h, _, _, _ | .node _ _ _ _ _ _ [] _, _, _, h, _, _, _ |
    .node _ _ _ _ _ _ (_ :: _ :: _ :: _) _, _, _, h, _, _, _ => by unfold pointsOnto at h; cases h
end

/-! ## The String of the code points (§11.1.1, §11.1.2) -/

/-- The same, for a loop: a value that a local has. -/
theorem strLength_ofUnits {us : List Nat} (h : ∀ u ∈ us, u < 65536) : M.strLength (M.strOfUnits us) = us.length := by
  rw [M.laws.strLength_eq, M.laws.strUnits_of us h]

theorem encode_lt : ∀ (cps : List Nat), (∀ cp ∈ cps, cp ≤ 0x10FFFF) → ∀ u ∈ Prim.encode cps, u < 65536
  | [], _, u, hu => by cases hu
  | cp :: cps, h, u, hu => by
    have hcp := h cp (.head _)
    have ih := encode_lt cps fun c hc => h c (.tail _ hc)
    unfold Prim.encode at hu
    split at hu
    · next hb =>
      rw [Nat.ble_eq] at hb
      rcases List.mem_cons.1 hu with rfl | hu
      · omega
      · exact ih u hu
    · next hb =>
      have hb : ¬cp ≤ 65535 := by rw [← Nat.ble_eq]; simp [hb]
      rcases List.mem_cons.1 hu with rfl | hu
      · show (cp - 65536) / 1024 + 55296 < 65536; omega
      · rcases List.mem_cons.1 hu with rfl | hu
        · show (cp - 65536) % 1024 + 56320 < 65536; omega
        · exact ih u hu

theorem ble_of {a b : Nat} (h : a ≤ b) : Nat.ble a b = true := by rw [Nat.ble_eq]; exact h

theorem encode_cons (c : Nat) (cps : List Nat) : Prim.encode (c :: cps) = Prim.encode [c] ++ Prim.encode cps := by
  cases h : Nat.ble c 65535 <;> simp only [Prim.encode, h] <;> rfl


/-- The division and the remainder of UTF16EncodeCodePoint, on integers that are no smaller than 0. -/
theorem halves {n : Nat} : (Math.int (.ofNat n)).div (.int 1024) = some (.ofRat ((n : Int) / (1024 : Int) : Rat)) ∧
    ((Math.ofRat ((n : Int) / (1024 : Int) : Rat)).floor.map Math.int) = some (.int (.ofNat (n / 1024))) ∧
    (Math.int (.ofNat n)).modulo (.int 1024) = some (.int (.ofNat (n % 1024))) := by
  refine ⟨rfl, ?_, ?_⟩
  · rw [Math.floor_eq (Math.rat?_ofRat _), Math.floor_div_intCast (by decide)]
    have : Int.fdiv (n : Int) 1024 = ((n / 1024 : Nat) : Int) := by rw [Int.fdiv_eq_ediv_of_nonneg _ (by decide)]; rfl
    rw [this]; rfl
  · show some (Math.int (Int.fmod (n : Int) 1024)) = _
    rw [Int.fmod_eq_emod_of_nonneg _ (by decide)]; rfl

section
variable {E : Env M}

theorem run_div (n : Nat) (σ : M.Store) : Prim.run .div E [Prim.nat n, .math (.int 1024)] σ = .ok (.math (.ofRat ((n : Int) / (1024 : Int) : Rat))) σ := rfl

theorem run_floor (n : Nat) (σ : M.Store) :
    Prim.run .floor E [.math (.ofRat ((n : Int) / (1024 : Int) : Rat))] σ = .ok (Prim.nat (n / 1024)) σ := by
  show Prim.defined ((Math.ofRat ((n : Int) / (1024 : Int) : Rat)).floor.map .int) σ = _
  rw [halves.2.1]; rfl

theorem run_modulo (n : Nat) (σ : M.Store) : Prim.run .modulo E [Prim.nat n, .math (.int 1024)] σ = .ok (Prim.nat (n % 1024)) σ := by
  show Prim.defined ((Math.int (.ofNat n)).modulo (.int 1024)) σ = _
  rw [halves.2.2]; rfl
end

section
variable (has : HasNames P)
include has

/-- §11.1.1: UTF16EncodeCodePoint. -/
theorem encodes {cp : Nat} (h : cp ≤ 0x10FFFF) (hl : 2 ≤ M.limits.stringLength) (σ : M.Store) :
    ∃ q, P.def? n%"UTF16EncodeCodePoint" = some (.proc q) ∧ q.params = [.required] ∧ Calls P H σ q [Prim.nat cp] fun v _ =>
      ∃ s, v = .str s ∧ M.strUnits s = Prim.encode [cp] := by
  have hd := has.steps n%"UTF16EncodeCodePoint" (by decide)
  refine ⟨_, hd, rfl, rfl, ?_⟩
  have at_ := has.fetch (a := n%"UTF16EncodeCodePoint") (by decide)
  have low : Math.le (.int 0) (.int (.ofNat cp)) = true := rfl
  have high : Math.le (.int (.ofNat cp)) (.int 1114111) = true := by
    show (!(Math.lt (.int 1114111) (.int (.ofNat cp)))) = true
    have : Math.lt (.int 1114111) (.int (.ofNat cp)) = false := by
      show Math.intLt 1114111 (.ofNat cp) = false
      rw [← Bool.not_eq_true, Math.intLt_iff]; show ¬((1114111 : Int) < (cp : Int)); omega
    rw [this]; rfl
  refine .assert (at_ 0) (fun E => ?_) ?_
  · show ifTrue _ (Res.ok (Math.le (.int 0) (.int (.ofNat cp))) σ) = _
    rw [low]
    show ifTrue _ (Res.ok (Math.le (.int (.ofNat cp)) (.int 1114111)) σ) = _
    rw [high]; rfl
  have is_small : Math.le (.int (.ofNat cp)) (.int 65535) = Nat.ble cp 65535 := by
    show (!(Math.intLt 65535 (.ofNat cp))) = _
    rw [Bool.eq_iff_iff, Nat.ble_eq, Bool.not_eq_true', ← Bool.not_eq_true, Math.intLt_iff]
    show ¬((65535 : Int) < (cp : Int)) ↔ _; omega
  have one_long : Prim.tooLong M 1 = none := by unfold Prim.tooLong; rw [ble_of (by omega : 1 ≤ M.limits.stringLength)]
  by_cases hs : cp ≤ 65535
  · refine .yes (at_ 1) (fun E => ?_) (.ret (at_ 2) (v := .str (M.strOfUnits [cp])) (fun E => ?_) (.refl _) ⟨_, rfl, ?_⟩)
    · show Res.ok (Math.le (.int (.ofNat cp)) (.int 65535)) σ = _
      rw [is_small, ble_of hs]
    · show Prim.toString E [Prim.nat cp] σ = _
      show (match Prim.tooLong M 1, some (M.strOfUnits [cp]) with | none, some s => Prim.pure (.str s) σ | some why, _ => _ | none, none => _) = _
      rw [one_long]; rfl
    · rw [M.laws.strUnits_of _ (by simp; omega)]
      unfold Prim.encode Prim.encode; rw [ble_of hs]
  · have big : Nat.ble cp 65535 = false := by rw [← Bool.not_eq_true, Nat.ble_eq]; exact hs
    have less : Math.sub (.int (.ofNat cp)) (.int 65536) = some (.int (.ofNat (cp - 65536))) := by
      show some (Math.int ((cp : Int) + -65536)) = _
      congr 2
      show (cp : Int) + -65536 = ((cp - 65536 : Nat) : Int); omega
    refine .no (at_ 1) (fun E => ?_) ?_
    · show Res.ok (Math.le (.int (.ofNat cp)) (.int 65535)) σ = _
      rw [is_small, big]
    refine .eval (at_ 3) (v := Prim.nat ((cp - 65536) / 1024 + 55296)) (fun E => ?_) (.refl _) ?_
    · show runPrim .toCodeUnit E (andThen (.ok []) (runPrim .add E (andThen (fun σ => .ok [.math (.int 55296)] σ) (runPrim .floor E (andThen (.ok [])
        (runPrim .div E (andThen (fun σ => .ok [.math (.int 1024)] σ) (Prim.defined (Math.sub (.int (.ofNat cp)) (.int 65536)) σ)))))))) = _
      rw [less]
      show runPrim .toCodeUnit E (andThen (.ok []) (runPrim .add E (andThen (fun σ => .ok [.math (.int 55296)] σ) (runPrim .floor E (andThen (.ok [])
        (Prim.run .div E [Prim.nat (cp - 65536), .math (.int 1024)] σ)))))) = _
      rw [run_div]
      show runPrim .toCodeUnit E (andThen (.ok []) (runPrim .add E (andThen (fun σ => .ok [.math (.int 55296)] σ)
        (Prim.run .floor E [.math (.ofRat (((cp - 65536 : Nat) : Int) / (1024 : Int) : Rat))] σ)))) = _
      rw [run_floor]; rfl
    refine .eval (at_ 4) (v := Prim.nat ((cp - 65536) % 1024 + 56320)) (fun E => ?_) (.refl _) ?_
    · show runPrim .toCodeUnit E (andThen (.ok []) (runPrim .add E (andThen (fun σ => .ok [.math (.int 56320)] σ) (runPrim .modulo E
        (andThen (fun σ => .ok [.math (.int 1024)] σ) (Prim.defined (Math.sub (.int (.ofNat cp)) (.int 65536)) σ)))))) = _
      rw [less]
      show runPrim .toCodeUnit E (andThen (.ok []) (runPrim .add E (andThen (fun σ => .ok [.math (.int 56320)] σ)
        (Prim.run .modulo E [Prim.nat (cp - 65536), .math (.int 1024)] σ)))) = _
      rw [run_modulo]; rfl
    have two_long : Prim.tooLong M 2 = none := by unfold Prim.tooLong; rw [ble_of hl]
    refine .ret (at_ 5) (v := .str (M.strConcat (M.strOfUnits [(cp - 65536) / 1024 + 55296]) (M.strOfUnits [(cp - 65536) % 1024 + 56320]))) (fun E => ?_)
      (.refl _) ⟨_, rfl, ?_⟩
    · show (match Prim.tooLong M 2 with | none => _ | some why => _) = _
      rw [two_long]; rfl
    · rw [M.laws.strUnits_concat, M.laws.strUnits_of _ (by simp; omega), M.laws.strUnits_of _ (by simp; omega)]
      unfold Prim.encode Prim.encode; rw [big]; rfl
end

/-! ## The loop of CodePointsToString (§11.1.2) -/

theorem encode_length_append (cps rest : List Nat) : (Prim.encode (cps ++ rest)).length = (Prim.encode cps).length + (Prim.encode rest).length := by
  induction cps with
  | nil => simp [Prim.encode]
  | cons c cps ih => rw [List.cons_append, encode_cons, encode_cons c cps, List.length_append, List.length_append, ih]; omega

theorem unitsOfVals_nat : ∀ (cps : List Nat), Prim.unitsOfVals (cps.map (Prim.nat (M := M))) = some cps
  | [] => rfl
  | c :: cps => by
    show (match Prim.unitsOfVals (cps.map Prim.nat) with | some us => some (c :: us) | none => none) = _
    rw [unitsOfVals_nat cps]

section
variable (has : HasNames P)
include has

/-- The loop with the code points that are left, when `done` is the String of those before. -/
theorem codes_loop (hl : 2 ≤ M.limits.stringLength) : ∀ (cps : List Nat)
    (done : M.Str) (L : Locals M) (σ : M.Store), (∀ cp ∈ cps, cp ≤ 0x10FFFF) → (M.strUnits done).length + (Prim.encode cps).length ≤ M.limits.stringLength →
    L.size = 5 → local? L 1 = .str done → local? L 3 = .rest (cps.map Prim.nat) →
    Returns P H σ n%"CodePointsToString" 2 L fun v _ => ∃ s, v = .str s ∧ M.strUnits s = M.strUnits done ++ Prim.encode cps
  | [], done, L, σ, _, _, _, h1, h3 => by
    have at_ := has.fetch (a := n%"CodePointsToString") (by decide)
    refine .past (at_ 2) (by rw [h3]; rfl) (.ret (at_ 6) (fun E => ?_) (.refl _) ⟨done, rfl, by simp [Prim.encode]⟩)
    show readLocal (local? L 1) σ = _; rw [h1]; rfl
  | cp :: cps, done, L, σ, hb, hlen, hs, h1, h3 => by
    have at_ := has.fetch (a := n%"CodePointsToString") (by decide)
    refine .next (at_ 2) (v := Prim.nat cp) (w := .rest (cps.map Prim.nat)) (by rw [h3]; rfl) ?_
    obtain ⟨q', hd, hp, inner⟩ := encodes (H := H) has (hb cp (.head _)) hl σ
    have hs₁ : (setLocal (setLocal L 3 (.rest (cps.map Prim.nat))) 2 (Prim.nat cp) : Locals M).size = 5 := by rw [size_setLocal, size_setLocal, hs]
    refine .call (at_ 3) (vs := [Prim.nat cp]) (vs' := [Prim.nat cp]) (fun E => ?_) hd (by rw [hp]; rfl) inner fun v σ₁ hk ⟨s, e, he⟩ => ?_
    · show prependTo (local? (setLocal (setLocal L 3 _) 2 (Prim.nat cp)) 2) (.ok [] σ) = _
      rw [local?_same _ (by rw [size_setLocal, hs]; decide)]; rfl
    subst e
    have hunits : (M.strUnits (M.strConcat done s)).length + (Prim.encode cps).length ≤ M.limits.stringLength := by
      rw [M.laws.strUnits_concat, List.length_append, he]
      have := hlen
      rw [encode_cons, List.length_append] at this; omega
    refine .eval (at_ 4) (v := .str (M.strConcat done s)) (fun E => ?_) (.refl _) (.loop (at_ 5) ?_)
    · show Prim.stringConcat E [local? _ 1, local? _ 4] σ₁ = _
      rw [local?_apart _ (by decide), local?_apart _ (by decide), local?_apart _ (by decide), h1, local?_same _ (by rw [hs₁]; decide)]
      show (match Prim.tooLong M (Prim.partsLength σ₁ [.str done, .str s]) with | none => _ | some why => _) = _
      have : Prim.tooLong M (Prim.partsLength σ₁ [.str done, .str s]) = none := by
        unfold Prim.tooLong
        rw [ble_of]
        show M.strLength done + (M.strLength s + 0) ≤ _
        rw [M.laws.strLength_eq, M.laws.strLength_eq]
        rw [M.laws.strUnits_concat, List.length_append] at hunits; omega
      rw [this]; rfl
    refine (codes_loop hl cps (M.strConcat done s) _ σ₁ (fun c hc => hb c (.tail _ hc)) hunits ?_ ?_ ?_).imp fun v σ' ⟨s', e, h⟩ => ⟨s', e, ?_⟩
    · rw [size_setLocal, size_setLocal, hs₁]
    · exact local?_same _ (by rw [size_setLocal, hs₁]; decide)
    · rw [local?_apart _ (by decide), local?_apart _ (by decide), local?_apart _ (by decide)]
      exact local?_same _ (by rw [hs]; decide)
    · rw [h, M.laws.strUnits_concat, he, List.append_assoc, ← encode_cons cp cps]

/-- §11.1.2: CodePointsToString of a List of code points. -/
theorem codes_give {cps : List Nat} {r : Ref} {σ : M.Store} (hr : IsList σ r (cps.map Prim.nat)) (hb : ∀ cp ∈ cps, cp ≤ 0x10FFFF)
    (hl : 2 ≤ M.limits.stringLength) (hlen : (Prim.encode cps).length ≤ M.limits.stringLength) :
    ∃ q, P.def? n%"CodePointsToString" = some (.proc q) ∧ q.params = [.required] ∧ Calls P H σ q [.list r] fun v _ =>
      ∃ s, v = .str s ∧ M.strUnits s = Prim.encode cps := by
  refine ⟨_, has.steps n%"CodePointsToString" (by decide), rfl, rfl, ?_⟩
  have at_ := has.fetch (a := n%"CodePointsToString") (by decide)
  have none_yet : M.strUnits (M.strLit u%"") = [] := by rw [M.laws.strUnits_lit]; rfl
  refine .eval (at_ 0) (v := .str (M.strLit u%"")) (fun E => rfl) (.refl _) ?_
  obtain ⟨r', σ₁, he, hl₁⟩ := newList_makes σ (cps.map (Prim.nat (M := M)))
  refine .eval (at_ 1) (v := .rest (cps.map Prim.nat)) (σ' := σ₁) (fun E => ?_) (.list hl₁) ?_
  · show elementsOf (Prim.codePoints E [.list r] σ) = _
    have : Prim.codePoints E [.list r] σ = .ok (.list r') σ₁ := by
      show (match Prim.unitsOfVals (M.elems σ r) with | some cps => Prim.newList (cps.map Prim.nat) σ | none => _) = _
      rw [hr.2, unitsOfVals_nat]; exact he
    rw [this]
    show Res.ok (Val.rest (M.elems σ₁ r')) σ₁ = _
    rw [(IsList.of hl₁).2]
  refine (codes_loop has hl cps (M.strLit u%"") _ σ₁ hb (by rw [none_yet]; simpa using hlen) rfl rfl rfl).imp fun v σ' ⟨s, e, h⟩ => ⟨s, e, ?_⟩
  rw [h, none_yet]; rfl

/-! ## The name of an identifier -/

omit has in
theorem stringOfPoints_spec {cps : List Nat} {s : M.Str} (h : stringOfPoints cps = some s) :
    (∀ cp ∈ cps, cp ≤ 0x10FFFF) ∧ 2 ≤ M.limits.stringLength ∧ (Prim.encode cps).length ≤ M.limits.stringLength ∧ s = M.strOfUnits (Prim.encode cps) := by
  unfold stringOfPoints at h
  simp only at h
  split at h
  · next hb hl =>
    cases h
    simp only [List.all_eq_true, Bool.and_eq_true, Nat.ble_eq] at hb
    unfold Prim.tooLong at hl
    split at hl
    · next hle => exact ⟨hb.2, hb.1, by rwa [Nat.ble_eq] at hle, rfl⟩
    · cases hl
  · cases h

/-- The String that the function has and the one of the steps have the same code units. -/
def IsString (s : M.Str) (v : Value M) : Prop := ∃ s', v = .str s' ∧ M.strUnits s' = M.strUnits s

/-- §13.1.2: StringValue of an |IdentifierName|. -/
theorem name_gives {σ : M.Store} {t : Ref} {n : ParseNode} {s : M.Str} (h : nameOf σ t n = some s) :
    Returns P H σ n%"StringValue@IdentifierName.1" 0 (initialLocals [.node t n] 3) fun v _ => IsString s v := by
  unfold nameOf at h
  split at h
  case h_2 => cases h
  next text ht =>
  split at h
  case h_2 => cases h
  next cps hc =>
  obtain ⟨hb, hl, hlen, rfl⟩ := stringOfPoints_spec h
  have ht : TextOf σ t text := ht
  obtain ⟨own, rfl, inner⟩ := points_give (H := H) has n [] cps hc ht
  have at_ := has.fetch (a := n%"StringValue@IdentifierName.1") (by decide)
  refine .sdo (at_ 0) rfl inner fun v σ₁ hk ⟨r, e, hr⟩ => ?_
  subst e
  rw [List.append_nil] at hb hlen ⊢
  obtain ⟨q, hd, hp, codes⟩ := codes_give (H := H) has hr hb hl hlen
  refine .call (at_ 1) (vs := [.list r]) (vs' := [.list r]) (fun E => rfl) hd (by rw [hp]; rfl) codes fun v σ₂ hk₂ ⟨s', e, hs⟩ => ?_
  subst e
  refine .ret (at_ 2) (fun E => rfl) (.refl _) ⟨s', rfl, ?_⟩
  rw [hs, M.laws.strUnits_of _ (encode_lt own hb)]
end

/-- What has a name is an |IdentifierName|. -/
theorem alternative_of {t : Ref} {n : ParseNode} {s : M.Str} (h : nameOf σ t n = some s) :
    ∃ i a p s x y ks cs, n = .node i a p s x y ks cs ∧ (a = n%"IdentifierName.1" ∨ a = n%"IdentifierName.2") := by
  have of : ∀ {text : M.Str} {rest cps : List Nat} {n : ParseNode}, pointsOnto text rest n = some cps →
      ∃ i a p s x y ks cs, n = .node i a p s x y ks cs ∧ (a = n%"IdentifierName.1" ∨ a = n%"IdentifierName.2") := by
    intro text rest cps n h
    unfold pointsOnto at h
    split at h
    · split at h
      · next hb _ => exact ⟨_, _, _, _, _, _, _, _, rfl, .inl (Nat.eq_of_beq_eq_true hb)⟩
      · cases h
    · split at h
      · next hb _ => exact ⟨_, _, _, _, _, _, _, _, rfl, .inr (Nat.eq_of_beq_eq_true hb)⟩
      · cases h
    · cases h
  unfold nameOf at h
  split at h
  · split at h
    · next hc => exact of hc
    · cases h
  · cases h

theorem nameOfIdentifier_is {t : Ref} {n : ParseNode} {s : M.Str} (h : nameOfIdentifier σ t n = some s) :
    ∃ i p st x y k cs, n = .node i n%"Identifier.1" p st x y [k] cs ∧ nameOf σ t k = some s := by
  unfold nameOfIdentifier at h
  split at h
  · split at h
    · next hb => rw [Nat.beq_eq] at hb; subst hb; exact ⟨_, _, _, _, _, _, _, rfl, h⟩
    · cases h
  · cases h

/-- §13.1.2: StringValue of an |Identifier|. -/
theorem identifier_gives {P : Machine.Program} (has : HasNames P) {σ : M.Store} {t : Ref} {n : ParseNode} {s : M.Str} (h : nameOfIdentifier σ t n = some s) :
    Does P H σ n%"StringValue" t n fun v _ => v = .str s := by
  obtain ⟨i, p, st, x, y, k, cs, rfl, h⟩ := nameOfIdentifier_is h
  have at_ := has.fetch (a := n%"StringValue@Identifier.1") (by decide)
  obtain ⟨i', a', p', st', x', y', ks', cs', rfl, alt⟩ := alternative_of h
  have inner : Does P H σ n%"StringValue" t (.node i' a' p' st' x' y' ks' cs') fun v _ => IsString s v := by
    have steps := name_gives (H := H) has h
    rcases alt with rfl | rfl <;>
      exact does_rule has (proc := n%"StringValue@IdentifierName.1") (kids := []) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl steps
  refine does_rule has (proc := n%"StringValue@Identifier.1") (kids := [0]) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl ?_
  refine .sdo (at_ 0) rfl inner fun v σ₁ _ ⟨s', e, h⟩ => ?_
  obtain rfl := M.laws.strUnits_inj _ _ h
  subst e
  exact .ret (at_ 1) (fun E => rfl) (.refl _) rfl

/-- spec 011 FR4, spec 002 FR3 (§12.7.1.2, §12.7.1.3, §13.1.2): the two algorithms that return the name of an identifier return what `nameOf`
has, for all arguments: also for a name with `\u0061` or `\u{61}` in it, and for one that strict mode code cannot have. -/
theorem names_are_the_steps {P : Machine.Program} (has : HasNames P) {a : AlgId} (which : a = n%"StringValue@IdentifierName.1" ∨ a = n%"StringValue@Identifier.1")
    {q : Proc} (hq : Es2026.def? a = some (.proc q)) {P' : Machine.Program} {cx : List Ref} {ag : Ref} {vs : List (Value M)} (hv : vs.length = q.params.length)
    {σ σ' : M.Store} {v : Value M}
    (ha : Shortcut.identifierName.answer P' cx ag vs σ = (some v, σ')) : StepsGive P H cx ag σ a vs v σ' := by
  have said : ∀ {w : Value M}, (nameOfNode σ w, σ) = (some v, σ') → ∃ t n s, w = .node t n ∧ nameOf σ t n = some s ∧ v = .str s ∧ σ' = σ := by
    intro w h
    injection h with h hσ
    unfold nameOfNode at h
    split at h
    · next t n =>
      split at h
      · next s hn => cases h; exact ⟨t, n, s, rfl, hn, rfl, hσ.symm⟩
      · cases h
    · cases h
  rcases which with rfl | rfl
  · cases hq
    match vs, hv with
    | [w], _ =>
      obtain ⟨t, n, s, rfl, hn, rfl, rfl⟩ := said ha
      exact ⟨_, has.steps n%"StringValue@IdentifierName.1" (by decide), rfl, .imp ((name_gives has hn).ends _ _ _) fun w _ ⟨k, s', e, h⟩ => by rw [e, M.laws.strUnits_inj _ _ h]; exact .alone rfl k⟩
  · cases hq
    match vs, hv with
    | [first, w], _ =>
    obtain ⟨t, n, s, rfl, hn, rfl, rfl⟩ := said ha
    refine ⟨_, has.steps n%"StringValue@Identifier.1" (by decide), rfl, .imp (Returns.ends (Q := fun v _ => v = .str s) ?_ _ _ _) fun w _ ⟨k, e⟩ => by rw [e]; exact .alone rfl k⟩
    have at_ := has.fetch (a := n%"StringValue@Identifier.1") (by decide)
    have inner : Does P H σ' n%"StringValue" t n fun v _ => IsString s v := by
      have alt := alternative_of hn
      have steps := name_gives (H := H) has hn
      obtain ⟨i, a, p, _, x, y, ks, cs, rfl, rfl | rfl⟩ := alt
      · exact does_rule has (proc := n%"StringValue@IdentifierName.1") (kids := []) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl steps
      · exact does_rule has (proc := n%"StringValue@IdentifierName.1") (kids := []) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl steps
    refine .sdo (at_ 0) rfl inner fun v σ₁ _ ⟨s', e, h⟩ => ?_
    obtain rfl := M.laws.strUnits_inj _ _ h
    subst e
    exact .ret (at_ 1) (fun E => rfl) (.refl _) rfl

/-- spec 011 FR4, spec 005 FR3: ES2026 as a whole has these steps, as the notation has them and as lowering makes them. -/
theorem the_standard_has_names : HasNames es2026.plain where
  steps a _ := by rw [def?_plain, show es2026 = Es2026 from Es2026.eq_lower]
  rules _ _ _ _ := by unfold rulesAt; rw [show es2026.plain.sdos = es2026.sdos from rfl, show es2026 = Es2026 from Es2026.eq_lower]

/-! ## Three names, both ways -/

section
abbrev N : Model := model .v8

/-- A node of an alternative with these children, and a character of the text. -/
def one (alt : Name) (kids : List ParseNode) : ParseNode := .node 1 alt 0 false 0 0 kids []
def char (start stop : Nat) : ParseNode := .node 1 n%"IdentifierStartChar.1" 0 false start stop [.term start stop] []
def digit (alt : Name) : ParseNode := one alt [.term 0 0]

/-- `a𠮷`, `\u0061b` and `\u{62}`: a text, and its tree as an |IdentifierName|. -/
def written : List (List Nat × ParseNode × List Nat) :=
  [([0x61, 0xD842, 0xDFB7], one n%"IdentifierName.2" [one n%"IdentifierName.1" [one n%"IdentifierStart.1" [char 0 1]], one n%"IdentifierPart.1" [char 1 3]],
      [0x61, 0xD842, 0xDFB7]),
   ([0x5C, 0x75, 0x30, 0x30, 0x36, 0x31, 0x62], one n%"IdentifierName.2" [one n%"IdentifierName.1" [one n%"IdentifierStart.2" [.term 0 1,
      one n%"UnicodeEscapeSequence.1" [.term 1 2, one n%"Hex4Digits.1" [digit n%"HexDigit.1", digit n%"HexDigit.1", digit n%"HexDigit.7", digit n%"HexDigit.2"]]]],
      one n%"IdentifierPart.1" [char 6 7]], [0x61, 0x62]),
   ([0x5C, 0x75, 0x7B, 0x36, 0x32, 0x7D], one n%"IdentifierName.1" [one n%"IdentifierStart.2" [.term 0 1, one n%"UnicodeEscapeSequence.2" [.term 1 3,
      one n%"CodePoint.1" [one n%"HexDigits.2" [one n%"HexDigits.1" [digit n%"HexDigit.7"], digit n%"HexDigit.3"]], .term 5 6]]], [0x62])]

/-- StringValue of an |Identifier| with this tree in it: the code units of the String, and how many steps it takes. -/
def asked (P : Machine.Program) (text : List Nat) (n : ParseNode) : Option (List Nat × Nat) :=
  match N.alloc N.empty n%"Source Text" [(n%"Text", .text (N.strOfUnits text))] with
  | (t, σ) => match run 400 P KernelTest.host ⟨[.alg n%"StringValue@Identifier.1" 0 (initialLocals [.absent, .node t n] 3) 0], [], 0, σ, (), 0⟩ [] with
    | .done (.str s) c _ => some (N.strUnits s, c.steps)
    | _ => none

/-- spec 011 FR4, FR14: the kernel gets the same names both ways, in two steps with the function, and in many without it. -/
theorem names_both_ways : written.all (fun (text, n, name) => match asked Es2026 text n, asked Es2026.plain text n with
    | some (a, i), some (b, j) => a == name && b == name && Nat.beq i 2 && Nat.blt 20 j
    | _, _ => false) = true := by decide +kernel

/-- spec 011 FR4, spec 005 FR13: a function that takes the text as it is written, without its escapes, gives another name than the steps. -/
theorem not_another_name : ∃ text n, (asked Es2026.plain text n).map (·.1) ≠ some text := by
  refine ⟨[0x5C, 0x75, 0x7B, 0x36, 0x32, 0x7D], (written.getD 2 ([], .absent, [])).2.1, ?_⟩
  decide +kernel
end

end EcmaEngine.ShortcutCorrect
