import EcmaEngine.TypedLengths

/-!
# The internal methods of TypedArrays (§10.4.5)

A TypedArray answers for a key that is the text of a Number by itself, and leaves every other key to the operations of ordinary objects (`Setting.numeric_key`). What the rules of §6.1.7.3 want of it
is about those other keys: an element can always be written and is configurable, and goes when the buffer is detached.
-/

namespace EcmaEngine.Invariants

open Ecma Ecma.Machine EcmaEngine.ShortcutCorrect EcmaEngine.Additions KernelTest

variable {M : Model} {H : HostOps M} {P : Machine.Program} {a : AlgId} {L₀ L L' : Locals M} {σ₀ b b' σ σ₁ σ₂ σ' : M.Store} {pc pc' n m : Nat} {E : Env M}

/-- What the steps find for a key that is no Number is *undefined*, and for any other one a Number. -/
theorem canonical_key (hr : ReadsNumbers P) {t : M.Str} {c : Value M} (h : Canonical P t c) : c = .undefined ∧ ¬(∃ x, Canonical P t (.num x)) ∨ ∃ x, c = .num x := by
  have h' := h
  unfold Canonical at h'
  split at h'
  · exact .inr ⟨_, h'⟩
  · obtain ⟨x, s, hx, _, e⟩ := h'
    obtain ⟨y, rfl⟩ := reads_number hr.settled hx
    cases hb : isSame s (.str t : Value M) with
    | true => rw [hb] at e; exact .inr ⟨y, e⟩
    | false =>
      rw [hb] at e
      have e : c = .undefined := e
      refine .inl ⟨e, fun ⟨x, hx⟩ => ?_⟩
      have := canonical_one hr.settled h hx
      rw [e] at this; cases this

/-- An integer index is a Number for the steps as well. -/
theorem numeric_number (hr : ReadsNumbers P) (hi : ReadsIndices M P) {t : M.Str} {c : Value M} (h : Canonical P t c) : IsNumeric P (.str t) ↔ ∃ x, c = .num x := by
  constructor
  · rintro ⟨t', e, hn⟩
    cases e
    rcases canonical_key hr h with ⟨rfl, hno⟩ | hx
    · rcases hn with hn | ⟨i, hx⟩
      · exact absurd hn hno
      · have := (integer_iff hr hi h (integerIndex_iff.1 hx).2).2 hx
        cases this
    · exact hx
  · rintro ⟨x, rfl⟩; exact ⟨t, rfl, .inl ⟨x, h⟩⟩

/-- There are no more elements than a block has bytes. -/
theorem IsSeated.room_le {o : Ref} (h : IsSeated P σ o) : elementsIn P σ o ≤ Prim.blockCapacity := by
  obtain ⟨u, start, bytes, t, hu, _, _, hst, hby, hle, hname, hsz, hlen⟩ := h.parts
  unfold elementsIn
  by_cases hd : M.field σ u n%"ArrayBufferData" = .null
  · rw [roomIn_detached hu hd]; exact Nat.zero_le _
  rw [roomIn_is (P := P) hu hd hst hby, hname]
  rcases hlen with hl | ⟨n, hl⟩
  · rw [hl]
    simp only
    split
    · exact Nat.le_trans (Nat.div_le_self _ _) (Nat.le_trans (Nat.sub_le _ _) hle)
    · exact Nat.zero_le _
  · rw [hl]
    show (if start + n * elementSize P (.str t : Value M) ≤ bytes then some n else none).getD 0 ≤ _
    split
    · next hb => exact Nat.le_trans (Nat.le_mul_of_pos_right n hsz) (by omega)
    · exact Nat.zero_le _

/-- The key is the index of an element when its Number is valid. -/
theorem below_valid {t : M.Str} {c : Value M} {o : Ref} (hs : IsSeated P σ o) (hc : Canonical P t c) : IsIndexBelow (elementsIn P σ o) (.str t) ↔ IsValid P σ o c := by
  constructor
  · rintro ⟨t', i, e, hi, hlt⟩
    cases e
    exact ⟨i, (integer_iff hs.numbers hs.indices hc (integerIndex_iff.1 hi).2).2 hi, hlt⟩
  · rintro ⟨i, hi, hlt⟩
    exact ⟨t, i, rfl, (integer_iff hs.numbers hs.indices hc (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hlt hs.room_le) (by decide))).1 hi, hlt⟩

theorem IsAmount.plain {v : Value M} (h : IsAmount v) : v.isLanguageValue = true := by rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl

section
variable (s : Setting M P H)
include s

/-- "If _P_ is a String, then Let _numericIndex_ be CanonicalNumericIndexString(_P_). If _numericIndex_ is not *undefined*, then …": which way a call goes, when the key is no Number and when it is
one. These three lines are the first ones of each of the methods that get a key. -/
theorem Setting.numeric_key {full : Prop} {g : AlgId} {ws : List (Value M)} {m d skip skip' : Nat} {k : Key M.toSorts} {p₀ p₁ p₂ : Notation.StepPath} (hr : ReadsNumbers P) (hi : ReadsIndices M P)
    (h₀ : Machine.fetch P g 0 = some ⟨p₀, .branch (.isA (.var 1) .string) skip⟩) (h₁ : Machine.fetch P g 1 = some ⟨p₁, .call d (.alg n%"CanonicalNumericIndexString") [.var 1]⟩)
    (h₂ : Machine.fetch P g 2 = some ⟨p₂, .branch (.not (.is (.var d) (.lit .undefined))) skip'⟩) (hk : local? (initialLocals ws m) 1 = k.val) (hd : d < (initialLocals ws m).size)
    (other : ∀ L' σ' b', (L' = initialLocals ws m ∨ ∃ v, L' = setLocal (initialLocals ws m) d v) → Keeps σ₀ σ' → ¬IsNumeric P k → ∀ pc, (pc = 1 + skip ∨ pc = 3 + skip') → FineFor P H (specs P) g full L₀ σ₀ n b' pc L' σ')
    (number : ∀ (t : M.Str) (x : M.Number) σ' b', k = .str t → Canonical P t (.num x) → Keeps σ₀ σ' → IsNumeric P k → FineFor P H (specs P) g full L₀ σ₀ n b' 3 (setLocal (initialLocals ws m) d (.num x)) σ') :
    FineFor P H (specs P) g full L₀ σ₀ n b 0 (initialLocals ws m) σ₀ := by
  have hv {E : Env M} {r : Bool} (h : test E (initialLocals ws m) (.isA (.var 1) .string) σ₀ = .ok r σ₀) : r = (match k with | .str _ => true | .sym _ => false) := by
    have h : about (fun v σ => .ok (isA E σ .string v)) (readLocal (local? (initialLocals ws m) 1) σ₀) = .ok r σ₀ := h
    rw [hk] at h
    cases k with
    | str t => injection (show Res.ok true σ₀ = .ok r σ₀ from h) with h; exact h.symm
    | sym t => injection (show Res.ok false σ₀ = .ok r σ₀ from h) with h; exact h.symm
  cases k with
  | sym x =>
    refine .ask s.answers h₀ rfl (fun _ _ h => nomatch hv h) fun _ _ _ => ?_
    have := other _ σ₀ b (.inl rfl) (.refl _) (fun ⟨_, e, _⟩ => nomatch e) (1 + skip) (.inl rfl)
    rw [show 0 + 1 + skip = 1 + skip by omega]; exact this
  | str t =>
    refine .ask s.answers h₀ rfl (fun _ _ _ => ?_) fun _ _ h => nomatch hv h
    refine s.named h₁ (by decide) rfl rfl rfl rfl (vs := [.str t]) (fun E => (args_are [1]).trans (by rw [List.map, List.map, hk]; rfl)) fun c σ₁ b₁ _ _ h => ?_
    obtain ⟨hc, hkp⟩ : Canonical P t c ∧ Keeps σ₀ σ₁ := h.elim (fun h => nomatch h.2) fun h => h hr t rfl
    have hnum := numeric_number hr hi hc
    rcases canonical_key hr hc with ⟨rfl, _⟩ | ⟨x, rfl⟩
    · refine .no s.answers h₂ (fun E _ => ?_) (by have := other _ σ₁ b₁ (.inr ⟨.undefined, rfl⟩) hkp (fun hn => by obtain ⟨_, e⟩ := hnum.1 hn; cases e) (3 + skip') (.inr rfl); exact this)
      show negate (test E _ _ σ₁) = _
      rw [Dates.test_is (v := .undefined) (w := .undefined) (Dates.eval_var (local?_same _ hd) nofun) rfl]; rfl
    · refine .yes s.answers h₂ (fun E _ => ?_) (number t x σ₁ b₁ rfl hc hkp (hnum.2 ⟨x, rfl⟩))
      show negate (test E _ _ σ₁) = _
      rw [Dates.test_is (v := .num x) (w := .undefined) (Dates.eval_var (local?_same _ hd) nofun) rfl]; rfl

omit s in
/-- A TypedArray that is asked for a fixed property: nothing is said of another object, nor of a key for which it has none. So the key is no Number. -/
theorem asked_typed (ws : List (Value M)) (σ₀ : M.Store) :
    (∃ (o : Ref) (k : Key M.toSorts) (p : Property M.toSorts) (rest : List (Value M)), ws = .obj o :: k.val :: rest ∧ IsPlain P σ₀ o ∧ own P σ₀ o k = some p ∧ isFixed p = true ∧ IsTyped σ₀ o) ∨
    ((∀ o rest, ws = .obj o :: rest → IsTyped σ₀ o) → ∀ (o : Ref) (k : Key M.toSorts) p rest, ws = .obj o :: k.val :: rest → IsPlain P σ₀ o → own P σ₀ o k = some p → isFixed p = true → False) := by
  by_cases h : ∃ (o : Ref) (k : Key M.toSorts) (p : Property M.toSorts) (rest : List (Value M)), ws = .obj o :: k.val :: rest ∧ IsPlain P σ₀ o ∧ own P σ₀ o k = some p ∧ isFixed p = true ∧ IsTyped σ₀ o
  · exact .inl h
  · exact .inr fun ht o k p rest h₁ h₂ h₃ h₄ => h ⟨o, k, p, rest, h₁, h₂, h₃, h₄, ht o _ h₁⟩

omit s in
/-- A plain object with such methods is one as long as nothing that is there changes. -/
theorem IsPlain.kept {o : Ref} (h : IsPlain P σ o) (ht : IsTyped σ o) (hk : Keeps σ σ') : IsPlain P σ' o := by
  have there : There σ o := there_of_field (f := n%"GetOwnProperty") (by rw [ht.1]; exact nofun)
  have hs := h.owns.seated ht
  have field (f : Name) := Properties.kept_field hk there f
  have typed : IsTyped σ' o ↔ IsTyped σ o := by unfold IsTyped; simp only [field]
  refine ⟨.inr (.inr (hs.kept there hk).1), (field _).trans h.asks, h.slot.imp fun _ h => (field _).trans h, fun k hr => ?_, fun _ hc => ?_⟩
  · rw [Properties.kept_prop hk there]
    refine h.apart k (hr.imp (fun hi => ?_) fun hn => ⟨ht, hn.2⟩)
    rw [indexOf_typed (typed.2 ht)] at hi; exact absurd rfl hi
  · obtain ⟨hauto, u, hu, hou, hm⟩ := h.settled ht ((field _).symm.trans hc)
    exact ⟨by rw [field]; exact hauto, u, (field _).trans hu, (Properties.kept_kind hk hou.there).trans hou, (Properties.kept_field hk hou.there _).trans hm⟩

/-- [[HasProperty]] (§10.4.5.3). -/
theorem typedHasProperty_returns (hl : PassesOn P H (specs P) n%"TypedArray.[[HasProperty]]") : ReturnsWell P H (specs P) n%"TypedArray.[[HasProperty]]" := by
  refine s.returns (by decide) rfl hl fun ws σ₀ hlen n => ?_
  have at_ := s.has.fetch (a := n%"TypedArray.[[HasProperty]]") (by decide)
  rcases asked_typed (P := P) ws σ₀ with ⟨o, k, p, rest, rfl, ho, hp, hfix, ht⟩ | hv
  case inr => exact .anything fun r σ' => s.post (a := n%"TypedArray.[[HasProperty]]") (by decide) rfl hlen fun _ _ _ h o k p e ho hp hf => (hv h o k p [] e ho hp hf).elim
  obtain rfl : rest = [] := List.eq_nil_of_length_eq_zero (Nat.succ.inj (Nat.succ.inj hlen))
  have hs := ho.owns.seated ht
  have there : There σ₀ o := there_of_field (f := n%"GetOwnProperty") (by rw [ht.1]; exact nofun)
  refine s.numeric_key hs.numbers hs.indices (at_ 0) (at_ 1) (at_ 2) (k := k) rfl (Nat.le_of_ble_eq_true rfl) (fun L' σ' b' hL hk _ pc hpc => ?_) fun _ _ _ _ _ _ _ hn => absurd hn (ho.free hp hfix ht)
  have hL : local? L' 0 = .obj o ∧ local? L' 1 = k.val ∧ L'.size = 4 := by rcases hL with rfl | ⟨v, rfl⟩ <;> exact ⟨rfl, rfl, rfl⟩
  obtain rfl : pc = 5 := by rcases hpc with rfl | rfl <;> rfl
  refine s.named (at_ 5) (by decide) rfl rfl rfl rfl (vs := [.obj o, k.val]) (fun E => (args_are [0, 1]).trans (by rw [List.map, List.map, List.map, hL.1, hL.2.1])) fun r σ₁ b₁ _ _ h => ?_
  refine s.passed (Q := onTyped (finds P)) (ws := [.obj o, k.val]) (r := r) (by decide) rfl rfl (at_ 6) (at_ 7) (by rw [size_setLocal, hL.2.2]; decide) (local?_same _ (by rw [hL.2.2]; decide)) rfl ?_
    (plain := fun u t w hq _ o' k' p' e₁ e₂ e₃ e₄ => nomatch hq (fun _ _ e => by cases e; exact ht) o' k' p' e₁ e₂ e₃ e₄)
  rcases h with h | h
  · exact fun w x e => absurd e (not_limit h.1)
  · intro w x e _ o' k' p' e' _ hp' _
    obtain ⟨rfl, rfl, _⟩ := same_call e'
    exact h w x e o' k' p rfl (ho.kept ht hk) ((own_kept hk there ho.owns k').trans hp) hfix

/-- [[Get]] (§10.4.5.5). -/
theorem typedGet_returns (hl : PassesOn P H (specs P) n%"TypedArray.[[Get]]") : ReturnsWell P H (specs P) n%"TypedArray.[[Get]]" := by
  refine s.returns (by decide) rfl hl fun ws σ₀ hlen n => ?_
  have at_ := s.has.fetch (a := n%"TypedArray.[[Get]]") (by decide)
  rcases asked_typed (P := P) ws σ₀ with ⟨o, k, p, rest, rfl, ho, hp, hfix, ht⟩ | hv
  case inr => exact .anything fun r σ' => s.post (a := n%"TypedArray.[[Get]]") (by decide) rfl hlen fun _ _ _ h o k r p e ho hp hf => (hv h o k p [r] e ho hp hf).elim
  obtain ⟨receiver, rfl⟩ := List.length_eq_one_iff.1 (Nat.succ.inj (Nat.succ.inj hlen))
  have hs := ho.owns.seated ht
  have there : There σ₀ o := there_of_field (f := n%"GetOwnProperty") (by rw [ht.1]; exact nofun)
  refine s.numeric_key hs.numbers hs.indices (at_ 0) (at_ 1) (at_ 2) (k := k) rfl (Nat.le_of_ble_eq_true rfl) (fun L' σ' b' hL hk _ pc hpc => ?_) fun _ _ _ _ _ _ _ hn => absurd hn (ho.free hp hfix ht)
  have hL : local? L' 0 = .obj o ∧ local? L' 1 = k.val ∧ local? L' 2 = receiver ∧ L'.size = 5 := by rcases hL with rfl | ⟨v, rfl⟩ <;> exact ⟨rfl, rfl, rfl, rfl⟩
  obtain rfl : pc = 5 := by rcases hpc with rfl | rfl <;> rfl
  refine s.named (at_ 5) (by decide) rfl rfl rfl rfl (vs := [.obj o, k.val, receiver]) (fun E => (args_are [0, 1, 2]).trans (by rw [List.map, List.map, List.map, List.map, hL.1, hL.2.1, hL.2.2.1])) fun r σ₁ b₁ _ _ h => ?_
  refine s.passed (Q := onTyped (reads P)) (ws := [.obj o, k.val, receiver]) (r := r) (by decide) rfl rfl (at_ 6) (at_ 7) (by rw [size_setLocal, hL.2.2.2]; decide) (local?_same _ (by rw [hL.2.2.2]; decide)) rfl ?_
    (plain := fun u t w hq _ o' k' r' p' e₁ e₂ e₃ e₄ => ?_)
  · rcases h with h | h
    · exact fun w x e => absurd e (not_limit h.1)
    · intro w x e _ o' k' r' p' e' _ hp' _
      obtain ⟨rfl, rfl, e''⟩ := same_call e'
      cases e''
      rw [hp] at hp'; cases hp'
      exact h w x e o' k' receiver p rfl (ho.kept ht hk) ((own_kept hk there ho.owns k').trans hp) hfix
  · have hq := hq (fun _ _ e => by cases e; exact ht) o' k' r' p' e₁ e₂ e₃ e₄
    cases p' with
    | data w _ _ _ => exact fun hw => absurd (hq hw).symm (value_plain w)
    | accessor g _ _ _ => exact fun hu => nomatch hq hu

/-- [[Set]] (§10.4.5.6). -/
theorem typedSet_returns (hl : PassesOn P H (specs P) n%"TypedArray.[[Set]]") : ReturnsWell P H (specs P) n%"TypedArray.[[Set]]" := by
  refine s.returns (by decide) rfl hl fun ws σ₀ hlen n => ?_
  have at_ := s.has.fetch (a := n%"TypedArray.[[Set]]") (by decide)
  rcases asked_typed (P := P) ws σ₀ with ⟨o, k, p, rest, rfl, ho, hp, hfix, ht⟩ | hv
  case inr => exact .anything fun r σ' => s.post (a := n%"TypedArray.[[Set]]") (by decide) rfl hlen fun _ _ _ h o k w r p e ho hp hf => (hv h o k p [w, r] e ho hp hf).elim
  obtain ⟨v, receiver, rfl⟩ := two (Nat.succ.inj (Nat.succ.inj hlen))
  have hs := ho.owns.seated ht
  have there : There σ₀ o := there_of_field (f := n%"GetOwnProperty") (by rw [ht.1]; exact nofun)
  refine s.numeric_key hs.numbers hs.indices (at_ 0) (at_ 1) (at_ 2) (k := k) rfl (Nat.le_of_ble_eq_true rfl) (fun L' σ' b' hL hk _ pc hpc => ?_) fun _ _ _ _ _ _ _ hn => absurd hn (ho.free hp hfix ht)
  have hL : local? L' 0 = .obj o ∧ local? L' 1 = k.val ∧ local? L' 2 = v ∧ local? L' 3 = receiver ∧ L'.size = 6 := by rcases hL with rfl | ⟨v, rfl⟩ <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain rfl : pc = 10 := by rcases hpc with rfl | rfl <;> rfl
  refine s.named (at_ 10) (by decide) rfl rfl rfl rfl (vs := [.obj o, k.val, v, receiver]) (fun E => (args_are [0, 1, 2, 3]).trans (by rw [List.map, List.map, List.map, List.map, List.map, hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.1]))
    fun r σ₁ b₁ _ _ h => ?_
  refine s.passed (Q := onTyped (writes P)) (ws := [.obj o, k.val, v, receiver]) (r := r) (by decide) rfl rfl (at_ 11) (at_ 12) (by rw [size_setLocal, hL.2.2.2.2]; decide) (local?_same _ (by rw [hL.2.2.2.2]; decide)) rfl ?_
    (plain := fun u t w hq _ o' k' w' r' p' e₁ e₂ e₃ e₄ => ?_)
  · rcases h with h | h
    · exact fun w x e => absurd e (not_limit h.1)
    · intro w x e _ o' k' w' r' p' e' _ hp' _
      obtain ⟨rfl, rfl, e''⟩ := same_call e'
      cases e''
      rw [hp] at hp'; cases hp'
      exact h w x e o' k' v receiver p rfl (ho.kept ht hk) ((own_kept hk there ho.owns k').trans hp) hfix
  · have hq := hq (fun _ _ e => by cases e; exact ht) o' k' w' r' p' e₁ e₂ e₃ e₄
    cases p' <;> exact fun hw => nomatch hq hw

/-- [[PreventExtensions]] (§10.4.5.1): only a TypedArray whose length is fixed is asked. -/
theorem typedPreventExtensions_sees : PassesOn P H (specs (M := M) P) n%"TypedArray.[[PreventExtensions]]" ∧ ReturnsWell P H (specs (M := M) P) n%"TypedArray.[[PreventExtensions]]" :=
  s.both (by decide) rfl (by decide) fun ws σ₀ hlen hneeds n => by
  obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 hlen
  have at_ := s.has.fetch (a := n%"TypedArray.[[PreventExtensions]]") (by decide)
  have post_ {r : Value M} {σ' : M.Store} (h : ∀ w x, r = .completion n%"normal" w x → prevents [v] σ₀ w σ') : (specs P).post n%"TypedArray.[[PreventExtensions]]" (initialLocals [v] 2) σ₀ r σ' :=
    s.post (a := n%"TypedArray.[[PreventExtensions]]") (by decide) rfl rfl fun w x e _ => h w x e
  refine s.named (at_ 0) (by decide) rfl rfl rfl rfl (vs := [v]) (fun E => rfl) fun r σ₁ b₁ _ hst h => ?_
  obtain ⟨rfl, hr⟩ : σ₁ = σ₀ ∧ ∀ o, recordIn v = some o → IsSeated P σ₀ o → r = .bool false ∨ HasFixedLength σ₀ o := h.elim (fun h => nomatch h.2) fun h => ⟨h.1, fun o ho hs => h.2 v o rfl ho hs⟩
  refine .ask s.answers (at_ 1) rfl (fun _ _ _ => .gives (at_ 2) rfl fun _ _ _ he _ _ => post_ fun w x e => ?_) fun E _ ht => ?_
  · subst e
    have he : toCompletion (.ok (.bool false) σ₁) = .ok (.completion n%"normal" w x) σ₁ := he
    cases he; exact ⟨⟨false, rfl⟩, nofun⟩
  -- the operation of ordinary objects is asked
  refine s.named_with (at_ 3) (by decide) rfl (by decide) rfl rfl (vs := [v]) (fun E => rfl) (fun _ => ?_) fun r' σ₂ b₂ _ _ h => ?_
  · refine ⟨fun e => absurd e (by decide), fun e => absurd e (by decide), fun e => absurd e (by decide), fun e => absurd e (by decide), fun e => absurd e (by decide), fun _ o ho hob hp ht => ?_⟩
    refine (hr o ho (hp.owns.seated ht)).resolve_left fun e => ?_
    have := test_bool_ok (x := 1) (L := setLocal (initialLocals [v] 2) 1 r) (r := false) e ‹test _ _ _ _ = .ok false _›; cases this
  · obtain ⟨hb, hc⟩ : prevents [v] σ₁ r' σ₂ := h.elim (fun h => nomatch h.2) id
    obtain ⟨t, rfl⟩ := hb
    refine .gives (at_ 4) rfl fun _ _ _ he _ _ => post_ fun w x e => ?_
    subst e
    have he : toCompletion (.ok (.bool t) σ₂) = .ok (.completion n%"normal" w x) σ₂ := he
    cases he; exact ⟨⟨t, rfl⟩, fun o e hr => hc o e hr⟩

/-- [[GetOwnProperty]] (§10.4.5.2). -/
theorem typedGetOwnProperty_returns (hl : PassesOn P H (specs P) n%"TypedArray.[[GetOwnProperty]]") : ReturnsWell P H (specs P) n%"TypedArray.[[GetOwnProperty]]" := by
  refine s.returns (by decide) rfl hl fun ws σ₀ hlen n => ?_
  have at_ := s.has.fetch (a := n%"TypedArray.[[GetOwnProperty]]") (by decide)
  obtain ⟨v, w, rfl⟩ := two hlen
  by_cases hv : ReadsNumbers P ∧ ReadsIndices M P ∧ ∃ (o : Ref) (k : Key M.toSorts), v = .obj o ∧ w = k.val ∧ IsTyped σ₀ o
  case neg => exact .anything fun _ _ => s.post (a := n%"TypedArray.[[GetOwnProperty]]") (by decide) rfl rfl fun _ _ _ hr hi o k e ht => absurd ⟨hr, hi, o, k, (List.cons.inj e).1, (List.cons.inj (List.cons.inj e).2).1, ht⟩ hv
  obtain ⟨hr, hi, o, k, rfl, rfl, ht⟩ := hv
  have there : There σ₀ o := there_of_field (f := n%"GetOwnProperty") (by rw [ht.1]; exact nofun)
  -- what comes is no Completion Record, so it is returned as a normal one
  have post_ {r : Value M} {σ' : M.Store} {c : Value M} (hr : r = .completion n%"normal" c (.enum n%"empty")) (h₁ : ¬IsNumeric P k → tellsOf M.prop σ₀ o k c σ')
      (h₂ : IsNumeric P k → IsSeated P σ₀ o → Tells σ' (elementOf P σ₀ o k) c ∧ (c = .undefined → Keeps σ₀ σ')) : (specs P).post n%"TypedArray.[[GetOwnProperty]]" (initialLocals [.obj o, k.val] 5) σ₀ r σ' :=
    s.post (a := n%"TypedArray.[[GetOwnProperty]]") (by decide) rfl rfl fun x y e _ _ o' k' e' _ => by
      obtain ⟨rfl, rfl, _⟩ := same_call e'
      subst hr; cases e; exact ⟨h₁, h₂⟩
  refine s.numeric_key hr hi (at_ 0) (at_ 1) (at_ 2) (k := k) rfl (Nat.le_of_ble_eq_true rfl) (fun L' σ' b' hL hk hn pc hpc => ?_) fun t x σ' b' e hc hk hn => ?_
  · -- the store says it
    have hL : local? L' 0 = .obj o ∧ local? L' 1 = k.val ∧ L'.size = 5 := by rcases hL with rfl | ⟨v, rfl⟩ <;> exact ⟨rfl, rfl, rfl⟩
    obtain rfl : pc = 7 := by rcases hpc with rfl | rfl <;> rfl
    refine s.named (at_ 7) (by decide) rfl rfl rfl rfl (vs := [.obj o, k.val]) (fun E => (args_are [0, 1]).trans (by rw [List.map, List.map, List.map, hL.1, hL.2.1])) fun r σ₁ b₁ _ _ h => ?_
    obtain ⟨hk₁, htells, _⟩ : tellsOf M.prop σ' o k r σ₁ := h.elim (fun h => nomatch h.2) fun h => h o k rfl
    refine .gives (at_ 8) rfl fun E w' _ he _ _ => ?_
    rcases completion_ok he (local?_same r (by rw [hL.2.2]; decide)) with ⟨_, _, _, _, e⟩ | ⟨e, _⟩
    · exact absurd e htells.plain
    · exact post_ e (fun _ => ⟨(Rests.of_keeps hk).trans hk₁, by rw [← Properties.kept_prop hk there]; exact htells, .inl there⟩) fun h => absurd h hn
  · subst e
    by_cases hs : IsSeated P σ₀ o
    case neg => exact .anything fun _ _ => s.post (a := n%"TypedArray.[[GetOwnProperty]]") (by decide) rfl rfl fun _ _ _ _ _ o' k' e' _ => by obtain ⟨rfl, rfl, _⟩ := same_call e'; exact ⟨fun h => absurd hn h, fun _ h => absurd h hs⟩
    obtain ⟨hs', hroom⟩ := hs.kept there hk
    have hel : elementsIn P σ' o = elementsIn P σ₀ o := by unfold elementsIn; rw [hroom]
    have hval : IsValid P σ' o (.num x) ↔ IsIndexBelow (elementsIn P σ₀ o) (.str t) := by rw [below_valid hs hc]; unfold IsValid; rw [hel]
    refine s.named (at_ 3) (by decide) rfl rfl rfl rfl (vs := [.obj o, .num x]) (fun E => rfl) fun r σ₁ b₁ _ _ h => ?_
    have h : (IsValid P σ' o (.num x) ∧ IsAmount r) ∨ (¬IsValid P σ' o (.num x) ∧ r = .undefined ∧ Keeps σ' σ₁) := h.elim (fun h => nomatch h.2) fun h => h o _ rfl hs'
    rcases h with ⟨hvalid, ha⟩ | ⟨hno, rfl, hk₁⟩
    · refine .no s.answers (at_ 4) (fun E _ => ?_) ?_
      · rcases ha with ⟨y, rfl⟩ | ⟨y, rfl⟩ <;> rfl
      refine .ret (at_ 6) fun E w' σ₂ _ he _ _ => ?_
      let u : LanguageValue M.toSorts := ⟨r, ha.plain⟩
      have hev : Machine.eval E (setLocal (setLocal (initialLocals [.obj o, (Key.str t).val] 5) 2 (.num x)) 3 r) (.record n%"Property Descriptor" [n%"Value", n%"Writable", n%"Enumerable", n%"Configurable"] [.var 3, .lit (.bool true), .lit (.bool true), .lit (.bool true)]) σ₁ =
          makeRecord n%"Property Descriptor" [n%"Value", n%"Writable", n%"Enumerable", n%"Configurable"] (.ok [u.val, .bool true, .bool true, .bool true] σ₁) := by
        rcases ha with ⟨y, rfl⟩ | ⟨y, rfl⟩ <;> rfl
      have he : toCompletion (Machine.eval E (setLocal (setLocal (initialLocals [.obj o, (Key.str t).val] 5) 2 (.num x)) 3 r) (.record n%"Property Descriptor" [n%"Value", n%"Writable", n%"Enumerable", n%"Configurable"] [.var 3, .lit (.bool true), .lit (.bool true), .lit (.bool true)]) σ₁) = .ok w' σ₂ := he
      rw [hev] at he
      cases hm : makeRecord n%"Property Descriptor" [n%"Value", n%"Writable", n%"Enumerable", n%"Configurable"] (.ok [u.val, .bool true, .bool true, .bool true] σ₁) with
      | fail _ _ => rw [hm] at he; cases he
      | ok d σ₃ =>
        rw [hm] at he
        obtain ⟨_, d, rfl, hd⟩ := describes_new (v := u) hm
        cases he
        refine post_ rfl (fun h => absurd hn h) fun _ _ => ⟨.inr ⟨_, _, d, ?_, .inr ⟨⟨.undefined, rfl⟩, u, true, true, rfl, rfl⟩, rfl, hd⟩, nofun⟩
        unfold elementOf; exact ite_eq_left ⟨ht, hval.1 hvalid⟩
    · refine .yes s.answers (at_ 4) (fun E _ => rfl) (.gives (at_ 5) rfl fun E w' _ he _ _ => ?_)
      cases he
      refine post_ rfl (fun h => absurd hn h) fun _ _ => ⟨.inl ⟨?_, rfl⟩, fun _ => hk.trans hk₁⟩
      unfold elementOf; exact ite_eq_right fun h => hno (hval.2 h.2)

/-- [[Delete]] (§10.4.5.7): an element stays, and everything else goes as it does from an ordinary object. -/
theorem typedDelete_returns (hl : PassesOn P H (specs P) n%"TypedArray.[[Delete]]") : ReturnsWell P H (specs P) n%"TypedArray.[[Delete]]" := by
  refine s.returns (by decide) rfl hl fun ws σ₀ hlen n => ?_
  have at_ := s.has.fetch (a := n%"TypedArray.[[Delete]]") (by decide)
  obtain ⟨v, w, rfl⟩ := two hlen
  have bool (r : Value M) (σ' : M.Store) (t : Bool) (e : r = .completion n%"normal" (.bool t) (.enum n%"empty"))
      (h : t = true → ∀ o (k : Key M.toSorts) p, v = .obj o → w = k.val → IsObject σ₀ o → IsPlain P σ₀ o → IsTyped σ₀ o → own P σ₀ o k = some p → isFixed p = false) :
      (specs P).post n%"TypedArray.[[Delete]]" (initialLocals [v, w] 4) σ₀ r σ' :=
    s.post (a := n%"TypedArray.[[Delete]]") (by decide) rfl rfl fun x y e' ht => by
      subst e; cases e'
      refine ⟨⟨t, rfl⟩, fun o k p e'' ho hp ht' hq => h (by injection ht') o k p (List.cons.inj e'').1 (List.cons.inj (List.cons.inj e'').2).1 ho hp (ht o _ e'') hq⟩
  have rest {n : Nat} {b : M.Store} {L : Locals M} {σ : M.Store} (hL : L.size = 4) (h0 : local? L 0 = v) (h1 : local? L 1 = w)
      (hkeep : ∀ o (k : Key M.toSorts) p, v = .obj o → w = k.val → IsObject σ₀ o → IsPlain P σ₀ o → IsTyped σ₀ o → own P σ₀ o k = some p → isFixed p = true → Keeps σ₀ σ) :
      FineFor P H (specs P) n%"TypedArray.[[Delete]]" False (initialLocals [v, w] 4) σ₀ n b 7 L σ := by
    refine s.named (at_ 7) (by decide) rfl rfl rfl rfl (vs := [v, w]) (fun E => (args_are [0, 1]).trans (by rw [List.map, List.map, List.map, h0, h1])) fun r σ₁ b₁ _ _ h => ?_
    refine .surely s.answers (at_ 8) (v := r) (local?_same _ (by rw [hL]; decide)) fun c y e => ?_
    subst e
    obtain ⟨⟨t, rfl⟩, hd⟩ : deletes P [v, w] σ c σ₁ := h.elim (fun h => absurd rfl (not_limit h.1)) fun h => h c y rfl
    refine .gives (at_ 9) rfl fun E w' _ he _ _ => ?_
    rcases completion_ok he (local?_same _ (by rw [size_setLocal, hL]; decide)) with ⟨_, _, _, _, e⟩ | ⟨e, _⟩
    · cases e
    · refine bool _ _ t e fun ht o k p e₁ e₂ ho hp htyped hq => ?_
      rw [← Bool.not_eq_true]
      intro hf
      have hk := hkeep o k p e₁ e₂ ho hp htyped hq hf
      subst e₁ e₂
      have := hd o k p rfl ((Properties.kept_kind hk ho.there).trans ho) (hp.kept htyped hk) (by rw [ht]) ((own_kept hk ho.there hp.owns k).trans hq)
      rw [hf] at this; cases this
  -- whichever way it gets there, nothing has changed where a rule asks for it
  refine .ask s.answers (at_ 0) rfl (fun E _ hstr => ?_) fun _ _ _ => rest rfl rfl rfl fun _ _ _ _ _ _ _ _ _ _ => .refl _
  refine s.named (at_ 1) (by decide) rfl rfl rfl rfl (vs := [w]) (fun E => rfl) fun c σ₁ b₁ _ _ h => ?_
  have hc : ∀ o (k : Key M.toSorts) p, v = .obj o → w = k.val → IsObject σ₀ o → IsPlain P σ₀ o → IsTyped σ₀ o → own P σ₀ o k = some p → isFixed p = true → Keeps σ₀ σ₁ ∧ c = .undefined := by
    intro o k p e₁ e₂ ho hp ht hq hf
    subst e₁ e₂
    have hs := hp.owns.seated ht
    cases k with
    | sym x => exact nomatch (show Res.ok false σ₀ = .ok true σ₀ from hstr)
    | str t =>
      obtain ⟨hcan, hk⟩ : Canonical P t c ∧ Keeps σ₀ σ₁ := h.elim (fun h => nomatch h.2) fun h => h hs.numbers t rfl
      refine ⟨hk, ?_⟩
      rcases canonical_key hs.numbers hcan with ⟨e, _⟩ | ⟨x, rfl⟩
      · exact e
      · exact absurd ((numeric_number hs.numbers hs.indices hcan).2 ⟨x, rfl⟩) (hp.free hq hf ht)
  refine .ask s.answers (at_ 2) rfl (fun E _ ht => ?_) fun _ _ _ => rest rfl rfl rfl fun o k p e₁ e₂ ho hp ht hq hf => (hc o k p e₁ e₂ ho hp ht hq hf).1
  -- the key is a Number, so what there is for it is no fixed property
  have loose : ∀ o (k : Key M.toSorts) p, v = .obj o → w = k.val → IsObject σ₀ o → IsPlain P σ₀ o → IsTyped σ₀ o → own P σ₀ o k = some p → isFixed p = false := fun o k p e₁ e₂ ho hp htyped hq => by
    rw [← Bool.not_eq_true]
    intro hf
    exact nomatch (is_undefined_ok (not_ok ht)).2 (hc o k p e₁ e₂ ho hp htyped hq hf).2
  refine s.call (at_ 3) (fun g e => by cases e; rfl) fun r σ₂ _ _ => .ask s.answers (at_ 4) rfl (fun _ _ _ => .gives (at_ 5) rfl fun _ _ _ he _ _ => ?_) fun _ _ _ => .gives (at_ 6) rfl fun _ _ _ he _ _ => ?_
  · cases he; exact bool _ _ true rfl fun _ => loose
  · cases he; exact bool _ _ false rfl nofun

/-- [[DefineOwnProperty]] (§10.4.5.4): of an element nothing is accepted that it isn't, and OrdinaryDefineOwnProperty is asked for the keys that are no Numbers. -/
theorem typedDefineOwnProperty_sees : PassesOn P H (specs (M := M) P) n%"TypedArray.[[DefineOwnProperty]]" ∧ ReturnsWell P H (specs (M := M) P) n%"TypedArray.[[DefineOwnProperty]]" :=
  s.both (by decide) rfl (by decide) fun ws σ₀ hlen _ n => by
  obtain ⟨v, w, d, rfl⟩ := three hlen
  have at_ := s.has.fetch (a := n%"TypedArray.[[DefineOwnProperty]]") (by decide)
  have post_ {r : Value M} {σ' : M.Store} (h : normally (onTyped (defines P)) [v, w, d] σ₀ r σ') : (specs P).post n%"TypedArray.[[DefineOwnProperty]]" (initialLocals [v, w, d] 5) σ₀ r σ' :=
    s.post (a := n%"TypedArray.[[DefineOwnProperty]]") (by decide) rfl rfl h
  have bool (r : Value M) (σ' : M.Store) (t : Bool) (e : r = .completion n%"normal" (.bool t) (.enum n%"empty"))
      (h : t = true → ∀ o (k : Key M.toSorts) d', v = .obj o → w = k.val → d = .record d' → IsObject σ₀ o → IsPlain P σ₀ o → IsTyped σ₀ o → allowed P σ₀ o k d') :
      (specs P).post n%"TypedArray.[[DefineOwnProperty]]" (initialLocals [v, w, d] 5) σ₀ r σ' := post_ fun x y e' ht => by
    subst e; cases e'
    refine ⟨⟨t, rfl⟩, fun o k d' e'' ho hp ht' => ?_⟩
    injection e'' with e₁ e''
    injection e'' with e₂ e''
    injection e'' with e₃ _
    exact h (by injection ht') o k d' e₁ e₂ e₃ ho hp (ht o [w, d] (by rw [e₁]))
  have rest {n : Nat} {b : M.Store} {L : Locals M} {σ : M.Store} (hL : L.size = 5) (h0 : local? L 0 = v) (h1 : local? L 1 = w) (h2 : local? L 2 = d)
      (hkeep : ReadsNumbers P → ReadsIndices M P → ∀ k : Key M.toSorts, w = k.val → Keeps σ₀ σ ∧ ¬IsNumeric P k) :
      FineFor P H (specs P) n%"TypedArray.[[DefineOwnProperty]]" True (initialLocals [v, w, d] 5) σ₀ n b 19 L σ := by
    refine s.named_with (at_ 19) (by decide) rfl (by decide) rfl rfl (vs := [v, w, d]) (fun E => (args_are [0, 1, 2]).trans (by rw [List.map, List.map, List.map, List.map, h0, h1, h2])) (fun _ => ?_) fun r σ₁ b₁ _ _ h => ?_
    · exact ⟨fun e => absurd e (by decide), fun e => absurd e (by decide), fun e => absurd e (by decide), fun e => absurd e (by decide), fun _ hr hi o k _ e₂ _ _ => (hkeep hr hi k e₂).2, fun e => absurd e (by decide)⟩
    refine .surely s.answers (at_ 20) (v := r) (local?_same _ (by rw [hL]; decide)) fun c y e => ?_
    subst e
    obtain ⟨⟨t, rfl⟩, hd⟩ : defines P [v, w, d] σ c σ₁ := h.elim (fun h => absurd rfl (not_limit h.1)) fun h => h c y rfl
    refine .gives (at_ 21) rfl fun E w' _ he _ _ => ?_
    rcases completion_ok he (local?_same _ (by rw [size_setLocal, hL]; decide)) with ⟨_, _, _, _, e⟩ | ⟨e, _⟩
    · cases e
    · refine bool _ _ t e fun ht o k d' e₁ e₂ e₃ ho hp htyped => ?_
      have hs := hp.owns.seated htyped
      obtain ⟨hk, hn⟩ := hkeep hs.numbers hs.indices k e₂
      subst e₁ e₂ e₃
      obtain ⟨h₁, h₂⟩ := hd o k d' rfl ((Properties.kept_kind hk ho.there).trans ho) (hp.kept htyped hk) (by rw [ht])
      have hsame := own_kept hk ho.there hp.owns k
      exact ⟨fun hc => by rw [← hsame]; exact h₁ ((Properties.kept_field hk ho.there _).trans hc), fun p hq hf => Obeys.before (.of_keeps hk) (h₂ p (hsame.trans hq) hf)⟩
  refine .ask s.answers (at_ 0) rfl (fun E _ hstr => ?_) fun E _ hstr => rest rfl rfl rfl rfl fun _ _ k e => ⟨.refl _, fun ⟨t, e', _⟩ => ?_⟩
  rotate_left
  · subst e'; subst e; exact nomatch (show Res.ok true σ₀ = .ok false σ₀ from hstr)
  refine s.named (at_ 1) (by decide) rfl rfl rfl rfl (vs := [w]) (fun E => rfl) fun c σ₁ b₁ _ _ h => ?_
  have key : ReadsNumbers P → ∀ k : Key M.toSorts, w = k.val → ∃ t, k = .str t ∧ Canonical P t c ∧ Keeps σ₀ σ₁ := fun hr k e => by
    cases k with
    | sym x => subst e; exact nomatch (show Res.ok false σ₀ = .ok true σ₀ from hstr)
    | str t => subst e; have := h.elim (fun h => nomatch h.2) fun h => h hr t rfl; exact ⟨t, rfl, this.1, this.2⟩
  refine .ask s.answers (at_ 2) rfl (fun E _ _ => ?_) fun E _ ht => rest rfl rfl rfl rfl fun hr hi k e => ?_
  rotate_left
  · obtain ⟨t, rfl, hc, hk⟩ := key hr k e
    refine ⟨hk, fun hn => ?_⟩
    obtain ⟨x, rfl⟩ := (numeric_number hr hi hc).1 hn
    exact nomatch (is_undefined_ok (not_ok ht)).1 rfl
  -- a Number: whether it is the index of an element
  refine s.named (at_ 3) (by decide) rfl rfl rfl rfl (vs := [v, c]) (fun E => rfl) fun r σ₂ b₂ _ _ h' => ?_
  have no {n pc : Nat} {b σ : M.Store} {L : Locals M} {p : Notation.StepPath} (hf : Machine.fetch P n%"TypedArray.[[DefineOwnProperty]]" pc = some ⟨p, .ret (.asCompletion (.lit (.bool false)))⟩) :
      FineFor P H (specs P) n%"TypedArray.[[DefineOwnProperty]]" True (initialLocals [v, w, d] 5) σ₀ n b pc L σ := .gives hf rfl fun _ _ _ he _ _ => by cases he; exact bool _ _ false rfl nofun
  refine .ask s.answers (at_ 4) rfl (fun _ _ _ => no (at_ 5)) fun E _ hval => ?_
  have yes : ∀ o (k : Key M.toSorts) d', v = .obj o → w = k.val → d = .record d' → IsObject σ₀ o → IsPlain P σ₀ o → IsTyped σ₀ o → allowed P σ₀ o k d' := fun o k d' e₁ e₂ _ ho hp htyped => by
    have hs := hp.owns.seated htyped
    obtain ⟨t, rfl, hc, hk⟩ := key hs.numbers k e₂
    subst e₁
    obtain ⟨hs', hroom⟩ := hs.kept ho.there hk
    have hvalid : IsValid P σ₁ o c := by
      rcases (h'.elim (fun h => nomatch h.2) fun h => h o c rfl hs').2 with ⟨_, h⟩ | ⟨e, _⟩
      · exact h
      · subst e; have := test_bool_ok (x := 4) rfl hval; cases this
    have hbelow := (below_valid hs hc).2 (by unfold IsValid elementsIn at hvalid ⊢; rw [← hroom]; exact hvalid)
    have hown : own P σ₀ o (.str t) = some (.data ⟨.undefined, rfl⟩ true true true) := by
      unfold own
      rw [hp.apart _ (.inr ⟨htyped, hbelow.numeric⟩), indexOf_typed htyped]
      show elementOf P σ₀ o _ = _
      unfold elementOf; exact ite_eq_left ⟨htyped, hbelow⟩
    exact ⟨fun _ => by rw [hown]; exact nofun, fun p hq hf => by rw [hown] at hq; cases hq; cases hf⟩
  have last {n : Nat} {b σ : M.Store} {L : Locals M} : FineFor P H (specs P) n%"TypedArray.[[DefineOwnProperty]]" True (initialLocals [v, w, d] 5) σ₀ n b 18 L σ :=
    .gives (at_ 18) rfl fun _ _ _ he _ _ => by cases he; exact bool _ _ true rfl fun _ => yes
  refine .ask s.answers (at_ 6) rfl (fun _ _ _ => no (at_ 7)) fun _ _ _ => .ask s.answers (at_ 8) rfl (fun _ _ _ => no (at_ 9)) fun _ _ _ => ?_
  refine s.call (at_ 10) (fun g e => by cases e; rfl) fun _ _ _ _ => .ask s.answers (at_ 11) rfl (fun _ _ _ => no (at_ 12)) fun _ _ _ => .ask s.answers (at_ 13) rfl (fun _ _ _ => no (at_ 14)) fun _ _ _ => ?_
  refine .ask s.answers (at_ 15) rfl (fun _ _ _ => s.call (at_ 16) (fun g e => by cases e; rfl) fun r _ _ _ => .unwrap s.answers (at_ 17) (v := r) rfl (fun _ _ _ => last) fun t u x e ht => .inr (post_ fun x' y' e' => ?_)) fun _ _ _ => last
  rw [e] at e'; injection e' with e' _ _; exact absurd e' ht

end

end EcmaEngine.Invariants
