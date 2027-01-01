import Ecma.Invariants

/-!
# An object that tells the truth keeps the invariants of its internal methods (§6.1.7.3)

The rules of `Ecma.Invariants` are about histories of calls. Here they follow from what is so of the object in each state of a run (`Truth`): that it can't be extended, what its prototype is, and which
properties it has. Two things are asked:
- of the states, that what the invariants fix stays fixed from one to every later one;
- of each call, that what it returned was so (`Truth.Tells`). What an answer teaches is so in the state in which the call ended, and no answer goes against what was so when the call began. Nothing is asked
  of what changes in between: a trap of a Proxy, or a getter, can change the object while the call runs.

So each kind of object needs these two facts, and nothing about histories (`Truth.keeps_rules`).
-/

namespace Ecma.Invariants

variable {S K V : Type} [BEq V]

theorem option_refl [EquivBEq V] (u : Option V) : (u == u) = true := by
  cases u <;> first | rfl | exact BEq.rfl (α := V)

/-- *null* and *undefined* compare as values do. -/
theorem option_trans [EquivBEq V] {u v w : Option V} (h : (u == v) = true) (h' : (v == w) = true) : (u == w) = true := by
  cases u <;> cases v <;> cases w <;> first | rfl | (cases h; done) | (cases h'; done) | exact PartialEquivBEq.trans (α := V) h h'

theorem option_symm [EquivBEq V] {u v : Option V} (h : (u == v) = true) : (v == u) = true := by
  cases u <;> cases v <;> first | rfl | cases h | exact PartialEquivBEq.symm (α := V) h

/-- What a property that is not configurable can become: nothing else, but for the value of one that can be written, and for being made one that can't. -/
def Becomes : Described V → Described V → Prop
  | .data v w e _, .data v' w' e' c' => e' = e ∧ c' = false ∧ (w = false → w' = false ∧ (v == v') = true)
  | .accessor g s e _, .accessor g' s' e' c' => (g == g') = true ∧ (s == s') = true ∧ e' = e ∧ c' = false
  | _, _ => False

/-- What is so of an object in each state of a run. -/
structure Truth (S K V : Type) [BEq V] where
  later : S → S → Prop
  trans : ∀ {s t u}, later s t → later t u → later s u
  /-- It can't be extended. -/
  closed : S → Prop
  prototype : S → Option V
  own : S → K → Option (Described V)
  closed_later : ∀ {s t}, later s t → closed s → closed t
  prototype_later : ∀ {s t}, later s t → closed s → (prototype s == prototype t) = true
  absent_later : ∀ {s t k}, later s t → closed s → own s k = none → own t k = none
  fixed_later : ∀ {s t k d}, later s t → own s k = some d → d.configurable = false → ∃ d', own t k = some d' ∧ Becomes d d'

/-- What [[DefineOwnProperty]] may say *true* of: nothing but what a property is already, when it is fixed. -/
def Allows (converts : V → Bool) (d : Desc V) : Described V → Prop
  | .data _ true _ _ => True
  | p => { d with value := d.value.filter fun v => !converts v }.isSame p = true

/-- What a call that began in the state `b` and ended in the state `e` returned, when the object tells the truth. `undefined` and `converts` are those of `Ecma.Invariants.rules`. -/
def Truth.Tells (T : Truth S K V) (undefined : V) (converts : K → V → Bool) (b e : S) : Observation K V → Prop
  | .getPrototypeOf v => T.closed e → (T.prototype e == v) = true
  | .setPrototypeOf v r => r = true → T.closed b → (T.prototype b == v) = true
  | .isExtensible r => (r = false → T.closed e) ∧ (r = true → ¬T.closed b)
  | .preventExtensions r => r = true → T.closed e
  | .getOwnProperty k d =>
    ((∀ d₀, d = some d₀ → d₀.configurable = false → ∃ p, T.own e k = some p ∧ Becomes d₀ p) ∧ (d = none → T.closed e → T.own e k = none)) ∧
      (∀ p, T.own b k = some p → p.configurable = false → ∃ d₀, d = some d₀ ∧ Becomes p d₀) ∧ (T.closed b → T.own b k = none → d = none)
  | .defineOwnProperty k d r => r = true → (T.closed b → T.own b k ≠ none) ∧ ∀ p, T.own b k = some p → p.configurable = false → Allows (converts k) d p
  | .hasProperty k r => r = false → ∀ p, T.own b k = some p → p.configurable = true
  | .get k v => ∀ p, T.own b k = some p → p.configurable = false → match p with
    | .data w false _ _ => (w == v) = true
    | .accessor g _ _ _ => (g == undefined) = true → (v == undefined) = true
    | _ => True
  | .set k v r => r = true → ∀ p, T.own b k = some p → p.configurable = false → match p with
    | .data w false _ _ => (w == v) = true
    | .accessor _ s _ _ => (s == undefined) = false
    | _ => True
  | .delete k r => r = true → ∀ p, T.own b k = some p → p.configurable = true
  | .ownPropertyKeys ks => ks.Nodup ∧ (∀ k p, T.own b k = some p → p.configurable = false → k ∈ ks) ∧ (T.closed b → ∀ k ∈ ks, T.own b k ≠ none)

/-! ## What the past teaches -/

section
variable [BEq K] [LawfulBEq K] [EquivBEq V] {T : Truth S K V} {undefined : V} {converts : K → V → Bool} {s t b e : S}

theorem Becomes.trans {p q r : Described V} (h : Becomes p q) (h' : Becomes q r) : Becomes p r := by
  cases p <;> cases q <;> first | exact h.elim | (cases r <;> first | exact h'.elim | skip)
  · exact ⟨h'.1.trans h.1, h'.2.1, fun hw => ⟨(h'.2.2 (h.2.2 hw).1).1, PartialEquivBEq.trans (h.2.2 hw).2 (h'.2.2 (h.2.2 hw).1).2⟩⟩
  · exact ⟨PartialEquivBEq.trans h.1 h'.1, PartialEquivBEq.trans h.2.1 h'.2.1, h'.2.2.1.trans h.2.2.1, h'.2.2.2⟩

omit [EquivBEq V] in
theorem Becomes.fixed {p q : Described V} (h : Becomes p q) : q.configurable = false := by
  cases p <;> cases q <;> first | exact h.elim | exact h.2.1 | exact h.2.2.2

/-- The calls that had returned, the last one first, are ones of which all is so in the state `s` that the later ones start from. -/
inductive Known {S K V : Type} [BEq V] (T : Truth S K V) (undefined : V) (converts : K → V → Bool) : S → List (Observation K V) → Prop where
  | nil {s : S} : Known T undefined converts s []
  | cons {s b e : S} {o : Observation K V} {past : List (Observation K V)} (h : Known T undefined converts e past) (hl : e = s ∨ T.later e s) (ht : T.Tells undefined converts b e o) :
      Known T undefined converts s (o :: past)

omit [BEq K] [LawfulBEq K] [EquivBEq V] in
theorem Known.later {past : List (Observation K V)} (h : Known T undefined converts s past) (hl : T.later s t) : Known T undefined converts t past := by
  cases h with
  | nil => exact .nil
  | cons h h₁ ht => exact .cons h (.inr (h₁.elim (fun e => e ▸ hl) fun h₁ => T.trans h₁ hl)) ht

omit [BEq K] [LawfulBEq K] [EquivBEq V] in
theorem Known.closed {past : List (Observation K V)} (h : Known T undefined converts s past) (hn : isNonExtensible past = true) : T.closed s := by
  induction h with
  | nil => cases hn
  | @cons s b e o past h hl ht ih =>
    have on (hc : T.closed e) : T.closed s := hl.elim (fun e => e ▸ hc) fun hl => T.closed_later hl hc
    unfold isNonExtensible at hn
    rw [List.any_cons, Bool.or_eq_true] at hn
    rcases hn with hn | hn
    · refine on ?_
      cases o with
      | isExtensible r => cases r <;> first | exact ht.1 rfl | cases hn
      | preventExtensions r => cases r <;> first | exact ht rfl | cases hn
      | _ => cases hn
    · exact on (ih hn)

omit [EquivBEq V] in
theorem Known.absent {past : List (Observation K V)} {k : K} (h : Known T undefined converts s past) (hn : isNonExistent k past = true) : T.closed s ∧ T.own s k = none := by
  induction h with
  | nil => cases hn
  | @cons s b e o past h hl ht ih =>
    have on (h : T.closed e ∧ T.own e k = none) : T.closed s ∧ T.own s k = none := hl.elim (fun e => e ▸ h) fun hl => ⟨T.closed_later hl h.1, T.absent_later hl h.1 h.2⟩
    have back (hn : isNonExistent k past = true) : T.closed s ∧ T.own s k = none := on (ih hn)
    unfold isNonExistent at hn
    split at hn
    · cases hn
    · next q past' heq =>
      cases heq
      rw [Bool.or_eq_true, Bool.and_eq_true] at hn
      rcases hn with ⟨hq, hn⟩ | hn
      · have hc := h.closed hn
        obtain rfl := eq_of_beq hq
        exact on ⟨hc, ht.1.2 rfl hc⟩
      · exact back hn
    · next heq => cases heq; exact back hn

theorem Known.fixed {past : List (Observation K V)} {k : K} {d : Described V} (h : Known T undefined converts s past) (hd : d ∈ seen past k) (hf : d.configurable = false) :
    ∃ p, T.own s k = some p ∧ Becomes d p := by
  induction h with
  | nil => cases hd
  | @cons s b e o past h hl ht ih =>
    have on {e : S} (hl : e = s ∨ T.later e s) (h : ∃ p, T.own e k = some p ∧ Becomes d p) : ∃ p, T.own s k = some p ∧ Becomes d p := by
      rcases hl with rfl | hl
      · exact h
      obtain ⟨p, hp, hb⟩ := h
      obtain ⟨p', hp', hb'⟩ := T.fixed_later hl hp hb.fixed
      exact ⟨p', hp', hb.trans hb'⟩
    unfold seen at hd
    rw [List.filterMap_cons] at hd
    split at hd
    · exact on hl (ih hd)
    · next d' heq =>
      rcases List.mem_cons.1 hd with rfl | hd
      · split at heq
        · next q d₀ =>
          split at heq
          · next hq => cases heq; obtain rfl := eq_of_beq hq; exact on hl (ht.1.1 _ rfl hf)
          · cases heq
        · cases heq
      · exact on hl (ih hd)

omit [BEq K] [LawfulBEq K] in
theorem Known.prototype {past : List (Observation K V)} {v : Option V} (h : Known T undefined converts s past) (hv : v ∈ observedPrototypes past) : T.closed s ∧ (T.prototype s == v) = true := by
  induction h with
  | nil => cases hv
  | @cons s b e o past h hl ht ih =>
    have on (h : T.closed e ∧ (T.prototype e == v) = true) : T.closed s ∧ (T.prototype s == v) = true :=
      hl.elim (fun e => e ▸ h) fun hl => ⟨T.closed_later hl h.1, option_trans (option_symm (T.prototype_later hl h.1)) h.2⟩
    unfold observedPrototypes at hv
    split at hv
    · cases hv
    · next w past' heq =>
      cases heq
      split at hv
      · next hn =>
        have hc := h.closed hn
        rcases List.mem_cons.1 hv with rfl | hv
        · exact on ⟨hc, ht hc⟩
        · exact on (ih hv)
      · exact on (ih hv)
    · next heq => cases heq; exact on (ih hv)

theorem same_isSame {d : Desc V} {p q : Described V} (h : d.isSame q = true) (hb : Becomes p q) (hp : ∀ v e c, p ≠ .data v true e c) (hc : p.configurable = false) : d.isSame p = true := by
  have on {o : Option V} {v v' : V} (he : (v == v') = true) (h : o.all (· == v') = true) : o.all (· == v) = true := by
    cases o with
    | none => rfl
    | some u => exact PartialEquivBEq.trans (α := V) h (PartialEquivBEq.symm he)
  cases p <;> cases q <;> first | exact hb.elim | skip
  · next v w e c v' w' e' c' =>
    obtain ⟨rfl, hc', hw⟩ := hb
    have hw₀ : w = false := by cases w <;> first | rfl | exact absurd rfl (hp v _ c)
    subst hw₀
    obtain ⟨rfl, hv⟩ := hw rfl
    have hc : c = false := hc
    subst hc hc'
    simp only [Desc.isSame, Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨⟨⟨on hv h.1.1.1.1.1, h.1.1.1.1.2⟩, h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩
  · next g s e c g' s' e' c' =>
    obtain ⟨hg, hs, rfl, hc'⟩ := hb
    have hc : c = false := hc
    subst hc hc'
    simp only [Desc.isSame, Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨⟨⟨h.1.1.1.1.1, h.1.1.1.1.2⟩, on hg h.1.1.1.2⟩, on hs h.1.1.2⟩, h.1.2⟩, h.2⟩

omit [BEq K] [LawfulBEq K] [EquivBEq V] in
/-- The rule about prototypes, in the words of the next one. -/
theorem samePrototype_all {v : Option V} : ∀ past : List (Observation K V), samePrototype.go v past = (observedPrototypes past).all (· == v)
  | [] => rfl
  | o :: past => by
    have ih := samePrototype_all (v := v) past
    cases o with
    | getPrototypeOf w =>
      unfold samePrototype.go observedPrototypes
      rw [ih]
      cases isNonExtensible past <;> rfl
    | _ => unfold samePrototype.go observedPrototypes; exact ih

omit [BEq V] [LawfulBEq K] [EquivBEq V] in
theorem seen_mem {past : List (Observation K V)} {k : K} {d : Described V} [LawfulBEq K] (h : .getOwnProperty k (some d) ∈ past) : d ∈ seen past k := by
  refine List.mem_filterMap.2 ⟨_, h, ?_⟩
  simp

omit [BEq V] [EquivBEq V] in
theorem noKeyTwice_of : ∀ {ks : List K}, ks.Nodup → noKeyTwice.go ks = true
  | [], _ => rfl
  | k :: ks, h => by
    obtain ⟨h₁, h₂⟩ := List.nodup_cons.1 h
    unfold noKeyTwice.go
    rw [noKeyTwice_of h₂, Bool.and_true, Bool.not_eq_true', ← Bool.not_eq_true, List.any_eq_true]
    rintro ⟨k', hk, e⟩
    exact h₁ (eq_of_beq e ▸ hk)

/-- A call that tells the truth keeps every rule, whatever had returned when it began, when all of that was so. -/
theorem Truth.keeps {past : List (Observation K V)} {o : Observation K V} (h : Known T undefined converts b past) (hl : T.later b e) (ht : T.Tells undefined converts b e o) :
    ∀ r ∈ rules undefined converts, r past o = true := by
  -- what was seen of a fixed property is so when the call begins
  have fixed {k : K} {d : Described V} (hd : d ∈ seen past k) (hf : d.configurable = false) := h.fixed hd hf
  have known {k : K} (hf : isFixed past k = true) : ∃ p, T.own b k = some p ∧ p.configurable = false := by
    obtain ⟨d, hd, hc⟩ := List.any_eq_true.1 hf
    obtain ⟨p, hp, hb⟩ := fixed hd (by simpa using hc)
    exact ⟨p, hp, hb.fixed⟩
  have all_seen {k : K} {f : Described V → Bool} (hf : ∀ d ∈ seen past k, d.configurable = false → f d = true) (hc : ∀ d : Described V, d.configurable = true → f d = true) : (seen past k).all f = true :=
    List.all_eq_true.2 fun d hd => by
      cases hd' : d.configurable with
      | true => exact hc d hd'
      | false => exact hf d hd hd'
  simp only [rules, List.mem_cons, List.not_mem_nil, or_false]
  rintro r (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · -- samePrototype
    cases o with
    | getPrototypeOf v =>
      show samePrototype.go v past = true
      rw [samePrototype_all]
      refine List.all_eq_true.2 fun w hw => ?_
      obtain ⟨hc, hp⟩ := h.prototype hw
      exact option_trans (option_symm hp) (option_trans (T.prototype_later hl hc) (ht (T.closed_later hl hc)))
    | _ => rfl
  · -- noNewPrototype
    cases o with
    | setPrototypeOf v r =>
      cases r with
      | false => rfl
      | true =>
        refine List.all_eq_true.2 fun w hw => ?_
        obtain ⟨hc, hp⟩ := h.prototype hw
        exact option_trans (option_symm hp) (ht rfl hc)
    | _ => rfl
  · -- staysNonExtensible
    cases o with
    | isExtensible r =>
      cases r with
      | false => rfl
      | true =>
        show (!past.any _) = true
        rw [Bool.not_eq_true', ← Bool.not_eq_true]
        intro hn
        refine ht.2 rfl (h.closed ?_)
        obtain ⟨o, ho, hf⟩ := List.any_eq_true.1 hn
        refine List.any_eq_true.2 ⟨o, ho, ?_⟩
        split at hf <;> first | rfl | cases hf
    | _ => rfl
  · -- isPrevented
    cases o with
    | isExtensible r =>
      cases r with
      | false => rfl
      | true =>
        show (!past.any _) = true
        rw [Bool.not_eq_true', ← Bool.not_eq_true]
        intro hn
        refine ht.2 rfl (h.closed ?_)
        obtain ⟨o, ho, hf⟩ := List.any_eq_true.1 hn
        refine List.any_eq_true.2 ⟨o, ho, ?_⟩
        split at hf <;> first | rfl | cases hf
    | _ => rfl
  · -- keepsItsValue
    cases o with
    | getOwnProperty k d =>
      refine List.all_eq_true.2 fun q hq => ?_
      split
      · next v e =>
        obtain ⟨p, hp, hb⟩ := fixed hq rfl
        obtain ⟨d₁, rfl, hb'⟩ := ht.2.1 p hp hb.fixed
        have hb := hb.trans hb'
        cases d₁ with
        | data w _ _ _ => exact PartialEquivBEq.symm (hb.2.2 rfl).2
        | accessor _ _ _ _ => exact hb.elim
      · rfl
    | _ => rfl
  · -- keepsItsAttributes
    cases o with
    | getOwnProperty k d =>
      refine all_seen (fun q hq hf => ?_) fun q hc => by rw [hc]; rfl
      obtain ⟨p, hp, hb⟩ := fixed hq hf
      obtain ⟨d₁, rfl, hb'⟩ := ht.2.1 p hp hb.fixed
      have hb := hb.trans hb'
      rw [hf, Bool.false_or]
      show q.agree d₁ = true
      cases q <;> cases d₁ <;> first | exact hb.elim | skip
      · obtain ⟨rfl, rfl, _⟩ := hb
        have hf : _ = false := hf
        simp only [Described.configurable] at hf
        subst hf
        simp [Described.agree]
      · obtain ⟨hg, hs, rfl, rfl⟩ := hb
        simp only [Described.configurable] at hf
        subst hf
        simp [Described.agree, hg, hs]
    | _ => rfl
  · -- staysNonWritable
    cases o with
    | getOwnProperty k d =>
      cases d with
      | none => rfl
      | some d =>
        cases d with
        | accessor _ _ _ _ => rfl
        | data v w e c =>
          cases w with
          | false => rfl
          | true =>
            refine List.all_eq_true.2 fun q hq => ?_
            split
            · obtain ⟨p, hp, hb⟩ := fixed hq rfl
              obtain ⟨d₁, e₁, hb'⟩ := ht.2.1 p hp hb.fixed
              cases e₁
              exact absurd ((hb.trans hb').2.2 rfl).1 nofun
            · rfl
    | _ => rfl
  · -- staysNonExistent
    cases o with
    | getOwnProperty k d =>
      cases d with
      | none => rfl
      | some d =>
        show (!isNonExistent k past) = true
        rw [Bool.not_eq_true', ← Bool.not_eq_true]
        intro hn
        obtain ⟨hc, ho⟩ := h.absent hn
        cases ht.2.2 hc ho
    | _ => rfl
  · -- changesNothingFixed
    cases o with
    | defineOwnProperty k d r =>
      cases r with
      | false => rfl
      | true =>
        refine all_seen (fun q hq hf => ?_) fun q hc => by rw [hc]; rfl
        obtain ⟨p, hp, hb⟩ := fixed hq hf
        have hal := (ht rfl).2 p hp hb.fixed
        rw [hf, Bool.false_or, Bool.or_eq_true]
        by_cases hw : ∃ v e c, q = .data v true e c
        · obtain ⟨v, e, c, rfl⟩ := hw; exact .inl rfl
        · refine .inr (same_isSame ?_ hb (fun v e c e' => hw ⟨v, e, c, e'⟩) hf)
          cases p with
          | accessor _ _ _ _ => exact hal
          | data v w e c =>
            cases w with
            | false => exact hal
            | true =>
              cases q with
              | accessor _ _ _ _ => exact hb.elim
              | data v' w' e' c' =>
                cases w' with
                | true => exact absurd ⟨_, _, _, rfl⟩ hw
                | false => exact absurd (hb.2.2 rfl).1 nofun
    | _ => rfl
  · -- noNewProperty
    cases o with
    | defineOwnProperty k d r =>
      cases r with
      | false => rfl
      | true =>
        show (!isNonExistent k past) = true
        rw [Bool.not_eq_true', ← Bool.not_eq_true]
        intro hn
        obtain ⟨hc, ho⟩ := h.absent hn
        exact (ht rfl).1 hc ho
    | _ => rfl
  · -- hasWhatIsFixed
    cases o with
    | hasProperty k r =>
      cases r with
      | true => rfl
      | false =>
        show (!isFixed past k) = true
        rw [Bool.not_eq_true', ← Bool.not_eq_true]
        intro hn
        obtain ⟨p, hp, hf⟩ := known hn
        rw [ht rfl p hp] at hf; cases hf
    | _ => rfl
  · -- getsTheValue
    cases o with
    | get k v =>
      refine List.all_eq_true.2 fun q hq => ?_
      split
      · obtain ⟨p, hp, hb⟩ := fixed hq rfl
        have hg := ht p hp hb.fixed
        cases p with
        | accessor _ _ _ _ => exact hb.elim
        | data w' w e c =>
          obtain ⟨_, _, hw⟩ := hb
          obtain ⟨rfl, hv⟩ := hw rfl
          exact PartialEquivBEq.trans hv hg
      · rfl
    | _ => rfl
  · -- getsUndefined
    cases o with
    | get k v =>
      refine List.all_eq_true.2 fun q hq => ?_
      split
      · next g s e =>
        obtain ⟨p, hp, hb⟩ := fixed hq rfl
        have hg := ht p hp hb.fixed
        cases p with
        | data _ _ _ _ => exact hb.elim
        | accessor g' s' e' c' =>
          cases hu : g == undefined with
          | false => rfl
          | true => rw [Bool.not_true, Bool.false_or]; exact hg (PartialEquivBEq.trans (PartialEquivBEq.symm hb.1) hu)
      · rfl
    | _ => rfl
  · -- setsNoFixedValue
    cases o with
    | set k v r =>
      cases r with
      | false => rfl
      | true =>
        refine List.all_eq_true.2 fun q hq => ?_
        split
        · obtain ⟨p, hp, hb⟩ := fixed hq rfl
          have hg := ht rfl p hp hb.fixed
          cases p with
          | accessor _ _ _ _ => exact hb.elim
          | data w' w e c =>
            obtain ⟨_, _, hw⟩ := hb
            obtain ⟨rfl, hv⟩ := hw rfl
            exact PartialEquivBEq.trans hv hg
        · rfl
    | _ => rfl
  · -- setsNothingWithoutSetter
    cases o with
    | set k v r =>
      cases r with
      | false => rfl
      | true =>
        refine List.all_eq_true.2 fun q hq => ?_
        split
        · next g s e =>
          obtain ⟨p, hp, hb⟩ := fixed hq rfl
          have hg := ht rfl p hp hb.fixed
          cases p with
          | data _ _ _ _ => exact hb.elim
          | accessor g' s' e' c' =>
            have hg : (s' == undefined) = false := hg
            cases hu : s == undefined with
            | false => rfl
            | true => rw [PartialEquivBEq.trans (PartialEquivBEq.symm hb.2.1) hu] at hg; cases hg
        · rfl
    | _ => rfl
  · -- deletesNothingFixed
    cases o with
    | delete k r =>
      cases r with
      | false => rfl
      | true =>
        show (!isFixed past k) = true
        rw [Bool.not_eq_true', ← Bool.not_eq_true]
        intro hn
        obtain ⟨p, hp, hf⟩ := known hn
        rw [ht rfl p hp] at hf; cases hf
    | _ => rfl
  · -- noKeyTwice
    cases o with
    | ownPropertyKeys ks => exact noKeyTwice_of ht.1
    | _ => rfl
  · -- hasTheFixedKeys
    cases o with
    | ownPropertyKeys ks =>
      refine List.all_eq_true.2 fun q hq => ?_
      split
      · next k d =>
        cases hf : d.configurable with
        | true => rfl
        | false =>
          obtain ⟨p, hp, hb⟩ := fixed (seen_mem hq) hf
          rw [Bool.false_or]
          exact List.any_eq_true.2 ⟨k, ht.2.1 k p hp hb.fixed, beq_self_eq_true k⟩
      · rfl
    | _ => rfl
  · -- hasNoOtherKeys
    cases o with
    | ownPropertyKeys ks =>
      refine List.all_eq_true.2 fun k hk => ?_
      rw [Bool.not_eq_true', ← Bool.not_eq_true]
      intro hn
      obtain ⟨hc, ho⟩ := h.absent hn
      exact ht.2.2 hc k hk ho
    | _ => rfl

/-! ## Histories -/

/-- Calls of an object that tells the truth, in the order in which they returned, after those of `past`, which has the last one first. The last one of these ended in the state `last`. What had returned when a
call began are the calls of `past` but for the last ones, and the state in which it began is a later one than that in which the last of them ended. -/
inductive Tell (T : Truth S K V) (undefined : V) (converts : K → V → Bool) : (past : List (S × Observation K V)) → List (Returned K V) → Prop where
  | done {past} : Tell T undefined converts past []
  | call {past : List (S × Observation K V)} {c : Returned K V} {rest : List (Returned K V)} {b e : S} (began : ∀ p, (past.drop (past.length - c.before)).head? = some p → T.later p.1 b)
      (runs : T.later b e) (order : ∀ p, past.head? = some p → T.later p.1 e) (tells : T.Tells undefined converts b e c.observation) (h : Tell T undefined converts ((e, c.observation) :: past) rest) :
      Tell T undefined converts past (c :: rest)

/-- What had returned is so, in the state in which the last of it ended, and so for every part of it. -/
def AllKnown (T : Truth S K V) (undefined : V) (converts : K → V → Bool) : List (S × Observation K V) → Prop
  | [] => True
  | (e, o) :: past => Known T undefined converts e (o :: past.map (·.2)) ∧ AllKnown T undefined converts past

omit [BEq K] [LawfulBEq K] [EquivBEq V] in
theorem AllKnown.drop : ∀ {past : List (S × Observation K V)} (n : Nat), AllKnown T undefined converts past → AllKnown T undefined converts (past.drop n)
  | past, 0, h => by rw [List.drop_zero]; exact h
  | [], _ + 1, h => h
  | _ :: past, n + 1, h => AllKnown.drop (past := past) n h.2

omit [BEq K] [LawfulBEq K] [EquivBEq V] in
/-- What had returned when a call began is so where it begins. -/
theorem AllKnown.known {past : List (S × Observation K V)} (h : AllKnown T undefined converts past) (hb : ∀ p, past.head? = some p → T.later p.1 b) : Known T undefined converts b (past.map (·.2)) := by
  cases past with
  | nil => exact .nil
  | cons p past => exact h.1.later (hb p rfl)

omit [BEq V] [BEq K] [LawfulBEq K] in
theorem keeps_go_cons (rule : Rule K V) (past : List (Observation K V)) (c : Returned K V) (rest : List (Returned K V)) :
    keeps.go rule past (c :: rest) = (rule (past.drop (past.length - c.before)) c.observation && keeps.go rule (c.observation :: past) rest) := rfl

/-- spec 010 FR12 (§6.1.7.3): **the history of an object that tells the truth keeps every rule.** -/
theorem Truth.keeps_rules {past : List (S × Observation K V)} {history : List (Returned K V)} (known : AllKnown T undefined converts past) (h : Tell T undefined converts past history) :
    ∀ r ∈ rules undefined converts, keeps.go r (past.map (·.2)) history = true := by
  intro r hr
  induction h with
  | done => rfl
  | @call past c rest b e began runs order tells _ ih =>
    rw [keeps_go_cons, Bool.and_eq_true]
    have before := (known.drop (past.length - c.before)).known began
    rw [List.map_drop] at before
    refine ⟨?_, ?_⟩
    · rw [List.length_map]; exact Truth.keeps before runs tells r hr
    · exact ih ⟨.cons (known.known order) (.inl rfl) tells, known⟩

/-- spec 010 FR12 (§6.1.7.3): so it is for a history from its beginning. -/
theorem Truth.keeps_all {history : List (Returned K V)} (h : Tell T undefined converts [] history) : ∀ r ∈ rules undefined converts, Invariants.keeps r history = true := T.keeps_rules (past := []) trivial h

/-! ## Calls in time -/

omit [BEq V] [BEq K] [LawfulBEq K] [EquivBEq V] in
/-- Of calls in the order in which they ended, those that had ended at some time are the first ones. -/
theorem firsts {C : Type} (ends : C → Nat) (time : Nat) : ∀ {cs : List C}, (cs.map ends).Pairwise (· < ·) → ∀ c ∈ cs.take (cs.filter fun c => Nat.ble (ends c) time).length, ends c ≤ time
  | [], _ => by simp
  | a :: cs, h => by
    obtain ⟨h₁, h₂⟩ := List.pairwise_cons.1 h
    intro c hc
    by_cases ha : ends a ≤ time
    · rw [List.filter_cons_of_pos (p := fun c => Nat.ble (ends c) time) (Nat.ble_eq_true_of_le ha), List.length_cons, List.take_succ_cons] at hc
      rcases List.mem_cons.1 hc with rfl | hc
      · exact ha
      · exact firsts ends time h₂ c hc
    · -- the others ended later still
      have none_ : (a :: cs).filter (fun c => Nat.ble (ends c) time) = [] := List.filter_eq_nil_iff.2 fun c hc h' => by
        have h' := Nat.le_of_ble_eq_true h'
        rcases List.mem_cons.1 hc with rfl | hc
        · exact ha h'
        · exact ha (Nat.le_trans (Nat.le_of_lt (h₁ _ (List.mem_map_of_mem hc))) h')
      rw [none_] at hc; cases hc

/-- spec 010 FR12 (§6.1.7.3): calls that begin and end at some times, in the order in which they ended, and with the states in which they did. When the object tells the truth, and each state is a later one
than those of the calls that had ended by then, their history keeps every rule. -/
theorem Truth.keeps_in_time {C : Type} (begins ends : C → Nat) (from_ to_ : C → S) (seen : C → Observation K V) {cs : List C} (order : (cs.map ends).Pairwise (· < ·)) (lasts : ∀ c ∈ cs, begins c < ends c)
    (after : ∀ c ∈ cs, ∀ c' ∈ cs, ends c ≤ begins c' → T.later (to_ c) (from_ c')) (runs : ∀ c ∈ cs, T.later (from_ c) (to_ c)) (ended : ∀ c ∈ cs, ∀ c' ∈ cs, ends c < ends c' → T.later (to_ c) (to_ c'))
    (tells : ∀ c ∈ cs, T.Tells undefined converts (from_ c) (to_ c) (seen c)) :
    ∀ r ∈ rules undefined converts, Invariants.keeps r (cs.map fun c => ⟨(cs.filter fun c' => Nat.ble (ends c') (begins c)).length, seen c⟩) = true := by
  refine T.keeps_all ?_
  suffices h : ∀ rest done, done ++ rest = cs → Tell T undefined converts (done.reverse.map fun c => (to_ c, seen c)) (rest.map fun c => ⟨(cs.filter fun c' => Nat.ble (ends c') (begins c)).length, seen c⟩) from
    h cs [] rfl
  intro rest
  induction rest with
  | nil => exact fun _ _ => .done
  | cons c rest ih =>
    intro done hcs
    have mem {c' : C} (h : c' ∈ done) : c' ∈ cs := hcs ▸ List.mem_append_left _ h
    have hc : c ∈ cs := hcs ▸ List.mem_append_right _ (.head _)
    have order' : ((done ++ c :: rest).map ends).Pairwise (· < ·) := hcs ▸ order
    rw [List.map_append, List.map_cons, List.pairwise_append] at order'
    obtain ⟨hdone, hrest, hboth⟩ := order'
    -- those that had returned when it began are among those before it
    have before : (cs.filter fun c' => Nat.ble (ends c') (begins c)) = done.filter fun c' => Nat.ble (ends c') (begins c) := by
      rw [← hcs, List.filter_append]
      refine (congrArg (List.filter (fun c' => Nat.ble (ends c') (begins c)) done ++ ·) (List.filter_eq_nil_iff.2 ?_)).trans (List.append_nil _)
      intro c' hc' h
      have h := Nat.le_of_ble_eq_true h
      have := lasts c hc
      rcases List.mem_cons.1 hc' with rfl | hc'
      · omega
      · have := (List.pairwise_cons.1 hrest).1 _ (List.mem_map_of_mem hc'); omega
    refine .call (b := from_ c) (e := to_ c) (fun p hp => ?_) (runs c hc) (fun p hp => ?_) (tells c hc) ?_
    · simp only [before] at hp
      have hlen := List.length_filter_le (fun c' => Nat.ble (ends c') (begins c)) done
      rw [← List.map_drop, List.length_map, List.length_reverse, List.drop_reverse, Nat.sub_sub_self hlen] at hp
      obtain ⟨c', hc', rfl⟩ := List.mem_map.1 (List.mem_of_head? hp)
      have hc' := List.mem_reverse.1 hc'
      exact after c' (mem (List.mem_of_mem_take hc')) c hc (firsts ends _ hdone c' hc')
    · obtain ⟨c', hc', rfl⟩ := List.mem_map.1 (List.mem_of_head? hp)
      have hc' := List.mem_reverse.1 hc'
      exact ended c' (mem hc') c hc (hboth _ (List.mem_map_of_mem hc') _ (.head _))
    · have := ih (done ++ [c]) (by rw [List.append_assoc]; exact hcs)
      rw [List.reverse_append] at this
      exact this

end

end Ecma.Invariants
