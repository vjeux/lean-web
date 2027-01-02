import Wasm.Text.Types

/-!
# Parameters, results, fields and locals are read as the grammars have them

`(param i32 i64)` is an abbreviation of `(param i32) (param i64)`, and each of these groups is read by the same function, `groups` (spec 016 FR2). Here it is held against the four grammars with such an abbreviation, through what they have in
common.
-/

namespace Wasm.Text

variable {β : Type}

/-! ## Wholes -/

/-- One token that is no bracket, or one pair of brackets with what is in it. -/
def Whole (us : List String) : Prop := (∃ t, us = [t] ∧ t ≠ "(" ∧ t ≠ ")") ∨ ∃ inner, us = "(" :: (inner ++ [")"]) ∧ Balanced inner

theorem Whole.balanced {us : List String} (h : Whole us) : Balanced us := by
  rcases h with ⟨t, rfl, ht⟩ | ⟨inner, rfl, h⟩
  · exact balanced_word ht
  · exact balanced_group h

theorem Whole.some {us : List String} (h : Whole us) : us ≠ [] := by rcases h with ⟨t, rfl, _⟩ | ⟨inner, rfl, _⟩ <;> simp

/-- The bracket that closes is the first one behind something well nested. -/
theorem bracket_cut {a b x y : List String} (ha : Balanced a) (hb : Balanced b) (e : a ++ ")" :: x = b ++ ")" :: y) : a = b ∧ x = y := by
  have longer {a b c x y : List String} (ha : Balanced a) (hb : Balanced b) (e : b = a ++ c) (e' : ")" :: x = c ++ ")" :: y) : a = b ∧ x = y := by
    cases c with
    | nil => exact ⟨by simpa using e.symm, by simpa using e'⟩
    | cons d c =>
      obtain rfl : d = ")" := (List.cons.inj e').1.symm
      have := hb.2 (a ++ [")"]) ⟨c, by rw [e]; simp⟩
      have same := ha.1
      have one : [")"].count ")" = 1 := by decide
      have none_ : [")"].count "(" = 0 := by decide
      rw [List.count_append, List.count_append, one, none_] at this; omega
  rcases List.append_eq_append_iff.mp e with ⟨c, e₁, e₂⟩ | ⟨c, e₁, e₂⟩
  · exact longer ha hb e₁ e₂
  · obtain ⟨rfl, rfl⟩ := longer hb ha e₁ e₂; exact ⟨rfl, rfl⟩

theorem whole_cut {a b x y : List String} (ha : Whole a) (hb : Whole b) (e : a ++ x = b ++ y) : a = b ∧ x = y := by
  rcases ha with ⟨t, rfl, ht⟩ | ⟨i, rfl, hi⟩ <;> rcases hb with ⟨u, rfl, hu⟩ | ⟨j, rfl, hj⟩
  · obtain ⟨rfl, rfl⟩ : t = u ∧ x = y := by simpa using e
    exact ⟨rfl, rfl⟩
  · exact absurd (List.cons.inj e).1 ht.1
  · exact absurd (List.cons.inj e).1.symm hu.1
  · have e : i ++ ")" :: x = j ++ ")" :: y := by simpa using e
    obtain ⟨rfl, rfl⟩ := bracket_cut hi hj e; exact ⟨rfl, rfl⟩

/-- Words divide into wholes in one way. -/
theorem wholes_unique {a b : List (List String)} (ha : ∀ u ∈ a, Whole u) (hb : ∀ u ∈ b, Whole u) (e : a.flatten = b.flatten) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons u b => have := (hb u (by simp)).some; rw [List.flatten_nil, List.flatten_cons] at e; exact absurd (List.append_eq_nil_iff.mp e.symm).1 this
  | cons u a ih =>
    cases b with
    | nil => have := (ha u (by simp)).some; rw [List.flatten_nil, List.flatten_cons] at e; exact absurd (List.append_eq_nil_iff.mp e).1 this
    | cons v b =>
      obtain ⟨rfl, e'⟩ := whole_cut (ha u (by simp)) (hb v (by simp)) (by simpa using e)
      rw [ih (b := b) (fun w h => ha w (by simp [h])) (fun w h => hb w (by simp [h])) e']

theorem node_is_whole {n : Node} (ok : n.Ok) : Whole n.words := by
  cases n with
  | atom t => exact .inl ⟨_, rfl, ok.2⟩
  | list source ns => exact .inr ⟨_, rfl, balanced_all ns ok⟩

theorem words_flatten (ns : List Node) : wordsOf ns = (ns.map (·.words)).flatten := by
  induction ns with
  | nil => rfl
  | cons n ns ih => simp [wordsOf, ih]

theorem ok_mem {ns : List Node} (ok : OkAll ns) : ∀ n ∈ ns, n.Ok := by
  induction ns with
  | nil => simp
  | cons m ns ih =>
    intro n h
    rcases List.mem_cons.mp h with rfl | h
    · exact ok.1
    · exact ih ok.2 n h

/-- Wholes that are the words of nodes are the words of each of them. -/
theorem wholes_nodes {ns : List Node} (ok : OkAll ns) {uss : List (List String)} (h : ∀ u ∈ uss, Whole u) (e : uss.flatten = wordsOf ns) : uss = ns.map (·.words) :=
  wholes_unique h (by intro u hu; obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hu; exact node_is_whole (ok_mem ok n hn)) (by rw [e, words_flatten])

/-! ## What the grammars of groups have in common -/

/-- A group with a name and one thing, or one without a name and any number of things. -/
inductive Grouped (word : String) (G : List String → β → Prop) : List String → List (β × Option Name) → Prop where
  | nil : Grouped word G [] []
  | named {id : String} {nm : Name} {us rest : List String} {b : β} {vs : List (β × Option Name)} : Spec.Tid id.toList nm → G us b → Grouped word G rest vs → Grouped word G (["(", word, id] ++ us ++ [")"] ++ rest) ((b, some nm) :: vs)
  | plain {uss : List (List String)} {bs : List β} {rest : List String} {vs : List (β × Option Name)} : uss.length = bs.length → (∀ us b, (us, b) ∈ List.zip uss bs → G us b) → Grouped word G rest vs →
      Grouped word G (["(", word] ++ uss.flatten ++ [")"] ++ rest) (bs.map (·, none) ++ vs)

/-- An identifier, or nothing, as the grammars have it in front of a type. -/
theorem id_cases {id? : Option Name} {bs? : Option (List String)} (same : id?.isSome = bs?.isSome) (each : ∀ name bs, (name, bs) ∈ zip? id? bs? → Lexeme Spec.Tid bs name) :
    id? = none ∧ bs?.getD [] = [] ∨ ∃ nm t, id? = some nm ∧ bs?.getD [] = [t] ∧ Spec.Tid t.toList nm := by
  cases id? with
  | none => cases bs? with | none => exact .inl ⟨rfl, rfl⟩ | some => cases same
  | some nm =>
    cases bs? with
    | none => cases same
    | some bs =>
      have g := each nm bs rfl
      cases g with
      | nothing g => obtain ⟨_, ⟨e, _⟩ | ⟨u, e, _⟩⟩ := id_iff.mp g <;> cases e
      | token _ g => exact .inr ⟨nm, _, rfl, rfl, g⟩

theorem id_lexeme {t : String} {nm : Name} (g : Spec.Tid t.toList nm) : Lexeme Spec.Tid [t] nm := by
  refine .token ?_ g
  rintro rfl
  obtain ⟨_, ⟨e, _⟩ | ⟨u, e, _⟩⟩ := id_iff.mp g <;> cases e

/-- Groups of one thing each, one behind the other. -/
theorem grouped_ones {word : String} {G : List String → β → Prop} {uss : List (List String)} {bs : List β} {rest : List String} {vs : List (β × Option Name)} (same : uss.length = bs.length)
    (each : ∀ us b, (us, b) ∈ List.zip uss bs → G us b) (one : ∀ {us b rest vs}, G us b → Grouped word G rest vs → Grouped word G (["(", word] ++ us ++ [")"] ++ rest) ((b, none) :: vs)) (h : Grouped word G rest vs) :
    Grouped word G ((uss.map fun us => ["(", word] ++ us ++ [")"]).flatten ++ rest) (bs.map (·, none) ++ vs) := by
  induction uss generalizing bs with
  | nil => cases bs with | nil => exact h | cons => cases same
  | cons us uss ih =>
    cases bs with
    | nil => cases same
    | cons b bs =>
      have := one (each us b (by simp)) (ih (by simpa using same) fun us' b' h => each us' b' (by simp [h]))
      simpa using this

/-- What one plain group stands for, taken apart into groups of one thing. -/
theorem ones_of_plain {word : String} {G : List String → β → Prop} {us : List String} {v : β × Option Name} {rest : List String} {vs : List (β × Option Name)} {b : β} {id? : Option Name} {ids : List String}
    (hid : id? = none ∧ ids = [] ∨ ∃ nm t, id? = some nm ∧ ids = [t] ∧ Spec.Tid t.toList nm) (g : G us b) (h : Grouped word G rest vs) (e : v = (b, id?)) : Grouped word G (["(", word] ++ ids ++ us ++ [")"] ++ rest) (v :: vs) := by
  subst e
  rcases hid with ⟨rfl, rfl⟩ | ⟨nm, t, rfl, rfl, hid⟩
  · have := Grouped.plain (uss := [us]) (bs := [b]) rfl (by intro us' b' h; simp at h; obtain ⟨rfl, rfl⟩ := h; exact g) h
    simpa using this
  · have := Grouped.named hid g h
    simpa using this

theorem flatten_balanced {uss : List (List String)} (h : ∀ u ∈ uss, Whole u) : Balanced uss.flatten := by
  induction uss with
  | nil => exact balanced_nil
  | cons u uss ih => exact (h u (by simp)).balanced.append (ih fun v hv => h v (by simp [hv]))

/-- What a grammar derives with each of these words is whole. -/
theorem all_whole {G : List String → β → Prop} (one : ∀ {us : List String} {b : β}, G us b → Whole us) {uss : List (List String)} {bs : List β} (same : uss.length = bs.length) (each : ∀ us b, (us, b) ∈ List.zip uss bs → G us b) : ∀ u ∈ uss, Whole u := by
  intro u hu
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
  exact one (each uss[i] (bs[i]'(same ▸ hi)) (List.mem_iff_getElem.mpr ⟨i, by rw [List.length_zip, ← same, Nat.min_self]; exact hi, by simp⟩))

theorem id_word {t : String} {nm : Name} (g : Spec.Tid t.toList nm) : t ≠ "(" ∧ t ≠ ")" := by
  constructor <;> rintro rfl <;> obtain ⟨_, ⟨e, _⟩ | ⟨u, e, _⟩⟩ := id_iff.mp g <;> cases e

/-- A group at the head with one thing in it that is no identifier: it is read as this thing. -/
theorem head_one {word : String} {G : List String → β → Prop} (one : ∀ {us : List String} {b : β}, G us b → Whole us) (same_ : ∀ {us : List String} {b b' : β}, G us b → G us b' → b = b')
    {us rest : List String} {b : β} {vs : List (β × Option Name)} (g : G us b) (h : Grouped word G (["(", word] ++ us ++ [")"] ++ rest) vs) : ∃ ws, vs = (b, none) :: ws ∧ Grouped word G rest ws := by
  generalize e : ["(", word] ++ us ++ [")"] ++ rest = all at h
  have whole := one g
  cases h with
  | nil => simp at e
  | named hid g' h =>
    rename_i id nm us' rest' b' vs
    have e : us ++ ")" :: rest = ([id] ++ us') ++ ")" :: rest' := by simpa using e
    obtain ⟨e₁, _⟩ := bracket_cut whole.balanced ((balanced_word (id_word hid)).append (one g').balanced) e
    -- One whole is no identifier with something behind it.
    obtain ⟨_, e₂⟩ := whole_cut (x := []) (y := us') whole (.inl ⟨id, rfl, id_word hid⟩) (by simpa using e₁)
    exact absurd e₂.symm (one g').some
  | plain same each h =>
    rename_i uss bs rest' vs
    have e : us ++ ")" :: rest = uss.flatten ++ ")" :: rest' := by simpa using e
    have wholes := all_whole one same each
    obtain ⟨e₁, rfl⟩ := bracket_cut whole.balanced (flatten_balanced wholes) e
    obtain rfl : uss = [us] := (wholes_unique (a := [us]) (by simpa using whole) wholes (by simpa using e₁)).symm
    cases bs with
    | nil => cases same
    | cons b' bs =>
      cases bs with
      | cons _ _ => simp at same
      | nil => obtain rfl := same_ g (each us b' (by simp)); exact ⟨vs, rfl, h⟩

/-- Groups with one thing each, joined into one. -/
theorem join {word : String} {G : List String → β → Prop} (one : ∀ {us : List String} {b : β}, G us b → Whole us) (same_ : ∀ {us : List String} {b b' : β}, G us b → G us b' → b = b') {uss : List (List String)} {bs : List β} (same : uss.length = bs.length)
    (each : ∀ us b, (us, b) ∈ List.zip uss bs → G us b) {rest : List String} {vs : List (β × Option Name)} (h : Grouped word G ((uss.map fun us => ["(", word] ++ us ++ [")"]).flatten ++ rest) vs) :
    ∃ ws, vs = bs.map (·, none) ++ ws ∧ Grouped word G rest ws := by
  induction uss generalizing bs vs with
  | nil => cases bs with | nil => exact ⟨vs, rfl, h⟩ | cons => cases same
  | cons us uss ih =>
    cases bs with
    | nil => cases same
    | cons b bs =>
      obtain ⟨ws, rfl, h₁⟩ := head_one one same_ (each us b (by simp)) (by simpa using h)
      obtain ⟨ws, rfl, h₂⟩ := ih (by simpa using same) (fun us' b' h => each us' b' (by simp [h])) h₁
      exact ⟨ws, rfl, h₂⟩

/-! ## The four grammars -/

theorem value_whole {I : IdCtxt} {us : List String} {t : ValType} (g : Spec.Tvaltype_ I us t) : Whole us := by
  rcases valtype_split.mp g with ⟨w, rfl, h⟩ | ⟨rt, g, _⟩
  · exact .inl ⟨w, rfl, by unfold plainType? at h; split at h <;> first | (cases h; done) | decide⟩
  · cases us with
    | nil => generalize e : ([] : List String) = us at g; cases g <;> simp at e
    | cons w more =>
      by_cases h : w = "("
      · subst h
        obtain ⟨null?, ht, t', _, rfl, g'⟩ := reftype_long g
        refine .inr ⟨"ref" :: ((if null? = none then [] else ["null"]) ++ [t']), by simp, (balanced_word (t := "ref") (by decide)).append (Balanced.append ?_ (balanced_one g'))⟩
        split
        · exact balanced_nil
        · exact balanced_word (by decide)
      · have single : more = [] := by
          generalize e : w :: more = us at g
          cases g with
          | mk _ _ _ => exact absurd (List.cons.inj e).1 h
          | _ => exact (List.cons.inj e).2
        subst single
        exact .inl ⟨w, rfl, h, by rintro rfl; exact absurd (short_letter g) (by decide)⟩

theorem index_unique {names : List (Option Name)} (once : Once names) {t : String} {x y : Idx} (hx : Spec.Tidx_ names [t] x) (hy : Spec.Tidx_ names [t] y) : x = y := by
  have number {x : Idx} (h : Lexeme Spec.Tu32 [t] x) : nat? t.toList = some x.toNat := by cases h with | token _ g => obtain ⟨g⟩ := g; exact uN_iff.mp g
  have name {nm : Name} (h : Lexeme Spec.Tid [t] nm) : Spec.Tid t.toList nm := by cases h with | token _ g => exact g
  have both {x : Idx} {nm : Name} (h : nat? t.toList = some x.toNat) (g : Spec.Tid t.toList nm) : False := by
    obtain ⟨d, cs, e, digit⟩ := uN_head (N := 32) (uN_iff.mpr h)
    obtain ⟨_, ⟨e', _⟩ | ⟨u, e', _⟩⟩ := id_iff.mp g <;> rw [e] at e' <;> cases e' <;> exact absurd digit (by decide)
  cases hx with
  | u32 hx => cases hy with
    | u32 hy => exact BitVec.eq_of_toNat_eq (Option.some.inj ((number hx).symm.trans (number hy)))
    | id hy _ => exact (both (number hx) (name hy)).elim
  | id hx px => cases hy with
    | u32 hy => exact (both (number hy) (name hx)).elim
    | id hy py =>
      obtain rfl := id_unique (name hx) (name hy)
      exact BitVec.eq_of_toNat_eq (once _ _ _ px py)

theorem heap_unique {I : IdCtxt} (once : Once I.TYPES) {t : String} {a b : HeapType} (ha : Spec.Theaptype_ I [t] a) (hb : Spec.Theaptype_ I [t] b) : a = b := by
  cases ha with
  | absheaptype g => exact (heaptype_word g hb).symm
  | IDX g => cases hb with
    | absheaptype g' => exact heaptype_word g' (.IDX g)
    | IDX g' => obtain ⟨g⟩ := g; obtain ⟨g'⟩ := g'; rw [index_unique once g g']

theorem ref_unique {I : IdCtxt} (once : Once I.TYPES) {us : List String} {a b : RefType} (ha : Spec.Treftype_ I us a) (hb : Spec.Treftype_ I us b) : a = b := by
  cases us with
  | nil => generalize e : ([] : List String) = us at ha; cases ha <;> simp at e
  | cons w more =>
    by_cases h : w = "("
    · subst h
      obtain ⟨n, ht, t, rfl, e, g⟩ := reftype_long ha
      obtain ⟨n', ht', t', rfl, e', g'⟩ := reftype_long hb
      rw [e] at e'
      have e' : (if n = none then [] else ["null"]) ++ [t, ")"] = (if n' = none then [] else ["null"]) ++ [t', ")"] := (List.cons.inj e').2
      cases n with
      | none => cases n' with
        | none => obtain rfl : t = t' := by simpa using e'
                  rw [heap_unique once g g']
        | some _ => simp at e'
      | some m => cases n' with
        | none => simp at e'
        | some m' => cases m; cases m'; obtain rfl : t = t' := by simpa using e'
                     rw [heap_unique once g g']
    · have single : more = [] := by
        generalize e : w :: more = us at ha
        cases ha with
        | mk _ _ _ => exact absurd (List.cons.inj e).1 h
        | _ => exact (List.cons.inj e).2
      subst single
      exact Option.some.inj ((short_iff.mpr ha).symm.trans (short_iff.mpr hb))

/-- spec 016 FR2: words have one value type. -/
theorem value_unique {I : IdCtxt} (once : Once I.TYPES) {us : List String} {a b : ValType} (ha : Spec.Tvaltype_ I us a) (hb : Spec.Tvaltype_ I us b) : a = b := by
  have apart {w : String} {t : ValType} {rt : RefType} (h : plainType? w = some t) (g : Spec.Treftype_ I [w] rt) : False := by
    have short := short_iff.mpr g
    unfold plainType? at h
    split at h <;> first | (cases h; done) | cases short
  rcases valtype_split.mp ha with ⟨w, rfl, h⟩ | ⟨rt, g, rfl⟩ <;> rcases valtype_split.mp hb with ⟨w', e, h'⟩ | ⟨rt', g', rfl⟩
  · obtain rfl : w = w' := by simpa using e
    exact Option.some.inj (h.symm.trans h')
  · exact (apart h g').elim
  · subst e; exact (apart h' g).elim
  · rw [ref_unique once g g']

/-- What holds of groups of one thing each holds of all of them, one behind the other. -/
theorem many_ones {word : String} {G : List String → β → Prop} {γ : Type} {M : List String → List γ → Prop} {f : β → γ} (single : ∀ {us : List String} {b : β} {rest : List String} {vs : List γ}, G us b → M rest vs → M (["(", word] ++ us ++ [")"] ++ rest) (f b :: vs))
    {uss : List (List String)} {bs : List β} {rest : List String} {vs : List γ} (same : uss.length = bs.length) (each : ∀ us b, (us, b) ∈ List.zip uss bs → G us b) (h : M rest vs) :
    M ((uss.map fun us => ["(", word] ++ us ++ [")"]).flatten ++ rest) (bs.map f ++ vs) := by
  induction uss generalizing bs with
  | nil => cases bs with | nil => exact h | cons => cases same
  | cons us uss ih =>
    cases bs with
    | nil => cases same
    | cons b bs =>
      have := single (each us b (by simp)) (ih (by simpa using same) fun us' b' h => each us' b' (by simp [h]))
      simpa using this

/-- spec 016 FR2: parameters, where `(param i32 i64)` is `(param i32) (param i64)`. -/
theorem param_grouped {I : IdCtxt} (once : Once I.TYPES) {us : List String} {vs : List (ValType × Option Name)} : Spec.Tparam_.many I us vs ↔ Grouped "param" (Spec.Tvaltype_ I) us vs := by
  have single {us : List String} {b : ValType} {rest : List String} {vs : List (ValType × Option Name)} (g : Spec.Tvaltype_ I us b) (h : Spec.Tparam_.many I rest vs) : Spec.Tparam_.many I (["(", "param"] ++ us ++ [")"] ++ rest) ((b, none) :: vs) := by
    simpa using Spec.Tparam_.many.cons (.mk (id? := none) (bs? := none) rfl nofun g) h
  constructor
  · intro h
    induction h using Spec.Tparam_.many.rec (motive_1 := fun _ _ _ => True) with
    | mk => trivial
    | nil => exact .nil
    | cons g _ _ ih =>
      cases g with
      | mk same each g => exact ones_of_plain (id_cases same each) g ih rfl
    | abbrev_param same each _ ih =>
      obtain ⟨ws, rfl, h⟩ := join value_whole (value_unique once) same each ih
      exact .plain same each h
  · intro h
    induction h with
    | nil => exact .nil
    | @named id nm us' rest b vs hid g _ ih =>
      have := Spec.Tparam_.many.cons (.mk (id? := some nm) (bs? := some [id]) rfl (by rintro _ _ h; cases h; exact id_lexeme hid) g) ih
      simpa using this
    | plain same each _ ih => exact .abbrev_param same each (many_ones single same each ih)

/-- spec 016 FR2: the fields of a structure, with their abbreviation. -/
theorem field_whole {I : IdCtxt} {us : List String} {ft : FieldType} (g : Spec.Tfieldtype_ I us ft) : Whole us := by
  have storage {us : List String} {zt : StorageType} (g : Spec.Tstoragetype_ I us zt) : Whole us := by
    cases g with
    | valtype g => exact value_whole g
    | packtype g => cases g <;> exact .inl ⟨_, rfl, by decide⟩
  cases g with
  | storagetype g => exact storage g
  | MUT g => exact .inr ⟨"mut" :: _, by simp, (balanced_word (t := "mut") (by decide)).append (storage g).balanced⟩

theorem storage_unique {I : IdCtxt} (once : Once I.TYPES) {us : List String} {a b : StorageType} (ha : Spec.Tstoragetype_ I us a) (hb : Spec.Tstoragetype_ I us b) : a = b := by
  have apart {us : List String} {t : ValType} {pt : PackType} (g : Spec.Tvaltype_ I us t) (g' : Spec.Tpacktype us pt) : False := by
    obtain ⟨w, rfl, h⟩ := packed_iff.mpr ⟨_, g', rfl⟩; exact packed_no_value h g
  cases ha with
  | valtype g => cases hb with
    | valtype g' => rw [value_unique once g g']
    | packtype g' => exact (apart g g').elim
  | packtype g => cases hb with
    | valtype g' => exact (apart g' g).elim
    | packtype g' =>
      obtain ⟨w, rfl, h⟩ := packed_iff.mpr ⟨_, g, rfl⟩
      obtain ⟨w', e, h'⟩ := packed_iff.mpr ⟨_, g', rfl⟩
      obtain rfl : w = w' := by simpa using e
      exact Option.some.inj (h.symm.trans h')

theorem field_unique {I : IdCtxt} (once : Once I.TYPES) {us : List String} {a b : FieldType} (ha : Spec.Tfieldtype_ I us a) (hb : Spec.Tfieldtype_ I us b) : a = b := by
  have apart {us : List String} {zt : StorageType} {more : List String} (e : us = "(" :: "mut" :: more) (g : Spec.Tstoragetype_ I us zt) : False := by subst e; exact absurd (storage_bracket g) (by decide)
  generalize e : us = us' at hb
  cases ha with
  | storagetype g => cases hb with
    | storagetype g' => subst e; rw [storage_unique once g g']
    | MUT g' => exact (apart (by rw [e]; rfl) g).elim
  | MUT g => cases hb with
    | storagetype g' => exact (apart (by rw [← e]; rfl) g').elim
    | MUT g' =>
      rename_i us₁ _ us₂
      have e : us₁ ++ [")"] = us₂ ++ [")"] := by simpa using e
      obtain rfl := List.append_cancel_right e
      rw [storage_unique once g g']

theorem field_grouped {I : IdCtxt} (once : Once I.TYPES) {us : List String} {vs : List (FieldType × Option Name)} : Spec.Tfield_.many I us vs ↔ Grouped "field" (Spec.Tfieldtype_ I) us vs := by
  have single {us : List String} {b : FieldType} {rest : List String} {vs : List (FieldType × Option Name)} (g : Spec.Tfieldtype_ I us b) (h : Spec.Tfield_.many I rest vs) : Spec.Tfield_.many I (["(", "field"] ++ us ++ [")"] ++ rest) ((b, none) :: vs) := by
    simpa using Spec.Tfield_.many.cons (.mk (id? := none) (bs? := none) rfl nofun g) h
  constructor
  · intro h
    induction h using Spec.Tfield_.many.rec (motive_1 := fun _ _ _ => True) with
    | mk => trivial
    | nil => exact .nil
    | cons g _ _ ih => cases g with | mk same each g => exact ones_of_plain (id_cases same each) g ih rfl
    | abbrev_field same each _ ih =>
      obtain ⟨ws, rfl, h⟩ := join field_whole (field_unique once) same each ih
      exact .plain same each h
  · intro h
    induction h with
    | nil => exact .nil
    | @named id nm us' rest b vs hid g _ ih =>
      have := Spec.Tfield_.many.cons (.mk (id? := some nm) (bs? := some [id]) rfl (by rintro _ _ h; cases h; exact id_lexeme hid) g) ih
      simpa using this
    | plain same each _ ih => exact .abbrev_field same each (many_ones single same each ih)

/-- spec 016 FR2: results, which have no names. -/
theorem result_grouped {I : IdCtxt} (once : Once I.TYPES) {us : List String} {ts : List ValType} : Spec.Tresult_.many I us ts ↔ Grouped "result" (Spec.Tvaltype_ I) us (ts.map (·, none)) := by
  have single {us : List String} {b : ValType} {rest : List String} {vs : List ValType} (g : Spec.Tvaltype_ I us b) (h : Spec.Tresult_.many I rest vs) : Spec.Tresult_.many I (["(", "result"] ++ us ++ [")"] ++ rest) (b :: vs) := by
    simpa using Spec.Tresult_.many.cons (.mk g) h
  constructor
  · intro h
    induction h using Spec.Tresult_.many.rec (motive_1 := fun _ _ _ => True) with
    | mk => trivial
    | nil => exact .nil
    | cons g _ _ ih => cases g with | mk g => simpa using ones_of_plain (id? := none) (.inl ⟨rfl, rfl⟩) g ih rfl
    | abbrev_result same each _ ih =>
      obtain ⟨ws, e, h⟩ := join value_whole (value_unique once) same each ih
      rw [e]; exact .plain same each h
  · intro h
    generalize e : ts.map (·, (none : Option Name)) = vs at h
    induction h generalizing ts with
    | nil => cases ts with | nil => exact .nil | cons => cases e
    | named _ _ _ _ => cases ts with | nil => cases e | cons => simp at e
    | @plain uss bs rest vs same each _ ih =>
      have e' : ts.map (·, (none : Option Name)) = bs.map (·, none) ++ vs := e
      obtain ⟨ts₁, ts₂, rfl, e₁, e₂⟩ := List.map_eq_append_iff.mp e'
      have inj {a b : List ValType} (e : a.map (·, (none : Option Name)) = b.map (·, none)) : a = b := by
        have := congrArg (List.map (·.1)) e
        rwa [List.map_map, List.map_map, show ((·.1) ∘ fun t : ValType => (t, (none : Option Name))) = id from rfl, List.map_id, List.map_id] at this
      obtain rfl := inj e₁
      have all := many_ones (M := Spec.Tresult_.many I) (f := id) single same each (ih e₂)
      rw [List.map_id] at all
      exact .abbrev_result same each all

/-- What a declaration of a local adds: its type, and its name in the context. -/
def localOf (p : ValType × Option Name) : List Local × IdCtxt := ([.LOCAL p.1], { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [p.2], LABELS := [], FIELDS := [], TYPEDEFS := [] })

/-- spec 016 FR2: locals. -/
theorem local_grouped {I : IdCtxt} (once : Once I.TYPES) {us : List String} {vs : List (List Local × IdCtxt)} : Spec.Tlocal_.many I us vs ↔ ∃ ps, vs = ps.map localOf ∧ Grouped "local" (Spec.Tvaltype_ I) us ps := by
  have single {us : List String} {b : ValType} {rest : List String} {vs : List (List Local × IdCtxt)} (g : Spec.Tvaltype_ I us b) (h : Spec.Tlocal_.many I rest vs) : Spec.Tlocal_.many I (["(", "local"] ++ us ++ [")"] ++ rest) (localOf (b, none) :: vs) := by
    simpa [localOf] using Spec.Tlocal_.many.cons (.mk (id? := none) (bs? := none) rfl nofun g) h
  constructor
  · intro h
    induction h using Spec.Tlocal_.many.rec (motive_1 := fun _ _ _ => True) with
    | mk => trivial
    | nil => exact ⟨[], rfl, .nil⟩
    | cons g _ _ ih =>
      obtain ⟨ps, rfl, ih⟩ := ih
      cases g with | mk same each g => exact ⟨(_, _) :: ps, rfl, ones_of_plain (id_cases same each) g ih rfl⟩
    | abbrev_local same each _ ih =>
      obtain ⟨ps, rfl, ih⟩ := ih
      obtain ⟨ws, rfl, h⟩ := join value_whole (value_unique once) same each ih
      exact ⟨_, rfl, .plain same each h⟩
  · rintro ⟨ps, rfl, h⟩
    induction h with
    | nil => exact .nil
    | @named id nm us' rest b vs hid g _ ih =>
      have := Spec.Tlocal_.many.cons (.mk (id? := some nm) (bs? := some [id]) rfl (by rintro _ _ h; cases h; exact id_lexeme hid) g) ih
      simpa [localOf] using this
    | plain same each _ ih =>
      rw [List.map_append, List.map_map]
      exact Spec.Tlocal_.many.abbrev_local same each (many_ones (f := fun b => localOf (b, none)) single same each ih)

theorem value_no_id {I : IdCtxt} {t : String} {nm : Name} {b : ValType} (h : Spec.Tid t.toList nm) : ¬Spec.Tvaltype_ I [t] b := by
  intro g
  have first : t.toList.head? = some '$' := by obtain ⟨_, ⟨e, _⟩ | ⟨u, e, _⟩⟩ := id_iff.mp h <;> rw [e] <;> rfl
  rcases valtype_split.mp g with ⟨w, e, h'⟩ | ⟨rt, g, _⟩
  · obtain rfl : t = w := by simpa using e
    unfold plainType? at h'
    split at h' <;> first | (cases h'; done) | (revert first; decide)
  · have := short_letter g; rw [first] at this; exact absurd this (by decide)

theorem field_no_id {I : IdCtxt} {t : String} {nm : Name} {b : FieldType} (h : Spec.Tid t.toList nm) : ¬Spec.Tfieldtype_ I [t] b := by
  intro g
  have first : t.toList.head? = some '$' := by obtain ⟨_, ⟨e, _⟩ | ⟨u, e, _⟩⟩ := id_iff.mp h <;> rw [e] <;> rfl
  generalize e : [t] = us at g
  cases g with
  | MUT g => have := congrArg List.length e; simp at this
  | storagetype g =>
    cases g with
    | valtype g => subst e; exact value_no_id h g
    | packtype g => cases g <;> (obtain rfl : t = _ := by simpa using e) <;> revert first <;> decide

/-! ## The reader -/

/-- What `allOf` takes: one thing after the other, up to the end. -/
theorem allOf_iff {read : List Node → P (β × List Node)} {G : List String → β → Prop} (steady : ∀ ns, Steady (read ns)) (reads : ∀ {ns rest : List Node} {b : β}, OkAll ns → (Reads (read ns) (b, rest) ↔ ∃ n, ns = n :: rest ∧ G n.words b))
    {fuel : Nat} {acc bs : List β} {ns : List Node} (ok : OkAll ns) (enough : ns.length ≤ fuel) :
    Reads (allOf read fuel acc ns) bs ↔ ∃ more, bs = acc.reverse ++ more ∧ ns.length = more.length ∧ ∀ n b, (n, b) ∈ List.zip ns more → G n.words b := by
  induction ns generalizing fuel acc bs with
  | nil =>
    have e : allOf read fuel acc [] = pure acc.reverse := by cases fuel <;> rfl
    rw [e, reads_pure]
    constructor
    · rintro rfl; exact ⟨[], by simp, rfl, nofun⟩
    · rintro ⟨more, rfl, same, _⟩; cases more with | nil => simp | cons => cases same
  | cons n ns ih =>
    cases fuel with
    | zero => simp at enough
    | succ k =>
      have e : allOf read (k + 1) acc (n :: ns) = read (n :: ns) >>= fun p => allOf read k (p.1 :: acc) p.2 := rfl
      rw [e, reads_bind (steady _)]
      constructor
      · rintro ⟨⟨b, rest⟩, h, h'⟩
        obtain ⟨_, e, g⟩ := (reads ok).mp h
        cases e
        obtain ⟨more, rfl, same, each⟩ := (ih ok.2 (by simpa using enough)).mp h'
        refine ⟨b :: more, by simp, by simp [same], ?_⟩
        intro n' b' h
        rcases List.mem_cons.mp (show _ ∈ _ :: _ from h) with h | h
        · cases h; exact g
        · exact each n' b' h
      · rintro ⟨more, rfl, same, each⟩
        cases more with
        | nil => cases same
        | cons b more =>
          refine ⟨(b, ns), (reads ok).mpr ⟨n, rfl, each n b (by simp)⟩, (ih ok.2 (by simpa using enough)).mpr ⟨more, by simp, by simpa using same, fun n' b' h => each n' b' (by simp [h])⟩⟩

theorem steady_allOf {read : List Node → P (β × List Node)} (steady : ∀ ns, Steady (read ns)) {fuel : Nat} {acc : List β} {ns : List Node} : Steady (allOf read fuel acc ns) := by
  induction fuel generalizing acc ns with
  | zero => cases ns with | nil => exact steady_pure | cons => exact steady_unexpected
  | succ k ih => cases ns with | nil => exact steady_pure | cons => exact (steady _).bind fun _ => ih

theorem id_first {ns rest : List Node} {nm : Name} (ok : OkAll ns) : id? ns = (some nm, rest) ↔ ∃ t, ns = .atom t :: rest ∧ Spec.Tid t.text.toList nm := by
  constructor
  · intro h
    unfold id? at h
    split at h
    · cases h; exact ⟨_, rfl, ok.1.1⟩
    · cases h
  · rintro ⟨t, rfl, g⟩
    have hk := id_kind ok.1.1 g
    obtain ⟨text, kind, source⟩ := t
    obtain rfl := hk
    rfl

theorem id_rest {ns : List Node} (h : (id? ns).1 = none) : id? ns = (none, ns) := by
  cases ns with
  | nil => rfl
  | cons n rest =>
    cases n with
    | list _ _ => rfl
    | atom t => obtain ⟨text, kind, source⟩ := t; cases kind <;> first | rfl | cases h

/-- Groups up to where none follows, in the same order. -/
theorem Grouped.append {word : String} {G : List String → β → Prop} {us vs : List String} {a b : List (β × Option Name)} (ha : Grouped word G us a) (hb : Grouped word G vs b) : Grouped word G (us ++ vs) (a ++ b) := by
  induction ha with
  | nil => exact hb
  | named hid g _ ih => simpa using Grouped.named hid g ih
  | plain same each _ ih => simpa using Grouped.plain same each ih

/-- One step of `groups`. -/
theorem groups_step {word : String} {read : List Node → P (β × List Node)} {k : Nat} {acc : List (β × Option Name)} {ns : List Node} : groups word read (k + 1) acc ns = match group? word ns with
    | none => pure (acc.reverse, ns)
    | some (inside, rest) => match id? inside with
      | (some x, inside) => read inside >>= fun p => done p.2 >>= fun _ => groups word read k ((p.1, some x) :: acc) rest
      | (none, inside) => allOf read inside.length [] inside >>= fun ts => groups word read k ((ts.map (·, none)).reverse ++ acc) rest := rfl

theorem steady_groups {word : String} {read : List Node → P (β × List Node)} (steady : ∀ ns, Steady (read ns)) {fuel : Nat} {acc : List (β × Option Name)} {ns : List Node} : Steady (groups word read fuel acc ns) := by
  induction fuel generalizing acc ns with
  | zero => exact steady_pure
  | succ k ih =>
    rw [groups_step]
    split
    · exact steady_pure
    · split
      · exact (steady _).bind fun _ => steady_done.bind fun _ => ih
      · exact (steady_allOf steady).bind fun _ => ih

/-- spec 016 FR2: groups are read as their grammars have them, each with its name or without one, up to where none of them follows. -/
theorem groups_iff {word : String} (letter : (word.toList.head?.any fun c => 'a' ≤ c && c ≤ 'z') = true) {read : List Node → P (β × List Node)} {G : List String → β → Prop} (steady : ∀ ns, Steady (read ns))
    (reads : ∀ {ns rest : List Node} {b : β}, OkAll ns → (Reads (read ns) (b, rest) ↔ ∃ n, ns = n :: rest ∧ G n.words b)) (one : ∀ {us : List String} {b : β}, G us b → Whole us)
    (noId : ∀ {t : String} {nm : Name} {b : β}, Spec.Tid t.toList nm → ¬G [t] b) {fuel : Nat} {acc ps : List (β × Option Name)} {ns rest : List Node} (ok : OkAll ns) (enough : ns.length ≤ fuel) :
    Reads (groups word read fuel acc ns) (ps, rest) ↔ ∃ ms more, ns = ms ++ rest ∧ ps = acc.reverse ++ more ∧ Grouped word G (wordsOf ms) more ∧ group? word rest = none := by
  induction fuel generalizing acc ps ns with
  | zero =>
    obtain rfl : ns = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp enough)
    show Reads (pure (acc.reverse, [])) (ps, rest) ↔ _
    rw [reads_pure]
    constructor
    · intro h; cases h; exact ⟨[], [], rfl, by simp, .nil, rfl⟩
    · rintro ⟨ms, more, e, rfl, g, _⟩
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp e.symm
      generalize e : wordsOf ([] : List Node) = us at g
      cases g with
      | nil => simp
      | _ => simp [wordsOf] at e
  | succ k ih =>
    rw [groups_step]
    constructor
    · intro h
      split at h
      · next none_ => cases reads_pure.mp h; exact ⟨[], [], rfl, by simp, .nil, none_⟩
      · next inside rest' found =>
        obtain ⟨n, rfl, words, ok'⟩ := group_some found
        obtain ⟨oki, okr⟩ := ok' ok
        have shorter : rest'.length ≤ k := by simpa using enough
        split at h
        · next x inside' hid =>
          obtain ⟨t, rfl, g⟩ := (id_first oki).mp hid
          obtain ⟨⟨b, r⟩, h, h'⟩ := (reads_bind (steady _)).mp h
          obtain ⟨_, h₁, h₂⟩ := (reads_bind steady_done).mp h'
          obtain rfl : r = [] := reads_done.mp h₁
          obtain ⟨n', e, g'⟩ := (reads oki.2).mp h
          subst e
          obtain ⟨ms, more, rfl, rfl, g'', none_⟩ := (ih okr shorter).mp h₂
          refine ⟨n :: ms, (b, some x) :: more, rfl, by simp, ?_, none_⟩
          have := Grouped.named (word := word) g g' g''
          simpa [wordsOf, words, Node.words] using this
        · next inside' hid =>
          have e : inside' = inside := by
            have := id_rest (ns := inside) (by rw [hid])
            rw [hid] at this; exact (Prod.mk.inj this).2
          subst e
          obtain ⟨ts, h, h'⟩ := (reads_bind (steady_allOf steady)).mp h
          obtain ⟨bs, e, same, each⟩ := (allOf_iff steady reads oki (Nat.le_refl _)).mp h
          obtain rfl : ts = bs := by simpa using e
          obtain ⟨ms, more, rfl, rfl, g'', none_⟩ := (ih okr shorter).mp h'
          refine ⟨n :: ms, ts.map (·, none) ++ more, rfl, by simp, ?_, none_⟩
          have := Grouped.plain (word := word) (uss := inside'.map (·.words)) (bs := ts) (by simpa using same) (by
            intro us b h
            obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp h
            simp only [List.getElem_zip, List.getElem_map, Prod.mk.injEq] at e
            rw [← e.1]
            exact each _ b (List.mem_iff_getElem.mpr ⟨i, by simpa using hi, by simp [e.2]⟩)) g''
          simpa [wordsOf, words, words_flatten] using this
    · rintro ⟨ms, more, rfl, rfl, g, none_⟩
      obtain ⟨okm, okr⟩ := okAll_append.mp ok
      generalize e : wordsOf ms = us at g
      cases g with
      | nil =>
        obtain rfl := no_words e
        rw [List.nil_append, none_, List.append_nil]; exact reads_pure.mpr rfl
      | @named id nm us' rest' b vs hid g h =>
        have inner : Balanced ([id] ++ us') := (balanced_word (id_word hid)).append (one g).balanced
        obtain ⟨ms₁, ms₂, rfl, e₁, e₂⟩ := nodes_cut okm (a := "(" :: word :: (([id] ++ us') ++ [")"])) (b := rest')
          (by have := balanced_group ((balanced_word (t := word) (by constructor <;> rintro rfl <;> exact absurd letter (by decide))).append inner); simpa using this) (by simpa using e)
        obtain ⟨ok₁, ok₂⟩ := okAll_append.mp okm
        obtain ⟨inside, found, ei, oki⟩ := group_found (rest := ms₂ ++ rest) ok₁ letter inner e₁
        have size : (ms₂ ++ rest).length ≤ k := by
          have : 1 ≤ ms₁.length := by cases ms₁ with | nil => cases e₁ | cons => simp
          simp at enough ⊢; omega
        rw [List.append_assoc, found]
        -- The identifier is the first node in the brackets, and the other one is the type.
        obtain ⟨a, b', rfl, ea, eb⟩ := nodes_cut oki (balanced_word (id_word hid)) ei
        obtain ⟨oka, okb⟩ := okAll_append.mp oki
        obtain ⟨t, rfl, rfl, okt⟩ := atom_of oka ea
        have hk := id_kind okt hid
        obtain ⟨text, kind, source⟩ := t
        obtain rfl := hk
        show Reads (read b' >>= fun p => done p.2 >>= fun _ => groups word read k ((p.1, some nm) :: acc) (ms₂ ++ rest)) _
        obtain ⟨n, rfl⟩ : ∃ n, b' = [n] := by
          have whole := one g
          rw [← eb] at whole
          cases b' with
          | nil => exact absurd rfl whole.some
          | cons n b' =>
            obtain ⟨_, e⟩ := whole_cut (x := wordsOf b') (y := []) (node_is_whole okb.1) whole (by simp [wordsOf])
            rw [no_words e]; exact ⟨n, rfl⟩
        refine (reads_bind (steady _)).mpr ⟨(b, []), (reads okb).mpr ⟨n, rfl, by simpa [wordsOf, ← eb] using g⟩, (reads_bind steady_done).mpr ⟨(), reads_done.mpr rfl, ?_⟩⟩
        exact (ih (okAll_append.mpr ⟨ok₂, okr⟩) size).mpr ⟨ms₂, vs, rfl, by simp, by rw [e₂]; exact h, none_⟩
      | @plain uss bs rest' vs same each h =>
        have wholes := all_whole one same each
        have inner := flatten_balanced wholes
        obtain ⟨ms₁, ms₂, rfl, e₁, e₂⟩ := nodes_cut okm (a := "(" :: word :: (uss.flatten ++ [")"])) (b := rest')
          (by have := balanced_group ((balanced_word (t := word) (by constructor <;> rintro rfl <;> exact absurd letter (by decide))).append inner); simpa using this) (by simpa using e)
        obtain ⟨ok₁, ok₂⟩ := okAll_append.mp okm
        obtain ⟨inside, found, ei, oki⟩ := group_found (rest := ms₂ ++ rest) ok₁ letter inner e₁
        have size : (ms₂ ++ rest).length ≤ k := by
          have : 1 ≤ ms₁.length := by cases ms₁ with | nil => cases e₁ | cons => simp
          simp at enough ⊢; omega
        have words := wholes_nodes oki wholes ei.symm
        rw [List.append_assoc, found]
        have noId : id? inside = (none, inside) := by
          refine id_rest ?_
          cases hid : (id? inside).1 with
          | none => rfl
          | some nm =>
            obtain ⟨t, e, g⟩ := (id_first (rest := (id? inside).2) oki).mp (Prod.ext hid rfl)
            rw [e] at words
            cases uss with
            | nil => cases words
            | cons u uss =>
              obtain rfl : u = [t.text] := (List.cons.inj words).1
              cases bs with
              | nil => cases same
              | cons b bs => exact absurd (each [t.text] b (by simp)) (noId g)
        simp only [noId]
        refine (reads_bind (steady_allOf steady)).mpr ⟨bs, (allOf_iff steady reads oki (Nat.le_refl _)).mpr ⟨bs, by simp, by rw [← same, words]; simp, fun n b h' => ?_⟩, ?_⟩
        · obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp h'
          simp only [List.getElem_zip, Prod.mk.injEq] at e
          rw [List.length_zip] at hi
          refine each _ _ (List.mem_iff_getElem.mpr ⟨i, by rw [List.length_zip, words, List.length_map]; exact hi, ?_⟩)
          simp [words, e.1, e.2]
        · exact (ih (okAll_append.mpr ⟨ok₂, okr⟩) size).mpr ⟨ms₂, vs, rfl, by simp, by rw [e₂]; exact h, none_⟩

theorem steady_fieldtype {s : Scope} {ns : List Node} : Steady (fieldtype s ns) := (steady_mutable fun _ => steady_storagetype).bind fun _ => steady_pure

/-- spec 016 FR2: parameters, or other groups of value types. -/
theorem values_iff {word : String} (letter : (word.toList.head?.any fun c => 'a' ≤ c && c ≤ 'z') = true) {s : Scope} {I : IdCtxt} (same : s.types = I.TYPES) (once : Once I.TYPES) {ps : List (ValType × Option Name)} {ns rest : List Node} (ok : OkAll ns) :
    Reads (groups word (valtype s) ns.length [] ns) (ps, rest) ↔ ∃ ms, ns = ms ++ rest ∧ Grouped word (Spec.Tvaltype_ I) (wordsOf ms) ps ∧ group? word rest = none := by
  rw [groups_iff letter (fun _ => steady_valtype) (fun ok => valtype_iff same once ok) value_whole value_no_id ok (Nat.le_refl _)]
  constructor
  · rintro ⟨ms, more, e, rfl, g, none_⟩; exact ⟨ms, e, by simpa using g, none_⟩
  · rintro ⟨ms, e, g, none_⟩; exact ⟨ms, ps, e, by simp, g, none_⟩

/-- spec 016 FR2: the fields of a structure. -/
theorem fields_iff {s : Scope} {I : IdCtxt} (same : s.types = I.TYPES) (once : Once I.TYPES) {ps : List (FieldType × Option Name)} {ns rest : List Node} (ok : OkAll ns) :
    Reads (groups "field" (fieldtype s) ns.length [] ns) (ps, rest) ↔ ∃ ms, ns = ms ++ rest ∧ Grouped "field" (Spec.Tfieldtype_ I) (wordsOf ms) ps ∧ group? "field" rest = none := by
  rw [groups_iff (by decide) (fun _ => steady_fieldtype) (fun ok => fieldtype_iff same once ok) field_whole field_no_id ok (Nat.le_refl _)]
  constructor
  · rintro ⟨ms, more, e, rfl, g, none_⟩; exact ⟨ms, e, by simpa using g, none_⟩
  · rintro ⟨ms, e, g, none_⟩; exact ⟨ms, ps, e, by simp, g, none_⟩

end Wasm.Text
