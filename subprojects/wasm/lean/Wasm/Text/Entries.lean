import Wasm.Text.Behind

/-!
# The declarations of a text, one by one

What a declaration adds to a module, by its words: for each kind what its grammar says, with the abbreviations written out (spec 016 FR2).
-/

namespace Wasm.Text

variable {I : Around} {J : IdCtxt} {s : Scope} {c : Counts} {source : List Char} {name : Option Name} {ns ms rest : List Node} {us vs : List String} {es : List Entry} {k : Extern}

/-- An identifier, if one is there. -/
def IdIs (us : List String) (name : Option Name) : Prop := us = [] ∧ name = none ∨ ∃ w nm, us = [w] ∧ name = some nm ∧ Spec.Tid w.toList nm

theorem idIs_iff {us : List String} {id? : Option Name} : IdIs us id? ↔ ∃ bs? : Option (List String), id?.isSome = bs?.isSome ∧ (∀ name bs, (name, bs) ∈ zip? id? bs? → Lexeme Spec.Tid bs name) ∧ us = bs?.getD [] := by
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨w, nm, rfl, rfl, g⟩)
    · exact ⟨none, rfl, by simp [zip?], rfl⟩
    · refine ⟨some [w], rfl, ?_, rfl⟩
      intro name bs hm
      simp only [zip?, Option.mem_some_iff, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      exact id_lexeme g
  · rintro ⟨bs?, same, each, rfl⟩
    rcases id_cases same each with ⟨rfl, hb⟩ | ⟨nm, t, rfl, hb, hid⟩
    · exact .inl ⟨hb, rfl⟩
    · exact .inr ⟨t, nm, hb, rfl, hid⟩

/-- The identifier of nodes, where no other could be read. -/
theorem id_split (ok : OkAll ns) (no : NoId vs) : wordsOf ns = us ++ vs ∧ IdIs us name ↔ name = (Text.id? ns).1 ∧ wordsOf (Text.id? ns).2 = vs ∧ wordsOf ns = us ++ vs := by
  constructor
  · rintro ⟨e, h⟩
    obtain ⟨bs?, same, each, rfl⟩ := idIs_iff.mp h
    obtain ⟨h₁, h₂, _⟩ := id_before ok same each e no
    exact ⟨h₁, h₂, e⟩
  · rintro ⟨rfl, rfl, e⟩
    obtain ⟨bs?, same, each, e', _⟩ := id_taken ok
    rw [e'] at e
    have := List.append_cancel_right e
    subst this
    exact ⟨e', idIs_iff.mpr ⟨bs?, same, each, rfl⟩⟩

/-! ## Imports of one thing, and of several -/

/-- An external type with its name. -/
inductive ExternalIs (J : IdCtxt) : List String → Option Name → ExternType → Prop where
  | mk {k : Extern} {us vs : List String} {name : Option Name} {xt : ExternType} : IdIs us name → External J k vs xt → ExternalIs J ("(" :: k.word :: (us ++ (vs ++ [")"]))) name xt

theorem calm_external {xt : ExternType} (g : External J k us xt) : Calm us := by
  cases k with
  | tag => obtain ⟨_, ⟨g⟩, _⟩ := g; exact calm_use g
  | global => obtain ⟨_, g, _⟩ := g; exact calm_globaltype g
  | memory => obtain ⟨_, g, _⟩ := g; exact calm_memtype g
  | table => obtain ⟨_, g, _⟩ := g; exact (calm_tabletype g).2
  | func => obtain ⟨_, _, g, _⟩ := g; exact calm_use g

theorem idIs_balanced (h : IdIs us name) : Balanced us := by
  rcases h with ⟨rfl, _⟩ | ⟨w, nm, rfl, _, g⟩
  · exact balanced_nil
  · exact balanced_word (id_word g)

theorem externalIs_whole {xt : ExternType} (g : ExternalIs J us name xt) : Whole us := by
  obtain ⟨h, g⟩ := g
  rename_i k us vs
  exact .inr ⟨k.word :: (us ++ vs), by simp, (balanced_word (by cases k <;> decide)).append ((idIs_balanced h).append (external_balanced g))⟩

theorem external_iff (f : (⟨s, [], []⟩ : Around).Fits J) (ok : OkAll ns) {xt : ExternType} : Reads (external s ns) (name, xt) ↔ ExternalIs J (wordsOf ns) name xt := by
  constructor
  · intro h
    unfold external at h
    split at h
    · next source t inside =>
      split at h
      · next k hk =>
        obtain ⟨xt', h₁, h₂⟩ := reads_bind.mp h
        cases reads_pure.mp h₂
        have oki : OkAll inside := ok.1.2
        obtain ⟨bs?, same, each, e, okr⟩ := id_taken oki
        have g := (externtype_iff f okr).mp h₁
        have := ExternalIs.mk (us := bs?.getD []) (idIs_iff.mpr ⟨bs?, same, each, rfl⟩) g
        rw [← extern_word.mp hk] at this
        have words : wordsOf [Node.list source (.atom t :: inside)] = "(" :: t.text :: (bs?.getD [] ++ (wordsOf (Text.id? inside).2 ++ [")"])) := by
          rw [words_list, words_atom, e, words_nil]; simp
        rw [words]; exact this
      · exact absurd h reads_unexpected
    · exact absurd h reads_unexpected
  · intro h
    generalize eu : wordsOf ns = us at h
    cases h with
    | @mk k us vs name xt h g =>
      obtain ⟨source, src, inside, rfl, e⟩ := group_node (inner := us ++ vs) ok k.letter ((idIs_balanced h).append (external_balanced g)) (by simpa using eu)
      have oki : OkAll inside := ok.1.2
      obtain ⟨rfl, e₂, _⟩ := (id_split oki (calm_external g).noId).mp ⟨e, h⟩
      have okr : OkAll (Text.id? inside).2 := by obtain ⟨_, _, _, _, h⟩ := id_taken oki; exact h
      have step : external s [.list source (.atom ⟨k.word, .word, src⟩ :: inside)] = externtype s k (Text.id? inside).2 >>= fun xt => pure ((Text.id? inside).1, xt) := by
        unfold external; simp only [extern_word.mpr rfl]
      rw [step]
      exact reads_bind.mpr ⟨xt, (externtype_iff f okr).mpr (e₂ ▸ g), reads_pure.mpr rfl⟩

/-- An item of an import, `w … xt` with its own type. -/
inductive ItemIs (J : IdCtxt) (nm_1 : Name) : List String → Entry → Prop where
  | mk {w : String} {us : List String} {nm_2 : Name} {name : Option Name} {xt : ExternType} : Spec.Tname w.toList nm_2 → ExternalIs J us name xt → ItemIs J nm_1 (w :: us) (Entry.one (.IMPORT nm_1 nm_2 xt) name)

theorem item_iff (f : (⟨s, [], []⟩ : Around).Fits J) (ok : OkAll ns) {nm_1 : Name} {e : Entry} : Reads (importItem s nm_1 ns) e ↔ ItemIs J nm_1 (wordsOf ns) e := by
  have step : importItem s nm_1 ns = Text.name ns >>= fun p => external s p.2 >>= fun q => pure (Entry.one (.IMPORT nm_1 p.1 q.2) q.1) := rfl
  rw [step, reads_bind]
  constructor
  · rintro ⟨⟨nm_2, more⟩, h₁, l₁⟩
    obtain ⟨t, rfl, g₁⟩ := (name_reads ok).mp h₁
    obtain ⟨⟨nm, xt⟩, h₂, l₂⟩ := reads_bind.mp l₁
    rw [words_atom, ← reads_pure.mp l₂]
    exact .mk g₁ ((external_iff f ok.2).mp h₂)
  · intro h
    generalize eu : wordsOf ns = us at h
    cases h with
    | mk g₁ g₂ =>
      obtain ⟨t, m, rfl, _, okm, rfl, rfl⟩ := cut_token ok (name_word g₁) eu
      exact ⟨_, (name_reads ok).mpr ⟨t, rfl, g₁⟩, reads_bind.mpr ⟨_, (external_iff f okm).mpr g₂, reads_pure.mpr rfl⟩⟩

/-- The items of an import one behind the other, each in its brackets. -/
inductive ItemsAre (G : List String → Entry → Prop) : List String → List Entry → Prop where
  | nil : ItemsAre G [] []
  | cons {us vs : List String} {e : Entry} {es : List Entry} : G us e → Balanced us → ItemsAre G vs es → ItemsAre G ("(" :: "item" :: (us ++ ")" :: vs)) (e :: es)

theorem itemsOf_step {n : Node} : itemsOf (n :: ns) = match group? "item" [n] with | some (inside, _) => (inside :: (itemsOf ns).1, (itemsOf ns).2) | none => ([], n :: ns) := rfl

/-- What stands in front of an import's type or of its end: items. -/
theorem itemsOf_iff (ok : OkAll ns) {read : List Node → P Entry} {G : List String → Entry → Prop} (reads : ∀ {ns : List Node} {e : Entry}, OkAll ns → (Reads (read ns) e ↔ G (wordsOf ns) e)) {es : List Entry} {vs : List String} (no : ∀ more, vs ≠ "(" :: "item" :: more) :
    (Reads ((itemsOf ns).1.mapM read) es ∧ wordsOf (itemsOf ns).2 = vs) ↔ ∃ us, wordsOf ns = us ++ vs ∧ ItemsAre G us es := by
  induction ns generalizing es with
  | nil =>
    constructor
    · rintro ⟨h, rfl⟩; cases reads_pure.mp h; exact ⟨[], rfl, .nil⟩
    · rintro ⟨us, e, h⟩
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp e.symm
      cases h; exact ⟨reads_pure.mpr rfl, rfl⟩
  | cons n ns ih =>
    rw [itemsOf_step]
    cases hg : group? "item" [n] with
    | none =>
      have here : ∀ more, wordsOf (n :: ns) ≠ "(" :: "item" :: more := by
        intro more e
        have : group? "item" (n :: ns) = none := by rw [group_step, hg]; rfl
        exact (group_none ok (by decide)).mp this ⟨more, e.symm⟩
      constructor
      · rintro ⟨h, rfl⟩; cases reads_pure.mp h; exact ⟨[], rfl, .nil⟩
      · rintro ⟨us, e, h⟩
        cases h with
        | nil => exact ⟨reads_pure.mpr rfl, e⟩
        | cons _ _ _ => exact absurd e (here _)
    | some p =>
      obtain ⟨inside, left⟩ := p
      have one : OkAll [n] := ⟨ok.1, trivial⟩
      obtain ⟨n', e, words, _, oki, _⟩ := group_words one hg
      obtain ⟨rfl, rfl⟩ := List.cons.inj e
      have ew : wordsOf (n :: ns) = "(" :: "item" :: (wordsOf inside ++ ")" :: wordsOf ns) := by show n.words ++ _ = _; rw [words]; simp
      show (Reads ((inside :: (itemsOf ns).1).mapM read) es ∧ wordsOf (itemsOf ns).2 = vs) ↔ _
      rw [List.mapM_cons]
      constructor
      · rintro ⟨h, e⟩
        obtain ⟨e₁, h₁, l₁⟩ := reads_bind.mp h
        obtain ⟨es', h₂, l₂⟩ := reads_bind.mp l₁
        obtain ⟨us, e', g⟩ := (ih ok.2).mp ⟨h₂, e⟩
        rw [ew, e', ← reads_pure.mp l₂]
        exact ⟨"(" :: "item" :: (wordsOf inside ++ ")" :: us), by simp, .cons ((reads oki).mp h₁) (balanced_all _ oki) g⟩
      · rintro ⟨us, e, h⟩
        rw [ew] at e
        cases h with
        | nil => exact absurd e.symm (no _)
        | @cons us' vs' e₁ es' g b h =>
          have e := (List.cons.inj (List.cons.inj (show "(" :: "item" :: (wordsOf inside ++ ")" :: wordsOf ns) = "(" :: "item" :: (us' ++ ")" :: (vs' ++ vs)) by rw [e]; simp)).2).2
          obtain ⟨rfl, e₃⟩ := bracket_cut (balanced_all _ oki) b e
          obtain ⟨h₂, e₂⟩ := (ih ok.2).mpr ⟨vs', e₃, h⟩
          exact ⟨reads_bind.mpr ⟨e₁, (reads oki).mpr g, reads_bind.mpr ⟨es', h₂, reads_pure.mpr rfl⟩⟩, e₂⟩

/-- An item that has only its name, where the type stands behind all of them. -/
inductive NamedIs (nm_1 : Name) (xt : ExternType) : List String → Entry → Prop where
  | mk {w : String} {nm_2 : Name} : Spec.Tname w.toList nm_2 → NamedIs nm_1 xt [w] (Entry.one (.IMPORT nm_1 nm_2 xt) none)

theorem named_iff (ok : OkAll ns) {nm_1 : Name} {xt : ExternType} {e : Entry} : Reads (sharedItem nm_1 xt ns) e ↔ NamedIs nm_1 xt (wordsOf ns) e := by
  have step : sharedItem nm_1 xt ns = Text.name ns >>= fun p => done p.2 >>= fun _ => pure (Entry.one (.IMPORT nm_1 p.1 xt) none) := rfl
  rw [step, reads_bind]
  constructor
  · rintro ⟨⟨nm_2, more⟩, h₁, l₁⟩
    obtain ⟨_, hd, l₂⟩ := reads_bind.mp l₁
    obtain rfl : more = [] := reads_done.mp hd
    obtain ⟨w, e, g⟩ := (name_all ok).mp h₁
    rw [e, ← reads_pure.mp l₂]; exact .mk g
  · intro h
    generalize eu : wordsOf ns = us at h
    cases h with
    | mk g => exact ⟨_, (name_all ok).mpr ⟨_, eu, g⟩, reads_bind.mpr ⟨(), reads_done.mpr rfl, reads_pure.mpr rfl⟩⟩

/-- What is imported: one thing with two names, or several from one module, each with its type or all with one. -/
inductive ImportIs (J : IdCtxt) : List String → List Entry → Prop where
  | one {w : String} {us : List String} {nm_1 : Name} {e : Entry} : Spec.Tname w.toList nm_1 → ItemIs J nm_1 us e → ImportIs J (w :: us) [e]
  | items {w : String} {us : List String} {nm_1 : Name} {es : List Entry} : Spec.Tname w.toList nm_1 → ItemsAre (ItemIs J nm_1) us es → ImportIs J (w :: us) es
  | names {w : String} {us vs : List String} {nm_1 : Name} {xt : ExternType} {es : List Entry} : Spec.Tname w.toList nm_1 → ItemsAre (NamedIs nm_1 xt) us es → ExternalIs J vs none xt → ImportIs J (w :: (us ++ vs)) es

theorem itemIs_first {nm_1 : Name} {e : Entry} (g : ItemIs J nm_1 us e) : ∃ w more, us = w :: more ∧ w ≠ "(" := by obtain ⟨g, _⟩ := g; exact ⟨_, _, rfl, (name_word g).1⟩

theorem itemsAre_first {G : List String → Entry → Prop} (g : ItemsAre G us es) : us = [] ∨ ∃ more, us = "(" :: more := by
  cases g with
  | nil => exact .inl rfl
  | cons _ _ _ => exact .inr ⟨_, rfl⟩

theorem externalIs_first {xt : ExternType} (g : ExternalIs J us name xt) : ∃ more, us = "(" :: more := by obtain ⟨_, _⟩ := g; exact ⟨_, rfl⟩

theorem externalIs_no_item {xt : ExternType} (g : ExternalIs J us name xt) : ∀ more, us ≠ "(" :: "item" :: more := by
  obtain ⟨_, _⟩ := g
  rename_i k _ _ _ _
  intro more e
  exact absurd (List.cons.inj (List.cons.inj e).2).1 (by cases k <;> decide)

/-- An import with one thing has a second name where the others have an item or nothing. -/
theorem compact_iff {n : Node} (ok : OkAll (n :: ns)) : isCompact (n :: ns) = true ↔ wordsOf ns = [] ∨ ∃ more, wordsOf ns = "(" :: more := by
  cases ns with
  | nil => exact ⟨fun _ => .inl rfl, fun _ => rfl⟩
  | cons m ns =>
    cases m with
    | atom t =>
      constructor
      · intro h; cases h
      · rintro (h | ⟨more, h⟩)
        · cases h
        · exact absurd (List.cons.inj (show t.text :: wordsOf ns = "(" :: more from h)).1 ok.2.1.2.1
    | list source inside => exact ⟨fun _ => .inr ⟨_, words_list ..⟩, fun _ => rfl⟩

theorem items_end {G : List String → Entry → Prop} {us : List String} {es : List Entry} (h : ItemsAre G us es) : Balanced us := by
  induction h with
  | nil => exact balanced_nil
  | cons _ b _ ih => have := (balanced_group ((balanced_word (t := "item") (by decide)).append b)).append ih; simpa using this

theorem importing_iff (f : (⟨s, [], []⟩ : Around).Fits J) (ok : OkAll ns) : Reads (importing s ns) es ↔ ImportIs J (wordsOf ns) es := by
  have step : importing s ns = Text.name ns >>= fun p => if isCompact ns then match (itemsOf p.2).2 with
        | [] => (itemsOf p.2).1.mapM (importItem s p.1)
        | n :: more => external s (n :: more) >>= fun q => if q.1.isSome then fail .sharedId n.source else (itemsOf p.2).1.mapM (sharedItem p.1 q.2)
      else importItem s p.1 p.2 >>= fun e => pure [e] := by
    unfold importing
    refine congrArg _ (funext fun p => ?_)
    dsimp only
    split
    · cases (itemsOf p.2).2 with
      | nil => rfl
      | cons n more =>
        show (external s (n :: more) >>= fun q => if q.1.isSome then (fail .sharedId n.source >>= fun (_ : Unit) => (itemsOf p.2).1.mapM (sharedItem p.1 q.2)) else (itemsOf p.2).1.mapM (sharedItem p.1 q.2)) = external s (n :: more) >>= fun q => _
        refine congrArg _ (funext fun q => ?_)
        cases q.1.isSome <;> rfl
    · rfl
  rw [step, reads_bind]
  constructor
  · rintro ⟨⟨nm_1, more⟩, h₁, l₁⟩
    obtain ⟨t, rfl, g₁⟩ := (name_reads ok).mp h₁
    rw [words_atom]
    split at l₁
    · next c =>
      dsimp only at l₁
      cases hb : (itemsOf more).2 with
      | nil =>
        rw [hb] at l₁
        obtain ⟨us, e, g⟩ := (itemsOf_iff ok.2 (fun ok => item_iff (nm_1 := nm_1) f ok) (vs := []) nofun).mp ⟨l₁, by rw [hb]; rfl⟩
        rw [List.append_nil] at e; rw [e]; exact .items g₁ g
      | cons n left =>
        rw [hb] at l₁
        obtain ⟨⟨nm, xt⟩, h₂, l₂⟩ := reads_bind.mp l₁
        have okb : OkAll (n :: left) := by
          rw [← hb]
          have all : ∀ ns : List Node, OkAll ns → OkAll (itemsOf ns).2 := by
            intro ns
            induction ns with
            | nil => intro _; trivial
            | cons n ns ih => intro ok; rw [itemsOf_step]; cases group? "item" [n] with | none => exact ok | some p => exact ih ok.2
          exact all _ ok.2
        have gx := (external_iff f okb).mp h₂
        cases nm with
        | some _ => exact absurd l₂ reads_fail
        | none =>
          obtain ⟨us, e, g⟩ := (itemsOf_iff ok.2 (fun ok => named_iff (nm_1 := nm_1) (xt := xt) ok) (vs := wordsOf (n :: left)) (externalIs_no_item gx)).mp ⟨l₂, by rw [hb]⟩
          rw [e]; exact .names g₁ g gx
    · obtain ⟨e, h₂, l₂⟩ := reads_bind.mp l₁
      rw [← reads_pure.mp l₂]; exact .one g₁ ((item_iff f ok.2).mp h₂)
  · intro h
    generalize eu : wordsOf ns = us at h
    have first {w : String} {us : List String} {nm_1 : Name} (g₁ : Spec.Tname w.toList nm_1) (eu : wordsOf ns = w :: us) : ∃ t m, ns = .atom t :: m ∧ t.text = w ∧ OkAll m ∧ wordsOf m = us ∧ Reads (Text.name ns) (nm_1, m) := by
      obtain ⟨t, m, rfl, _, okm, rfl, e⟩ := cut_token ok (name_word g₁) eu
      exact ⟨t, m, rfl, rfl, okm, e, (name_reads ok).mpr ⟨t, rfl, g₁⟩⟩
    cases h with
    | one g₁ g₂ =>
      obtain ⟨t, m, rfl, _, okm, rfl, h₁⟩ := first g₁ eu
      refine ⟨_, h₁, ?_⟩
      have : isCompact (.atom t :: m) ≠ true := fun c => by
        obtain ⟨w, more, e, no⟩ := itemIs_first g₂
        rcases (compact_iff ok).mp c with h | ⟨_, h⟩ <;> rw [e] at h
        · cases h
        · exact no (List.cons.inj h).1
      rw [ite_eq_right this]
      exact reads_bind.mpr ⟨_, (item_iff f okm).mpr g₂, reads_pure.mpr rfl⟩
    | items g₁ g₂ =>
      obtain ⟨t, m, rfl, _, okm, rfl, h₁⟩ := first g₁ eu
      refine ⟨_, h₁, ?_⟩
      rw [ite_eq_left ((compact_iff ok).mpr (itemsAre_first g₂))]
      obtain ⟨h₂, e₂⟩ := (itemsOf_iff okm (fun ok => item_iff f ok) (vs := []) nofun).mpr ⟨_, (List.append_nil _).symm, g₂⟩
      dsimp only
      rw [no_words e₂]; exact h₂
    | @names w us vs nm_1 xt es g₁ g₂ g₃ =>
      obtain ⟨t, m, rfl, _, okm, e, h₁⟩ := first g₁ eu
      refine ⟨_, h₁, ?_⟩
      have compact : wordsOf m = [] ∨ ∃ more, wordsOf m = "(" :: more := by
        rw [e]
        rcases itemsAre_first g₂ with rfl | ⟨more, rfl⟩
        · obtain ⟨more, rfl⟩ := externalIs_first g₃; exact .inr ⟨more, rfl⟩
        · exact .inr ⟨more ++ vs, rfl⟩
      rw [ite_eq_left ((compact_iff ok).mpr compact)]
      obtain ⟨h₂, e₂⟩ := (itemsOf_iff okm (fun ok => named_iff ok) (externalIs_no_item g₃)).mpr ⟨us, e, g₂⟩
      dsimp only
      cases hb : (itemsOf m).2 with
      | nil => rw [hb] at e₂; obtain ⟨more, rfl⟩ := externalIs_first g₃; cases e₂
      | cons n left =>
        rw [hb] at e₂
        have okb : OkAll (n :: left) := by
          rw [← hb]
          have all : ∀ ns : List Node, OkAll ns → OkAll (itemsOf ns).2 := by
            intro ns
            induction ns with
            | nil => intro _; trivial
            | cons n ns ih => intro ok; rw [itemsOf_step]; cases group? "item" [n] with | none => exact ok | some p => exact ih ok.2
          exact all _ okm
        exact reads_bind.mpr ⟨(none, xt), (external_iff f okb).mpr (by rw [e₂]; exact g₃), h₂⟩

/-! ## Exports, and what a declaration is -/

/-- `Texternidx_`, by the kind. -/
theorem externidx_words {xx : ExternIdx} : Spec.Texternidx_ J us xx ↔ ∃ (k : Extern) (w : String) (x : Idx), us = ["(", k.word, w, ")"] ∧ Indexed J k.space [w] x ∧ xx = k.idx x := by
  constructor
  · intro g
    have one {sp : Space} {bs : List String} {x : Idx} (g : Indexed J sp bs x) : ∃ w, bs = [w] := by obtain ⟨w, e, _⟩ := g.word; exact ⟨w, e⟩
    cases g with
    | TAG g => obtain ⟨w, rfl⟩ := one (sp := .tagidx) g; exact ⟨.tag, w, _, rfl, g, rfl⟩
    | GLOBAL g => obtain ⟨w, rfl⟩ := one (sp := .globalidx) g; exact ⟨.global, w, _, rfl, g, rfl⟩
    | MEM g => obtain ⟨w, rfl⟩ := one (sp := .memidx) g; exact ⟨.memory, w, _, rfl, g, rfl⟩
    | TABLE g => obtain ⟨w, rfl⟩ := one (sp := .tableidx) g; exact ⟨.table, w, _, rfl, g, rfl⟩
    | FUNC g => obtain ⟨w, rfl⟩ := one (sp := .funcidx) g; exact ⟨.func, w, _, rfl, g, rfl⟩
  · rintro ⟨k, w, x, rfl, g, rfl⟩
    cases k with
    | tag => exact Spec.Texternidx_.TAG (bs := [w]) g
    | global => exact Spec.Texternidx_.GLOBAL (bs := [w]) g
    | memory => exact Spec.Texternidx_.MEM (bs := [w]) g
    | table => exact Spec.Texternidx_.TABLE (bs := [w]) g
    | func => exact Spec.Texternidx_.FUNC (bs := [w]) g

/-- What one declaration adds, by its words. Types come with all their names. -/
inductive DeclIs (J : IdCtxt) (s : Scope) (c : Counts) : List String → List Entry → Prop where
  | behind {k : Extern} {us vs : List String} {name : Option Name} {es : List Entry} : IdIs us name → Behind J s c name k vs es → DeclIs J s c ("(" :: k.word :: (us ++ (vs ++ [")"]))) es
  | type {us : List String} {rt : RecType} {names : List (Option Name)} {fields : List (List (Option Name))} : Spec.Trectype_ J us (rt, withTypes names fields) → names.length = fields.length → DeclIs J s c us [{ decl := .TYPE rt, names, fields }]
  | import_ {us : List String} {es : List Entry} : ImportIs J us es → DeclIs J s c ("(" :: "import" :: (us ++ [")"])) es
  | export_ {w : String} {us : List String} {nm : Name} {xx : ExternIdx} : Spec.Tname w.toList nm → Spec.Texternidx_ J us xx → DeclIs J s c ("(" :: "export" :: w :: (us ++ [")"])) [{ decl := .EXPORT nm xx }]
  | start {us : List String} {x : Idx} : Spec.Tfuncidx_ J us x → DeclIs J s c ("(" :: "start" :: (us ++ [")"])) [{ decl := .START x }]
  | data {us vs : List String} {name : Option Name} {bytes : List Byte} : IdIs us name → Spec.Tdatastring vs bytes → DeclIs J s c ("(" :: "data" :: (us ++ (vs ++ [")"]))) [Entry.one (.DATA bytes .PASSIVE) name]
  | dataAt {us vs ws ts : List String} {name : Option Name} {x : Idx} {ex : Expr} {bytes : List Byte} : IdIs us name → Spec.Tmemuse_ J vs x → Spec.Toffsetexpr_ J ws ex → Spec.Tdatastring ts bytes →
      DeclIs J s c ("(" :: "data" :: (us ++ (vs ++ (ws ++ (ts ++ [")"]))))) [Entry.one (.DATA bytes (.ACTIVE x ex)) name]
  | elem {us vs : List String} {name : Option Name} {el : Elem} : IdIs us name → Segment J vs el → DeclIs J s c ("(" :: "elem" :: (us ++ (vs ++ [")"]))) [Entry.one el.toDecl name]

/-- The keyword that a declaration begins with decides which one it is. -/
theorem words_keyword {d : Declaration} : d.words = "(" :: d.word :: (wordsOf d.nodes ++ [")"]) := rfl

theorem calm_offset {e : Expr} (g : Spec.Toffsetexpr_ J us e) : us ≠ [] ∧ NoId us := by
  obtain ⟨w, more, rfl, _⟩ := offset_first g; exact ⟨by simp, noId_bracket⟩

theorem noId_segment {el : Elem} (g : Segment J us el) : NoId us := by
  have list {us : List String} {v : RefType × List Expr} (g : Spec.Telemlist_ J us v) : NoId us := by
    rcases elemlist_first g with ⟨_, rt, rfl, a, b, rfl, h⟩ | ⟨more, rfl⟩
    · exact noId_append (noId_reference h) (ref_one h).2.1
    · exact noId_letter (by decide)
  have use {us : List String} {x : Idx} (g : Spec.Ttableuse_ J us x) : NoId us := by
    rcases tableuse_words.mp g with ⟨_, rfl, _⟩ | ⟨rfl, _⟩
    · exact noId_bracket
    · exact noId_nil
  cases g with
  | passive g => exact list g
  | declare _ => exact noId_letter (by decide)
  | active g g' _ => exact noId_both (use g) (noId_append (calm_offset g').2 (calm_offset g').1)
  | short g' _ => exact noId_append (calm_offset g').2 (calm_offset g').1

theorem noId_data {vs ws ts : List String} {x : Idx} {ex : Expr} (g : Spec.Tmemuse_ J vs x) (g' : Spec.Toffsetexpr_ J ws ex) : NoId (vs ++ (ws ++ ts)) := by
  rcases memuse_words.mp g with ⟨_, rfl, _⟩ | ⟨rfl, _⟩
  · exact noId_append noId_bracket (by simp)
  · rw [List.nil_append]; exact noId_append (calm_offset g').2 (calm_offset g').1

theorem rectype_shape (once : Once J.TYPES) {rt : RecType} {J' : IdCtxt} (g : Spec.Trectype_ J us (rt, J')) : ∃ w inner, us = "(" :: w :: (inner ++ [")"]) ∧ (w = "type" ∨ w = "rec") ∧ Balanced inner := by
  cases g with
  | @mk sts _ bs _ g => exact ⟨"rec", bs, by simp, .inr rfl, list_whole (fun g => typedef_whole once g) g⟩
  | abbrev_typedef g h =>
    obtain ⟨inner, rfl, b⟩ := typedef_words once g
    exact ⟨"type", inner, rfl, .inl rfl, b⟩

/-- Which name stands behind a keyword, and what comes then: `id?` splits them, and the grammar says so. -/
theorem id_cut (ok : OkAll ns) {P : Option Name → List String → Prop} (no : ∀ {name vs}, P name vs → NoId vs) : P (Text.id? ns).1 (wordsOf (Text.id? ns).2) ↔ ∃ us vs name, wordsOf ns = us ++ vs ∧ IdIs us name ∧ P name vs := by
  constructor
  · intro h
    obtain ⟨bs?, same, each, e, _⟩ := id_taken ok
    exact ⟨_, _, _, e, idIs_iff.mpr ⟨bs?, same, each, rfl⟩, h⟩
  · rintro ⟨us, vs, name, e, hi, h⟩
    obtain ⟨rfl, e₂, _⟩ := (id_split ok (no h)).mp ⟨e, hi⟩
    rw [e₂]; exact h

theorem entries_eq {d : Declaration} : entries s c d = match externOf? d.word with
    | some k => behindName s c d.source (Text.id? d.nodes).1 k (Text.id? d.nodes).2
    | none =>
      if d.word = "type" ∨ d.word = "rec" then recursive s d >>= fun p => pure [{ decl := .TYPE p.1, names := d.typeNames, fields := p.2 }]
      else if d.word = "import" then importing s d.nodes
      else if d.word = "export" then exporting ⟨s, [], []⟩ d.nodes >>= fun e => pure [e]
      else if d.word = "start" then Around.index ⟨s, [], []⟩ .funcidx d.nodes >>= fun p => done p.2 >>= fun _ => pure [{ decl := .START p.1 }]
      else if d.word = "data" then dataOf ⟨s, [], []⟩ (Text.id? d.nodes).1 (Text.id? d.nodes).2 >>= fun e => pure [e]
      else if d.word = "elem" then elemOf ⟨s, [], []⟩ (Text.id? d.nodes).1 (Text.id? d.nodes).2 >>= fun e => pure [e]
      else unexpected [.atom ⟨d.word, .word, d.source⟩] := by
  unfold entries Declaration.typeNames; cases externOf? d.word <;> rfl

theorem exporting_iff (f : I.Fits J) (ok : OkAll ns) {e : Entry} : Reads (exporting I ns) e ↔ ∃ w us nm xx, wordsOf ns = w :: us ∧ Spec.Tname w.toList nm ∧ Spec.Texternidx_ J us xx ∧ e = { decl := .EXPORT nm xx } := by
  constructor
  · intro h
    unfold exporting at h
    obtain ⟨⟨nm, more⟩, h₁, l₁⟩ := reads_bind.mp h
    obtain ⟨t, rfl, g₁⟩ := (name_reads ok).mp h₁
    dsimp only at l₁
    split at l₁
    · next source u inside =>
      split at l₁
      · next k hk =>
        obtain ⟨⟨x, left⟩, h₂, l₂⟩ := reads_bind.mp l₁
        obtain ⟨_, hd, l₃⟩ := reads_bind.mp l₂
        obtain rfl : left = [] := reads_done.mp hd
        obtain ⟨v, rfl, g₂⟩ := (aroundIndex_iff f ok.2.1.2).mp h₂
        refine ⟨t.text, _, nm, k.idx x, rfl, g₁, externidx_words.mpr ⟨k, v.text, x, ?_, g₂, rfl⟩, (reads_pure.mp l₃).symm⟩
        rw [words_list, words_atom, words_atom, words_nil, extern_word.mp hk]; rfl
      · exact absurd l₁ reads_unexpected
    · exact absurd l₁ reads_unexpected
  · rintro ⟨w, us, nm, xx, e₁, g₁, g₂, rfl⟩
    obtain ⟨t, m, rfl, _, okm, rfl, e₂⟩ := cut_token ok (name_word g₁) e₁
    obtain ⟨k, v, x, rfl, g, rfl⟩ := externidx_words.mp g₂
    obtain ⟨v', ev, hv⟩ := g.word
    obtain ⟨source, src, inside, rfl, e₃⟩ := group_node (inner := [v]) okm k.letter (balanced_word (by cases ev; exact hv)) e₂
    obtain ⟨u, rfl, rfl, _⟩ := atom_of okm.1.2 e₃
    have step : exporting I (.atom t :: [.list source (.atom ⟨k.word, .word, src⟩ :: [.atom u])]) = Text.name (.atom t :: [.list source (.atom ⟨k.word, .word, src⟩ :: [.atom u])]) >>= fun p => match p.2 with
        | [.list _ (.atom t :: inside)] => match externOf? t.text with
          | some k => I.index k.space inside >>= fun q => done q.2 >>= fun _ => pure { decl := .EXPORT p.1 (k.idx q.1) }
          | none => unexpected [.atom t]
        | nodes => unexpected nodes := rfl
    rw [step]
    refine reads_bind.mpr ⟨_, (name_reads ok).mpr ⟨t, rfl, g₁⟩, ?_⟩
    dsimp only
    rw [extern_word.mpr rfl]
    exact reads_bind.mpr ⟨_, (aroundIndex_iff f okm.1.2).mpr ⟨u, rfl, g⟩, reads_bind.mpr ⟨(), reads_done.mpr rfl, reads_pure.mpr rfl⟩⟩

/-! ## Every declaration -/

theorem data_split {us vs ws ts : List String} {w : String} {xs : List String} (e : "(" :: w :: (xs ++ [")"]) = "(" :: "data" :: (us ++ (vs ++ (ws ++ (ts ++ [")"]))))) : w = "data" ∧ xs = us ++ (vs ++ (ws ++ ts)) := by
  obtain ⟨rfl, e⟩ := List.cons.inj (List.cons.inj e).2
  exact ⟨rfl, List.append_cancel_right (bs := [")"]) (by simpa using e)⟩

theorem words_split {us vs : List String} {w v : String} {xs : List String} (e : "(" :: w :: (xs ++ [")"]) = "(" :: v :: (us ++ (vs ++ [")"]))) : w = v ∧ xs = us ++ vs := by
  obtain ⟨rfl, e⟩ := List.cons.inj (List.cons.inj e).2
  exact ⟨rfl, List.append_cancel_right (bs := [")"]) (by simpa using e)⟩

theorem words_one {us : List String} {w v : String} {xs : List String} (e : "(" :: w :: (xs ++ [")"]) = "(" :: v :: (us ++ [")"])) : w = v ∧ xs = us := by
  have e₁ := List.cons.inj (List.cons.inj e).2
  exact ⟨e₁.1, List.append_cancel_right e₁.2⟩

theorem extern_others : externOf? "type" = none ∧ externOf? "rec" = none ∧ externOf? "import" = none ∧ externOf? "export" = none ∧ externOf? "start" = none ∧ externOf? "data" = none ∧ externOf? "elem" = none := by decide

/-- spec 016 FR2: what a declaration of a text adds to its module is what the grammar derives. -/
theorem entries_iff (f : (⟨s, [], []⟩ : Around).Fits J) {d : Declaration} (ok : OkAll d.nodes) : Reads (entries s c d) es ↔ DeclIs J s c d.words es := by
  have types : s.types = J.TYPES := f.types
  have once : Once J.TYPES := f.once .typeidx
  have okr : OkAll (Text.id? d.nodes).2 := by obtain ⟨_, _, _, _, h⟩ := id_taken ok; exact h
  have bound {α β : Type} {p : P α} {g : α → β} {b : β} : Reads (p >>= fun a => pure (g a)) b ↔ ∃ a, Reads p a ∧ g a = b := by simp only [reads_bind, reads_pure]
  rw [entries_eq, words_keyword]
  cases hk : externOf? d.word with
  | some k =>
    have word := extern_word.mp hk
    dsimp only
    rw [behindName_iff f okr, id_cut ok (P := fun name vs => Behind J s c name k vs es) Behind.noId]
    constructor
    · rintro ⟨us, vs, name, e, hi, h⟩
      rw [e, word, List.append_assoc]; exact .behind hi h
    · intro h
      generalize eu : "(" :: d.word :: (wordsOf d.nodes ++ [")"]) = us at h
      have no {w : String} (e : externOf? w = none) : d.word ≠ w := by rintro rfl; rw [hk] at e; cases e
      obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇⟩ := extern_others
      cases h with
      | @behind k' us vs name es hi h =>
        obtain ⟨e₁, e₂⟩ := words_split eu
        obtain rfl : k = k' := by have := extern_word.mpr e₁; rw [hk] at this; exact Option.some.inj this
        exact ⟨us, vs, name, e₂, hi, h⟩
      | type g _ =>
        obtain ⟨w, inner, rfl, hw, _⟩ := rectype_shape once g
        have := (words_one eu).1
        rcases hw with rfl | rfl
        · exact absurd this (no n₁)
        · exact absurd this (no n₂)
      | import_ _ => exact absurd (words_one eu).1 (no n₃)
      | export_ _ _ => exact absurd (List.cons.inj (List.cons.inj eu).2).1 (no n₄)
      | start _ => exact absurd (words_one eu).1 (no n₅)
      | data _ _ => exact absurd (words_split eu).1 (no n₆)
      | dataAt _ _ _ _ => exact absurd (data_split eu).1 (no n₆)
      | elem _ _ => exact absurd (words_split eu).1 (no n₇)
  | none =>
    dsimp only
    have not_behind {k : Extern} (h : d.word = k.word) : False := by rw [extern_word.mpr h] at hk; cases hk
    by_cases ht : d.word = "type" ∨ d.word = "rec"
    · rw [ite_eq_left ht, bound]
      constructor
      · rintro ⟨⟨rt, fields⟩, h, rfl⟩
        refine .type ((rectype_iff types once ok ht).mpr ⟨fields, h, rfl⟩) ?_
        obtain ⟨_, sts, l, _, _, _, rfl⟩ := reads_recursive.mp h
        simpa [Declaration.typeNames] using l
      · intro h
        generalize eu : "(" :: d.word :: (wordsOf d.nodes ++ [")"]) = us at h
        have no {w : String} (e : w ≠ "type" ∧ w ≠ "rec") : d.word ≠ w := fun h => ht.elim (fun h' => e.1 (h.symm.trans h')) fun h' => e.2 (h.symm.trans h')
        cases h with
        | behind _ _ => exact (not_behind (words_split eu).1).elim
        | @type _ rt names fields g l =>
          subst eu
          obtain ⟨fields', h, e⟩ := (rectype_iff types once ok ht).mp g
          have e₁ : names = d.typeNames := congrArg IdCtxt.TYPES e
          have e₂ : fields = fields' := congrArg IdCtxt.FIELDS e
          subst e₁ e₂
          exact ⟨(rt, fields), h, rfl⟩
        | import_ _ => exact absurd (words_one eu).1 (no (by decide))
        | export_ _ _ => exact absurd (List.cons.inj (List.cons.inj eu).2).1 (no (by decide))
        | start _ => exact absurd (words_one eu).1 (no (by decide))
        | data _ _ => exact absurd (words_split eu).1 (no (by decide))
        | dataAt _ _ _ _ => exact absurd (data_split eu).1 (no (by decide))
        | elem _ _ => exact absurd (words_split eu).1 (no (by decide))
    rw [ite_eq_right ht]
    -- What the other declarations are, by their keyword.
    have is_ {w : String} (hw : d.word = w) (h : DeclIs J s c ("(" :: d.word :: (wordsOf d.nodes ++ [")"])) es) :
        (w = "import" ∧ ImportIs J (wordsOf d.nodes) es) ∨ (w = "export" ∧ ∃ v us nm xx, wordsOf d.nodes = v :: us ∧ Spec.Tname v.toList nm ∧ Spec.Texternidx_ J us xx ∧ es = [{ decl := .EXPORT nm xx }]) ∨
        (w = "start" ∧ ∃ x, Spec.Tfuncidx_ J (wordsOf d.nodes) x ∧ es = [{ decl := .START x }]) ∨
        (w = "data" ∧ ∃ us vs name, wordsOf d.nodes = us ++ vs ∧ IdIs us name ∧ ∃ e, es = [e] ∧ ((∃ bytes, Spec.Tdatastring vs bytes ∧ e = { decl := .DATA bytes .PASSIVE, names := [name] }) ∨
          ∃ us vs' ws x ex bytes, vs = us ++ (vs' ++ ws) ∧ Spec.Tmemuse_ J us x ∧ Spec.Toffsetexpr_ J vs' ex ∧ Spec.Tdatastring ws bytes ∧ e = { decl := .DATA bytes (.ACTIVE x ex), names := [name] })) ∨
        (w = "elem" ∧ ∃ us vs name, wordsOf d.nodes = us ++ vs ∧ IdIs us name ∧ ∃ e, es = [e] ∧ ∃ el, Segment J vs el ∧ e = { decl := el.toDecl, names := [name] }) := by
      subst hw
      generalize eu : "(" :: d.word :: (wordsOf d.nodes ++ [")"]) = us at h
      cases h with
      | behind _ _ => exact (not_behind (words_split eu).1).elim
      | type g _ =>
        obtain ⟨w, inner, rfl, hw, _⟩ := rectype_shape once g
        rw [(words_one eu).1] at ht; exact absurd hw ht
      | import_ g => obtain ⟨e₁, e₂⟩ := words_one eu; exact .inl ⟨e₁, e₂ ▸ g⟩
      | @export_ w us nm xx g g' =>
        obtain ⟨e₁, e₂⟩ := words_one (us := w :: us) (by simpa using eu)
        exact .inr (.inl ⟨e₁, w, us, nm, xx, e₂, g, g', rfl⟩)
      | start g => obtain ⟨e₁, e₂⟩ := words_one eu; exact .inr (.inr (.inl ⟨e₁, _, e₂ ▸ g, rfl⟩))
      | data hi g => obtain ⟨e₁, e₂⟩ := words_split eu; exact .inr (.inr (.inr (.inl ⟨e₁, _, _, _, e₂, hi, _, rfl, .inl ⟨_, g, rfl⟩⟩)))
      | dataAt hi g g' g'' => obtain ⟨e₁, e₂⟩ := data_split eu; exact .inr (.inr (.inr (.inl ⟨e₁, _, _, _, e₂, hi, _, rfl, .inr ⟨_, _, _, _, _, _, rfl, g, g', g'', rfl⟩⟩)))
      | elem hi g => obtain ⟨e₁, e₂⟩ := words_split eu; exact .inr (.inr (.inr (.inr ⟨e₁, _, _, _, e₂, hi, _, rfl, _, g, rfl⟩)))
    by_cases h₁ : d.word = "import"
    · rw [ite_eq_left h₁, importing_iff f ok]
      constructor
      · intro g; rw [h₁]; exact .import_ g
      · intro h; rcases is_ h₁ h with ⟨_, g⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ <;> first | exact g | exact absurd e (by decide)
    rw [ite_eq_right h₁]
    by_cases h₂ : d.word = "export"
    · rw [ite_eq_left h₂, bound]
      constructor
      · rintro ⟨e, h, rfl⟩
        obtain ⟨w, us, nm, xx, ew, g, g', rfl⟩ := (exporting_iff f ok).mp h
        rw [h₂, ew]; exact .export_ g g'
      · intro h
        rcases is_ h₂ h with ⟨e, _⟩ | ⟨_, v, us, nm, xx, ew, g, g', rfl⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩
        · exact absurd e (by decide)
        · exact ⟨_, (exporting_iff f ok).mpr ⟨v, us, nm, xx, ew, g, g', rfl⟩, rfl⟩
        all_goals exact absurd e (by decide)
    rw [ite_eq_right h₂]
    by_cases h₃ : d.word = "start"
    · rw [ite_eq_left h₃, reads_bind]
      constructor
      · rintro ⟨⟨x, more⟩, h, l₁⟩
        obtain ⟨_, hd, l₂⟩ := reads_bind.mp l₁
        obtain rfl : more = [] := reads_done.mp hd
        obtain ⟨n, e, g⟩ := (funcidx_iff f ok).mp h
        rw [h₃, ← reads_pure.mp l₂, e]; exact .start (by simpa [wordsOf] using g)
      · intro h
        rcases is_ h₃ h with ⟨e, _⟩ | ⟨e, _⟩ | ⟨_, x, g, rfl⟩ | ⟨e, _⟩ | ⟨e, _⟩
        · exact absurd e (by decide)
        · exact absurd e (by decide)
        · obtain ⟨n, e, en⟩ := one_node ok (funcidx_whole g) rfl
          exact ⟨(x, []), (funcidx_iff f ok).mpr ⟨n, e, by rw [en]; exact g⟩, reads_bind.mpr ⟨(), reads_done.mpr rfl, reads_pure.mpr rfl⟩⟩
        all_goals exact absurd e (by decide)
    rw [ite_eq_right h₃]
    by_cases h₄ : d.word = "data"
    · rw [ite_eq_left h₄, bound]
      have cut (e : Entry) := id_cut ok (P := fun name vs => (∃ bytes, Spec.Tdatastring vs bytes ∧ e = { decl := .DATA bytes .PASSIVE, names := [name] }) ∨
          ∃ us vs' ws x ex bytes, vs = us ++ (vs' ++ ws) ∧ Spec.Tmemuse_ J us x ∧ Spec.Toffsetexpr_ J vs' ex ∧ Spec.Tdatastring ws bytes ∧ e = { decl := .DATA bytes (.ACTIVE x ex), names := [name] }) (by
        rintro name vs (⟨_, g, _⟩ | ⟨_, _, _, _, _, _, rfl, g, g', _⟩)
        · exact noId_strings g
        · exact noId_data g g')
      constructor
      · rintro ⟨e, h, rfl⟩
        obtain ⟨us, vs, name, ew, hi, h⟩ := (cut e).mp ((dataOf_iff f okr).mp h)
        rw [h₄, ew]
        rcases h with ⟨bytes, g, rfl⟩ | ⟨as, bs, cs, x, ex, bytes, rfl, g, g', g'', rfl⟩
        · rw [List.append_assoc]; exact .data hi g
        · have := DeclIs.dataAt (c := c) (s := s) hi g g' g''
          simpa [Entry.one] using this
      · intro h
        rcases is_ h₄ h with ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨_, us, vs, name, ew, hi, e, rfl, g⟩ | ⟨e, _⟩
        · exact absurd e (by decide)
        · exact absurd e (by decide)
        · exact absurd e (by decide)
        · exact ⟨e, (dataOf_iff f okr).mpr ((cut e).mpr ⟨us, vs, name, ew, hi, g⟩), rfl⟩
        · exact absurd e (by decide)
    rw [ite_eq_right h₄]
    by_cases h₅ : d.word = "elem"
    · rw [ite_eq_left h₅, bound]
      have cut (e : Entry) := id_cut ok (P := fun name vs => ∃ el, Segment J vs el ∧ e = { decl := el.toDecl, names := [name] }) (by rintro name vs ⟨el, g, _⟩; exact noId_segment g)
      constructor
      · rintro ⟨e, h, rfl⟩
        obtain ⟨us, vs, name, ew, hi, el, g, rfl⟩ := (cut e).mp ((elemOf_iff f okr).mp h)
        rw [h₅, ew, List.append_assoc]; exact .elem hi g
      · intro h
        rcases is_ h₅ h with ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨_, us, vs, name, ew, hi, e, rfl, g⟩
        · exact absurd e (by decide)
        · exact absurd e (by decide)
        · exact absurd e (by decide)
        · exact absurd e (by decide)
        · exact ⟨e, (elemOf_iff f okr).mpr ((cut e).mpr ⟨us, vs, name, ew, hi, g⟩), rfl⟩
    rw [ite_eq_right h₅]
    constructor
    · intro h; exact absurd h reads_unexpected
    · intro h
      rcases is_ rfl h with ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩
      · exact absurd e h₁
      · exact absurd e h₂
      · exact absurd e h₃
      · exact absurd e h₄
      · exact absurd e h₅

end Wasm.Text
