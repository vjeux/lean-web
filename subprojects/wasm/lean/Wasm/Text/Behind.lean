import Wasm.Text.Defined

/-!
# What a declaration adds to a module

Behind a name come inline exports, and then an inline import or the definition itself. An export in front of a definition is one of the next index, as the grammar writes it out (spec 016 FR2).
-/

namespace Wasm.Text

variable {I : Around} {J : IdCtxt} {s : Scope} {c : Counts} {source : List Char} {name : Option Name} {ns ms rest : List Node} {us vs : List String} {es : List Entry} {k : Extern}

/-! ## The first words of phrases -/

/-- Words that begin no identifier and no inline export or import. -/
def Calm (us : List String) : Prop := us = [] ∨ (∃ w more, us = w :: more ∧ w ≠ "(" ∧ ∀ nm, ¬Spec.Tid w.toList nm) ∨ ∃ w more, us = "(" :: w :: more ∧ w ≠ "export" ∧ w ≠ "import"

theorem calm_nil : Calm [] := .inl rfl
theorem calm_bracket {w : String} (h : w ≠ "export" ∧ w ≠ "import") : Calm ("(" :: w :: us) := .inr (.inr ⟨w, us, rfl, h⟩)
theorem calm_letter {w : String} (h : (w.toList.head?.any fun c => 'a' ≤ c && c ≤ 'z') = true) : Calm (w :: us) := .inr (.inl ⟨w, us, rfl, by rintro rfl; exact absurd h (by decide), fun _ => letter_no_id h⟩)

theorem Calm.append (h : Calm us) (h' : us = [] → Calm vs) : Calm (us ++ vs) := by
  rcases h with rfl | ⟨w, more, rfl, h⟩ | ⟨w, more, rfl, h⟩
  · exact h' rfl
  · exact .inr (.inl ⟨w, more ++ vs, rfl, h⟩)
  · exact .inr (.inr ⟨w, more ++ vs, rfl, h⟩)

theorem Calm.noId (h : Calm us) : NoId us := by
  rcases h with rfl | ⟨w, more, rfl, _, h⟩ | ⟨w, more, rfl, _⟩
  · exact noId_nil
  · intro _ _ nm e; cases e; exact h nm
  · exact noId_bracket

theorem Calm.no_dots (h : Calm us) : (∀ more, us ≠ "(" :: "export" :: more) ∧ ∀ more, us ≠ "(" :: "import" :: more := by
  rcases h with rfl | ⟨w, m, rfl, h, _⟩ | ⟨w, m, rfl, h⟩
  · exact ⟨nofun, nofun⟩
  · exact ⟨fun more e => h (List.cons.inj e).1, fun more e => h (List.cons.inj e).1⟩
  · exact ⟨fun more e => h.1 (List.cons.inj (List.cons.inj e).2).1, fun more e => h.2 (List.cons.inj (List.cons.inj e).2).1⟩

theorem calm_value {t : ValType} (g : Spec.Tvaltype_ J us t) : Calm us := by
  rcases value_whole g with ⟨w, rfl, h⟩ | ⟨inner, rfl, _⟩
  · exact .inr (.inl ⟨w, [], rfl, h.1, fun _ h' => value_no_id h' g⟩)
  · cases inner with
    | nil => have := value_bracket g; exact absurd this (by decide)
    | cons w inner => obtain rfl : w = "ref" := value_bracket g; exact calm_bracket (by decide)

theorem calm_globaltype {gt : GlobalType} (g : Spec.Tglobaltype_ J us gt) : Calm us := by
  cases g with
  | valtype g => exact calm_value g
  | MUT _ => exact calm_bracket (by decide)

theorem calm_use {u : TypeIdx × IdCtxt} (g : Spec.Ttypeuse_ J us u) : Calm us := by
  have params {us : List String} {ps : List (ValType × Option Name)} (g : Spec.Tparam_.many J us ps) : Calm us := by
    induction g using Spec.Tparam_.many.rec (motive_1 := fun us _ _ => us ≠ [] ∧ Calm us) with
    | mk => exact ⟨by simp, calm_bracket (by decide)⟩
    | nil => exact calm_nil
    | cons _ _ h _ => exact h.2.append fun e => absurd e h.1
    | abbrev_param => exact calm_bracket (by decide)
  have results {us : List String} {ts : List ValType} (g : Spec.Tresult_.many J us ts) : Calm us := by
    induction g using Spec.Tresult_.many.rec (motive_1 := fun us _ _ => us ≠ [] ∧ Calm us) with
    | mk => exact ⟨by simp, calm_bracket (by decide)⟩
    | nil => exact calm_nil
    | cons _ _ h _ => exact h.2.append fun e => absurd e h.1
    | abbrev_result => exact calm_bracket (by decide)
  cases g with
  | abbrev_param _ g g' _ _ _ _ => exact (params g).append fun _ => results g'
  | _ => exact calm_bracket (by decide)

theorem calm_locals {ps : List (ValType × Option Name)} (g : Grouped "local" (Spec.Tvaltype_ J) us ps) : Calm us := by
  rcases locals_first g with rfl | ⟨more, rfl⟩
  · exact calm_nil
  · exact calm_bracket (by decide)

theorem calm_seq (h : IsSeq us) : Calm us := by
  rcases h.begins with rfl | ⟨w, more, rfl, hw⟩ | ⟨w, more, rfl, hw⟩
  · exact calm_nil
  · exact calm_letter (start_letter hw)
  · refine calm_bracket ⟨?_, ?_⟩ <;> (rintro rfl; rw [no_start (by decide)] at hw; cases hw)

theorem calm_expr {e : Expr} (g : Spec.Texpr_ J us e) : Calm us := by obtain ⟨g⟩ := g; exact calm_seq (all_closed g)

theorem calm_limits {lim : Limits} (g : Spec.Tlimits us lim) : us ≠ [] ∧ Calm us := by
  obtain ⟨w, more, rfl, n, h⟩ := limits_first g
  exact ⟨by simp, .inr (.inl ⟨w, more, rfl, (unsigned_word h).1, fun _ => number_no_id h⟩)⟩

theorem calm_address {a : AddrType} (g : Spec.Taddrtype us a) : Calm us := by
  rcases addrtype_words.mp g with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact calm_letter (by decide)
  · exact calm_letter (by decide)
  · exact calm_nil

theorem calm_memtype {mt : MemType} (g : Spec.Tmemtype_ J us mt) : Calm us := by
  cases g with
  | PAGE g g' => exact (calm_address g).append fun _ => (calm_limits g').2
  | PAGE_SHARED g g' => exact ((calm_address g).append fun _ => (calm_limits g').2).append fun e => absurd (List.append_eq_nil_iff.mp e).2 (calm_limits g').1

theorem calm_tabletype {tt : TableType} (g : Spec.Ttabletype_ J us tt) : us ≠ [] ∧ Calm us := by
  cases g with
  | mk g g' _ => exact ⟨fun e => (calm_limits g').1 (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp e).1).2, ((calm_address g).append fun _ => (calm_limits g').2).append fun e => absurd (List.append_eq_nil_iff.mp e).2 (calm_limits g').1⟩

/-! ## Definitions -/

/-- What a definition is, behind its keyword, its name and its inline exports. -/
def DefinedAs (J : IdCtxt) (s : Scope) (c : Counts) (name : Option Name) : Extern → List String → List Entry → Prop
  | .tag, us, es => ∃ jt, Spec.Ttagtype_ J us jt ∧ es = [Entry.one (.TAG jt) name]
  | .global, us, es => ∃ vs ws gt e, us = vs ++ ws ∧ Spec.Tglobaltype_ J vs gt ∧ Spec.Texpr_ J ws e ∧ es = [Entry.one (.GLOBAL gt e) name]
  | .memory, us, es => (∃ mt, Spec.Tmemtype_ J us mt ∧ es = [Entry.one (.MEMORY mt) name]) ∨
      ∃ vs ws a bytes n x, us = vs ++ "(" :: "data" :: (ws ++ [")"]) ∧ Spec.Taddrtype vs a ∧ Spec.Tdatastring ws bytes ∧ n.toNat = (bytes.length + 65535) / 65536 ∧ x.toNat = c.mems ∧ es = dataEntries a bytes n x name
  | .table, us, es => TableIs J c name us es
  | .func, us, es => FuncIs J s name us es

theorem defined_iff (f : (⟨s, [], []⟩ : Around).Fits J) (ok : OkAll ns) : Reads (defined s c source name k ns) es ↔ DefinedAs J s c name k (wordsOf ns) es := by
  cases k with
  | tag => exact tag_iff f ok
  | global => exact global_iff f ok
  | memory => exact memory_iff ok
  | table => exact table_iff f ok
  | func => exact func_iff f ok

/-- What stands behind a name: inline exports, and then an inline import or the definition. -/
inductive Behind (J : IdCtxt) (s : Scope) (c : Counts) (name : Option Name) (k : Extern) : List String → List Entry → Prop where
  | export_ {w : String} {nm : Name} {us : List String} {x : Idx} {es : List Entry} : Spec.Tname w.toList nm → x.toNat = c.of k → Behind J s c name k us es → Behind J s c name k ("(" :: "export" :: w :: ")" :: us) ({ decl := .EXPORT nm (k.idx x) } :: es)
  | import_ {w_1 w_2 : String} {nm_1 nm_2 : Name} {us : List String} {xt : ExternType} : Spec.Tname w_1.toList nm_1 → Spec.Tname w_2.toList nm_2 → External J k us xt →
      Behind J s c name k ("(" :: "import" :: w_1 :: w_2 :: ")" :: us) [Entry.one (.IMPORT nm_1 nm_2 xt) name]
  | define {us : List String} {es : List Entry} : DefinedAs J s c name k us es → Behind J s c name k us es

/-- No definition begins with a name, or as an inline export or import does. -/
theorem defined_calm (g : DefinedAs J s c name k us es) : Calm us := by
  cases k with
  | tag => obtain ⟨_, ⟨g⟩, _⟩ := g; exact calm_use g
  | global => obtain ⟨_, _, _, _, rfl, g, g', _⟩ := g; exact (calm_globaltype g).append fun _ => calm_expr g'
  | memory =>
    rcases g with ⟨_, g, _⟩ | ⟨_, _, _, _, _, _, rfl, g, _⟩
    · exact calm_memtype g
    · exact (calm_address g).append fun _ => calm_bracket (by decide)
  | table =>
    cases g with
    | init g _ _ => exact (calm_tabletype g).2.append fun e => absurd e (calm_tabletype g).1
    | alone g => exact (calm_tabletype g).2
    | elems g g' _ _ _ => exact (calm_address g).append fun _ => (calm_value (.reftype g')).append fun e => absurd e (ref_one g').2.1
  | func =>
    cases g with
    | mk g g' g'' _ _ => exact (calm_use g).append fun _ => (calm_locals g').append fun _ => calm_expr g''

theorem Behind.noId (h : Behind J s c name k us es) : NoId us := by
  cases h with
  | export_ _ _ _ => exact noId_bracket
  | import_ _ _ _ => exact noId_bracket
  | define g => exact (defined_calm g).noId

theorem external_balanced {xt : ExternType} (g : External J k us xt) : Balanced us := by
  cases k with
  | tag => obtain ⟨_, ⟨g⟩, _⟩ := g; exact use_balanced g
  | global => obtain ⟨_, g, _⟩ := g; exact (globaltype_whole g).balanced
  | memory => obtain ⟨_, g, _⟩ := g; cases g with
    | PAGE g g' => exact (address_balanced g).append (limits_balanced g')
    | PAGE_SHARED g g' => exact ((address_balanced g).append (limits_balanced g')).append (balanced_word (by decide))
  | table => obtain ⟨_, g, _⟩ := g; cases g with | mk g g' g'' => exact ((address_balanced g).append (limits_balanced g')).append (ref_one g'').1
  | func => obtain ⟨_, _, g, _⟩ := g; exact use_balanced g

/-! ## Reading it -/

theorem group_step {word : String} {n : Node} : group? word (n :: ns) = (group? word [n]).map fun p => (p.1, ns) := by
  cases n with
  | atom t => rfl
  | list source inside =>
    cases inside with
    | nil => rfl
    | cons m inside =>
      cases m with
      | list _ _ => rfl
      | atom t =>
        show (if t.text = word then some (inside, ns) else none) = (if t.text = word then some (inside, []) else none).map _
        split <;> rfl

theorem behind_nil : behindName s c source name k [] = defined s c source name k [] := rfl

theorem behind_cons {n : Node} : behindName s c source name k (n :: ns) = match group? "export" [n], group? "import" [n] with
    | some (inside, _), _ => Text.name inside >>= fun p => done p.2 >>= fun _ => numbered 32 (c.of k) source >>= fun x => behindName s c source name k ns >>= fun es => pure ({ decl := .EXPORT p.1 (k.idx x) } :: es)
    | none, some (inside, _) => Text.name inside >>= fun p => Text.name p.2 >>= fun q => done q.2 >>= fun _ => externtype s k ns >>= fun xt => pure [Entry.one (.IMPORT p.1 q.1 xt) name]
    | none, none => defined s c source name k (n :: ns) := rfl

theorem name_all (ok : OkAll ns) {nm : Name} : Reads (Text.name ns) (nm, []) ↔ ∃ w, wordsOf ns = [w] ∧ Spec.Tname w.toList nm := by
  rw [name_reads ok]
  constructor
  · rintro ⟨t, rfl, g⟩; exact ⟨t.text, rfl, g⟩
  · rintro ⟨w, e, g⟩
    obtain ⟨t, m, rfl, _, _, rfl, e'⟩ := cut_token ok (name_word g) e
    obtain rfl := no_words e'; exact ⟨t, rfl, g⟩

/-- spec 016 FR2: what stands behind the name of a declaration is read as the grammar has it, with all its inline exports. -/
theorem behindName_iff (f : (⟨s, [], []⟩ : Around).Fits J) (ok : OkAll ns) : Reads (behindName s c source name k ns) es ↔ Behind J s c name k (wordsOf ns) es := by
  have define_ {ns : List Node} (ok : OkAll ns) (no : ∀ word, word = "export" ∨ word = "import" → group? word ns = none) {es : List Entry} : Reads (defined s c source name k ns) es ↔ Behind J s c name k (wordsOf ns) es := by
    rw [defined_iff f ok]
    constructor
    · exact .define
    · intro h
      have none_ {word : String} (h : word = "export" ∨ word = "import") : ∀ more, wordsOf ns ≠ "(" :: word :: more := fun more e =>
        (group_none ok (by rcases h with rfl | rfl <;> decide)).mp (no word h) ⟨more, e.symm⟩
      generalize eu : wordsOf ns = us at h
      cases h with
      | export_ _ _ _ => exact absurd eu (none_ (.inl rfl) _)
      | import_ _ _ _ => exact absurd eu (none_ (.inr rfl) _)
      | define g => exact g
  induction ns generalizing es with
  | nil => rw [behind_nil]; exact define_ (ns := []) trivial fun _ _ => rfl
  | cons n ns ih =>
    have one : OkAll [n] := ⟨ok.1, trivial⟩
    rw [behind_cons]
    cases he : group? "export" [n] with
    | some p =>
      obtain ⟨inside, left⟩ := p
      obtain ⟨n', e, words, _, oki, _⟩ := group_words one he
      obtain ⟨rfl, rfl⟩ := List.cons.inj e
      have ew : wordsOf (n :: ns) = "(" :: "export" :: (wordsOf inside ++ ")" :: wordsOf ns) := by show n.words ++ _ = _; rw [words]; simp
      show Reads (Text.name inside >>= fun p => done p.2 >>= fun _ => numbered 32 (c.of k) source >>= fun x => behindName s c source name k ns >>= fun es => pure ({ decl := .EXPORT p.1 (k.idx x) } :: es)) es ↔ _
      rw [reads_bind, ew]
      constructor
      · rintro ⟨⟨nm, more⟩, h₁, l₁⟩
        obtain ⟨_, hd, l₂⟩ := reads_bind.mp l₁
        obtain rfl : more = [] := reads_done.mp hd
        obtain ⟨x, h₂, l₃⟩ := reads_bind.mp l₂
        obtain ⟨es', h₃, l₄⟩ := reads_bind.mp l₃
        obtain ⟨w, e, g⟩ := (name_all oki).mp h₁
        rw [e, ← reads_pure.mp l₄]
        exact .export_ g (numbered_iff.mp h₂) ((ih ok.2).mp h₃)
      · intro h
        generalize eu : "(" :: "export" :: (wordsOf inside ++ ")" :: wordsOf ns) = us at h
        cases h with
        | @export_ w nm us x es g hx h =>
          obtain ⟨e, rfl⟩ := bracket_cut (balanced_all _ oki) (balanced_word (name_word g)) (show wordsOf inside ++ ")" :: wordsOf ns = [w] ++ ")" :: us from (List.cons.inj (List.cons.inj eu).2).2)
          exact ⟨(nm, []), (name_all oki).mpr ⟨w, e, g⟩, reads_bind.mpr ⟨(), reads_done.mpr rfl, reads_bind.mpr ⟨x, numbered_iff.mpr hx, reads_bind.mpr ⟨es, (ih ok.2).mpr h, reads_pure.mpr rfl⟩⟩⟩⟩
        | import_ _ _ _ => exact absurd (List.cons.inj (List.cons.inj eu).2).1 (by decide)
        | define g => exact absurd eu.symm ((defined_calm g).no_dots.1 _)
    | none =>
      cases hi : group? "import" [n] with
      | some p =>
        obtain ⟨inside, left⟩ := p
        obtain ⟨n', e, words, _, oki, _⟩ := group_words one hi
        obtain ⟨rfl, rfl⟩ := List.cons.inj e
        have ew : wordsOf (n :: ns) = "(" :: "import" :: (wordsOf inside ++ ")" :: wordsOf ns) := by show n.words ++ _ = _; rw [words]; simp
        show Reads (Text.name inside >>= fun p => Text.name p.2 >>= fun q => done q.2 >>= fun _ => externtype s k ns >>= fun xt => pure [Entry.one (.IMPORT p.1 q.1 xt) name]) es ↔ _
        rw [reads_bind, ew]
        constructor
        · rintro ⟨⟨nm_1, more⟩, h₁, l₁⟩
          obtain ⟨t, rfl, g₁⟩ := (name_reads oki).mp h₁
          obtain ⟨⟨nm_2, more'⟩, h₂, l₂⟩ := reads_bind.mp l₁
          obtain ⟨_, hd, l₃⟩ := reads_bind.mp l₂
          obtain rfl : more' = [] := reads_done.mp hd
          obtain ⟨w, e, g₂⟩ := (name_all oki.2).mp h₂
          obtain ⟨xt, h₃, l₄⟩ := reads_bind.mp l₃
          rw [words_atom, e, ← reads_pure.mp l₄]
          exact .import_ g₁ g₂ ((externtype_iff f ok.2).mp h₃)
        · intro h
          generalize eu : "(" :: "import" :: (wordsOf inside ++ ")" :: wordsOf ns) = us at h
          cases h with
          | export_ _ _ _ => exact absurd (List.cons.inj (List.cons.inj eu).2).1 (by decide)
          | @import_ w_1 w_2 nm_1 nm_2 us xt g₁ g₂ g =>
            obtain ⟨e, rfl⟩ := bracket_cut (balanced_all _ oki) ((balanced_word (name_word g₁)).append (balanced_word (name_word g₂))) (show wordsOf inside ++ ")" :: wordsOf ns = ([w_1] ++ [w_2]) ++ ")" :: us from (List.cons.inj (List.cons.inj eu).2).2)
            obtain ⟨t, m, rfl, _, okm, rfl, e'⟩ := cut_token oki (name_word g₁) e
            exact ⟨(nm_1, m), (name_reads oki).mpr ⟨t, rfl, g₁⟩, reads_bind.mpr ⟨(nm_2, []), (name_all okm).mpr ⟨w_2, e', g₂⟩, reads_bind.mpr ⟨(), reads_done.mpr rfl, reads_bind.mpr ⟨xt, (externtype_iff f ok.2).mpr g, reads_pure.mpr rfl⟩⟩⟩⟩
          | define g => exact absurd eu.symm ((defined_calm g).no_dots.2 _)
      | none =>
        refine define_ ok ?_
        rintro word (rfl | rfl)
        · rw [group_step, he]; rfl
        · rw [group_step, hi]; rfl

end Wasm.Text
