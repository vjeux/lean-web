import Wasm.Text.Module

/-!
# What the parser answers is what the text format says

`parse_spec`: the parser gives a module exactly for the texts that the grammars and the chapter's words make one of, and that module (spec 016 FR2).
-/

namespace Wasm.Text

variable {J J' K : IdCtxt} {s : Scope} {c : Counts} {us ws ts x y : List String} {vs : List (Decl × IdCtxt)} {es fs : List Entry} {ds : List Declaration} {m : Module} {ns : List Node} {f : Features}

/-- spec 016 FR2: "a type index is automatically inserted". With these types, in the order in which the uses are expanded, the declarations of a module are read exactly where the grammar derives them, and as the module that it derives. -/
theorem implicit_spec (ok : OkAll ns) : Reads (moduleOf ns) m ↔ ∃ J, Derived J (wordsOf ns) m := ⟨moduleOf_sound ok, fun ⟨_, h⟩ => moduleOf_complete ok h⟩

/-! ## A text has one context -/

theorem decls_unique (f : (⟨s, [], []⟩ : Around).Fits J) (h : DeclsAre J s c us es) (h' : DeclsAre J s c us fs) : es = fs := by
  induction h generalizing fs with
  | nil => exact (decls_empty f h' rfl).symm
  | cons g _ ih => obtain ⟨fs, rfl, h₂⟩ := decls_cut f h' rfl g; rw [ih h₂]

/-- The scope of a context. -/
def scopeFor (J : IdCtxt) : Scope :=
  { types := J.TYPES, tags := J.TAGS, globals := J.GLOBALS, mems := J.MEMS, tables := J.TABLES, funcs := J.FUNCS, datas := J.DATAS, elems := J.ELEMS, fields := J.FIELDS, defs := J.TYPEDEFS.toArray }

theorem scopeFor_fits (calm : Calm' J) (ok : Spec.Idctxt_ok J) : (⟨scopeFor J, [], []⟩ : Around).Fits J := scope_fits calm ok ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl (by simp [scopeFor])

theorem decls_balanced (once : Once J.TYPES) (h : DeclsAre J s c us es) : Balanced us := by
  induction h with
  | nil => exact balanced_nil
  | cons g _ ih => exact (declIs_whole once g).balanced.append ih

/-- spec 016 FR2: declarations have one context and one meaning. -/
theorem context_unique (g : Spec.Tdecldots_ J noNames us vs) (e : J = Spec.concat_idctxt (vs.map (·.2))) (ok : Spec.Idctxt_ok J) {vs' : List (Decl × IdCtxt)} (g' : Spec.Tdecldots_ J' noNames us vs') (e' : J' = Spec.concat_idctxt (vs'.map (·.2))) (ok' : Spec.Idctxt_ok J') :
    J = J' ∧ vs = vs' := by
  have f₁ := scopeFor_fits (calm_of g e) ok
  have f₂ := scopeFor_fits (calm_of g' e') ok'
  obtain ⟨es, rfl, h₁⟩ := decls_back f₁ g {} counted_none
  obtain ⟨fs, rfl, h₂⟩ := decls_back f₂ g' {} counted_none
  have o₁ : Once J.TYPES := f₁.once .typeidx
  have o₂ : Once J'.TYPES := f₂.once .typeidx
  obtain ⟨ns, okn, rfl⟩ := nodes_for (decls_balanced o₁ h₁)
  obtain ⟨ds, hds⟩ := declarations_there (ws := []) okn (by rw [List.append_nil]; exact h₁) o₁
  obtain ⟨okd, words⟩ := declarations_words okn hds
  rw [← words] at h₁ h₂
  have names : slotsOf es = slotsOf fs := (all_names o₁ okd h₁).symm.trans (all_names o₂ okd h₂)
  have e₁ := context_split es
  have e₂ := context_split fs
  rw [List.map_map, show ((·.2) ∘ Entry.value) = (·.context) from rfl] at e e'
  rw [e₁] at e; rw [e₂] at e'
  have same : J.TYPES = J'.TYPES := by rw [e, e', names]
  obtain ⟨rts, r₁, t₁⟩ := all_types (s := scopeFor J) rfl o₁ okd h₁
  obtain ⟨rts', r₂, t₂⟩ := all_types (s := scopeFor J') rfl o₂ okd h₂
  have st : SameTypes (scopeFor J) (scopeFor J') := fun nodes => by show index "type" J.TYPES nodes = index "type" J'.TYPES nodes; rw [same]
  rw [recursive_same st] at r₁
  obtain rfl := reads_same r₁ r₂
  have eJ : J = J' := by rw [e, e', names, t₁, t₂]
  subst eJ
  exact ⟨rfl, by rw [decls_unique f₁ h₁ h₂]⟩

/-! ## The module of the grammar -/

theorem opening_no_decl (h : us = [] ∨ IsDecl us) {more : List String} : us ≠ "(" :: "module" :: more := by
  rintro rfl
  rcases h with h | ⟨w, more', e, hw⟩
  · cases h
  · obtain ⟨rfl, _⟩ := List.cons.inj (List.cons.inj e).2; exact absurd hw (by decide)

/-- spec 016 FR2: `Tmodule` of declarations, with the context that they have. -/
theorem module_iff (g : Spec.Tdecldots_ J noNames us vs) (e : J = Spec.concat_idctxt (vs.map (·.2))) (ok : Spec.Idctxt_ok J) :
    Spec.Tmodule ("(" :: "module" :: (us ++ [")"])) m ↔ Spec.ordered (vs.map (·.1)) = true ∧ (Spec.startsd (vs.map (·.1))).length ≤ 1 ∧ m = moduleWith (vs.map (·.1)) := by
  have starts (ds : List Decl) (h : (Spec.startsd ds).length ≤ 1) : (Spec.startsd ds).head?.toList = Spec.startsd ds := by
    match Spec.startsd ds, h with
    | [], _ => rfl
    | [_], _ => rfl
  constructor
  · intro h
    generalize eu : "(" :: "module" :: (us ++ [")"]) = ts at h
    cases h with
    | abbrev_decldots g' _ => exact absurd eu.symm (opening_no_decl (decls_calm g').2)
    | @mk types imports tags globals mems tables funcs datas elems start? exports Is decls I' bs? name? bs_1 same each len g' e' ok' h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ =>
      have eu : us ++ [")"] = bs?.getD [] ++ bs_1 ++ [")"] := by have := (List.cons.inj (List.cons.inj eu).2).2; simpa using this
      have eu := List.append_cancel_right eu
      -- No identifier stands in front of declarations that begin with a bracket.
      have none_ : bs?.getD [] = [] := by
        rcases option_phrase same each with h | ⟨nm, h⟩
        · exact h
        · generalize bs?.getD [] = ids at eu h
          cases h with
          | nothing g => rfl
          | token _ gid =>
            rcases (decls_calm g).2 with h | ⟨_, _, h, _⟩
            · rw [h] at eu; cases eu
            · rw [h] at eu; exact absurd (List.cons.inj eu).1.symm (id_word gid).1
      rw [none_, List.nil_append] at eu
      subst eu
      have ev : ((List.zip Is decls).map fun (I, decl) => (decl, I)).map (·.1) = decls := by
        rw [List.map_map, show ((·.1) ∘ fun (p : IdCtxt × Decl) => (p.2, p.1)) = (·.2) from rfl]; exact List.map_snd_zip (by omega)
      have ec : ((List.zip Is decls).map fun (I, decl) => (decl, I)).map (·.2) = Is := by
        rw [List.map_map, show ((·.2) ∘ fun (p : IdCtxt × Decl) => (p.2, p.1)) = (·.1) from rfl]; exact List.map_fst_zip (by omega)
      obtain ⟨rfl, rfl⟩ := context_unique g e ok g' (by rw [ec]; exact e') ok'
      rw [ev]
      subst h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₁
      have le : (Spec.startsd decls).length ≤ 1 := by rw [← h₁₀]; cases start? <;> simp
      refine ⟨h₁₂, le, ?_⟩
      have : start? = (Spec.startsd decls).head? := by rw [← h₁₀]; cases start? <;> rfl
      rw [this]; rfl
  · rintro ⟨h₁, h₂, rfl⟩
    have ez : (List.zip (vs.map (·.2)) (vs.map (·.1))).map (fun (I, decl) => (decl, I)) = vs := by
      clear g e h₁ h₂ ok
      induction vs with
      | nil => rfl
      | cons v vs ih => simp only [List.map_cons, List.zip_cons_cons, ih]
    have := Spec.Tmodule.mk (Is := vs.map (·.2)) (decls := vs.map (·.1)) (I' := J) (bs? := none) (name? := none) (bs_1 := us) (start? := (Spec.startsd (vs.map (·.1))).head?) rfl (by simp [zip?]) (by simp) (by rw [ez]; exact g) e ok rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (starts _ h₂) rfl h₁
    exact of_words this (by simp) rfl

/-! ## With the brackets around the declarations -/

/-- What the grammar makes of declarations with the types that are inserted, between the brackets of a module. -/
def Between (us : List String) (m : Module) : Prop := ∃ decls' I vs, Spec.Tdecldots_ I (Spec.concat_idctxt []) decls' vs ∧ I = Spec.concat_idctxt (vs.map (·.2)) ∧ Spec.Idctxt_ok I ∧ Completed I us decls' ∧ Spec.Tmodule ("(" :: "module" :: (decls' ++ [")"])) m

theorem between_iff : Between us m ↔ ∃ J, Derived J us m := by
  constructor
  · rintro ⟨us', J, vs, g, e, ok, hc, hm⟩
    obtain ⟨h₁, h₂, h₃⟩ := (module_iff g e ok).mp hm
    exact ⟨J, us', vs, g, e, ok, hc, h₁, h₂, h₃⟩
  · rintro ⟨J, us', vs, g, e, ok, hc, h₁, h₂, h₃⟩
    exact ⟨us', J, vs, g, e, ok, hc, (module_iff g e ok).mpr ⟨h₁, h₂, h₃⟩⟩

theorem isModule_iff : IsModule ts m ↔ ∃ head decls, (ts = head ++ (decls ++ [")"]) ∧ Opening head decls ∨ head = [] ∧ ts = decls) ∧ Between decls m := by
  constructor
  · rintro ⟨head, decls, decls', I, vs, h, rest⟩; exact ⟨head, decls, h, decls', I, vs, rest⟩
  · rintro ⟨head, decls, h, decls', I, vs, rest⟩; exact ⟨head, decls, decls', I, vs, h, rest⟩

/-- The declarations of a text begin with the keyword of one. -/
theorem between_first (h : Between us m) : us = [] ∨ IsDecl us := by
  obtain ⟨us', J, vs, g, e, ok, ⟨places_, added, hu, _, rfl⟩, _⟩ := h
  have f := scopeFor_fits (calm_of g e) ok
  obtain ⟨es, _, h⟩ := decls_back f g {} counted_none
  cases hu with
  | nil => exact .inl rfl
  | @cons ts rest _ _ d _ =>
    refine .inr ?_
    have use_ : ∃ w more, ts = "(" :: w :: more := by
      cases d with
      | none _ _ => exact ⟨_, _, rfl⟩
      | import_ _ _ _ => exact ⟨_, _, rfl⟩
      | items _ _ => exact ⟨_, _, rfl⟩
      | shared _ _ _ => exact ⟨_, _, rfl⟩
      | function _ _ _ _ _ => exact ⟨_, _, rfl⟩
      | other _ _ => exact ⟨_, _, rfl⟩
    obtain ⟨w, more, rfl⟩ := use_
    refine ⟨w, more ++ rest, rfl, ?_⟩
    have := (decls_calm g).2
    rcases this with h | ⟨v, more', h, hv⟩
    · cases h
    · obtain ⟨rfl, _⟩ := List.cons.inj (List.cons.inj h).2; exact hv

theorem moduleOf_between (ok : OkAll ns) : Reads (moduleOf ns) m ↔ Between (wordsOf ns) m := (implicit_spec ok).trans between_iff.symm

/-- Where a mistake is, it is a mistake, whichever of the two is named. -/
theorem first_mistake {α β : Type} {a : β} {answer : Except Fault α} {g : α → β} : firstMistake ns (answer.map g) = .ok a ↔ ∃ b, answer = .ok b ∧ g b = a := by
  cases answer with
  | ok b =>
    constructor
    · intro h; cases h; exact ⟨b, rfl, rfl⟩
    · rintro ⟨_, h, h'⟩; cases h; cases h'; rfl
  | error e =>
    constructor
    · intro h; cases h
    · rintro ⟨_, h, _⟩; cases h

theorem allUses_balanced {ps : List Place} (h : AllUses us ps) : Balanced us := by
  induction h with
  | nil => exact balanced_nil
  | cons d _ ih => exact (declUses_whole d).balanced.append ih

/-- A module in its brackets, as nodes and as words. -/
theorem moduleIn_iff (ok : OkAll ns) {inside : List Node} : moduleIn? ns = some inside ↔ ∃ source t, ns = [.list source (.atom t :: inside)] ∧ t.text = "module" := by
  constructor
  · intro h
    unfold moduleIn? at h
    split at h
    · next source t inside' =>
      split at h
      · next e => cases h; exact ⟨source, t, rfl, e⟩
      · cases h
    · cases h
  · rintro ⟨source, t, rfl, e⟩; show (if t.text = "module" then some inside else none) = _; rw [ite_eq_left e]

/-- spec 016 FR2: the nodes of a text are a module where the grammar derives one of them, with its brackets or without them. -/
theorem moduleOfAll_iff (ok : OkAll ns) : (∃ name, moduleOfAll ns = .ok (name, m)) ↔ IsModule (wordsOf ns) m := by
  rw [isModule_iff]
  unfold moduleOfAll
  cases hm : moduleIn? ns with
  | some inside =>
    obtain ⟨source, t, rfl, et⟩ := (moduleIn_iff ok).mp hm
    have oki : OkAll inside := ok.1.2
    obtain ⟨x', ex, hx, okx⟩ := id_optional oki
    have words : wordsOf [Node.list source (.atom t :: inside)] = "(" :: "module" :: (wordsOf inside ++ [")"]) := by rw [words_list, words_atom, et, words_nil]; rfl
    dsimp only
    simp only [first_mistake]
    constructor
    · rintro ⟨name, m', hm', e⟩
      cases e
      exact ⟨"(" :: "module" :: x', wordsOf (behindId inside), .inl ⟨by rw [words, ex]; simp, x', rfl, hx⟩, (moduleOf_between okx).mp hm'⟩
    · rintro ⟨head, decls, h, b⟩
      have : wordsOf (behindId inside) = decls := by
        rcases h with ⟨e, y, rfl, hy⟩ | ⟨_, rfl⟩
        · rw [words, ex] at e
          have := List.append_cancel_right (as := x' ++ wordsOf (behindId inside)) (bs := [")"]) (cs := y ++ decls) (by simpa using (List.cons.inj (List.cons.inj e).2).2)
          exact (optional_unique hx hy this).2
        · exact absurd words (by have := opening_no_decl (between_first b) (more := wordsOf inside ++ [")"]); exact this)
      subst this
      exact ⟨_, m, (moduleOf_between okx).mpr b, rfl⟩
  | none =>
    dsimp only
    simp only [first_mistake]
    constructor
    · rintro ⟨name, m', hm', e⟩
      cases e
      exact ⟨[], wordsOf ns, .inr ⟨rfl, rfl⟩, (moduleOf_between ok).mp hm'⟩
    · rintro ⟨head, decls, h, b⟩
      rcases h with ⟨e, y, rfl, hy⟩ | ⟨_, rfl⟩
      · -- Then the nodes are these brackets.
        exfalso
        have bal : Balanced (y ++ decls) := by
          obtain ⟨J, _, _, _, _, _, ⟨_, _, hu, _, _⟩, _⟩ := between_iff.mp b
          exact (id_optional_balanced hy).append (allUses_balanced hu)
        obtain ⟨source, src, inside, rfl, _⟩ := group_node (w := "module") ok (by decide) bal (by rw [e]; simp)
        rw [(moduleIn_iff ok).mpr ⟨source, _, rfl, rfl⟩] at hm; cases hm
      · exact ⟨_, m, (moduleOf_between ok).mpr b, rfl⟩

/-! ## Imports of several things -/

/-- An import that brings several things at once stands among these nodes. -/
theorem compact_found : ((ns.findSome? fun
    | .list source (.atom t :: inside) => if t.text = "import" ∧ isCompact inside then some source else none
    | _ => none).isSome = true) ↔ ∃ source t inside, .list source (.atom t :: inside) ∈ ns ∧ t.text = "import" ∧ isCompact inside = true := by
  rw [List.findSome?_isSome_iff]
  constructor
  · rintro ⟨n, hn, h⟩
    split at h
    · next source t inside =>
      split at h
      · next hc => exact ⟨source, t, inside, hn, hc.1, hc.2⟩
      · cases h
    · cases h
  · rintro ⟨source, t, inside, hn, ht, hc⟩
    exact ⟨_, hn, by dsimp only; rw [ite_eq_left ⟨ht, hc⟩]; rfl⟩

/-- Each node of declarations is one. -/
theorem allUses_each (ok : OkAll ns) {ps : List Place} (h : AllUses (wordsOf ns) ps) : ∀ n ∈ ns, ∃ qs, DeclUses n.words qs := by
  induction ns generalizing ps with
  | nil => exact nofun
  | cons n ns ih =>
    generalize eu : wordsOf (n :: ns) = us at h
    cases h with
    | nil => exact absurd (List.append_eq_nil_iff.mp (show n.words ++ wordsOf ns = [] from eu)).1 (node_is_whole ok.1).some
    | @cons ts rest qs qs' d h =>
      obtain ⟨e₁, e₂⟩ := whole_cut (node_is_whole ok.1) (declUses_whole d) (show n.words ++ wordsOf ns = ts ++ rest from eu)
      intro n' hn
      rcases List.mem_cons.mp hn with rfl | hn
      · exact ⟨qs, e₁ ▸ d⟩
      · exact ih ok.2 (e₂ ▸ h) n' hn

/-- The words behind the first name of an import tell whether a second one is there. -/
theorem import_compact {n' : Node} (ok : n'.Ok) {source : List Char} {t : Token} {inside : List Node} (e : n' = .list source (.atom t :: inside)) (ht : t.text = "import") {qs : List Place} (h : DeclUses n'.words qs) :
    ∃ nm more, wordsOf inside = nm :: more ∧ (isCompact inside = true ↔ (more ++ [")"]).head? ∈ [some "(", some ")"]) := by
  subst e
  have oki : OkAll inside := ok.2
  have words : (Node.list source (.atom t :: inside)).words = "(" :: "import" :: (wordsOf inside ++ [")"]) := by show "(" :: (t.text :: wordsOf inside ++ [")"]) = _; rw [ht]; rfl
  rw [words] at h
  have first : ∃ nm more, wordsOf inside ++ [")"] = nm :: more ∧ IsName nm := by
    generalize eu : "(" :: "import" :: (wordsOf inside ++ [")"]) = us at h
    cases h with
    | none hw _ => have := (List.cons.inj (List.cons.inj eu).2).1; subst this; simp at hw
    | import_ h₁ _ _ => exact ⟨_, _, (List.cons.inj (List.cons.inj eu).2).2, h₁⟩
    | items h₁ _ => exact ⟨_, _, (List.cons.inj (List.cons.inj eu).2).2, h₁⟩
    | shared h₁ _ _ => exact ⟨_, _, (List.cons.inj (List.cons.inj eu).2).2, h₁⟩
    | function hw _ _ _ _ => have := (List.cons.inj (List.cons.inj eu).2).1; subst this; simp at hw
    | other hw _ => have := (List.cons.inj (List.cons.inj eu).2).1; subst this; simp at hw
  obtain ⟨nm, more, e, hn⟩ := first
  cases inside with
  | nil => exact absurd (List.cons.inj e).1.symm hn.word.2
  | cons n rest =>
    cases n with
    | list source' inner => rw [words_list] at e; exact absurd (List.cons.inj e).1.symm hn.word.1
    | atom u =>
      refine ⟨u.text, wordsOf rest, words_atom .., (compact_iff oki).trans ?_⟩
      cases rest with
      | nil => exact ⟨fun _ => by simp [words_nil], fun _ => .inl rfl⟩
      | cons m rest =>
        cases m with
        | atom v =>
          have hv := oki.2.1.2
          rw [words_atom]
          constructor
          · rintro (h | ⟨_, h⟩)
            · cases h
            · exact absurd (List.cons.inj h).1 hv.1
          · intro h
            simp only [List.cons_append, List.head?_cons, List.mem_cons, Option.some.injEq, List.not_mem_nil, or_false] at h
            rcases h with h | h
            · exact absurd h hv.1
            · exact absurd h hv.2
        | list source' inner => rw [words_list]; exact ⟨fun _ => by simp, fun _ => .inr ⟨_, rfl⟩⟩

/-- Among declarations, an import of several things is found by the words alone. `behind` is the end of the module's brackets, or nothing. -/
theorem compact_among (ok : OkAll ns) {ps : List Place} (hu : AllUses (wordsOf ns) ps) {behind : List String} (hb : behind = [] ∨ behind = [")"]) :
    (∃ source t inside, .list source (.atom t :: inside) ∈ ns ∧ t.text = "import" ∧ isCompact inside = true) ↔
      ∃ before nm rest, wordsOf ns ++ behind = before ++ "(" :: "import" :: nm :: rest ∧ Balanced before ∧ rest.head? ∈ [some "(", some ")"] := by
  have each := allUses_each ok hu
  constructor
  · rintro ⟨source, t, inside, hm, ht, hc⟩
    obtain ⟨before, after, rfl⟩ := List.append_of_mem hm
    obtain ⟨okb, okn⟩ := okAll_append.mp ok
    obtain ⟨qs, d⟩ := each _ hm
    obtain ⟨nm, more, e, hh⟩ := import_compact okn.1 rfl ht d
    refine ⟨wordsOf before, nm, more ++ ")" :: (wordsOf after ++ behind), ?_, balanced_all _ okb, ?_⟩
    · rw [wordsOf_append, words_list, words_atom, ht, e]; simp
    · have := hh.mp hc
      cases more with
      | nil => simp
      | cons w more => simpa using this
  · rintro ⟨before, nm, rest, e, bal, hh⟩
    -- What is in front of it is made of whole declarations.
    have cut : ∃ z, wordsOf ns = before ++ z ∧ z ++ behind = "(" :: "import" :: nm :: rest := by
      rcases List.append_eq_append_iff.mp e with ⟨z, e₁, e₂⟩ | ⟨z, e₁, e₂⟩
      · rcases hb with rfl | rfl
        · obtain ⟨rfl, e₃⟩ := List.append_eq_nil_iff.mp e₂.symm; cases e₃
        · cases z with
          | nil => exact absurd (List.cons.inj e₂).1 (by decide)
          | cons w z => have := (List.cons.inj e₂).2; cases z <;> cases this
      · exact ⟨z, e₁, e₂.symm⟩
    obtain ⟨z, e₁, e₂⟩ := cut
    obtain ⟨ms, after, rfl, _, e₃⟩ := nodes_cut ok bal e₁
    cases after with
    | nil =>
      have : z = [] := e₃.symm
      subst this
      rcases hb with rfl | rfl
      · cases e₂
      · exact absurd (List.cons.inj e₂).1 (by decide)
    | cons n after =>
      have hm : n ∈ ms ++ n :: after := List.mem_append_right _ (List.mem_cons_self ..)
      obtain ⟨qs, d⟩ := each n hm
      have okn : n.Ok := (okAll_append.mp ok).2.1
      have e₄ : n.words ++ (wordsOf after ++ behind) = "(" :: "import" :: nm :: rest := by rw [← e₂, ← e₃]; simp [wordsOf]
      cases n with
      | atom t => exact absurd (List.cons.inj e₄).1 okn.2.1
      | list source inside' =>
        have e₅ : wordsOf inside' ++ ")" :: (wordsOf after ++ behind) = "import" :: nm :: rest := by have := (List.cons.inj e₄).2; simpa using this
        cases inside' with
        | nil => exact absurd (List.cons.inj e₅).1 (by decide)
        | cons m inside =>
          cases m with
          | list source' inner => rw [words_list] at e₅; exact absurd (List.cons.inj e₅).1 (by decide)
          | atom t =>
            have ht : t.text = "import" := (List.cons.inj e₅).1
            obtain ⟨nm', more, e₆, hc⟩ := import_compact okn rfl ht d
            have e₇ : more ++ ")" :: (wordsOf after ++ behind) = rest := by
              have := (List.cons.inj e₅).2
              rw [e₆] at this; exact (List.cons.inj this).2
            refine ⟨source, t, inside, hm, ht, hc.mpr ?_⟩
            rw [← e₇] at hh
            cases more with
            | nil => simp
            | cons w more => simpa using hh

/-- The declarations of a text that is a module are its own, with the brackets around them or without. -/
theorem declarations_same {head head' decls decls' : List String} (h : ts = head ++ (decls ++ [")"]) ∧ Opening head decls ∨ head = [] ∧ ts = decls) (h' : ts = head' ++ (decls' ++ [")"]) ∧ Opening head' decls' ∨ head' = [] ∧ ts = decls')
    (first : decls = [] ∨ IsDecl decls) : decls = decls' ∨ ts = decls' ∧ ∃ x, Balanced x ∧ ts = "(" :: "module" :: (x ++ (decls ++ [")"])) := by
  rcases h with ⟨e, x, rfl, hx⟩ | ⟨rfl, rfl⟩
  · rcases h' with ⟨e', y, rfl, hy⟩ | ⟨rfl, rfl⟩
    · refine .inl ?_
      rw [e] at e'
      have := List.append_cancel_right (as := x ++ decls) (bs := [")"]) (cs := y ++ decls') (by simpa using (List.cons.inj (List.cons.inj e').2).2)
      exact (optional_unique hx hy this).2
    · exact .inr ⟨rfl, x, id_optional_balanced hx, by rw [e]; simp⟩
  · rcases h' with ⟨e', y, rfl, hy⟩ | ⟨rfl, rfl⟩
    · exact absurd e' (opening_no_decl first)
    · exact .inl rfl

/-- spec 016 FR2, FR4: in a text that is a module, an import of several things is found where the text has one. -/
theorem compactIn_iff (ok : OkAll ns) (h : IsModule (wordsOf ns) m) : (compactIn? ns).isSome = true ↔ Compact (wordsOf ns) := by
  rw [isModule_iff] at h
  obtain ⟨head, decls, h, b⟩ := h
  have first := between_first b
  obtain ⟨_, _, _, _, _, _, ⟨places_, _, hu, _, _⟩, _⟩ := b
  -- An import can only be among the declarations, since the brackets of the module have another keyword.
  have words : (∃ source t inside, .list source (.atom t :: inside) ∈ (moduleIn? ns).getD ns ∧ t.text = "import" ∧ isCompact inside = true) ↔ ∃ before nm rest, decls ++ [")"] = before ++ "(" :: "import" :: nm :: rest ∧ Balanced before ∧ rest.head? ∈ [some "(", some ")"] := by
    cases hm : moduleIn? ns with
    | some inside =>
      obtain ⟨source, t, rfl, et⟩ := (moduleIn_iff ok).mp hm
      have oki : OkAll inside := ok.1.2
      obtain ⟨x', ex, hx, okx⟩ := id_optional oki
      have ew : wordsOf [Node.list source (.atom t :: inside)] = "(" :: "module" :: (wordsOf inside ++ [")"]) := by rw [words_list, words_atom, et, words_nil]; rfl
      have ed : wordsOf (behindId inside) = decls := by
        rcases h with ⟨e, y, rfl, hy⟩ | ⟨_, rfl⟩
        · rw [ew, ex] at e
          have := List.append_cancel_right (as := x' ++ wordsOf (behindId inside)) (bs := [")"]) (cs := y ++ decls) (by simpa using (List.cons.inj (List.cons.inj e).2).2)
          exact (optional_unique hx hy this).2
        · exact absurd ew (opening_no_decl first)
      rw [← ed] at hu ⊢
      rw [← compact_among okx hu (.inr rfl)]
      -- An identifier in front of them is no import.
      have sub {source : List Char} {t : Token} {ms : List Node} : Node.list source (.atom t :: ms) ∈ inside ↔ Node.list source (.atom t :: ms) ∈ behindId inside := by
        unfold behindId id?
        split
        · simp
        · exact Iff.rfl
      simp only [Option.getD_some, sub]
    | none =>
      have ed : wordsOf ns = decls := by
        rcases h with ⟨e, y, rfl, hy⟩ | ⟨_, h⟩
        · obtain ⟨source, src, inside, rfl, _⟩ := group_node (w := "module") ok (by decide) ((id_optional_balanced hy).append (allUses_balanced hu)) (by rw [e]; simp)
          rw [(moduleIn_iff ok).mpr ⟨source, _, rfl, rfl⟩] at hm; cases hm
        · exact h
      rw [← ed] at hu ⊢
      exact compact_among ok hu (.inr rfl)
  rw [show compactIn? ns = ((moduleIn? ns).getD ns).findSome? (fun | .list source (.atom t :: inside) => if t.text = "import" ∧ isCompact inside then some source else none | _ => none) from rfl, compact_found, words]
  constructor
  · rintro ⟨before, nm, rest, h'⟩; exact ⟨head, decls, before, nm, rest, h, h'⟩
  · rintro ⟨head', decls', before, nm, rest, h', e, hb, hh⟩
    rcases declarations_same h h' first with rfl | ⟨rfl, x, bx, e'⟩
    · exact ⟨before, nm, rest, e, hb, hh⟩
    · -- The brackets of a module are one thing, and no import is in front of them.
      exfalso
      rw [e'] at e
      cases before with
      | nil => exact absurd (List.cons.inj (List.cons.inj e).2).1 (by decide)
      | cons w before =>
        obtain ⟨rfl, e₁⟩ := List.cons.inj e
        obtain ⟨c', e₂⟩ : ∃ c, "(" :: before = ("(" :: (("module" :: (x ++ decls)) ++ [")"])) ++ c := by
          obtain ⟨ms, okm, em⟩ := nodes_for (us := "module" :: (x ++ decls)) ((balanced_word (by decide)).append (bx.append (allUses_balanced hu)))
          have := node_whole (n := .list [] ms) okm (a := "(" :: before) (b := "(" :: "import" :: nm :: rest) (rest := [")"]) hb (by simp) (by show _ = "(" :: (wordsOf ms ++ [")"]) ++ [")"]; rw [em, ← e]; simp)
          rw [show (Node.list [] ms).words = "(" :: (wordsOf ms ++ [")"]) from rfl, em] at this; exact this
        -- So nothing but the last bracket is behind them.
        have e₃ : c' ++ "(" :: "import" :: nm :: rest = [")"] := by
          have := e; rw [e₂, List.append_assoc] at this
          exact (List.append_cancel_left (as := "(" :: (("module" :: (x ++ decls)) ++ [")"])) (by simpa using this)).symm
        have := congrArg List.length e₃; simp at this; omega

/-! ## The parser -/

theorem notWith_iff (ok : OkAll ns) (h : IsModule (wordsOf ns) m) : notWith f ns m = none ↔ f.Allow m ∧ (Compact (wordsOf ns) → f.compactImports = true) ∧ (m.uses .legacyExceptions = true → ¬Compact (wordsOf ns) ∧ m.uses .threads = false ∧ m.uses .wideArithmetic = false) := by
  rw [← Features.missing_iff, ← compactIn_iff ok h]
  unfold notWith
  cases f.missing m with
  | some p => simp
  | none =>
    cases compactIn? ns with
    | some source => cases hc : f.compactImports <;> cases hl : m.uses .legacyExceptions <;> simp
    | none => cases hl : m.uses .legacyExceptions <;> cases ht : m.uses .threads <;> cases hw : m.uses .wideArithmetic <;> simp

/-- The module of these nodes, where nothing is in it that it cannot have. -/
theorem moduleOfNodes_iff : (∃ name, moduleOfNodes ns f = .ok (name, m)) ↔ (∃ name, moduleOfAll ns = .ok (name, m)) ∧ notWith f ns m = none := by
  have step : moduleOfNodes ns f = moduleOfAll ns >>= fun p => match notWith f ns p.2 with
      | some e => .error e
      | none => .ok (p.1, p.2) := rfl
  rw [step]
  cases moduleOfAll ns with
  | error e =>
    constructor
    · rintro ⟨_, h⟩; cases h
    · rintro ⟨⟨_, h⟩, _⟩; cases h
  | ok p =>
    obtain ⟨name, m'⟩ := p
    have step : ((Except.ok (name, m') : Except Fault (Option Name × Module)) >>= fun p => match notWith f ns p.2 with
        | some e => .error e
        | none => .ok (p.1, p.2)) = match notWith f ns m' with
        | some e => .error e
        | none => .ok (name, m') := rfl
    rw [step]
    constructor
    · rintro ⟨name', h⟩
      cases hn : notWith f ns m' with
      | some e => rw [hn] at h; cases h
      | none => rw [hn] at h; cases h; exact ⟨⟨_, rfl⟩, hn⟩
    · rintro ⟨⟨_, h⟩, hn⟩
      cases h
      exact ⟨name, by rw [hn]⟩

theorem parse_nodes {source : String} : parse source f = .ok m ↔ ∃ ns name, nodesOf source.toList = .ok ns ∧ moduleOfNodes ns f = .ok (name, m) := by
  have step : parse source f = match nodesOf source.toList >>= (moduleOfNodes · f) with
      | .ok (_, m) => .ok m
      | .error ⟨why, rest⟩ => .error ⟨why, source.toList.length - rest.length⟩ := rfl
  rw [step]
  cases hn : nodesOf source.toList with
  | error e =>
    constructor
    · intro h; cases h
    · rintro ⟨_, _, h, _⟩; cases h
  | ok ns =>
    show (match moduleOfNodes ns f with
      | .ok (_, m) => .ok m
      | .error ⟨why, rest⟩ => .error ⟨why, source.toList.length - rest.length⟩ : Except Error Module) = .ok m ↔ _
    cases hm : moduleOfNodes ns f with
    | error e =>
      constructor
      · intro h; cases h
      · rintro ⟨_, _, h, h'⟩; cases h; rw [hm] at h'; cases h'
    | ok p =>
      constructor
      · intro h; cases h; exact ⟨ns, p.1, rfl, hm⟩
      · rintro ⟨_, _, h, h'⟩; cases h; rw [hm] at h'; cases h'; rfl

theorem isModule_balanced (h : IsModule ts m) : Balanced ts := by
  rw [isModule_iff] at h
  obtain ⟨head, decls, h, b⟩ := h
  obtain ⟨_, _, _, _, _, _, ⟨_, _, hu, _, _⟩, _⟩ := b
  rcases h with ⟨rfl, x, rfl, hx⟩ | ⟨_, rfl⟩
  · have := group_part (word := "module") (by decide) ((id_optional_balanced hx).append (allUses_balanced hu)); simpa using this
  · exact allUses_balanced hu

/-- spec 016 FR2, FR4: "A text string is a well-formed description of a module if and only if it is generated by the grammar": the parser answers with a module exactly where the grammars and the words of the chapter make one of the text, and with that module. -/
theorem parse_spec {source : String} : parse source f = .ok m ↔ IsText source.toList m f := by
  rw [parse_nodes]
  constructor
  · rintro ⟨ns, name, hn, hm⟩
    -- The nodes are made of the tokens of the text.
    obtain ⟨ht, _, ok⟩ := nodes_read hn
    obtain ⟨h₁, h₂⟩ := moduleOfNodes_iff.mp ⟨name, hm⟩
    have h := (moduleOfAll_iff ok).mp h₁
    exact ⟨wordsOf ns, ht, h, (notWith_iff ok h).mp h₂⟩
  · rintro ⟨ts, ht, h, rest⟩
    obtain ⟨ns, hn, rfl, ok⟩ := nodes_spec.mp ⟨ht, isModule_balanced h⟩
    obtain ⟨name, hm⟩ := moduleOfNodes_iff.mpr ⟨(moduleOfAll_iff ok).mpr h, (notWith_iff ok h).mpr rest⟩
    exact ⟨ns, name, hn, hm⟩

end Wasm.Text
