import Wasm.Text.Several

/-!
# What the grammar derives are the declarations that are read

The other direction of `Several.lean`: each phrase of the grammar for declarations, with what it writes out, is a declaration by its own words (spec 016 FR2).
-/

namespace Wasm.Text

variable {I : Around} {J K : IdCtxt} {s : Scope} {c : Counts} {name : Option Name} {ns : List Node} {us us' vs ws ids : List String} {es fs : List Entry} {k : Extern}

/-! ## The parts that an abbreviation has beside what it writes out -/

/-- A table without an initializer, in the grammar's words, is that of its written-out text. -/
theorem table_back (f : (⟨s, [], []⟩ : Around).Fits J) {v : Table × IdCtxt} (g : Spec.Ttable_ J us v) : ∃ e, (v.1.toDecl, v.2) = e.value ∧ DeclIs J s c us [e] := by
  induction g with
  | mk same each g g' some_ =>
    exact ⟨Entry.one _ _, rfl, of_words (G := fun us es => DeclIs J s c us es) (.behind (k := .table) (idIs_of same each) (.define (.init g g' some_))) (by simp [Extern.word]) rfl⟩
  | @abbrev_table tt ht at_ lim bs? name? bs_1 null? bs_3 v same each g e gh h ih =>
    subst e
    obtain ⟨e, hv, hd⟩ := ih
    have here := DeclIs.behind (s := s) (c := c) (k := .table) (idIs_of' same each) (.define (.init g (null_expr gh) (by simp)))
    have := declIs_unique f hd (of_words (G := fun us es => DeclIs J s c us es) here (by simp [Extern.word]) rfl)
    obtain rfl := (List.cons.inj this).1
    exact ⟨_, hv, of_words (G := fun us es => DeclIs J s c us es) (.behind (k := .table) (idIs_of' same each) (.define (.alone g))) (by simp [Extern.word]) rfl⟩

theorem elem_back (f : (⟨s, [], []⟩ : Around).Fits J) {v : Elem × IdCtxt} (g : Spec.Telem_ J us v) : ∃ e, (v.1.toDecl, v.2) = e.value ∧ DeclIs J s c us [e] := by
  induction g with
  | ELEM_PASSIVE same each g => exact ⟨Entry.one _ _, rfl, of_words (G := fun us es => DeclIs J s c us es) (.elem (idIs_of same each) (.passive g)) (by simp) rfl⟩
  | ELEM_ACTIVE same each g g' g'' => exact ⟨Entry.one _ _, rfl, of_words (G := fun us es => DeclIs J s c us es) (.elem (idIs_of same each) (.active g g' g'')) (by simp) rfl⟩
  | ELEM_DECLARE same each g => exact ⟨Entry.one _ _, rfl, of_words (G := fun us es => DeclIs J s c us es) (.elem (idIs_of same each) (.declare g)) (by simp) rfl⟩
  | @abbrev_elem bs? name? bs_1 expr bs_2 xs v same each g g' h ih =>
    obtain ⟨e, hv, hd⟩ := ih
    have func : Spec.Telemlist_ J ("func" :: bs_2) (.REF none .FUNC, xs.map fun x => [.REF_FUNC x]) := by
      obtain ⟨ns, ok, rfl⟩ := nodes_for (list_whole funcidx_whole g')
      have okn : OkAll (.atom ⟨"func", .word, []⟩ :: ns) := ⟨keyword_node (by decide), ok⟩
      exact (elemlist_words f okn).mpr (.inr ⟨_, ns, xs, rfl, rfl, g', rfl, rfl⟩)
    have here := DeclIs.elem (s := s) (c := c) (idIs_of' same each) (.active (tableuse_words.mpr (.inr ⟨rfl, rfl⟩)) g func)
    have := declIs_unique f hd (of_words (G := fun us es => DeclIs J s c us es) here (by simp) rfl)
    obtain rfl := (List.cons.inj this).1
    exact ⟨_, hv, of_words (G := fun us es => DeclIs J s c us es) (.elem (idIs_of' same each) (.short g g')) (by simp) rfl⟩

/-- Two names one behind the other. -/
theorem two_names {bss : List (List String)} {nms : List Name} (two : bss.length = 2) (same : bss.length = nms.length) (each : ∀ bs nm, (bs, nm) ∈ List.zip bss nms → Lexeme Spec.Tname bs nm) :
    ∃ w_1 w_2 nm_1 nm_2, bss = [[w_1], [w_2]] ∧ Spec.Tname w_1.toList nm_1 ∧ Spec.Tname w_2.toList nm_2 := by
  match bss, nms, two, same with
  | [a, b], [nm_1, nm_2], _, _ =>
    obtain ⟨w_1, rfl, g⟩ := name_lexeme.mp (each a nm_1 (by simp))
    obtain ⟨w_2, rfl, g'⟩ := name_lexeme.mp (each b nm_2 (by simp))
    exact ⟨w_1, w_2, nm_1, nm_2, rfl, g, g'⟩

theorem import_back (f : (⟨s, [], []⟩ : Around).Fits J) {v : Import × IdCtxt} (g : Spec.Timport_ J us v) : ∃ e, (v.1.toDecl, v.2) = e.value ∧ DeclIs J s c us [e] := by
  -- An import inside of what it declares, where the same is written the other way round.
  have inline {k : Extern} {bs? : Option (List String)} {name? : Option Name} {bss : List (List String)} {nms : List Name} {vs ws : List String} {xt : ExternType} {v : Import × IdCtxt} (same : bs?.isSome = name?.isSome) (each : ∀ bs nm, (bs, nm) ∈ zip? bs? name? → Lexeme Spec.Tid bs nm)
      (two : bss.length = 2) (len : bss.length = nms.length) (names : ∀ bs nm, (bs, nm) ∈ List.zip bss nms → Lexeme Spec.Tname bs nm) (g : External J k vs xt) (hw : ws = "(" :: "import" :: (bss.flatten ++ ("(" :: k.word :: (bs?.getD [] ++ (vs ++ [")"])) ++ [")"])))
      (ih : ∃ e, (v.1.toDecl, v.2) = e.value ∧ DeclIs J s c ws [e]) : ∃ e, (v.1.toDecl, v.2) = e.value ∧ DeclIs J s c ("(" :: k.word :: (bs?.getD [] ++ ("(" :: "import" :: (bss.flatten ++ (")" :: vs)) ++ [")"]))) [e] := by
    obtain ⟨w_1, w_2, nm_1, nm_2, rfl, g₁, g₂⟩ := two_names two len names
    obtain ⟨e, hv, hd⟩ := ih
    have here : DeclIs J s c ws [Entry.one (.IMPORT nm_1 nm_2 xt) name?] := hw ▸ .import_ (.one g₁ (.mk g₂ (.mk (idIs_of' same each) g)))
    obtain rfl := (List.cons.inj (declIs_unique f hd here)).1
    exact ⟨_, hv, .behind (idIs_of' same each) (.import_ g₁ g₂ g)⟩
  induction g with
  | mk g g' g'' =>
    obtain ⟨w_1, rfl, g₁⟩ := name_lexeme.mp g
    obtain ⟨w_2, rfl, g₂⟩ := name_lexeme.mp g'
    obtain ⟨name, gx, e⟩ := externtype_words.mp g''
    dsimp only at e; subst e
    exact ⟨Entry.one _ name, rfl, of_words (G := fun us es => DeclIs J s c us es) (.import_ (.one g₁ (.mk g₂ gx))) (by simp) rfl⟩
  | abbrev_tag same each two len names g h ih =>
    obtain ⟨e, hv, hd⟩ := inline (k := .tag) same each two len names ⟨_, g, rfl⟩ (by simp [Extern.word]) ih
    exact ⟨e, hv, of_words hd (by simp [Extern.word]) rfl⟩
  | abbrev_global same each two len names g h ih =>
    obtain ⟨e, hv, hd⟩ := inline (k := .global) same each two len names ⟨_, g, rfl⟩ (by simp [Extern.word]) ih
    exact ⟨e, hv, of_words hd (by simp [Extern.word]) rfl⟩
  | abbrev_memory same each two len names g h ih =>
    obtain ⟨e, hv, hd⟩ := inline (k := .memory) same each two len names ⟨_, g, rfl⟩ (by simp [Extern.word]) ih
    exact ⟨e, hv, of_words hd (by simp [Extern.word]) rfl⟩
  | abbrev_table same each two len names g h ih =>
    obtain ⟨e, hv, hd⟩ := inline (k := .table) same each two len names ⟨_, g, rfl⟩ (by simp [Extern.word]) ih
    exact ⟨e, hv, of_words hd (by simp [Extern.word]) rfl⟩
  | abbrev_func same each two len names g h ih =>
    obtain ⟨e, hv, hd⟩ := inline (k := .func) same each two len names ⟨_, _, g, rfl⟩ (by simp [Extern.word]) ih
    exact ⟨e, hv, of_words hd (by simp [Extern.word]) rfl⟩

/-- The locals of a function, as the grammar counts them. -/
theorem func_back (f : (⟨s, [], []⟩ : Around).Fits J) {v : Func × IdCtxt} (g : Spec.Tfunc_ J us v) : ∃ e, (v.1.toDecl, v.2) = e.value ∧ DeclIs J s c us [e] := by
  cases g with
  | @mk x locss e id? I_1 I_2s I' bs? bs_1 bs_2 bs_3 b same each g₁ len g₂ g₃ hI ok hb some_ =>
    obtain ⟨params, _, e₁⟩ := (typeuse_words f.knows).mp g₁
    subst e₁
    obtain ⟨ps, e₂, g₂'⟩ := (local_grouped (f.once .typeidx)).mp g₂
    -- Both lists are those of the locals.
    have parts : I_2s = ps.map (fun p => (localOf p).2) ∧ locss = ps.map fun p => (localOf p).1 := by
      have h₁ := congrArg (List.map (·.2)) e₂
      have h₂ := congrArg (List.map (·.1)) e₂
      rw [List.map_map, List.map_map] at h₁ h₂
      have l₁ : ((·.2) ∘ fun (p : IdCtxt × List Local) => (p.2, p.1)) = (·.1) := rfl
      have l₂ : ((·.1) ∘ fun (p : IdCtxt × List Local) => (p.2, p.1)) = (·.2) := rfl
      have z₁ : (List.zip I_2s locss).map (·.1) = I_2s := List.map_fst_zip (by omega)
      have z₂ : (List.zip I_2s locss).map (·.2) = locss := List.map_snd_zip (by omega)
      exact ⟨z₁.symm.trans h₁, z₂.symm.trans h₂⟩
    obtain ⟨rfl, rfl⟩ := parts
    rw [locals_context, body_context f] at hI
    subst hI
    have once : Once (params ++ ps.map (·.2)) := by
      cases ok with | mk _ _ _ _ _ _ _ _ h _ _ _ => exact once_iff.mp h
    have hb := (has_functype_iff f).mp hb
    have body : FuncIs J s id? (bs_1 ++ (bs_2 ++ bs_3)) [Entry.one (.FUNC x (ps.map fun p => .LOCAL p.1) e) id?] := .mk g₁ g₂' g₃ once fun h => by
      rcases some_ with h' | h'
      · rw [locals_context] at h'; exact absurd h (concatopt_any.mp h')
      · rw [← hb]; exact h'
    refine ⟨Entry.one _ id?, ?_, of_words (G := fun us es => DeclIs J s c us es) (.behind (k := .func) (idIs_of same each) (.define body)) (by simp [Extern.word]) rfl⟩
    rw [locals_values]; rfl

/-! ## One declaration -/

/-- A single declaration of the grammar is one by its words. -/
theorem decl_back (f : (⟨s, [], []⟩ : Around).Fits J) {v : Decl × IdCtxt} (g : Spec.Tdecl_ J us v) : ∃ e, v = e.value ∧ DeclIs J s c us [e] := by
  have once : Once J.TYPES := f.once .typeidx
  cases g with
  | type g =>
    cases g with
    | @mk qt I' I'' n sts bs g hn hq hI =>
      -- What a recursive type adds to the context are the names of its definitions and of their fields.
      have shape : ∃ names fields, I' = withTypes names fields ∧ names.length = fields.length := by
        obtain ⟨w, inner, e, hw, b⟩ := rectype_shape once g
        obtain ⟨ns, ok, rfl⟩ := nodes_for b
        obtain ⟨fields, h, e'⟩ := (rectype_iff (s := s) (d := ⟨[], w, ns⟩) f.types once ok hw).mp (by rw [show Declaration.words ⟨[], w, ns⟩ = _ from e.symm]; exact g)
        refine ⟨_, fields, e', ?_⟩
        obtain ⟨_, sts, l, _, _, _, rfl⟩ := reads_recursive.mp h
        simpa [Declaration.typeNames] using l
      obtain ⟨names, fields, rfl, l⟩ := shape
      subst hn hI
      subst hq
      refine ⟨{ decl := .TYPE (.REC sts), names, fields }, Prod.ext rfl ?_, .type g l⟩
      apply ctx_ext <;> simp [ctx_append, withTypes, Entry.value, Entry.context, definitions]
  | import_ g => exact import_back f g
  | tag g => cases g with | mk same each g => exact ⟨Entry.one _ _, rfl, of_words (G := fun us es => DeclIs J s c us es) (.behind (k := .tag) (idIs_of same each) (.define ⟨_, g, rfl⟩)) (by simp [Extern.word]) rfl⟩
  | global_ g => cases g with | mk same each g g' => exact ⟨Entry.one _ _, rfl, of_words (G := fun us es => DeclIs J s c us es) (.behind (k := .global) (idIs_of same each) (.define ⟨_, _, _, _, rfl, g, g', rfl⟩)) (by simp [Extern.word]) rfl⟩
  | mem g => cases g with | mk same each g => exact ⟨Entry.one _ _, rfl, of_words (G := fun us es => DeclIs J s c us es) (.behind (k := .memory) (idIs_of same each) (.define (.inl ⟨_, g, rfl⟩))) (by simp [Extern.word]) rfl⟩
  | table g => exact table_back f g
  | func g => exact func_back f g
  | data g =>
    cases g with
    | DATA_PASSIVE same each g => exact ⟨Entry.one _ _, rfl, of_words (G := fun us es => DeclIs J s c us es) (.data (idIs_of same each) g) (by simp) rfl⟩
    | DATA_ACTIVE same each g g' g'' => exact ⟨Entry.one _ _, rfl, of_words (G := fun us es => DeclIs J s c us es) (.dataAt (idIs_of same each) g g' g'') (by simp) rfl⟩
  | elem g => exact elem_back f g
  | start g => cases g with | mk g => exact ⟨{ decl := .START _ }, rfl, of_words (G := fun us es => DeclIs J s c us es) (.start g) (by simp) rfl⟩
  | export_ g =>
    cases g with
    | mk g g' =>
      obtain ⟨w, rfl, gn⟩ := name_lexeme.mp g
      exact ⟨{ decl := .EXPORT _ _ }, rfl, of_words (G := fun us es => DeclIs J s c us es) (.export_ gn g') (by simp) rfl⟩

/-! ## Declarations that stand for several -/

/-- Of declarations one behind the other, the first one and the others. -/
theorem decls_cut (f : (⟨s, [], []⟩ : Around).Fits J) {gs : List Entry} (h : DeclsAre J s c ws gs) (e : ws = us ++ vs) (g : DeclIs J s c us es) : ∃ fs, gs = es ++ fs ∧ DeclsAre J s (es.foldl Counts.add c) vs fs := by
  have once : Once J.TYPES := f.once .typeidx
  cases h with
  | nil => exact absurd (List.append_eq_nil_iff.mp e.symm).1 (declIs_whole once g).some
  | @cons _ us' vs' es' fs' g' h' =>
    obtain ⟨rfl, rfl⟩ := whole_cut (declIs_whole once g') (declIs_whole once g) e
    obtain rfl := declIs_unique f g' g
    exact ⟨fs', rfl, h'⟩

theorem decls_empty (f : (⟨s, [], []⟩ : Around).Fits J) (h : DeclsAre J s c us es) (e : us = []) : es = [] := by
  cases h with
  | nil => rfl
  | cons g _ => exact absurd (List.append_eq_nil_iff.mp e).1 (declIs_whole (f.once .typeidx) g).some

/-- What is one declaration by its brackets is no more than one. -/
theorem decls_one (f : (⟨s, [], []⟩ : Around).Fits J) (h : DeclsAre J s c us es) (w : Whole us) : DeclIs J s c us es := by
  cases h with
  | nil => exact absurd rfl w.some
  | @cons _ us' vs' es' fs' g' h' =>
    obtain ⟨e₁, e₂⟩ := whole_cut (b := us' ++ vs') (x := vs') (y := []) (declIs_whole (f.once .typeidx) g') w (by simp)
    have e₃ := decls_empty f h' e₂
    subst e₂; subst e₃
    simpa using g'

/-- Two declarations and nothing else. -/
theorem decls_two (f : (⟨s, [], []⟩ : Around).Fits J) {gs : List Entry} (h : DeclsAre J s c ws gs) (e : ws = us ++ vs) (g : DeclIs J s c us es) (g' : DeclIs J s (es.foldl Counts.add c) vs fs) : gs = es ++ fs := by
  obtain ⟨hs, e₁, h₁⟩ := decls_cut f h e g
  have one := decls_one f h₁ (declIs_whole (f.once .typeidx) g')
  rw [e₁, declIs_unique f one g']

/-- The values of the grammar come from what is read. -/
theorem values_back {I_1s : List IdCtxt} {decl_1s : List Decl} (l : I_1s.length = decl_1s.length) (e : (List.zip I_1s decl_1s).map (fun (I_1, decl_1) => (decl_1, I_1)) = es.map Entry.value) : I_1s = es.map (·.context) ∧ decl_1s = es.map (·.decl) := by
  have h₁ := congrArg (List.map (·.2)) e
  have h₂ := congrArg (List.map (·.1)) e
  rw [List.map_map, List.map_map] at h₁ h₂
  have l₁ : ((·.2) ∘ fun (p : IdCtxt × Decl) => (p.2, p.1)) = (·.1) := rfl
  have l₂ : ((·.1) ∘ fun (p : IdCtxt × Decl) => (p.2, p.1)) = (·.2) := rfl
  have z₁ : (List.zip I_1s decl_1s).map (·.1) = I_1s := List.map_fst_zip (by omega)
  have z₂ : (List.zip I_1s decl_1s).map (·.2) = decl_1s := List.map_snd_zip (by omega)
  exact ⟨z₁.symm.trans h₁, z₂.symm.trans h₂⟩

/-- What the grammar derives as declarations. -/
def Chained (J : IdCtxt) (s : Scope) (K : IdCtxt) (us : List String) (vs : List (Decl × IdCtxt)) : Prop := ∀ c, Counted c K → ∃ es, vs = es.map Entry.value ∧ DeclsAre J s c us es
/-- And as one of them, which stands for several. -/
def Stands (J : IdCtxt) (s : Scope) (K : IdCtxt) (us : List String) (vs : List (Decl × IdCtxt)) : Prop := ∀ c, Counted c K → ∃ es, vs = es.map Entry.value ∧ DeclIs J s c us es

/-! ## Inline exports -/

theorem exportdots_words (g : Spec.Texportdots us) : ∃ w nm, us = ["(", "export", w, ")"] ∧ Spec.Tname w.toList nm := by
  cases g with | mk g => obtain ⟨w, rfl, g⟩ := name_lexeme.mp g; exact ⟨w, _, rfl, by assumption⟩

theorem importdots_words (g : Spec.Timportdots us) : ∃ w_1 w_2 nm_1 nm_2, us = ["(", "import", w_1, w_2, ")"] ∧ Spec.Tname w_1.toList nm_1 ∧ Spec.Tname w_2.toList nm_2 := by
  cases g with | mk g g' => obtain ⟨w, rfl, h⟩ := name_lexeme.mp g; obtain ⟨w', rfl, h'⟩ := name_lexeme.mp g'; exact ⟨w, w', _, _, rfl, by assumption, by assumption⟩

theorem option_phrase {α : Type} {G : List String → α → Prop} {bs? : Option (List String)} {a? : Option α} (same : bs?.isSome = a?.isSome) (each : ∀ bs a, (bs, a) ∈ zip? bs? a? → G bs a) : bs?.getD [] = [] ∨ ∃ a, G (bs?.getD []) a := by
  cases bs? with
  | none => exact .inl rfl
  | some bs => cases a? with
    | none => cases same
    | some a => exact .inr ⟨a, each bs a (by simp [zip?])⟩

/-- What stands behind an inline export is well nested, and no name. -/
theorem dots_shape (once : Once J.TYPES) (dots : Dots J k us) : Balanced us ∧ NoId us := by
  have exports {bss : List (List String)} (h : ∀ bs ∈ bss, Spec.Texportdots bs) : Balanced bss.flatten ∧ NoId bss.flatten := by
    constructor
    · refine flatten_balanced fun u hu => ?_
      obtain ⟨w, nm, rfl, g⟩ := exportdots_words (h u hu)
      exact .inr ⟨["export", w], rfl, (balanced_word (by decide)).append (balanced_word (name_word g))⟩
    · cases bss with
      | nil => exact noId_nil
      | cons b bss => obtain ⟨w, nm, rfl, g⟩ := exportdots_words (h b (List.mem_cons_self ..)); exact noId_bracket
  have import_ {bs : List String} (h : Spec.Timportdots bs) : Balanced bs ∧ NoId bs := by
    obtain ⟨w_1, w_2, nm_1, nm_2, rfl, g, g'⟩ := importdots_words h
    exact ⟨balanced_group (a := ["import", w_1, w_2]) ((balanced_word (by decide)).append ((balanced_word (name_word g)).append (balanced_word (name_word g')))), noId_bracket⟩
  have join {a b : List String} (h : Balanced a ∧ NoId a) (h' : Balanced b ∧ NoId b) : Balanced (a ++ b) ∧ NoId (a ++ b) := ⟨h.1.append h'.1, noId_both h.2 h'.2⟩
  have address {bs? : Option (List String)} {a? : Option AddrType} (same : bs?.isSome = a?.isSome) (each : ∀ bs a, (bs, a) ∈ zip? bs? a? → Spec.Taddrtype bs a) : Balanced (bs?.getD []) ∧ NoId (bs?.getD []) := by
    rcases option_phrase same each with h | ⟨a, h⟩
    · rw [h]; exact ⟨balanced_nil, noId_nil⟩
    · exact ⟨address_balanced h, noId_address h⟩
  have outer {k : Extern} {us : List String} {xt : ExternType} (h : External J k us xt) : Balanced us ∧ NoId us := ⟨external_balanced h, (calm_external h).noId⟩
  have code {us : List String} {e : Expr} {J : IdCtxt} (h : Spec.Texpr_ J us e) : Balanced us ∧ NoId us := ⟨by obtain ⟨h⟩ := h; exact (all_closed h).closed.balanced, (calm_expr h).noId⟩
  have group {w : String} {us : List String} (hw : w ≠ "(" ∧ w ≠ ")") (h : Balanced us) : Balanced ("(" :: w :: (us ++ [")"])) ∧ NoId ("(" :: w :: (us ++ [")"])) := ⟨group_part hw h, noId_bracket⟩
  have ref {us : List String} {rt : RefType} (h : Spec.Treftype_ J us rt) : Balanced us ∧ NoId us := ⟨(ref_one h).1, noId_reference h⟩
  cases k with
  | tag =>
    cases (show Spec.Texporttagdots_ J us from dots) with
    | tagtype h g => exact join (exports h) (outer (k := .tag) ⟨_, g, rfl⟩)
    | tagtype_2 h i g => exact join (join (exports h) (import_ i)) (outer (k := .tag) ⟨_, g, rfl⟩)
  | global =>
    cases (show Spec.Texportglobaldots_ J us from dots) with
    | expr h g g' => exact join (join (exports h) (outer (k := .global) ⟨_, g, rfl⟩)) (code g')
    | globaltype h i g => exact join (join (exports h) (import_ i)) (outer (k := .global) ⟨_, g, rfl⟩)
  | memory =>
    cases (show Spec.Texportmemdots_ J us from dots) with
    | memtype h g => exact join (exports h) (outer (k := .memory) ⟨_, g, rfl⟩)
    | datastring h same each g => have := join (join (exports h) (address same each)) (group (w := "data") (by decide) (strings_balanced g)); simpa using this
    | memtype_2 h i g => exact join (join (exports h) (import_ i)) (outer (k := .memory) ⟨_, g, rfl⟩)
  | table =>
    cases (show Spec.Texporttabledots_ J us from dots) with
    | expr h g same each =>
      refine join (join (exports h) (outer (k := .table) ⟨_, g, rfl⟩)) ?_
      rcases option_phrase same each with h | ⟨a, h⟩
      · rw [h]; exact ⟨balanced_nil, noId_nil⟩
      · exact code h
    | list h same each g list => have := join (join (join (exports h) (address same each)) (ref g)) (group (w := "elem") (by decide) (list_whole item_whole list)); simpa using this
    | funcidx h same each g _ len each' =>
      have := join (join (join (exports h) (address same each)) (ref g)) (group (w := "elem") (by decide) (flatten_balanced (all_whole (G := Spec.Tfuncidx_ J) funcidx_whole len each')))
      simpa using this
    | tabletype h i g => exact join (join (exports h) (import_ i)) (outer (k := .table) ⟨_, g, rfl⟩)
  | func =>
    cases (show Spec.Texportfuncdots_ J us from dots) with
    | expr h g g' g'' =>
      obtain ⟨ps, _, g'⟩ := (local_grouped once).mp g'
      exact join (join (join (exports h) ⟨use_balanced g, (calm_use g).noId⟩) ⟨grouped_balanced (by decide) value_whole g', (calm_locals g').noId⟩) (code g'')
    | typeuse h i g => exact join (join (exports h) (import_ i)) ⟨use_balanced g, (calm_use g).noId⟩

/-- A declaration of something that can be imported, taken apart. -/
theorem behind_of (f : (⟨s, [], []⟩ : Around).Fits J) (g : DeclIs J s c ws es) (e : ws = "(" :: k.word :: (ids ++ (us ++ [")"]))) (hi : IdIs ids name) (b : Balanced us) (no : NoId us) : Behind J s c name k us es := by
  obtain ⟨ns, ok, ew⟩ := nodes_for ((idIs_balanced hi).append b)
  have read := (entries_iff (d := ⟨[], k.word, ns⟩) (c := c) (es := es) f ok).mpr (by rw [words_keyword, show wordsOf (⟨[], k.word, ns⟩ : Declaration).nodes = ids ++ us from ew, List.append_assoc, ← e]; exact g)
  rw [entries_eq, extern_word.mpr rfl] at read
  dsimp only at read
  obtain ⟨_, _, _, _, okr⟩ := id_taken ok
  have behind := (behindName_iff f okr).mp read
  obtain ⟨e₁, e₂, _⟩ := (id_split ok no).mp ⟨ew, hi⟩
  rw [e₁, ← e₂]; exact behind

/-- An inline export: what it is written out as is the export and then the declaration without it. -/
theorem export_back (f : (⟨s, [], []⟩ : Around).Fits J) {bs? : Option (List String)} {name? : Option Name} {bs_1 bs_2 bs_3 ws : List String} {name_1 : Name} {x : Idx} {vs : List (Decl × IdCtxt)} (same : bs?.isSome = name?.isSome)
    (each : ∀ bs nm, (bs, nm) ∈ zip? bs? name? → Lexeme Spec.Tid bs nm) (gn : Lexeme Spec.Tname bs_1 name_1) (dots : Dots J k bs_2) (gx : Lexeme Spec.Tu32 bs_3 x) (hx : ∀ c, Counted c K → x.toNat = c.of k)
    (hw : ws = ("(" :: "export" :: (bs_1 ++ ("(" :: k.word :: (bs_3 ++ [")"])) ++ [")"])) ++ ("(" :: k.word :: (bs?.getD [] ++ (bs_2 ++ [")"])))) (ih : Chained J s K ws vs) :
    Stands J s K ("(" :: k.word :: (bs?.getD [] ++ ("(" :: "export" :: (bs_1 ++ ")" :: bs_2) ++ [")"]))) vs := by
  intro c hc
  obtain ⟨es, rfl, h⟩ := ih c hc
  obtain ⟨w, rfl, gw⟩ := name_lexeme.mp gn
  have index : Indexed J k.space bs_3 x := indexed_iff.mpr (.u32 gx)
  obtain ⟨wx, rfl, _⟩ := index.word
  have first : DeclIs J s c ("(" :: "export" :: w :: (["(", k.word, wx, ")"] ++ [")"])) [{ decl := .EXPORT name_1 (k.idx x) }] := .export_ gw (externidx_words.mpr ⟨k, wx, x, rfl, index, rfl⟩)
  obtain ⟨fs, rfl, h₁⟩ := decls_cut f h (us := "(" :: "export" :: w :: (["(", k.word, wx, ")"] ++ [")"])) (vs := "(" :: k.word :: (bs?.getD [] ++ (bs_2 ++ [")"]))) (by rw [hw]; simp) first
  have hi := idIs_of' same each
  obtain ⟨b, no⟩ := dots_shape (f.once .typeidx) dots
  have whole : Whole ("(" :: k.word :: (bs?.getD [] ++ (bs_2 ++ [")"]))) := .inr ⟨k.word :: (bs?.getD [] ++ bs_2), by simp, (balanced_word k.noBracket).append ((idIs_balanced hi).append b)⟩
  have behind := behind_of f (decls_one f h₁ whole) rfl hi b no
  exact ⟨_, rfl, .behind hi (.export_ gw (hx c hc) behind)⟩

/-! ## Contents inside of a memory or a table -/

/-- A declaration with something in it, whose written-out text is two declarations: what these say is what the one says. -/
theorem two_back (f : (⟨s, [], []⟩ : Around).Fits J) {us₁ us₂ : List String} {e₁ e₂ : Entry} {vs : List (Decl × IdCtxt)} (ih : Chained J s K ws vs) (hw : ws = us₁ ++ us₂) (g₁ : ∀ c, Counted c K → DeclIs J s c us₁ [e₁]) (g₂ : ∀ c, DeclIs J s c us₂ [e₂])
    (h : ∀ c, Counted c K → DeclIs J s c us [e₁, e₂]) : Stands J s K us vs := by
  intro c hc
  obtain ⟨es, rfl, hd⟩ := ih c hc
  exact ⟨_, rfl, by rw [decls_two f hd hw (g₁ c hc) (g₂ _)]; exact h c hc⟩

theorem Stands.re {vs : List (Decl × IdCtxt)} {us' : List String} (h : Stands J s K us vs) (e : us = us') : Stands J s K us' vs := e ▸ h

/-- An element segment, taken apart. -/
theorem segment_of (f : (⟨s, [], []⟩ : Around).Fits J) (g : DeclIs J s c ws es) (e : ws = "(" :: "elem" :: (us ++ [")"])) (b : Balanced us) (no : NoId us) : ∃ el, Segment J us el := by
  obtain ⟨ns, ok, ew⟩ := nodes_for b
  have read := (entries_iff (d := ⟨[], "elem", ns⟩) (c := c) (es := es) f ok).mpr (by rw [words_keyword, show wordsOf (⟨[], "elem", ns⟩ : Declaration).nodes = us from ew, ← e]; exact g)
  have step : entries s c ⟨[], "elem", ns⟩ = elemOf ⟨s, [], []⟩ (Text.id? ns).1 (Text.id? ns).2 >>= fun e => pure [e] := by rw [entries_eq]; rfl
  rw [step] at read
  obtain ⟨e', read, _⟩ := reads_bind.mp read
  obtain ⟨_, _, _, _, okr⟩ := id_taken ok
  obtain ⟨el, seg, _⟩ := (elemOf_iff f okr).mp read
  obtain ⟨_, e₂, _⟩ := (id_split (us := []) (name := none) ok no).mp ⟨ew, .inl ⟨rfl, rfl⟩⟩
  exact ⟨el, e₂ ▸ seg⟩

theorem offset_whole {e : Expr} (g : Spec.Toffsetexpr_ J us e) : Whole us := within_offset.whole (by decide) g

/-- Of a segment with its table and its place, the elements. -/
theorem elements_of {as ts bs : List String} {el : Elem} {x : Idx} {ex : Expr} (seg : Segment J (("(" :: "table" :: (bs ++ [")"])) ++ (as ++ ts)) el) (gx : Indexed J .tableidx bs x) (ga : Spec.Toffsetexpr_ J as ex) : ∃ v, Spec.Telemlist_ J ts v := by
  obtain ⟨wx, rfl, hx⟩ := gx.word
  have whole : Whole ("(" :: "table" :: ([wx] ++ [")"])) := .inr ⟨["table", wx], rfl, (balanced_word (by decide)).append (balanced_word hx)⟩
  generalize eu : ("(" :: "table" :: ([wx] ++ [")"])) ++ (as ++ ts) = us at seg
  cases seg with
  | passive g =>
    exfalso
    have first : ∃ w more, us = w :: more ∧ (w = "(" → ∃ m, more = "ref" :: m) := by
      rcases elemlist_first g with ⟨_, rt, _, a, b, e, h⟩ | ⟨more, rfl⟩
      · rcases reference_first h with ⟨t, rfl, letter⟩ | ⟨more, rfl⟩
        · exact ⟨t, b, e, by rintro rfl; exact absurd letter (by decide)⟩
        · exact ⟨"(", "ref" :: more ++ b, e, fun _ => ⟨_, rfl⟩⟩
      · exact ⟨_, _, rfl, fun h => absurd h (by decide)⟩
    obtain ⟨w, more, rfl, h⟩ := first
    obtain ⟨rfl, e⟩ := List.cons.inj eu
    obtain ⟨m, rfl⟩ := h rfl
    exact absurd (List.cons.inj e).1 (by decide)
  | declare _ => exact absurd (List.cons.inj eu).1 (by decide)
  | @active us' vs' ws' x' ex' rt es' g g' g'' =>
    rcases tableuse_words.mp g with ⟨bs', rfl, h⟩ | ⟨rfl, _⟩
    · obtain ⟨w', rfl, hw'⟩ := h.word
      have whole' : Whole ("(" :: "table" :: ([w'] ++ [")"])) := .inr ⟨["table", w'], rfl, (balanced_word (by decide)).append (balanced_word hw')⟩
      obtain ⟨_, e⟩ := whole_cut whole whole' eu
      obtain ⟨_, rfl⟩ := whole_cut (offset_whole ga) (offset_whole g') e
      exact ⟨_, g''⟩
    · exact absurd eu.symm (offset_no_group g' (word := "table") (by decide) (by decide))
  | short g _ => exact absurd eu.symm (offset_no_group g (word := "table") (by decide) (by decide))

/-- A list of functions that is written out in such a segment has as many elements as the list, so fewer than 2^32. -/
theorem written_small {rt : RefType} {bss : List (List String)} {xs : List Idx} (g' : Spec.Treftype_ J vs rt) (len : xs.length = bss.length) (each : ∀ x bs, (x, bs) ∈ List.zip xs bss → Spec.Tfuncidx_ J bs x) {v : RefType × List Expr} (g : Spec.Telemlist_ J (vs ++ written_ bss) v) : xs.length < 2 ^ 32 := by
  have wholes : ∀ u ∈ bss.map fun bs => "(" :: "ref.func" :: (bs ++ [")"]), Whole u := by
    intro u hu
    obtain ⟨bs, hb, rfl⟩ := List.mem_map.mp hu
    obtain ⟨x, hx⟩ := mem_zip_of len hb
    obtain ⟨g⟩ := each x bs hx
    obtain ⟨w, rfl, hw⟩ := index_words g
    exact .inr ⟨["ref.func", w], rfl, (balanced_word (by decide)).append (balanced_word hw)⟩
  generalize eu : vs ++ written_ bss = us at g
  cases g with
  | mk g h =>
    obtain ⟨_, e⟩ := whole_cut (value_whole (.reftype g')) (value_whole (.reftype g)) eu
    obtain ⟨same, each', small⟩ := h
    have := wholes_unique wholes (all_whole (G := Spec.Telemexpr_ J) item_whole same.symm fun us b hm => each' b us (mem_zip_swap hm)) e
    have := congrArg List.length this
    rw [List.length_map] at this
    omega
  | abbrev_func _ _ _ =>
    exfalso
    rcases reference_first g' with ⟨t, rfl, _⟩ | ⟨more, rfl⟩
    · obtain ⟨rfl, _⟩ := List.cons.inj eu
      have := short_iff.mpr g'; cases this
    · exact absurd (List.cons.inj eu).1 (by decide)

theorem data_back (f : (⟨s, [], []⟩ : Around).Fits J) {vs : List (Decl × IdCtxt)} {bs? : Option (List String)} {name? : Option Name} {bs_2 bs_3 bs_5 bs_6 ws : List String} {at_ : AddrType} {bytes : List Byte} {n : U64} {x : Idx} (same : bs?.isSome = name?.isSome) (each : ∀ bs nm, (bs, nm) ∈ zip? bs? name? → Lexeme Spec.Tid bs nm) (g : Spec.Taddrtype bs_2 at_)
    (g' : Spec.Tdatastring bs_3 bytes) (hx : x.toNat = K.MEMS.length) (hn : (n.toNat : Int) = Spec.ceilz ((bytes.length : Rat) / ((64 * Spec.Ki : Nat) : Rat))) (gn : Lexeme Spec.Tu64 bs_5 n) (gx : Lexeme Spec.Tu32 bs_6 x)
    (hw : ws = ("(" :: "memory" :: (bs?.getD [] ++ ((bs_2 ++ (bs_5 ++ bs_5)) ++ [")"]))) ++ ("(" :: "data" :: ([] ++ (("(" :: "memory" :: (bs_6 ++ [")"])) ++ (["(", constOf at_, "0", ")"] ++ (bs_3 ++ [")"])))))) (ih : Chained J s K ws vs) :
    Stands J s K ("(" :: "memory" :: (bs?.getD [] ++ ((bs_2 ++ "(" :: "data" :: (bs_3 ++ [")"])) ++ [")"]))) vs := by
  have hi := idIs_of' same each
  have index : Indexed J .memidx bs_6 x := indexed_iff.mpr (.u32 gx)
  refine two_back f (e₁ := Entry.one (.MEMORY (.PAGE at_ ⟨n, some n⟩ none)) name?) (e₂ := Entry.one (.DATA bytes (.ACTIVE x (zero at_))) none) ih hw ?_ ?_ ?_
  · intro c _; exact .behind (k := .memory) hi (.define (.inl ⟨_, .PAGE g (.u64_2 gn gn), rfl⟩))
  · intro c; exact .dataAt (.inl ⟨rfl, rfl⟩) (memuse_words.mpr (.inl ⟨_, rfl, index⟩)) (zero_word at_) g'
  · intro c hc; exact .behind (k := .memory) hi (.define (.inr ⟨_, _, _, _, _, _, rfl, g, g', pages_iff.mp hn, hx.trans hc.mems, rfl⟩))

theorem elem_back' (f : (⟨s, [], []⟩ : Around).Fits J) {vs : List (Decl × IdCtxt)} {bs? : Option (List String)} {name? : Option Name} {bs_1 bs_2 bs_3 bs_5 bs_6 ts ws : List String} {at_ : AddrType} {rt : RefType} {es : List Expr} {n : U64} {x : Idx} (same : bs?.isSome = name?.isSome) (each : ∀ bs nm, (bs, nm) ∈ zip? bs? name? → Lexeme Spec.Tid bs nm)
    (g : Spec.Taddrtype bs_1 at_) (g' : Spec.Treftype_ J bs_2 rt) (inside : InTable J bs_3 es) (list : Spec.Telemlist_ J ts (rt, es)) (hx : x.toNat = K.TABLES.length) (hn : n.toNat = es.length) (gn : Lexeme Spec.Tu64 bs_5 n) (gx : Lexeme Spec.Tu32 bs_6 x)
    (hw : ws = ("(" :: "table" :: (bs?.getD [] ++ ((bs_1 ++ (bs_5 ++ bs_5) ++ bs_2) ++ [")"]))) ++ ("(" :: "elem" :: ([] ++ ((("(" :: "table" :: (bs_6 ++ [")"])) ++ (["(", constOf at_, "0", ")"] ++ ts)) ++ [")"])))) (ih : Chained J s K ws vs) :
    Stands J s K ("(" :: "table" :: (bs?.getD [] ++ ((bs_1 ++ (bs_2 ++ "(" :: "elem" :: (bs_3 ++ [")"]))) ++ [")"]))) vs := by
  have hi := idIs_of' same each
  have index : Indexed J .tableidx bs_6 x := indexed_iff.mpr (.u32 gx)
  refine two_back f (e₁ := Entry.one (.TABLE (.mk at_ ⟨n, some n⟩ rt) [.REF_NULL rt.heaptype]) name?) (e₂ := Entry.one (.ELEM rt es (.ACTIVE x (zero at_))) none) ih hw ?_ ?_ ?_
  · intro c _; exact .behind (k := .table) hi (.define (.alone (.mk g (.u64_2 gn gn) g')))
  · intro c; exact .elem (.inl ⟨rfl, rfl⟩) (.active (tableuse_words.mpr (.inl ⟨_, rfl, index⟩)) (zero_word at_) list)
  · intro c hc; exact .behind (k := .table) hi (.define (.elems g g' inside hn (hx.trans hc.tables)))

theorem written_items {xs : List Idx} {bss : List (List String)} (len : xs.length = bss.length) (each : ∀ x bs, (x, bs) ∈ List.zip xs bss → Spec.Tfuncidx_ J bs x) (small : xs.length < 2 ^ 32) : Spec.Tlist (Spec.Telemexpr_ J) (written_ bss) (xs.map fun x => [.REF_FUNC x]) := by
  refine .mk (bss := bss.map fun bs => "(" :: "ref.func" :: (bs ++ [")"])) (by simpa using len) ?_ (by simpa using small)
  intro e bs hm
  obtain ⟨i, hi, e'⟩ := List.mem_iff_getElem.mp hm
  have hi' : i < (List.zip (xs.map fun x => [Instr.REF_FUNC x]) (bss.map fun bs => "(" :: "ref.func" :: (bs ++ [")"]))).length := hi
  rw [List.length_zip, List.length_map, List.length_map] at hi'
  have e' : [Instr.REF_FUNC xs[i]] = e ∧ "(" :: "ref.func" :: (bss[i] ++ [")"]) = bs := by simpa using e'
  rw [← e'.1, ← e'.2]
  exact func_item (each _ _ (List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩))

theorem funcs_back (f : (⟨s, [], []⟩ : Around).Fits J) {vs : List (Decl × IdCtxt)} {bs? : Option (List String)} {name? : Option Name} {bs_1 bs_2 bs_5 bs_6 ws : List String} {bss : List (List String)} {ys : List Idx} {at_ : AddrType} {rt : RefType} {n : U64} {x : Idx} (same : bs?.isSome = name?.isSome) (each : ∀ bs nm, (bs, nm) ∈ zip? bs? name? → Lexeme Spec.Tid bs nm)
    (g : Spec.Taddrtype bs_1 at_) (g' : Spec.Treftype_ J bs_2 rt) (some_ : ys ≠ []) (len : ys.length = bss.length) (each' : ∀ x bs, (x, bs) ∈ List.zip ys bss → Spec.Tfuncidx_ J bs x) (hx : x.toNat = K.TABLES.length) (hn : n.toNat = ys.length) (gn : Lexeme Spec.Tu64 bs_5 n) (gx : Lexeme Spec.Tu32 bs_6 x)
    (hw : ws = ("(" :: "table" :: (bs?.getD [] ++ ((bs_1 ++ (bs_5 ++ bs_5) ++ bs_2) ++ [")"]))) ++ ("(" :: "elem" :: ([] ++ ((("(" :: "table" :: (bs_6 ++ [")"])) ++ (["(", constOf at_, "0", ")"] ++ (bs_2 ++ written_ bss))) ++ [")"])))) (ih : Chained J s K ws vs) :
    Stands J s K ("(" :: "table" :: (bs?.getD [] ++ ((bs_1 ++ (bs_2 ++ "(" :: "elem" :: (bss.flatten ++ [")"]))) ++ [")"]))) vs := by
  intro c hc
  have index : Indexed J .tableidx bs_6 x := indexed_iff.mpr (.u32 gx)
  have small : ys.length < 2 ^ 32 := by
    obtain ⟨es, _, h⟩ := ih c hc
    have first : DeclIs J s c ("(" :: "table" :: (bs?.getD [] ++ ((bs_1 ++ (bs_5 ++ bs_5) ++ bs_2) ++ [")"]))) [Entry.one (.TABLE (.mk at_ ⟨n, some n⟩ rt) [.REF_NULL rt.heaptype]) name?] := .behind (k := .table) (idIs_of' same each) (.define (.alone (.mk g (.u64_2 gn gn) g')))
    obtain ⟨fs, _, h⟩ := decls_cut f h hw first
    have bw : Balanced (written_ bss) := flatten_balanced fun u hu => by
      obtain ⟨bs, hb, rfl⟩ := List.mem_map.mp hu
      obtain ⟨x, hx⟩ := mem_zip_of len hb
      exact .inr ⟨"ref.func" :: bs, by simp, (balanced_word (by decide)).append (funcidx_whole (each' x bs hx)).balanced⟩
    obtain ⟨wx, rfl, hwx⟩ := index.word
    have inner : Balanced (("(" :: "table" :: ([wx] ++ [")"])) ++ (["(", constOf at_, "0", ")"] ++ (bs_2 ++ written_ bss))) :=
      (group_part (by decide) (balanced_word hwx)).append ((offset_balanced (zero_word (J := J) at_)).append ((ref_one g').1.append bw))
    have whole : Whole ("(" :: "elem" :: ([] ++ ((("(" :: "table" :: ([wx] ++ [")"])) ++ (["(", constOf at_, "0", ")"] ++ (bs_2 ++ written_ bss))) ++ [")"]))) := .inr ⟨"elem" :: (("(" :: "table" :: ([wx] ++ [")"])) ++ (["(", constOf at_, "0", ")"] ++ (bs_2 ++ written_ bss))), by simp, (balanced_word (t := "elem") (by decide)).append inner⟩
    obtain ⟨el, seg⟩ := segment_of f (decls_one f h whole) rfl inner noId_bracket
    obtain ⟨v, list⟩ := elements_of seg index (zero_word at_)
    exact written_small g' len each' list
  have inside : InTable J bss.flatten (ys.map fun x => [.REF_FUNC x]) := by
    refine .inr ⟨?_, ys, .mk len each' small, rfl⟩
    intro e
    cases bss with
    | nil => exact some_ (List.length_eq_zero_iff.mp len)
    | cons b bss =>
      obtain ⟨y, hy⟩ := mem_zip_of len (List.mem_cons_self ..)
      exact (funcidx_whole (each' y b hy)).some (List.append_eq_nil_iff.mp e).1
  exact elem_back' f same each g g' inside (.mk g' (written_items len each' small)) hx (by simpa using hn) gn gx hw ih c hc

/-! ## Imports of several things -/

/-- Items, whose imports are written out one by one. -/
theorem items_back (f : (⟨s, [], []⟩ : Around).Fits J) {w : String} {nm_1 : Name} (gw : Spec.Tname w.toList nm_1) {nms : List Name} {as bs : List (List String)} {xs : List (ExternType × IdCtxt)} (l₁ : nms.length = as.length) (l₂ : nms.length = bs.length) (l₃ : nms.length = xs.length)
    (h₁ : ∀ nm a, (nm, a) ∈ List.zip nms as → Lexeme Spec.Tname a nm) (h₂ : ∀ b v, (b, v) ∈ List.zip bs xs → Spec.Texterntype_ J b v) {c : Counts} {es : List Entry} (h : DeclsAre J s c ((List.zip as bs).map fun (a, b) => ["(", "import"] ++ [w] ++ a ++ b ++ [")"]).flatten es) :
    ItemsAre (ItemIs J nm_1) ((List.zip as bs).map fun (a, b) => ["(", "item"] ++ a ++ b ++ [")"]).flatten es := by
  induction nms generalizing as bs xs c es with
  | nil =>
    obtain rfl := List.length_eq_zero_iff.mp l₁.symm
    obtain rfl := decls_empty f h rfl
    exact .nil
  | cons nm nms ih =>
    cases as with
    | nil => cases l₁
    | cons a as => cases bs with
      | nil => cases l₂
      | cons b bs => cases xs with
        | nil => cases l₃
        | cons v xs =>
          obtain ⟨w_2, rfl, g₂⟩ := name_lexeme.mp (h₁ nm a (List.mem_cons_self ..))
          obtain ⟨name, gx, _⟩ := externtype_words.mp (h₂ b v (List.mem_cons_self ..))
          have item : ItemIs J nm_1 (w_2 :: b) (Entry.one (.IMPORT nm_1 nm v.1) name) := .mk g₂ gx
          have first : DeclIs J s c ("(" :: "import" :: ((w :: w_2 :: b) ++ [")"])) [Entry.one (.IMPORT nm_1 nm v.1) name] := .import_ (.one gw item)
          obtain ⟨fs, rfl, h'⟩ := decls_cut f h (vs := ((List.zip as bs).map fun (a, b) => ["(", "import"] ++ [w] ++ a ++ b ++ [")"]).flatten) (by simp) first
          have rest := ih (Nat.succ.inj l₁) (Nat.succ.inj l₂) (Nat.succ.inj l₃) (fun nm a hm => h₁ nm a (List.mem_cons_of_mem _ hm)) (fun b v hm => h₂ b v (List.mem_cons_of_mem _ hm)) h'
          exact of_words (.cons item ((balanced_word (name_word g₂)).append (externalIs_whole gx).balanced) rest) (by simp) rfl

theorem names_back (f : (⟨s, [], []⟩ : Around).Fits J) {w : String} {nm_1 : Name} (gw : Spec.Tname w.toList nm_1) {nms : List Name} {as : List (List String)} {xt : ExternType} (gx : ExternalIs J us none xt) (l₁ : nms.length = as.length) (h₁ : ∀ nm a, (nm, a) ∈ List.zip nms as → Lexeme Spec.Tname a nm) {c : Counts} {es : List Entry}
    (h : DeclsAre J s c (as.map fun a => ["(", "import"] ++ [w] ++ a ++ us ++ [")"]).flatten es) : ItemsAre (NamedIs nm_1 xt) (as.map fun a => ["(", "item"] ++ a ++ [")"]).flatten es := by
  induction nms generalizing as c es with
  | nil =>
    obtain rfl := List.length_eq_zero_iff.mp l₁.symm
    obtain rfl := decls_empty f h rfl
    exact .nil
  | cons nm nms ih =>
    cases as with
    | nil => cases l₁
    | cons a as =>
      obtain ⟨w_2, rfl, g₂⟩ := name_lexeme.mp (h₁ nm a (List.mem_cons_self ..))
      have first : DeclIs J s c ("(" :: "import" :: ((w :: w_2 :: us) ++ [")"])) [Entry.one (.IMPORT nm_1 nm xt) none] := .import_ (.one gw (.mk g₂ gx))
      obtain ⟨fs, rfl, h'⟩ := decls_cut f h (vs := (as.map fun a => ["(", "import"] ++ [w] ++ a ++ us ++ [")"]).flatten) (by simp) first
      have rest := ih (Nat.succ.inj l₁) (fun nm a hm => h₁ nm a (List.mem_cons_of_mem _ hm)) h'
      exact of_words (.cons (.mk g₂) (balanced_word (name_word g₂)) rest) (by simp) rfl

/-! ## All declarations -/

theorem chained_one (f : (⟨s, [], []⟩ : Around).Fits J) {d : Decl} {D : IdCtxt} {vs : List (Decl × IdCtxt)} (g : Spec.Tdecl_ J us (d, D)) (h : Chained J s (K ++ D) us' vs) : Chained J s K (us ++ us') ((d, D) :: vs) := by
  intro c hc
  obtain ⟨e, hv, hd⟩ := decl_back (c := c) f g
  have : D = e.context := congrArg Prod.snd hv
  subst this
  obtain ⟨es, rfl, h'⟩ := h _ (hc.add e)
  exact ⟨e :: es, by rw [List.map_cons, hv], .cons hd h'⟩

theorem chained_many {I_1s : List IdCtxt} {decl_1s : List Decl} {vs : List (Decl × IdCtxt)} (l : I_1s.length = decl_1s.length) (g : Stands J s K us ((List.zip I_1s decl_1s).map fun (I_1, decl_1) => (decl_1, I_1))) (h : Chained J s (K ++ Spec.concat_idctxt I_1s) us' vs) :
    Chained J s K (us ++ us') (((List.zip I_1s decl_1s).map fun (I_1, decl_1) => (decl_1, I_1)) ++ vs) := by
  intro c hc
  obtain ⟨es, hv, hd⟩ := g c hc
  obtain ⟨rfl, rfl⟩ := values_back l hv
  obtain ⟨fs, rfl, h'⟩ := h _ (hc.adds es)
  exact ⟨es ++ fs, by rw [hv, List.map_append], .cons hd h'⟩

/-- What the grammar derives as declarations is read as these. -/
theorem decls_back (f : (⟨s, [], []⟩ : Around).Fits J) {vs : List (Decl × IdCtxt)} (g : Spec.Tdecldots_ J K us vs) : Chained J s K us vs := by
  refine Spec.Tdecldots_.rec (motive_1 := fun K us vs _ => Stands J s K us vs) (motive_2 := fun K us vs _ => Stands J s K us vs) (motive_3 := fun K us vs _ => Stands J s K us vs) (motive_4 := fun K us vs _ => Stands J s K us vs) (motive_5 := fun K us vs _ => Stands J s K us vs)
    (motive_6 := fun K us vs _ => Stands J s K us vs) (motive_7 := fun K us vs _ => Stands J s K us vs) (motive_8 := fun K us vs _ => Stands J s K us vs) (motive_9 := fun K us vs _ => Chained J s K us vs)
    ?e1 ?e2 ?e3 ?e4 ?e5 ?d1 ?d2 ?t1 ?t2 ?t3 ?t4 ?i1 ?i2 ?nil ?one ?m2 ?m3 ?m4 ?m5 ?m6 ?m7 ?m8 ?m9 g
  case e1 => intro K x bs? name? bs_1 name_1 bs_2 bs_3 vs same each gn dots hx gx _ ih; exact (export_back f (k := .tag) same each gn dots gx (fun c hc => hx.trans hc.tags) (by simp [Extern.word]) ih).re (by simp [Extern.word])
  case e2 => intro K x bs? name? bs_1 name_1 bs_2 bs_3 vs same each gn dots hx gx _ ih; exact (export_back f (k := .global) same each gn dots gx (fun c hc => hx.trans hc.globals) (by simp [Extern.word]) ih).re (by simp [Extern.word])
  case e3 => intro K x bs? name? bs_1 name_1 bs_2 bs_3 vs same each gn dots hx gx _ ih; exact (export_back f (k := .memory) same each gn dots gx (fun c hc => hx.trans hc.mems) (by simp [Extern.word]) ih).re (by simp [Extern.word])
  case e4 => intro K x bs? name? bs_1 name_1 bs_2 bs_3 vs same each gn dots hx gx _ ih; exact (export_back f (k := .table) same each gn dots gx (fun c hc => hx.trans hc.tables) (by simp [Extern.word]) ih).re (by simp [Extern.word])
  case e5 => intro K x bs? name? bs_1 name_1 bs_2 bs_3 vs same each gn dots hx gx _ ih; exact (export_back f (k := .func) same each gn dots gx (fun c hc => hx.trans hc.funcs) (by simp [Extern.word]) ih).re (by simp [Extern.word])
  case nil => intro K c _; exact ⟨[], rfl, .nil⟩
  case one => intro K d D Ds ds bs bs_1 g l h ih; exact chained_one f g ih
  case m2 => intro K Ds ds Ds' ds' bs bs_1 l _ l' _ ih ih'; exact chained_many l ih ih'
  case m3 => intro K Ds ds Ds' ds' bs bs_1 l _ l' _ ih ih'; exact chained_many l ih ih'
  case m4 => intro K Ds ds Ds' ds' bs bs_1 l _ l' _ ih ih'; exact chained_many l ih ih'
  case m5 => intro K Ds ds Ds' ds' bs bs_1 l _ l' _ ih ih'; exact chained_many l ih ih'
  case m6 => intro K Ds ds Ds' ds' bs bs_1 l _ l' _ ih ih'; exact chained_many l ih ih'
  case m7 => intro K Ds ds Ds' ds' bs bs_1 l _ l' _ ih ih'; exact chained_many l ih ih'
  case m8 => intro K Ds ds Ds' ds' bs bs_1 l _ l' _ ih ih'; exact chained_many l ih ih'
  case m9 => intro K Ds ds Ds' ds' bs bs_1 l _ l' _ ih ih'; exact chained_many l ih ih'
  case d1 => intro K at_ bytes n x bs? name? bs_2 bs_3 bs_5 bs_6 vs same each g g' hx hat _ hn gn gx _ ih; subst hat; exact (data_back f same each g g' hx hn gn gx (by simp [constOf]) ih).re (by simp)
  case d2 => intro K at_ bytes n x bs? name? bs_2 bs_3 bs_5 bs_6 vs same each g g' hx hat _ hn gn gx _ ih; subst hat; exact (data_back f same each g g' hx hn gn gx (by simp [constOf]) ih).re (by simp)
  case t1 => intro K at_ es n x bs? name? bs_1 bs_2 rt bs_3 bs_5 bs_6 vs same each g g' list hx hat hn gn gx _ ih; subst hat; exact (elem_back' f same each g g' (.inl list) (.mk g' list) hx hn gn gx (by simp [constOf]) ih).re (by simp)
  case t2 => intro K at_ es n x bs? name? bs_1 bs_2 rt bs_3 bs_5 bs_6 vs same each g g' list hx hat hn gn gx _ ih; subst hat; exact (elem_back' f same each g g' (.inl list) (.mk g' list) hx hn gn gx (by simp [constOf]) ih).re (by simp)
  case t3 => intro K at_ ys n x bs? name? bs_1 bs_2 rt bs_3s bs_5 bs_6 vs same each g g' some_ len each' hx hat hn gn gx _ ih; subst hat; exact (funcs_back f same each g g' some_ len each' hx hn gn gx (by simp [constOf, written_]) ih).re (by simp)
  case t4 => intro K at_ ys n x bs? name? bs_1 bs_2 rt bs_3s bs_5 bs_6 vs same each g g' some_ len each' hx hat hn gn gx _ ih; subst hat; exact (funcs_back f same each g g' some_ len each' hx hn gn gx (by simp [constOf, written_]) ih).re (by simp)
  case i1 =>
    intro K nm_1 nms bs as bs' xs vs g l₁ l₂ l₃ h₁ h₂ _ ih c hc
    obtain ⟨w, rfl, gw⟩ := name_lexeme.mp g
    obtain ⟨es, rfl, h⟩ := ih c hc
    exact ⟨es, rfl, of_words (G := fun us es => DeclIs J s c us es) (.import_ (.items gw (items_back f gw l₁ l₂ l₃ h₁ h₂ h))) (by simp) rfl⟩
  case i2 =>
    intro K nm_1 nms xt I' bs as bs_2 vs g l₁ h₁ gx none_ _ ih c hc
    obtain ⟨w, rfl, gw⟩ := name_lexeme.mp g
    obtain ⟨es, rfl, h⟩ := ih c hc
    obtain ⟨name, gx', e⟩ := externtype_words.mp gx
    dsimp only at gx' e; subst e
    obtain rfl : name = none := by
      cases name with
      | none => rfl
      | some nm => exfalso; cases xt <;> exact absurd none_ (by simp [externIn, Extern.slot, Slot.with, Spec.concatopt_])
    exact ⟨es, rfl, of_words (G := fun us es => DeclIs J s c us es) (.import_ (.names gw (names_back f gw gx' l₁ h₁ h) gx')) (by simp) rfl⟩

/-- spec 016 FR2: declarations one behind the other are what the grammar derives: each one by what its words say, with what stands in front of it counted. -/
theorem decls_iff (f : (⟨s, [], []⟩ : Around).Fits J) (hc : Counted c K) {vs : List (Decl × IdCtxt)} : Spec.Tdecldots_ J K us vs ↔ ∃ es, vs = es.map Entry.value ∧ DeclsAre J s c us es := by
  constructor
  · intro g; exact decls_back f g c hc
  · rintro ⟨es, rfl, h⟩; exact decls_derived f hc h

end Wasm.Text
