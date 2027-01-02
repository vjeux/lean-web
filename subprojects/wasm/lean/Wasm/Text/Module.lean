import Wasm.Text.Whole

/-!
# A module is what the grammar derives, with the types that are inserted

(spec 016 FR2)
-/

namespace Wasm.Text

variable {J K : IdCtxt} {s : Scope} {c : Counts} {us ws : List String} {vs : List (Decl × IdCtxt)} {es : List Entry} {ds : List Declaration} {m : Module} {ns : List Node}

/-! ## The reader in one equation -/

/-- The source that is named for what is wrong with names. -/
def lastSource (ds : List Declaration) : List Char := (ds.getLast?.map (·.source)).getD []

theorem moduleOf_eq : moduleOf ns = ns.mapM declaration >>= fun ds => scopeOf ds >>= fun s => (ds.filter definesTypes).mapM (recursive s) >>= fun types =>
    (types.flatMap (·.2)).forM (fun names => unique "field" names (lastSource ds)) >>= fun _ =>
    ((((insertTypes s (types.flatMap fun t => definitions t.1).toArray (ds.flatMap usesOf)).toList.drop (types.flatMap fun t => definitions t.1).toArray.size).filterMap recOf).forM (fewIn (lastSource ds))) >>= fun _ =>
    allEntries (withTypesOf s (types.flatMap (·.2)) (insertTypes s (types.flatMap fun t => definitions t.1).toArray (ds.flatMap usesOf))
      (((insertTypes s (types.flatMap fun t => definitions t.1).toArray (ds.flatMap usesOf)).toList.drop (types.flatMap fun t => definitions t.1).toArray.size).filterMap recOf)) {} {} [] ds >>= fun es =>
    pure (moduleWith (es.map (·.decl) ++ (((insertTypes s (types.flatMap fun t => definitions t.1).toArray (ds.flatMap usesOf)).toList.drop (types.flatMap fun t => definitions t.1).toArray.size).filterMap recOf).map .TYPE)) := rfl

/-- What is inserted, from the types and the uses of a module. -/
def addedIn (s : Scope) (types : List (RecType × List (List (Option Name)))) (ds : List Declaration) : List (List String) × List (Option DefType) := newTypes s (types.flatMap fun t => definitions t.1).toArray (ds.flatMap usesOf)

theorem defs_eq {types : List (RecType × List (List (Option Name)))} : (insertTypes s (types.flatMap fun t => definitions t.1).toArray (ds.flatMap usesOf)).toList = (types.flatMap fun t => definitions t.1) ++ (addedIn s types ds).2 := by
  rw [insertTypes_new]; rfl

/-! ## Declarations of a text -/

theorem declaration_ok {n : Node} {d : Declaration} (ok : n.Ok) (h : Reads (declaration n) d) : d.Ok ∧ d.words = n.words := by
  unfold declaration at h
  split at h
  · cases reads_pure.mp h
    exact ⟨⟨ok.1.2, ok.2⟩, by simp [Declaration.words, Node.words, wordsOf]⟩
  · exact absurd h reads_unexpected

theorem declarations_words (ok : OkAll ns) (h : Reads (ns.mapM declaration) ds) : (∀ d ∈ ds, d.Ok) ∧ wordsOfAll ds = wordsOf ns := by
  induction ns generalizing ds with
  | nil => cases reads_pure.mp h; exact ⟨nofun, rfl⟩
  | cons n ns ih =>
    rw [List.mapM_cons] at h
    obtain ⟨d, h₁, h⟩ := reads_bind.mp h
    obtain ⟨ds', h₂, h⟩ := reads_bind.mp h
    cases reads_pure.mp h
    obtain ⟨okd, ed⟩ := declaration_ok ok.1 h₁
    obtain ⟨okds, e⟩ := ih ok.2 h₂
    refine ⟨fun d' hd => (List.mem_cons.mp hd).elim (fun e => e ▸ okd) (okds d'), ?_⟩
    show d.words ++ wordsOfAll ds' = n.words ++ wordsOf ns
    rw [ed, e]

/-- What is well nested and begins with declarations is made of them. -/
theorem declarations_there (ok : OkAll ns) (h : DeclsAre J s c (wordsOf ns ++ ws) es) (once : Once J.TYPES) : ∃ ds, Reads (ns.mapM declaration) ds := by
  induction ns generalizing c es with
  | nil => exact ⟨[], reads_pure.mpr rfl⟩
  | cons n ns ih =>
    generalize eu : wordsOf (n :: ns) ++ ws = us at h
    cases h with
    | nil =>
      have : n.words = [] := (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp eu).1).1
      exact absurd this (node_is_whole ok.1).some
    | @cons _ us' vs' es₁ fs₁ g h =>
      obtain ⟨e₁, e₂⟩ := whole_cut (x := wordsOf ns ++ ws) (node_is_whole ok.1) (declIs_whole once g) (by rw [← eu]; simp [wordsOf])
      obtain ⟨ds, hd⟩ := ih ok.2 (e₂ ▸ h)
      obtain ⟨w, inner, e₃, _⟩ := declIs_inner once g
      have hn : ∃ d, Reads (declaration n) d := by
        cases n with
        | atom t => exact absurd (List.cons.inj (show t.text :: [] = "(" :: w :: (inner ++ [")"]) from e₁.trans e₃)).1 ok.1.2.1
        | list source inside =>
          cases inside with
          | nil => have := e₁.trans e₃; simp [Node.words, wordsOf] at this
          | cons m inside =>
            cases m with
            | atom t => exact ⟨_, reads_pure.mpr rfl⟩
            | list source' inner' => have := e₁.trans e₃; simp [Node.words, wordsOf] at this; exact absurd this.1.symm ‹_ ∧ _›.1
      obtain ⟨d, hn⟩ := hn
      exact ⟨d :: ds, by rw [List.mapM_cons]; exact reads_bind.mpr ⟨d, hn, reads_bind.mpr ⟨ds, hd, reads_pure.mpr rfl⟩⟩⟩

theorem concat_append' (As Bs : List IdCtxt) : Spec.concat_idctxt (As ++ Bs) = Spec.concat_idctxt As ++ Spec.concat_idctxt Bs := by
  induction As with
  | nil => show Spec.concat_idctxt Bs = noNames ++ _; apply ctx_ext <;> rfl
  | cons A As ih => rw [List.cons_append, concat_cons, concat_cons, ih, ctx_assoc]

/-- Declarations behind others. -/
theorem decls_append {fs : List Entry} (h : DeclsAre J s c us es) (h' : DeclsAre J s (es.foldl Counts.add c) ws fs) : DeclsAre J s c (us ++ ws) (es ++ fs) := by
  induction h with
  | nil => exact h'
  | @cons c us vs es₁ es₂ g _ ih => rw [List.append_assoc, List.append_assoc]; exact .cons g (ih (by rw [← List.foldl_append]; exact h'))

/-- And taken apart, where the first ones are those of a text. -/
theorem decls_split (once : Once J.TYPES) (ok : ∀ d ∈ ds, d.Ok) (h : DeclsAre J s c (wordsOfAll ds ++ ws) es) : ∃ es₁ es₂, es = es₁ ++ es₂ ∧ DeclsAre J s c (wordsOfAll ds) es₁ ∧ DeclsAre J s (es₁.foldl Counts.add c) ws es₂ := by
  induction ds generalizing c es with
  | nil => exact ⟨[], es, rfl, .nil, h⟩
  | cons d ds ih =>
    have okd := ok d (List.mem_cons_self ..)
    have words : wordsOfAll (d :: ds) ++ ws = d.words ++ (wordsOfAll ds ++ ws) := by show (d.words ++ wordsOfAll ds) ++ ws = _; rw [List.append_assoc]
    rw [words] at h
    generalize eu : d.words ++ (wordsOfAll ds ++ ws) = us at h
    cases h with
    | nil => cases eu
    | @cons _ us' vs' es₁ fs₁ g h =>
      obtain ⟨rfl, rfl⟩ := whole_cut okd.whole (declIs_whole once g) eu
      obtain ⟨es₂, es₃, rfl, h₁, h₂⟩ := ih (fun d hd => ok d (List.mem_cons_of_mem _ hd)) h
      exact ⟨es₁ ++ es₂, es₃, by rw [List.append_assoc], .cons g h₁, by rw [List.foldl_append]; exact h₂⟩

/-! ## What is inserted, once more -/

/-- What is inserted has its types. -/
theorem inserted_added {there : List (Option DefType)} {ps : List Place} {added : List (List String)} (h : Inserted J there ps added) : ∃ defs, Each (IsAdded J) added defs := by
  induction h with
  | nil => exact ⟨[], .nil⟩
  | new g _ _ _ ih => obtain ⟨defs, h⟩ := ih; exact ⟨_ :: defs, .cons ⟨_, _, _, g, rfl⟩ h⟩
  | _ => assumption

theorem added_unique (once : Once J.TYPES) {added : List (List String)} {defs defs' : List (Option DefType)} (h : Each (IsAdded J) added defs) (h' : Each (IsAdded J) added defs') : defs = defs' := by
  have alone {use behind : List String} {t_1s t_2s : List ValType} (g : Signature J use behind t_1s t_2s) : Signature J use [] t_1s t_2s := { read := g.read, params := (by rintro ⟨_, e⟩; cases e), results := (by rintro ⟨_, e⟩; cases e) }
  induction h generalizing defs' with
  | nil => cases h'; rfl
  | cons g _ ih =>
    cases h' with
    | cons g' h' =>
      obtain ⟨⟨_, _, _, g, rfl⟩⟩ := g
      obtain ⟨⟨_, _, _, g', rfl⟩⟩ := g'
      obtain ⟨_, rfl, rfl⟩ := signature_same once (alone g) (alone g') rfl
      rw [ih h']

theorem Each.length {α β : Type} {R : α → β → Prop} {as : List α} {bs : List β} (h : Each R as bs) : as.length = bs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- What is inserted is its own recursive type. -/
theorem added_defs {added : List (List String)} {defs : List (Option DefType)} (h : Each (IsAdded J) added defs) : (defs.filterMap recOf).flatMap definitions = defs ∧ (defs.filterMap recOf).length = defs.length ∧ ∀ d ∈ defs, WholeDef d := by
  induction h with
  | nil => exact ⟨rfl, rfl, nofun⟩
  | cons g _ ih =>
    obtain ⟨⟨_, t_1s, t_2s, _, rfl⟩⟩ := g
    obtain ⟨h₁, h₂, h₃⟩ := ih
    rw [List.filterMap_cons_some (recOf_function t_1s t_2s)]
    refine ⟨by rw [List.flatMap_cons, h₁, definitions_alone]; rfl, by simp [h₂], fun d hd => ?_⟩
    rcases List.mem_cons.mp hd with rfl | hd
    · exact ⟨_, 0, _, rfl, rfl⟩
    · exact h₃ d hd

/-- The types that are written are whole. -/
theorem definitions_whole (rt : RecType) : ∀ d ∈ definitions rt, WholeDef d := by
  obtain ⟨sts⟩ := rt
  intro d hd
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hd
  exact ⟨sts, i, sts[i]'(List.mem_range.mp hi), rfl, List.getElem?_eq_getElem (List.mem_range.mp hi)⟩

/-- Types at the end change nothing of the order, the imports and the starts. -/
theorem order_types (o : Order) (ds : List Decl) (rts : List RecType) : ((ds ++ rts.map Decl.TYPE).foldlM Order.step o).isSome = (ds.foldlM Order.step o).isSome := by
  have types (o : Order) : (rts.map Decl.TYPE).foldlM Order.step o = some o := by
    induction rts with
    | nil => rfl
    | cons rt rts ih => rw [List.map_cons, List.foldlM_cons]; exact ih
  rw [List.foldlM_append]
  cases ds.foldlM Order.step o with
  | none => rfl
  | some o₁ => show ((rts.map Decl.TYPE).foldlM Order.step o₁).isSome = _; rw [types]

/-! ## The module -/

/-- What the declarations of a module are by the grammar, with the types that are inserted: the module between the brackets of `(module …)`. -/
def Derived (J : IdCtxt) (us : List String) (m : Module) : Prop :=
  ∃ us' vs, Spec.Tdecldots_ J noNames us' vs ∧ J = Spec.concat_idctxt (vs.map (·.2)) ∧ Spec.Idctxt_ok J ∧ Completed J us us' ∧ Spec.ordered (vs.map (·.1)) = true ∧ (Spec.startsd (vs.map (·.1))).length ≤ 1 ∧ m = moduleWith (vs.map (·.1))

theorem calm_of (g : Spec.Tdecldots_ J K us vs) (h : J = Spec.concat_idctxt (vs.map (·.2))) : Calm' J := by
  rw [h]; exact Calm'.concat _ fun L hL => by obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hL; exact (decls_calm g).1 v hv

/-- The context of a module by what its declarations add, with what is inserted behind them. -/
theorem contexts_eq {rts : List RecType} : Spec.concat_idctxt ((es ++ rts.map addedEntry).map (·.context)) =
    { ctxOf (slotsOf es) with TYPES := namesFor .type (slotsOf es) ++ List.replicate rts.length none, FIELDS := (typesIn es).1 ++ rts.map (fun _ => noFields), TYPEDEFS := (typesIn es).2 ++ rts.flatMap definitions } := by
  rw [List.map_append, concat_append', context_split, added_context]
  apply ctx_ext <;> simp [ctx_append, noNames, ctxOf]

/-- The context that the reader has of a module: its names, its types and those that are inserted. -/
def contextOf (s : Scope) (types : List (RecType × List (List (Option Name)))) (ds : List Declaration) : IdCtxt :=
  { ctxOf (ds.flatMap namesIn) with
    TYPES := s.types ++ List.replicate ((addedIn s types ds).2.filterMap recOf).length none, FIELDS := types.flatMap (·.2) ++ ((addedIn s types ds).2.filterMap recOf).map (fun _ => noFields),
    TYPEDEFS := (types.flatMap fun t => definitions t.1) ++ (addedIn s types ds).2 }

theorem typesOf_calm {types : List (RecType × List (List (Option Name)))} (h : ∀ d ∈ (addedIn s types ds).2, WholeDef d) : Calm' (contextOf s types ds) where
  locals := rfl
  labels := rfl
  defs := fun d hd => by
    rcases List.mem_append.mp (show d ∈ (types.flatMap fun t => definitions t.1) ++ _ from hd) with hd | hd
    · obtain ⟨t, _, ht⟩ := List.mem_flatMap.mp hd; exact definitions_whole t.1 d ht
    · exact h d hd

/-- The scope that a module is read in. -/
def scopeIn (s : Scope) (types : List (RecType × List (List (Option Name)))) (ds : List Declaration) : Scope :=
  withTypesOf s (types.flatMap (·.2)) (insertTypes s (types.flatMap fun t => definitions t.1).toArray (ds.flatMap usesOf)) ((addedIn s types ds).2.filterMap recOf)

theorem dropped {types : List (RecType × List (List (Option Name)))} : (insertTypes s (types.flatMap fun t => definitions t.1).toArray (ds.flatMap usesOf)).toList.drop (types.flatMap fun t => definitions t.1).toArray.size = (addedIn s types ds).2 := by
  rw [defs_eq]; simp

theorem replicate_map {α β : Type} (xs : List α) (b : β) : xs.map (fun _ => b) = List.replicate xs.length b := by induction xs with | nil => rfl | cons _ _ ih => simp [ih, List.replicate_succ]

/-- The reader's scope fits the context that it has, and the grammar's context is that one. -/
theorem scopeIn_fits {types : List (RecType × List (List (Option Name)))} (has : s.Has (ctxOf (ds.flatMap namesIn))) (oe : OnceEach (ctxOf (ds.flatMap namesIn))) (hf : ∀ names ∈ types.flatMap (·.2), Once names) (whole : ∀ d ∈ (addedIn s types ds).2, WholeDef d) :
    (⟨scopeIn s types ds, [], []⟩ : Around).Fits (contextOf s types ds) := by
  have calm := typesOf_calm (s := s) (types := types) (ds := ds) whole
  have names : Once noFields := by
    intro i j x hi hj
    have small {k : Nat} (hk : noFields[k]? = some (some x)) : k = 0 := by cases k with | zero => rfl | succ k => cases hk
    rw [small hi, small hj]
  refine scope_fits calm ((idctxt_ok_iff calm).mpr ⟨⟨?_, oe.tags, oe.globals, oe.mems, oe.tables, oe.funcs, oe.datas, oe.elems⟩, ?_⟩) ⟨?_, has.tags, has.globals, has.mems, has.tables, has.funcs, has.datas, has.elems⟩ rfl defs_eq
  · show Once (s.types ++ List.replicate _ none); rw [has.types]; exact once_none.mpr oe.types
  · intro n hn
    rcases List.mem_append.mp (show n ∈ types.flatMap (·.2) ++ _ from hn) with hn | hn
    · exact hf n hn
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hn; exact names
  · show s.types ++ _ = s.types ++ _; rw [replicate_map]

/-- What the reader does for a module, step by step. -/
theorem moduleOf_parts : Reads (moduleOf ns) m ↔ ∃ ds s types es, Reads (ns.mapM declaration) ds ∧ Reads (scopeOf ds) s ∧ Reads ((ds.filter definesTypes).mapM (recursive s)) types ∧ Reads ((types.flatMap (·.2)).forM fun names => unique "field" names (lastSource ds)) () ∧
    Reads (((addedIn s types ds).2.filterMap recOf).forM (fewIn (lastSource ds))) () ∧ Reads (allEntries (scopeIn s types ds) {} {} [] ds) es ∧ moduleWith (es.map (·.decl) ++ ((addedIn s types ds).2.filterMap recOf).map .TYPE) = m := by
  rw [moduleOf_eq]
  simp only [dropped, reads_bind, reads_pure]
  constructor
  · rintro ⟨ds, h₁, s, h₂, types, h₃, _, h₄, _, h₅, es, h₆, h₇⟩; exact ⟨ds, s, types, es, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩
  · rintro ⟨ds, s, types, es, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩; exact ⟨ds, h₁, s, h₂, types, h₃, (), h₄, (), h₅, es, h₆, h₇⟩

/-- spec 016 FR2: the declarations of a module are read where the grammar derives them with the types that are inserted. -/
theorem moduleOf_sound (ok : OkAll ns) (h : Reads (moduleOf ns) m) : ∃ J, Derived J (wordsOf ns) m := by
  obtain ⟨ds, s, types, es, hds, hs, ht, hf, hw, he, rfl⟩ := moduleOf_parts.mp h
  obtain ⟨okd, words⟩ := declarations_words ok hds
  obtain ⟨has, nf, nd, oe⟩ := scopeOf_iff.mp hs
  have okus : ∀ u ∈ ds.flatMap usesOf, OkAll u.2 := fun u hu => by obtain ⟨d, hd, hu⟩ := List.mem_flatMap.mp hu; exact usesOf_ok (okd d hd).2 u hu
  -- The types without the inserted ones are enough to read them.
  have same : SameTypes s (scopeIn s types ds) := same_later (n := ((addedIn s types ds).2.filterMap recOf).length) (by show s.types ++ _ = _; rw [replicate_map])
  have once₀ : Once (ctxOf (ds.flatMap namesIn)).TYPES := oe.types
  have added₀ := newTypes_added (J := ctxOf (ds.flatMap namesIn)) (s := s) (defs := (types.flatMap fun t => definitions t.1).toArray) has.types once₀ okus
  have f := scopeIn_fits has oe (fields_once.mp hf) (added_defs added₀).2.2
  have once : Once (contextOf s types ds).TYPES := f.once .typeidx
  have types_ : (scopeIn s types ds).types = (contextOf s types ds).TYPES := f.types
  have added : Each (IsAdded (contextOf s types ds)) (addedIn s types ds).1 (addedIn s types ds).2 := by
    have := newTypes_added (J := contextOf s types ds) (s := scopeIn s types ds) (defs := (types.flatMap fun t => definitions t.1).toArray) types_ once okus
    rw [← newTypes_same same] at this; exact this
  obtain ⟨fs, e₀, hd, order⟩ := (entries_all f okd).mp he
  obtain rfl : es = fs := e₀
  -- What the declarations add are the names and the types that were read before.
  have names := all_names once okd hd
  obtain ⟨rts, hr, et⟩ := all_types types_ once okd hd
  have er : rts = types := by rw [← recursive_same same] at hr; exact reads_same hr ht
  subst er
  have all := decls_append hd ((added_decls (s := scopeIn s rts ds) once f added (source := lastSource ds)).mpr ⟨rfl, hw⟩)
  refine ⟨contextOf s rts ds, _, _, decls_derived f counted_none all, ?_, f.ok, ?_, ?_⟩
  · rw [List.map_map, show ((·.2) ∘ Entry.value) = (·.context) from rfl, contexts_eq, ← names, et, (added_defs added).1]
    unfold contextOf; rw [has.types]; rfl
  · refine ⟨(ds.flatMap usesOf).map place, (addedIn s rts ds).1, ?_, ?_, by rw [← words]⟩
    · rw [← words]; exact allUses_found once okd hd
    · have := inserted_found (J := contextOf s rts ds) (s := scopeIn s rts ds) types_ once (defs := (rts.flatMap fun t => definitions t.1).toArray) okus
      rw [← newTypes_same same] at this
      have e : (contextOf s rts ds).TYPEDEFS.take ((contextOf s rts ds).TYPEDEFS.length - (addedIn s rts ds).1.length) = rts.flatMap fun t => definitions t.1 := by
        show ((rts.flatMap fun t => definitions t.1) ++ (addedIn s rts ds).2).take _ = _
        rw [added.length]; simp [contextOf]
      rw [e]; exact this
  · have ev : ((es ++ ((addedIn s rts ds).2.filterMap recOf).map addedEntry).map Entry.value).map (·.1) = es.map (·.decl) ++ ((addedIn s rts ds).2.filterMap recOf).map Decl.TYPE := by simp [Entry.value, addedEntry, Function.comp_def]
    rw [ev]
    have := order_spec (o := {}).mp (by rw [order_types]; exact order : ((es.map (·.decl) ++ ((addedIn s rts ds).2.filterMap recOf).map Decl.TYPE).foldlM Order.step {}).isSome = true)
    exact ⟨this.1, this.2, rfl⟩

/-- spec 016 FR2: and where the grammar derives them, they are read as what it derives. -/
theorem moduleOf_complete (ok : OkAll ns) (h : Derived J (wordsOf ns) m) : Reads (moduleOf ns) m := by
  obtain ⟨us', vs, g, eJ, okJ, ⟨places_, added, hu, hi, rfl⟩, ordered, starts, rfl⟩ := h
  have calm := calm_of g eJ
  have once : Once J.TYPES := ((idctxt_ok_iff calm).mp okJ).1.types
  -- A scope that fits this context, as long as the reader's own is not known.
  let t : Scope := { types := J.TYPES, tags := J.TAGS, globals := J.GLOBALS, mems := J.MEMS, tables := J.TABLES, funcs := J.FUNCS, datas := J.DATAS, elems := J.ELEMS, fields := J.FIELDS, defs := J.TYPEDEFS.toArray }
  have ft : (⟨t, [], []⟩ : Around).Fits J := scope_fits calm okJ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl (by simp [t])
  obtain ⟨es, rfl, all⟩ := decls_back ft g {} counted_none
  obtain ⟨ds, hds⟩ := declarations_there ok all once
  obtain ⟨okd, words⟩ := declarations_words ok hds
  rw [← words] at all hu
  obtain ⟨es₁, es₂, rfl, hd, ha⟩ := decls_split once okd all
  obtain ⟨defs, hdefs⟩ := inserted_added hi
  obtain ⟨rfl, few_⟩ := (added_decls (source := lastSource ds) once ft hdefs).mp ha
  obtain ⟨rts, hr, et⟩ := all_types (s := t) rfl once okd hd
  have names := all_names once okd hd
  -- What the grammar's context is, by the parts of the module.
  have eC : J = { ctxOf (slotsOf es₁) with TYPES := namesFor .type (slotsOf es₁) ++ List.replicate (defs.filterMap recOf).length none, FIELDS := (typesIn es₁).1 ++ (defs.filterMap recOf).map (fun _ => noFields), TYPEDEFS := (typesIn es₁).2 ++ defs } := by
    have := contexts_eq (es := es₁) (rts := defs.filterMap recOf)
    rw [(added_defs hdefs).1] at this
    rw [eJ, List.map_map, show ((·.2) ∘ Entry.value) = (·.context) from rfl]; exact this
  have eTypes : J.TYPES = (ctxOf (ds.flatMap namesIn)).TYPES ++ List.replicate (defs.filterMap recOf).length none := by rw [eC, names]; rfl
  have eFields : J.FIELDS = rts.flatMap (·.2) ++ (defs.filterMap recOf).map (fun _ => noFields) := by rw [eC, et]; rfl
  have eDefs : J.TYPEDEFS = (rts.flatMap fun t => definitions t.1) ++ defs := by rw [eC, et]
  obtain ⟨⟨o₁, o₂, o₃, o₄, o₅, o₆, o₇, o₈⟩, of⟩ := (idctxt_ok_iff calm).mp okJ
  -- The names are read.
  let s : Scope := ⟨(ctxOf (ds.flatMap namesIn)).TYPES, (ctxOf (ds.flatMap namesIn)).TAGS, (ctxOf (ds.flatMap namesIn)).GLOBALS, (ctxOf (ds.flatMap namesIn)).MEMS, (ctxOf (ds.flatMap namesIn)).TABLES, (ctxOf (ds.flatMap namesIn)).FUNCS, (ctxOf (ds.flatMap namesIn)).DATAS,
    (ctxOf (ds.flatMap namesIn)).ELEMS, [], #[]⟩
  have hs : Reads (scopeOf ds) s := scopeOf_iff.mpr ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, by
    rw [eTypes] at o₁
    rw [eC] at o₂ o₃ o₄ o₅ o₆ o₇ o₈
    rw [names]
    exact ⟨names ▸ once_none.mp o₁, o₂, o₃, o₄, o₅, o₆, o₇, o₈⟩⟩
  -- The types, which stand for the same with those behind them.
  have same : SameTypes s t := same_later (n := (defs.filterMap recOf).length) eTypes
  have ht : Reads ((ds.filter definesTypes).mapM (recursive s)) rts := by rw [recursive_same same]; exact hr
  have okus : ∀ u ∈ ds.flatMap usesOf, OkAll u.2 := fun u hu => by obtain ⟨d, hd, hu⟩ := List.mem_flatMap.mp hu; exact usesOf_ok (okd d hd).2 u hu
  -- What is inserted is the same.
  have ep : places_ = (ds.flatMap usesOf).map place := allUses_unique hu (allUses_found once okd hd)
  subst ep
  have take_ : J.TYPEDEFS.take (J.TYPEDEFS.length - added.length) = rts.flatMap fun t => definitions t.1 := by rw [eDefs, hdefs.length]; simp
  rw [take_] at hi
  have found := inserted_found (J := J) (s := t) rfl once (defs := (rts.flatMap fun t => definitions t.1).toArray) okus
  have eAdded : added = (addedIn s rts ds).1 := by
    refine inserted_unique once hi ?_
    unfold addedIn; rw [newTypes_same same]; simpa using found
  have added' : Each (IsAdded J) (addedIn s rts ds).1 (addedIn s rts ds).2 := by
    have := newTypes_added (J := J) (s := t) (defs := (rts.flatMap fun t => definitions t.1).toArray) rfl once okus
    unfold addedIn; rw [newTypes_same same]; exact this
  have eDefined : defs = (addedIn s rts ds).2 := added_unique once (eAdded ▸ hdefs) added'
  subst eDefined
  -- And everything else is read in the same scope.
  have eScope : scopeIn s rts ds = t := by
    have e₁ : (ctxOf (ds.flatMap namesIn)).TYPES ++ ((addedIn s rts ds).2.filterMap recOf).map (fun _ => none) = J.TYPES := by rw [replicate_map]; exact eTypes.symm
    have e₂ : insertTypes s (rts.flatMap fun t => definitions t.1).toArray (ds.flatMap usesOf) = J.TYPEDEFS.toArray := by rw [← Array.toList_inj, defs_eq, eDefs]
    have h₂ : (ctxOf (ds.flatMap namesIn)).TAGS = J.TAGS := by rw [eC, names]
    have h₃ : (ctxOf (ds.flatMap namesIn)).GLOBALS = J.GLOBALS := by rw [eC, names]
    have h₄ : (ctxOf (ds.flatMap namesIn)).MEMS = J.MEMS := by rw [eC, names]
    have h₅ : (ctxOf (ds.flatMap namesIn)).TABLES = J.TABLES := by rw [eC, names]
    have h₆ : (ctxOf (ds.flatMap namesIn)).FUNCS = J.FUNCS := by rw [eC, names]
    have h₇ : (ctxOf (ds.flatMap namesIn)).DATAS = J.DATAS := by rw [eC, names]
    have h₈ : (ctxOf (ds.flatMap namesIn)).ELEMS = J.ELEMS := by rw [eC, names]
    show Scope.mk _ _ _ _ _ _ _ _ _ _ = Scope.mk _ _ _ _ _ _ _ _ _ _
    rw [e₂]
    congr 1
    exact eFields.symm
  have values (es : List Entry) : (es.map Entry.value).map (·.1) = es.map (·.decl) := by rw [List.map_map]; rfl
  have ev : ((es₁ ++ ((addedIn s rts ds).2.filterMap recOf).map addedEntry).map Entry.value).map (·.1) = es₁.map (·.decl) ++ ((addedIn s rts ds).2.filterMap recOf).map Decl.TYPE := by rw [values, List.map_append, List.map_map]; rfl
  rw [ev] at ordered starts ⊢
  have order := (order_spec (o := {})).mpr ⟨ordered, starts⟩
  rw [order_types] at order
  refine moduleOf_parts.mpr ⟨ds, s, rts, es₁, hds, hs, ht, fields_once.mpr fun n hn => of n (by rw [eFields]; exact List.mem_append_left _ hn), few_, ?_, rfl⟩
  rw [eScope]
  exact (entries_all ft okd).mpr ⟨es₁, rfl, hd, order⟩

end Wasm.Text
