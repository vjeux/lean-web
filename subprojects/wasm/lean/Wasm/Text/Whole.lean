import Wasm.Text.Added

/-!
# A module is read as the grammar has it

The names, the types, what is inserted and then everything else, in one scope that is the context of the grammar (spec 016 FR2).
-/

namespace Wasm.Text

variable {J K : IdCtxt} {s : Scope} {c : Counts} {us ws : List String} {vs : List (Decl × IdCtxt)} {es fs : List Entry} {ds : List Declaration} {m : Module}

/-! ## The types that are written -/

/-- What a definition of types adds. -/
def typeEntry (p : Declaration × RecType × List (List (Option Name))) : Entry := { decl := .TYPE p.2.1, names := p.1.typeNames, fields := p.2.2 }

theorem typeEntry_context (p : Declaration × RecType × List (List (Option Name))) : (typeEntry p).context.FIELDS = p.2.2 ∧ (typeEntry p).context.TYPEDEFS = definitions p.2.1 := ⟨rfl, rfl⟩

/-- What has no types adds no fields and no definitions. -/
theorem other_types {e : Entry} (h : ∀ rt, e.decl ≠ .TYPE rt) : e.context.FIELDS = [] ∧ e.context.TYPEDEFS = [] := by
  obtain ⟨d, names, fields⟩ := e
  cases d with
  | TYPE rt => exact absurd rfl (h rt)
  | IMPORT _ _ xt => cases xt <;> exact ⟨rfl, rfl⟩
  | _ => exact ⟨rfl, rfl⟩

theorem typesIn_append : typesIn (es ++ fs) = ((typesIn es).1 ++ (typesIn fs).1, (typesIn es).2 ++ (typesIn fs).2) := by simp [typesIn]

/-- The entries of a declaration that defines types. -/
theorem types_read (types : s.types = J.TYPES) (once : Once J.TYPES) {d : Declaration} (ok : OkAll d.nodes) (hd : definesTypes d = true) (h : DeclIs J s c d.words es) : ∃ rt fields, Reads (recursive s d) (rt, fields) ∧ es = [typeEntry (d, rt, fields)] := by
  have hw : d.word = "type" ∨ d.word = "rec" := by simpa [definesTypes] using hd
  rw [words_keyword] at h
  generalize eu : "(" :: d.word :: (wordsOf d.nodes ++ [")"]) = us at h
  have no {w : String} (e : w ≠ "type" ∧ w ≠ "rec") (e' : d.word = w) : False := hw.elim (fun h' => e.1 (e'.symm.trans h')) fun h' => e.2 (e'.symm.trans h')
  cases h with
  | @type _ rt names fields g l =>
    subst eu
    obtain ⟨fields', h, e⟩ := (rectype_iff types once ok hw).mp g
    have e₁ : names = d.typeNames := congrArg IdCtxt.TYPES e
    have e₂ : fields = fields' := congrArg IdCtxt.FIELDS e
    subst e₁ e₂
    exact ⟨rt, fields, h, rfl⟩
  | @behind k _ _ _ _ _ _ => exact (no (by cases k <;> decide) (words_split eu).1).elim
  | import_ _ => exact (no (by decide) (words_one eu).1).elim
  | export_ _ _ => exact (no (by decide) (List.cons.inj (List.cons.inj eu).2).1).elim
  | start _ => exact (no (by decide) (words_one eu).1).elim
  | data _ _ => exact (no (by decide) (words_split eu).1).elim
  | dataAt _ _ _ _ => exact (no (by decide) (data_split eu).1).elim
  | elem _ _ => exact (no (by decide) (words_split eu).1).elim

/-- Entries without types. -/
def NoTypes (es : List Entry) : Prop := ∀ e ∈ es, ∀ rt, e.decl ≠ .TYPE rt

theorem NoTypes.typesIn (h : NoTypes es) : typesIn es = ([], []) := by
  unfold Text.typesIn
  refine Prod.ext (List.flatten_eq_nil_iff.mpr fun l hl => ?_) (List.flatten_eq_nil_iff.mpr fun l hl => ?_)
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hl; exact (other_types (h e he)).1
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hl; exact (other_types (h e he)).2

theorem noTypes_one {e : Entry} (h : ∀ rt, e.decl ≠ .TYPE rt) : NoTypes [e] := fun e' he => by rw [List.mem_singleton.mp he]; exact h

theorem defined_noTypes {name : Option Name} {k : Extern} (h : DefinedAs J s c name k us es) : NoTypes es := by
  cases k with
  | tag => obtain ⟨_, _, rfl⟩ := h; exact noTypes_one (by simp [Entry.one])
  | global => obtain ⟨_, _, _, _, _, _, _, rfl⟩ := h; exact noTypes_one (by simp [Entry.one])
  | memory =>
    rcases h with ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, rfl⟩
    · exact noTypes_one (by simp [Entry.one])
    · intro e he; simp only [dataEntries, List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> simp [Entry.one]
  | table =>
    cases h with
    | elems _ _ _ _ _ => intro e he; simp only [elemEntries, List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> simp [Entry.one]
    | _ => exact noTypes_one (by simp [Entry.one])
  | func => cases h; exact noTypes_one (by simp [Entry.one])

theorem behind_noTypes {name : Option Name} {k : Extern} (h : Behind J s c name k us es) : NoTypes es := by
  induction h with
  | export_ _ _ _ ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · simp
    · exact ih e he
  | import_ _ _ _ => exact noTypes_one (by simp [Entry.one])
  | define g => exact defined_noTypes g

theorem items_noTypes {G : List String → Entry → Prop} (one : ∀ {us e}, G us e → ∀ rt, e.decl ≠ .TYPE rt) (h : ItemsAre G us es) : NoTypes es := by
  induction h with
  | nil => exact nofun
  | cons g _ _ ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact one g
    · exact ih e he

/-- And those of another one have no types. -/
theorem others_read (once : Once J.TYPES) {d : Declaration} (hd : ¬definesTypes d = true) (h : DeclIs J s c d.words es) : NoTypes es := by
  rw [words_keyword] at h
  generalize eu : "(" :: d.word :: (wordsOf d.nodes ++ [")"]) = us at h
  cases h with
  | type g _ =>
    obtain ⟨w, inner, rfl, hw, _⟩ := rectype_shape once g
    exact absurd (by rw [definesTypes, (words_one eu).1]; simpa using hw) hd
  | behind _ b => exact behind_noTypes b
  | import_ g =>
    cases g with
    | one _ g => cases g; exact noTypes_one (by simp [Entry.one])
    | items _ h => exact items_noTypes (fun g => by cases g; simp [Entry.one]) h
    | names _ h _ => exact items_noTypes (fun g => by cases g; simp [Entry.one]) h
  | export_ _ _ => exact noTypes_one (by simp)
  | start _ => exact noTypes_one (by simp)
  | data _ _ => exact noTypes_one (by simp [Entry.one])
  | dataAt _ _ _ _ => exact noTypes_one (by simp [Entry.one])
  | elem _ _ => exact noTypes_one (by cases ‹Elem›; simp [Entry.one, Elem.toDecl])

/-- spec 016 FR2: the types of a module can be read before everything else: they are those that its declarations add. -/
theorem all_types (types : s.types = J.TYPES) (once : Once J.TYPES) (ok : ∀ d ∈ ds, d.Ok) (h : DeclsAre J s c (wordsOfAll ds) es) :
    ∃ rts, Reads ((ds.filter definesTypes).mapM (recursive s)) rts ∧ typesIn es = ((rts.map (·.2)).flatten, rts.flatMap fun t => definitions t.1) := by
  induction ds generalizing c es with
  | nil =>
    generalize eu : wordsOfAll [] = us at h
    cases h with
    | nil => exact ⟨[], reads_pure.mpr rfl, rfl⟩
    | cons g _ => exact absurd (List.append_eq_nil_iff.mp eu.symm).1 (declIs_whole once g).some
  | cons d ds ih =>
    have okd := ok d (List.mem_cons_self ..)
    have words : wordsOfAll (d :: ds) = d.words ++ wordsOfAll ds := rfl
    rw [words] at h
    generalize eu : d.words ++ wordsOfAll ds = us at h
    cases h with
    | nil => cases eu
    | @cons _ us' vs' es₁ fs₁ g h =>
      obtain ⟨rfl, rfl⟩ := whole_cut okd.whole (declIs_whole once g) eu
      obtain ⟨rts, hr, e⟩ := ih (fun d hd => ok d (List.mem_cons_of_mem _ hd)) h
      by_cases hd : definesTypes d = true
      · obtain ⟨rt, fields, r, rfl⟩ := types_read types once okd.2 hd g
        refine ⟨(rt, fields) :: rts, ?_, ?_⟩
        · rw [List.filter_cons, ite_eq_left hd, List.mapM_cons]
          exact reads_bind.mpr ⟨_, r, reads_bind.mpr ⟨_, hr, reads_pure.mpr rfl⟩⟩
        · rw [typesIn_append, e]; simp [typesIn, typeEntry_context]
      · refine ⟨rts, ?_, ?_⟩
        · rw [List.filter_cons, ite_eq_right hd]; exact hr
        · rw [typesIn_append, (others_read once hd g).typesIn, e]; rfl

/-! ## The types that are inserted -/

/-- What is inserted, as definitions beside the words of them. -/
structure IsAdded (J : IdCtxt) (use : List String) (d : Option DefType) : Prop where
  signature : ∃ behind t_1s t_2s, Signature J use behind t_1s t_2s ∧ d = some (functionDef t_1s t_2s)

theorem newTypes_added (same : s.types = J.TYPES) (once : Once J.TYPES) {defs : Array (Option DefType)} {uses : List Use} (ok : ∀ u ∈ uses, OkAll u.2) : Each (IsAdded J) (newTypes s defs uses).1 (newTypes s defs uses).2 := by
  induction uses generalizing defs with
  | nil => exact .nil
  | cons u uses ih =>
    obtain ⟨isBlock, nodes⟩ := u
    have okn : OkAll nodes := ok (isBlock, nodes) (List.mem_cons_self ..)
    have ih := fun {defs} => ih (defs := defs) fun u hu => ok u (List.mem_cons_of_mem _ hu)
    rw [newTypes_step]
    cases h : signature s nodes with
    | error e => exact ih
    | ok p =>
      obtain ⟨params, results, rest⟩ := p
      obtain ⟨use, e, g⟩ := signature_found same once okn h
      dsimp only
      have taken : (wordsOf nodes).take ((wordsOf nodes).length - (wordsOf rest).length) = use := by rw [e]; simp
      split
      · exact ih
      · rw [taken]; exact .cons ⟨_, _, _, g, rfl⟩ ih

/-- The recursive types of what is inserted, with no more than they may have. -/
theorem added_few {source : List Char} {t_1s t_2s : List ValType} {u : Unit} : Reads (fewIn source (aloneRec t_1s t_2s)) u ↔ t_1s.length < 2 ^ 32 ∧ t_2s.length < 2 ^ 32 := by
  show Reads (few t_1s _ >>= fun _ => few t_2s _) u ↔ _
  rw [reads_bind]
  constructor
  · rintro ⟨_, h₁, h₂⟩; exact ⟨reads_few.mp h₁, reads_few.mp h₂⟩
  · rintro ⟨h₁, h₂⟩; exact ⟨(), reads_few.mpr h₁, reads_few.mpr h₂⟩

theorem recOf_function (t_1s t_2s : List ValType) : recOf (some (functionDef t_1s t_2s)) = some (aloneRec t_1s t_2s) := rfl

theorem definitions_alone (t_1s t_2s : List ValType) : definitions (aloneRec t_1s t_2s) = [some (functionDef t_1s t_2s)] := rfl

/-- The declarations of what is inserted add their definitions, whatever stands in front of them. -/
theorem added_decls (once : Once J.TYPES) (f : (⟨s, [], []⟩ : Around).Fits J) {added : List (List String)} {defs : List (Option DefType)} (h : Each (IsAdded J) added defs) {source : List Char} :
    DeclsAre J s c (added.map typeOf).flatten es ↔ es = (defs.filterMap recOf).map addedEntry ∧ Reads ((defs.filterMap recOf).forM (fewIn source)) () := by
  induction h generalizing c es with
  | nil =>
    constructor
    · intro h; exact ⟨decls_empty f h rfl, reads_pure.mpr rfl⟩
    · rintro ⟨rfl, _⟩; exact .nil
  | @cons use d added defs g _ ih =>
    obtain ⟨⟨behind, t_1s, t_2s, sig, rfl⟩⟩ := g
    have step : (aloneRec t_1s t_2s :: defs.filterMap recOf).forM (fewIn source) = fewIn source (aloneRec t_1s t_2s) >>= fun _ => (defs.filterMap recOf).forM (fewIn source) := rfl
    rw [List.map_cons, List.flatten_cons, List.filterMap_cons_some (recOf_function t_1s t_2s), List.map_cons, step]
    constructor
    · intro h
      generalize eu : typeOf use ++ (added.map typeOf).flatten = us at h
      cases h with
      | nil => cases eu
      | @cons _ us' vs' es₁ fs₁ g h =>
        have whole : Whole (typeOf use) := by
          exact .inr ⟨"type" :: ("(" :: "func" :: (use ++ [")"])), by simp [typeOf], by simpa using (balanced_word (t := "type") (by decide)).append (group_part (word := "func") (by decide) (signature_use_balanced once sig))⟩
        obtain ⟨rfl, rfl⟩ := whole_cut whole (declIs_whole once g) eu
        obtain ⟨rfl, h₁, h₂⟩ := (added_iff once sig).mp g
        obtain ⟨rfl, hr⟩ := ih.mp h
        exact ⟨rfl, reads_bind.mpr ⟨(), added_few.mpr ⟨h₁, h₂⟩, hr⟩⟩
    · rintro ⟨rfl, hr⟩
      obtain ⟨_, h₁, h₂⟩ := reads_bind.mp hr
      exact .cons ((added_iff once sig).mpr ⟨rfl, added_few.mp h₁⟩) (ih.mpr ⟨rfl, h₂⟩)

/-! ## The scope of a module -/

/-- The names of fields are well-formed where the reader finds none twice. -/
theorem fields_once {fields : List (List (Option Name))} {source : List Char} : Reads (fields.forM fun names => unique "field" names source) () ↔ ∀ names ∈ fields, Once names := by
  induction fields with
  | nil => exact ⟨fun _ => nofun, fun _ => reads_pure.mpr rfl⟩
  | cons names fields ih =>
    show Reads (unique "field" names source >>= fun _ => fields.forM fun names => unique "field" names source) () ↔ _
    rw [reads_bind]
    constructor
    · rintro ⟨_, h₁, h₂⟩ n hn
      rcases List.mem_cons.mp hn with rfl | hn
      · exact reads_unique.mp h₁
      · exact ih.mp h₂ n hn
    · intro h
      exact ⟨(), reads_unique.mpr (h names (List.mem_cons_self ..)), ih.mpr fun n hn => h n (List.mem_cons_of_mem _ hn)⟩

/-- Contexts of declarations, whose lists of names are those of the scope, and whose types are whole. -/
theorem scope_fits (calm : Calm' J) (ok : Spec.Idctxt_ok J) (h : s.Has J) (fields : s.fields = J.FIELDS) (defs : s.defs.toList = J.TYPEDEFS) : (⟨s, [], []⟩ : Around).Fits J where
  types := h.types
  tags := h.tags
  globals := h.globals
  mems := h.mems
  tables := h.tables
  funcs := h.funcs
  datas := h.datas
  elems := h.elems
  locals := calm.locals.symm
  labels := calm.labels.symm
  fields := fields
  defs := defs
  whole := fun x d hd => by
    have hm : d ∈ J.TYPEDEFS := defs ▸ List.mem_of_getElem? hd
    exact calm.defs d hm
  ok := ok

/-- A context is well-formed where no name is there twice, in none of its lists. -/
theorem idctxt_ok_iff (calm : Calm' J) : Spec.Idctxt_ok J ↔ OnceEach J ∧ ∀ names ∈ J.FIELDS, Once names := by
  constructor
  · intro h
    cases h with
    | mk h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ _ _ h₉ e => subst e; exact ⟨⟨once_iff.mp h₁, once_iff.mp h₂, once_iff.mp h₃, once_iff.mp h₄, once_iff.mp h₅, once_iff.mp h₆, once_iff.mp h₇, once_iff.mp h₈⟩, fun n hn => once_iff.mp (h₉ n hn)⟩
  · rintro ⟨⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, h₉⟩
    exact .mk (once_iff.mpr h₁) (once_iff.mpr h₂) (once_iff.mpr h₃) (once_iff.mpr h₄) (once_iff.mpr h₅) (once_iff.mpr h₆) (once_iff.mpr h₇) (once_iff.mpr h₈) (by rw [calm.locals]; rfl) (by rw [calm.labels]; rfl) (fun n hn => once_iff.mpr (h₉ n hn)) rfl

/-- Names that end with some that are missing are there once where the others are. -/
theorem once_none {names : List (Option Name)} {n : Nat} : Once (names ++ List.replicate n none) ↔ Once names := by
  constructor
  · intro h i j x hi hj
    exact h i j x (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1]; exact hi) (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hj).1]; exact hj)
  · intro h i j x hi hj
    have inside {k : Nat} (hk : (names ++ List.replicate n none)[k]? = some (some x)) : names[k]? = some (some x) := by
      rcases Nat.lt_or_ge k names.length with l | l
      · rw [List.getElem?_append_left l] at hk; exact hk
      · rw [List.getElem?_append_right l] at hk
        have := (List.mem_replicate.mp (List.mem_of_getElem? hk)).2; cases this
    exact h i j x (inside hi) (inside hj)

/-- The context of what is inserted. -/
theorem added_context (rts : List RecType) : Spec.concat_idctxt ((rts.map addedEntry).map (·.context)) =
    { noNames with TYPES := List.replicate rts.length none, FIELDS := rts.map fun _ => noFields, TYPEDEFS := rts.flatMap definitions } := by
  induction rts with
  | nil => rfl
  | cons rt rts ih => rw [List.map_cons, List.map_cons, concat_cons, ih]; rfl

end Wasm.Text
