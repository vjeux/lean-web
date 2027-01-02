import Wasm.Text.Chain

/-!
# Declarations without abbreviations

What a declaration adds to its module and to the names is what the grammar of each kind derives, where nothing is written out first (spec 016 FR2).
-/

namespace Wasm.Text

variable {I : Around} {J K : IdCtxt} {s : Scope} {c : Counts} {name : Option Name} {ns : List Node} {us vs ids : List String} {es fs : List Entry} {k : Extern}

/-! ## The names that a declaration adds -/

/-- The context that a declaration brings: its names in their list, and of types their definitions. -/
def Entry.context (e : Entry) : IdCtxt :=
  match e.decl with
  | .TYPE rt => { TYPES := e.names, TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], FIELDS := e.fields, TYPEDEFS := definitions rt }
  | .IMPORT _ _ xt => (externIn xt).slot.with e.names
  | .TAG _ => Slot.tag.with e.names
  | .GLOBAL _ _ => Slot.global.with e.names
  | .MEMORY _ => Slot.memory.with e.names
  | .TABLE _ _ => Slot.table.with e.names
  | .FUNC _ _ _ => Slot.func.with e.names
  | .DATA _ _ => Slot.data.with e.names
  | .ELEM _ _ _ => Slot.elem.with e.names
  | .START _ | .EXPORT _ _ => { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], FIELDS := [], TYPEDEFS := [] }

/-- What the grammar has for it. -/
def Entry.value (e : Entry) : Decl × IdCtxt := (e.decl, e.context)

def noNames : IdCtxt := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], FIELDS := [], TYPEDEFS := [] }

/-- The same phrase, whose words are written in another way. -/
theorem of_words {α : Type} {G : List String → α → Prop} {us vs : List String} {a b : α} (g : G us a) (e : us = vs) (e' : a = b) : G vs b := e ▸ e' ▸ g

theorem ctx_ext {A B : IdCtxt} (h₁ : A.TYPES = B.TYPES) (h₂ : A.TAGS = B.TAGS) (h₃ : A.GLOBALS = B.GLOBALS) (h₄ : A.MEMS = B.MEMS) (h₅ : A.TABLES = B.TABLES) (h₆ : A.FUNCS = B.FUNCS) (h₇ : A.DATAS = B.DATAS) (h₈ : A.ELEMS = B.ELEMS)
    (h₉ : A.LOCALS = B.LOCALS) (h₁₀ : A.LABELS = B.LABELS) (h₁₁ : A.FIELDS = B.FIELDS) (h₁₂ : A.TYPEDEFS = B.TYPEDEFS) : A = B := by
  cases A; cases B; simp_all

theorem ctx_append (A B : IdCtxt) : A ++ B = IdCtxt.mk (A.TYPES ++ B.TYPES) (A.TAGS ++ B.TAGS) (A.GLOBALS ++ B.GLOBALS) (A.MEMS ++ B.MEMS) (A.TABLES ++ B.TABLES) (A.FUNCS ++ B.FUNCS) (A.DATAS ++ B.DATAS) (A.ELEMS ++ B.ELEMS) (A.LOCALS ++ B.LOCALS) (A.LABELS ++ B.LABELS)
    (A.FIELDS ++ B.FIELDS) (A.TYPEDEFS ++ B.TYPEDEFS) := rfl

theorem ctx_assoc (A B C : IdCtxt) : A ++ B ++ C = A ++ (B ++ C) := by apply ctx_ext <;> exact List.append_assoc ..
theorem ctx_none (A : IdCtxt) : A ++ noNames = A := by apply ctx_ext <;> exact List.append_nil _
theorem concat_cons (A : IdCtxt) (As : List IdCtxt) : Spec.concat_idctxt (A :: As) = A ++ Spec.concat_idctxt As := rfl
/-- The counts are those of a context. -/
structure Counted (c : Counts) (K : IdCtxt) : Prop where
  tags : K.TAGS.length = c.tags
  globals : K.GLOBALS.length = c.globals
  mems : K.MEMS.length = c.mems
  tables : K.TABLES.length = c.tables
  funcs : K.FUNCS.length = c.funcs

theorem Counted.add (h : Counted c K) (e : Entry) : Counted (c.add e) (K ++ e.context) := by
  obtain ⟨d, names, fields⟩ := e
  have g := h
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  cases d with
  | IMPORT _ _ xt => cases xt <;> constructor <;> simp [Counts.add, slotOf, Entry.context, Slot.with, externIn, Extern.slot, ctx_append, *]
  | _ => constructor <;> simp [Counts.add, slotOf, Entry.context, Slot.with, ctx_append, *]

theorem Counted.adds (h : Counted c K) (es : List Entry) : Counted (es.foldl Counts.add c) (K ++ Spec.concat_idctxt (es.map (·.context))) := by
  induction es generalizing c K with
  | nil => show Counted c (K ++ noNames); rw [ctx_none]; exact h
  | cons e es ih => rw [List.foldl_cons, List.map_cons, concat_cons, ← ctx_assoc]; exact ih (h.add e)

/-! ## Each kind -/

/-- The name of a phrase, in the form in which the grammars have it. -/
theorem IdIs.parts (h : IdIs ids name) : ∃ bs? : Option (List String), name.isSome = bs?.isSome ∧ (∀ nm bs, (nm, bs) ∈ zip? name bs? → Lexeme Spec.Tid bs nm) ∧ ids = bs?.getD [] := idIs_iff.mp h

theorem idIs_of {id? : Option Name} {bs? : Option (List String)} (same : id?.isSome = bs?.isSome) (each : ∀ nm bs, (nm, bs) ∈ zip? id? bs? → Lexeme Spec.Tid bs nm) : IdIs (bs?.getD []) id? := idIs_iff.mpr ⟨bs?, same, each, rfl⟩
theorem idIs_of' {id? : Option Name} {bs? : Option (List String)} (same : bs?.isSome = id?.isSome) (each : ∀ bs nm, (bs, nm) ∈ zip? bs? id? → Lexeme Spec.Tid bs nm) : IdIs (bs?.getD []) id? := by
  refine idIs_of same.symm fun nm bs hm => each bs nm ?_
  cases id? <;> cases bs? <;> simp_all [zip?]

/-- And with the two the other way round, as abbreviations have them. -/
theorem IdIs.parts' (h : IdIs ids name) : ∃ bs? : Option (List String), bs?.isSome = name.isSome ∧ (∀ bs nm, (bs, nm) ∈ zip? bs? name → Lexeme Spec.Tid bs nm) ∧ ids = bs?.getD [] := by
  obtain ⟨bs?, same, each, e⟩ := h.parts
  refine ⟨bs?, same.symm, fun bs nm hm => each nm bs ?_, e⟩
  cases name <;> cases bs? <;> simp_all [zip?]

theorem tag_decl (h : IdIs ids name) {jt : TagType} (g : Spec.Ttagtype_ J us jt) : Spec.Tdecl_ J ("(" :: "tag" :: (ids ++ (us ++ [")"]))) (Entry.one (.TAG jt) name).value := by
  obtain ⟨bs?, same, each, rfl⟩ := h.parts
  exact of_words (Spec.Tdecl_.tag (Spec.Ttag_.mk same each g)) (by simp) rfl

theorem global_decl (h : IdIs ids name) {gt : GlobalType} {e : Expr} (g : Spec.Tglobaltype_ J us gt) (g' : Spec.Texpr_ J vs e) : Spec.Tdecl_ J ("(" :: "global" :: (ids ++ (us ++ vs ++ [")"]))) (Entry.one (.GLOBAL gt e) name).value := by
  obtain ⟨bs?, same, each, rfl⟩ := h.parts
  exact of_words (Spec.Tdecl_.global_ (Spec.Tglobal_.mk same each g g')) (by simp) rfl

theorem memory_decl (h : IdIs ids name) {mt : MemType} (g : Spec.Tmemtype_ J us mt) : Spec.Tdecl_ J ("(" :: "memory" :: (ids ++ (us ++ [")"]))) (Entry.one (.MEMORY mt) name).value := by
  obtain ⟨bs?, same, each, rfl⟩ := h.parts
  exact of_words (Spec.Tdecl_.mem (Spec.Tmem_.mk same each g)) (by simp) rfl

theorem table_decl (h : IdIs ids name) {tt : TableType} {e : Expr} (g : Spec.Ttabletype_ J us tt) (g' : Spec.Texpr_ J vs e) (some_ : e ≠ []) : Spec.Tdecl_ J ("(" :: "table" :: (ids ++ (us ++ vs ++ [")"]))) (Entry.one (.TABLE tt e) name).value := by
  obtain ⟨bs?, same, each, rfl⟩ := h.parts
  exact of_words (Spec.Tdecl_.table (Spec.Ttable_.mk same each g g' some_)) (by simp) rfl

/-- The heap type of a reference type is written somewhere, also where the whole has a short form. -/
theorem reference_heap {rt : RefType} (g : Spec.Treftype_ J us rt) : ∃ bs, Spec.Theaptype_ J bs rt.heaptype := by
  induction g with
  | mk _ _ g => exact ⟨_, g⟩
  | _ => assumption

theorem null_expr {ht : HeapType} (g : Spec.Theaptype_ J us ht) : Spec.Texpr_ J ("(" :: "ref.null" :: (us ++ [")"])) [.REF_NULL ht] := by
  have plain : Spec.Tplaininstr_ J ("ref.null" :: us) (.REF_NULL ht) := .REF_NULL g
  have := Spec.Tfoldedinstr_.abbrev_plaininstr (bs := "ref.null" :: us) (bs_1 := []) (instrs := []) (instrs_1 := [.REF_NULL ht]) plain derived_nil (by simpa using derived_one (.plaininstr plain))
  exact .mk (fold_alone (by simpa using this))

theorem table_alone (h : IdIs ids name) {tt : TableType} (g : Spec.Ttabletype_ J us tt) : Spec.Tdecl_ J ("(" :: "table" :: (ids ++ (us ++ [")"]))) (Entry.one (.TABLE tt [.REF_NULL tt.reftype.heaptype]) name).value := by
  have heap : ∃ bs, Spec.Theaptype_ J bs tt.reftype.heaptype := by cases g with | mk _ _ g => exact reference_heap g
  obtain ⟨bs, heap⟩ := heap
  obtain ⟨bs?, same, each, rfl⟩ := h.parts
  obtain ⟨_, same', each', _⟩ := h.parts'
  obtain ⟨at_, lim, ⟨null?, ht⟩⟩ := tt
  have inner := Spec.Ttable_.mk same each g (null_expr heap) (by simp)
  exact of_words (Spec.Tdecl_.table (Spec.Ttable_.abbrev_table (bs? := bs?) (name? := name) same.symm (fun bs nm hm => each nm bs (by cases name <;> cases bs? <;> simp_all [zip?])) g rfl heap (of_words inner (by simp) rfl))) (by simp) rfl

theorem data_decl (h : IdIs ids name) {bytes : List Byte} (g : Spec.Tdatastring us bytes) : Spec.Tdecl_ J ("(" :: "data" :: (ids ++ (us ++ [")"]))) (Entry.one (.DATA bytes .PASSIVE) name).value := by
  obtain ⟨bs?, same, each, rfl⟩ := h.parts
  exact of_words (Spec.Tdecl_.data (I := J) (Spec.Tdata_.DATA_PASSIVE same each g)) (by simp) rfl

theorem dataAt_decl (h : IdIs ids name) {ts : List String} {x : Idx} {ex : Expr} {bytes : List Byte} (g : Spec.Tmemuse_ J us x) (g' : Spec.Toffsetexpr_ J vs ex) (g'' : Spec.Tdatastring ts bytes) :
    Spec.Tdecl_ J ("(" :: "data" :: (ids ++ (us ++ (vs ++ (ts ++ [")"]))))) (Entry.one (.DATA bytes (.ACTIVE x ex)) name).value := by
  obtain ⟨bs?, same, each, rfl⟩ := h.parts
  exact of_words (Spec.Tdecl_.data (Spec.Tdata_.DATA_ACTIVE same each g g' g'')) (by simp) rfl

theorem elem_decl (f : I.Fits J) (h : IdIs ids name) {el : Elem} (g : Segment J us el) : Spec.Tdecl_ J ("(" :: "elem" :: (ids ++ (us ++ [")"]))) (Entry.one el.toDecl name).value := by
  obtain ⟨bs?, same, each, rfl⟩ := h.parts
  cases g with
  | passive g => exact of_words (Spec.Tdecl_.elem (Spec.Telem_.ELEM_PASSIVE same each g)) (by simp) rfl
  | declare g => exact of_words (Spec.Tdecl_.elem (Spec.Telem_.ELEM_DECLARE same each g)) (by simp) rfl
  | active g g' g'' => exact of_words (Spec.Tdecl_.elem (Spec.Telem_.ELEM_ACTIVE same each g g' g'')) (by simp) rfl
  | @short vs ws ex xs g g' =>
    have func : Spec.Telemlist_ J ("func" :: ws) (.REF none .FUNC, xs.map fun x => [.REF_FUNC x]) := by
      obtain ⟨ns, ok, rfl⟩ := nodes_for (list_whole funcidx_whole g')
      have okn : OkAll (.atom ⟨"func", .word, []⟩ :: ns) := ⟨keyword_node (by decide), ok⟩
      exact (elemlist_words f okn).mpr (.inr ⟨_, ns, xs, rfl, rfl, g', rfl, rfl⟩)
    have inner := Spec.Telem_.ELEM_ACTIVE same each (tableuse_words.mpr (.inr ⟨rfl, rfl⟩)) g func
    exact of_words (Spec.Tdecl_.elem (Spec.Telem_.abbrev_elem (bs? := bs?) (name? := name) same.symm (fun bs nm hm => each nm bs (by cases name <;> cases bs? <;> simp_all [zip?])) g g' (of_words inner (by simp) rfl))) (by simp) rfl

theorem start_decl {x : Idx} (g : Spec.Tfuncidx_ J us x) : Spec.Tdecl_ J ("(" :: "start" :: (us ++ [")"])) ({ decl := .START x } : Entry).value := by
  exact of_words (Spec.Tdecl_.start (Spec.Tstart_.mk g)) (by simp) rfl

theorem name_read {w : String} {nm : Name} (g : Spec.Tname w.toList nm) : Lexeme Spec.Tname [w] nm := name_lexeme.mpr ⟨w, rfl, g⟩

theorem export_decl {w : String} {nm : Name} {xx : ExternIdx} (g : Spec.Tname w.toList nm) (g' : Spec.Texternidx_ J us xx) : Spec.Tdecl_ J ("(" :: "export" :: w :: (us ++ [")"])) ({ decl := .EXPORT nm xx } : Entry).value := by
  exact of_words (Spec.Tdecl_.export_ (Spec.Texport_.mk (name_read g) g')) (by simp) rfl

/-! ## Functions -/

theorem has_functype_iff (f : (⟨s, [], []⟩ : Around).Fits J) {x : Idx} {b : Bool} : Spec.has_functype J x b ↔ b = (s.functionAt x).isSome := by
  have defs : s.defs.toList = J.TYPEDEFS := f.defs
  have yes : Spec.has_functype.before_clause_2 J x ↔ (s.functionAt x).isSome = true := by
    constructor
    · rintro ⟨h, h'⟩
      rw [functionAt_some.mpr ⟨_, _, _, _, by rw [defs]; exact h, h'⟩]; rfl
    · intro h
      obtain ⟨⟨a, b⟩, h⟩ := Option.isSome_iff_exists.mp h
      obtain ⟨_, _, _, _, h, h'⟩ := functionAt_some.mp h
      exact .clause_1 (by rw [← defs]; exact h) h'
  constructor
  · intro h
    cases h with
    | clause_1 h h' => exact (yes.mp (.clause_1 h h')).symm
    | clause_2 h =>
      cases hs : (s.functionAt x).isSome with
      | false => rfl
      | true => exact absurd (yes.mpr hs) h
  · rintro rfl
    cases hs : (s.functionAt x).isSome with
    | false => exact .clause_2 fun h => by rw [yes.mp h] at hs; cases hs
    | true =>
      cases yes.mpr hs with
      | clause_1 h h' => exact .clause_1 h h'

theorem locals_context (ps : List (ValType × Option Name)) : Spec.concat_idctxt (ps.map fun p => (localOf p).2) = withLocals (ps.map (·.2)) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rw [List.map_cons, concat_cons, ih]; rfl

theorem locals_values (ps : List (ValType × Option Name)) : Spec.concat_ (ps.map fun p => (localOf p).1) = ps.map fun p => .LOCAL p.1 := by
  rw [Numbers.concat_eq]
  induction ps with
  | nil => rfl
  | cons p ps ih => rw [List.map_cons, List.flatten_cons, ih]; rfl

theorem body_context (f : (⟨s, [], []⟩ : Around).Fits J) (params locals : List (Option Name)) : J ++ withLocals params ++ withLocals locals = bodyCtx J params locals := by
  have none_ : J.LOCALS = [] := f.locals.symm
  apply ctx_ext <;> simp [ctx_append, withLocals, bodyCtx, none_]

theorem concatopt_any {names : List (Option Name)} : Spec.concatopt_ names = [] ↔ ¬names.any Option.isSome = true := by
  constructor
  · intro h h'
    obtain ⟨o, hm, ho⟩ := List.any_eq_true.mp h'
    obtain ⟨nm, rfl⟩ := Option.isSome_iff_exists.mp ho
    have := mem_concatopt.mpr hm
    rw [h] at this; cases this
  · intro h
    cases hc : Spec.concatopt_ names with
    | nil => rfl
    | cons nm nms => exact absurd (List.any_eq_true.mpr ⟨some nm, mem_concatopt.mp (by rw [hc]; exact List.mem_cons_self ..), rfl⟩) h

theorem func_decl (f : (⟨s, [], []⟩ : Around).Fits J) (h : IdIs ids name) (g : FuncIs J s name us es) : ∃ e, es = [e] ∧ Spec.Tdecl_ J ("(" :: "func" :: (ids ++ (us ++ [")"]))) e.value := by
  obtain ⟨bs?, same, each, rfl⟩ := h.parts
  cases g with
  | @mk us vs ws x params ps e g₁ g₂ g₃ once some_ =>
    refine ⟨_, rfl, ?_⟩
    have many : Spec.Tlocal_.many J vs ((List.zip (ps.map fun p => (localOf p).2) (ps.map fun p => (localOf p).1)).map fun (I_2, locs) => (locs, I_2)) := by
      refine (local_grouped (f.once .typeidx)).mpr ⟨ps, ?_, g₂⟩
      rw [List.zip_map', List.map_map]; rfl
    have g := Spec.Tfunc_.mk same each g₁ (by simp) many (I' := bodyCtx J params (ps.map (·.2))) g₃ (by rw [locals_context, body_context f]) (body_fits f once).ok ((has_functype_iff f).mpr rfl) (by
      rw [locals_context]
      by_cases h : ((ps.map (·.2)).any Option.isSome) = true
      · exact .inr (some_ h)
      · exact .inl (concatopt_any.mpr h))
    rw [locals_values] at g
    exact of_words (Spec.Tdecl_.func g) (by simp) rfl

/-! ## Types -/

theorem type_decl {rt : RecType} {names : List (Option Name)} {fields : List (List (Option Name))} (g : Spec.Trectype_ J us (rt, withTypes names fields)) : Spec.Tdecl_ J us ({ decl := .TYPE rt, names, fields } : Entry).value := by
  obtain ⟨sts⟩ := rt
  refine of_words (Spec.Tdecl_.type (Spec.Ttype_.mk g rfl rfl rfl)) rfl ?_
  refine Prod.ext rfl ?_
  apply ctx_ext <;> simp [ctx_append, withTypes, Entry.value, Entry.context, definitions]

/-! ## Imports of one thing -/

/-- The external types of the grammar, with the name that they give. -/
theorem externtype_words {v : ExternType × IdCtxt} : Spec.Texterntype_ J us v ↔ ∃ name, ExternalIs J us name v.1 ∧ v.2 = (externIn v.1).slot.with [name] := by
  constructor
  · intro g
    cases g with
    | TAG same each g => exact ⟨_, of_words (G := fun us xt => ExternalIs J us _ xt) (.mk (k := .tag) (idIs_of same each) ⟨_, g, rfl⟩) (by simp [Extern.word]) rfl, rfl⟩
    | GLOBAL same each g => exact ⟨_, of_words (G := fun us xt => ExternalIs J us _ xt) (.mk (k := .global) (idIs_of same each) ⟨_, g, rfl⟩) (by simp [Extern.word]) rfl, rfl⟩
    | MEM same each g => exact ⟨_, of_words (G := fun us xt => ExternalIs J us _ xt) (.mk (k := .memory) (idIs_of same each) ⟨_, g, rfl⟩) (by simp [Extern.word]) rfl, rfl⟩
    | TABLE same each g => exact ⟨_, of_words (G := fun us xt => ExternalIs J us _ xt) (.mk (k := .table) (idIs_of same each) ⟨_, g, rfl⟩) (by simp [Extern.word]) rfl, rfl⟩
    | FUNC_IDX same each g => exact ⟨_, of_words (G := fun us xt => ExternalIs J us _ xt) (.mk (k := .func) (idIs_of same each) ⟨_, _, g, rfl⟩) (by simp [Extern.word]) rfl, rfl⟩
  · rintro ⟨name, g, e⟩
    obtain ⟨xt, K⟩ := v
    dsimp only at g e
    subst e
    obtain ⟨h, g⟩ := g
    rename_i k ids vs
    obtain ⟨bs?, same, each, rfl⟩ := h.parts
    cases k with
    | tag => obtain ⟨_, g, rfl⟩ := g; exact of_words (Spec.Texterntype_.TAG same each g) (by simp [Extern.word]) rfl
    | global => obtain ⟨_, g, rfl⟩ := g; exact of_words (Spec.Texterntype_.GLOBAL same each g) (by simp [Extern.word]) rfl
    | memory => obtain ⟨_, g, rfl⟩ := g; exact of_words (Spec.Texterntype_.MEM same each g) (by simp [Extern.word]) rfl
    | table => obtain ⟨_, g, rfl⟩ := g; exact of_words (Spec.Texterntype_.TABLE same each g) (by simp [Extern.word]) rfl
    | func => obtain ⟨_, _, g, rfl⟩ := g; exact of_words (Spec.Texterntype_.FUNC_IDX same each g) (by simp [Extern.word]) rfl

theorem import_decl {w_1 w_2 : String} {nm_1 nm_2 : Name} {xt : ExternType} (g : Spec.Tname w_1.toList nm_1) (g' : Spec.Tname w_2.toList nm_2) (h : ExternalIs J us name xt) :
    Spec.Tdecl_ J ("(" :: "import" :: w_1 :: w_2 :: (us ++ [")"])) (Entry.one (.IMPORT nm_1 nm_2 xt) name).value :=
  have whole : Spec.Texterntype_ J _ (xt, (externIn xt).slot.with [name]) := externtype_words.mpr ⟨name, h, rfl⟩
  of_words (Spec.Tdecl_.import_ (Spec.Timport_.mk (name_read g) (name_read g') whole)) (by simp) rfl

/-- And where the import stands inside of what it declares. -/
theorem inline_decl {w_1 w_2 : String} {nm_1 nm_2 : Name} {xt : ExternType} (h : IdIs ids name) (g : Spec.Tname w_1.toList nm_1) (g' : Spec.Tname w_2.toList nm_2) (g'' : External J k us xt) :
    Spec.Tdecl_ J ("(" :: k.word :: (ids ++ ("(" :: "import" :: w_1 :: w_2 :: ")" :: us ++ [")"]))) (Entry.one (.IMPORT nm_1 nm_2 xt) name).value := by
  have whole : Spec.Texterntype_ J _ (xt, (externIn xt).slot.with [name]) := externtype_words.mpr ⟨name, .mk h g'', rfl⟩
  have outer := Spec.Timport_.mk (name_read g) (name_read g') whole
  obtain ⟨bs?, same, each, rfl⟩ := h.parts'
  have two : ([[w_1], [w_2]] : List (List String)).length = 2 ∧ ([[w_1], [w_2]] : List (List String)).length = [nm_1, nm_2].length := ⟨rfl, rfl⟩
  have names : ∀ bs_1 name_1, (bs_1, name_1) ∈ List.zip [[w_1], [w_2]] [nm_1, nm_2] → Lexeme Spec.Tname bs_1 name_1 := by
    intro bs nm hm
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact name_read g
    · exact name_read g'
  cases k with
  | tag => obtain ⟨_, h, rfl⟩ := g''; exact of_words (Spec.Tdecl_.import_ (Spec.Timport_.abbrev_tag same each two.1 two.2 names h (of_words outer (by simp [Extern.word]) rfl))) (by simp [Extern.word]) rfl
  | global => obtain ⟨_, h, rfl⟩ := g''; exact of_words (Spec.Tdecl_.import_ (Spec.Timport_.abbrev_global same each two.1 two.2 names h (of_words outer (by simp [Extern.word]) rfl))) (by simp [Extern.word]) rfl
  | memory => obtain ⟨_, h, rfl⟩ := g''; exact of_words (Spec.Tdecl_.import_ (Spec.Timport_.abbrev_memory same each two.1 two.2 names h (of_words outer (by simp [Extern.word]) rfl))) (by simp [Extern.word]) rfl
  | table => obtain ⟨_, h, rfl⟩ := g''; exact of_words (Spec.Tdecl_.import_ (Spec.Timport_.abbrev_table same each two.1 two.2 names h (of_words outer (by simp [Extern.word]) rfl))) (by simp [Extern.word]) rfl
  | func => obtain ⟨_, _, h, rfl⟩ := g''; exact of_words (Spec.Tdecl_.import_ (Spec.Timport_.abbrev_func same each two.1 two.2 names h (of_words outer (by simp [Extern.word]) rfl))) (by simp [Extern.word]) rfl

end Wasm.Text
