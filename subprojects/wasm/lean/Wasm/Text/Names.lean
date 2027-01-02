import Wasm.Text.Insertion

/-!
# The names of a module are found before it is read

`scopeOf` takes them from the declarations without reading these, and they are the context that the grammar makes of what they add (spec 016 FR2).
-/

namespace Wasm.Text

variable {J K : IdCtxt} {s : Scope} {c : Counts} {name : Option Name} {ns ms rest : List Node} {us vs : List String} {es fs : List Entry} {k : Extern} {ps qs : List (Slot × Option Name)}

/-! ## The names of entries -/

/-- The names that an entry has, each with its list. -/
def Entry.slots (e : Entry) : List (Slot × Option Name) := match slotOf e.decl with
  | some slot => e.names.map fun nm => (slot, nm)
  | none => []

/-- The context with these names. -/
def ctxOf (ps : List (Slot × Option Name)) : IdCtxt :=
  { TYPES := namesFor .type ps, TAGS := namesFor .tag ps, GLOBALS := namesFor .global ps, MEMS := namesFor .memory ps, TABLES := namesFor .table ps, FUNCS := namesFor .func ps, DATAS := namesFor .data ps, ELEMS := namesFor .elem ps, LOCALS := [], LABELS := [], FIELDS := [], TYPEDEFS := [] }

theorem namesFor_append (slot : Slot) : namesFor slot (ps ++ qs) = namesFor slot ps ++ namesFor slot qs := List.filterMap_append

theorem ctxOf_append : ctxOf (ps ++ qs) = ctxOf ps ++ ctxOf qs := by unfold ctxOf; simp only [namesFor_append]; rfl

/-- Names of one list are in this one and in no other. -/
theorem namesFor_same (slot : Slot) (names : List (Option Name)) : namesFor slot (names.map fun nm => (slot, nm)) = names := by
  unfold namesFor; rw [List.filterMap_map]
  induction names with
  | nil => rfl
  | cons nm names ih => simp [Function.comp_def]

theorem namesFor_other {slot slot' : Slot} (h : slot' ≠ slot) (names : List (Option Name)) : namesFor slot (names.map fun nm => (slot', nm)) = [] := by
  unfold namesFor; rw [List.filterMap_map]
  exact List.filterMap_eq_nil_iff.mpr fun nm _ => by simp [h]

/-- The context of an entry without what a definition of a type has beside its name. -/
theorem slots_context (e : Entry) : { e.context with FIELDS := [], TYPEDEFS := [] } = ctxOf e.slots := by
  obtain ⟨d, names, fields⟩ := e
  cases d with
  | IMPORT _ _ xt => cases xt <;> simp [Entry.context, Entry.slots, slotOf, externIn, Extern.slot, Slot.with, ctxOf, namesFor_same, namesFor_other]
  | START _ => rfl
  | EXPORT _ _ => rfl
  | _ => simp [Entry.context, Entry.slots, slotOf, Slot.with, ctxOf, namesFor_same, namesFor_other]

/-- All entries' names. -/
def slotsOf (es : List Entry) : List (Slot × Option Name) := es.flatMap Entry.slots

/-- What types have beside their names. -/
def typesIn (es : List Entry) : List (List (Option Name)) × List (Option DefType) := ((es.map (·.context.FIELDS)).flatten, (es.map (·.context.TYPEDEFS)).flatten)

theorem context_split (es : List Entry) : Spec.concat_idctxt (es.map (·.context)) = { ctxOf (slotsOf es) with FIELDS := (typesIn es).1, TYPEDEFS := (typesIn es).2 } := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have h := slots_context e
    have h₁ := congrArg IdCtxt.TYPES h; have h₂ := congrArg IdCtxt.TAGS h; have h₃ := congrArg IdCtxt.GLOBALS h; have h₄ := congrArg IdCtxt.MEMS h; have h₅ := congrArg IdCtxt.TABLES h; have h₆ := congrArg IdCtxt.FUNCS h
    have h₇ := congrArg IdCtxt.DATAS h; have h₈ := congrArg IdCtxt.ELEMS h; have h₉ := congrArg IdCtxt.LOCALS h; have h₁₀ := congrArg IdCtxt.LABELS h
    dsimp only at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀
    rw [List.map_cons, concat_cons, ih, show slotsOf (e :: es) = e.slots ++ slotsOf es from rfl, ctxOf_append]
    apply ctx_ext <;> simp [ctx_append, typesIn, *] <;> simp [ctxOf]

/-! ## The names of a declaration -/

theorem one_slots (d : Decl) (slot : Slot) (h : slotOf d = some slot) (name : Option Name) : (Entry.one d name).slots = [(slot, name)] := by unfold Entry.slots Entry.one; rw [h]; rfl

theorem slotsOf_append : slotsOf (es ++ fs) = slotsOf es ++ slotsOf fs := List.flatMap_append

theorem slotsOf_one {e : Entry} : slotsOf [e] = e.slots := List.append_nil _

theorem limits_no_group {lim : Limits} {word : String} (ok : OkAll ns) (g : Spec.Tlimits us lim) (e : wordsOf ns = us ++ vs) : group? word ns = none := by
  obtain ⟨w, more, rfl, n, hn⟩ := limits_first g
  obtain ⟨t, m, rfl, _, _, _, _⟩ := cut_token ok (more := more ++ vs) (unsigned_word hn) (by simpa using e)
  rfl

theorem reference_no_group {rt : RefType} {word : String} (hw : word ≠ "ref") (letter : (word.toList.head?.any fun c => 'a' ≤ c && c ≤ 'z') = true) (ok : OkAll ns) (g : Spec.Treftype_ J us rt) (e : wordsOf ns = us ++ vs) : group? word ns = none := by
  refine (group_none ok letter).mpr ?_
  rintro ⟨more, e'⟩
  rw [e] at e'
  rcases reference_first g with ⟨t, rfl, h⟩ | ⟨more', rfl⟩
  · have := (List.cons.inj e').1; subst this; exact absurd h (by decide)
  · exact hw (List.cons.inj (List.cons.inj e').2).1

/-- Behind the limits of a table, or the first of them, stands no segment. -/
theorem tabletype_no_group (ok : OkAll ns) {tt : TableType} (g : Spec.Ttabletype_ J us tt) (e : wordsOf ns = us ++ vs) : group? "elem" ((addrtype ns).2.drop 1) = none := by
  obtain ⟨at_, lim, rt⟩ := tt
  obtain ⟨g, g', g''⟩ := g
  rename_i as ls rs
  obtain ⟨m₁, m₂, rfl, ok₂, e₂, ha⟩ := addrtype_cut ok (us := as) (vs := ls ++ (rs ++ vs)) g (by rw [e]; simp) (limits_no_address g')
  rw [ha]
  cases g' with
  | u64 hn =>
    obtain ⟨w, rfl, h₁⟩ := u64_iff.mp hn
    obtain ⟨t, m, rfl, _, okm, _, em⟩ := cut_token ok₂ (more := rs ++ vs) (unsigned_word h₁) (by simpa using e₂)
    exact reference_no_group (by decide) (by decide) okm g'' em
  | u64_2 hn hn' =>
    obtain ⟨w, rfl, h₁⟩ := u64_iff.mp hn
    obtain ⟨w', rfl, h₂⟩ := u64_iff.mp hn'
    obtain ⟨t, m, rfl, _, okm, _, em⟩ := cut_token ok₂ (more := w' :: (rs ++ vs)) (unsigned_word h₁) (by simpa using e₂)
    obtain ⟨t', m', rfl, _, _, _, _⟩ := cut_token okm (more := rs ++ vs) (unsigned_word h₂) em
    rfl

theorem memtype_no_group (ok : OkAll ns) {mt : MemType} (g : Spec.Tmemtype_ J (wordsOf ns) mt) : group? "data" (addrtype ns).2 = none := by
  generalize e : wordsOf ns = us at g
  cases g with
  | @PAGE _ _ as ls g g' =>
    obtain ⟨m₁, m₂, rfl, ok₂, e₂, ha⟩ := addrtype_cut ok (us := as) (vs := ls) g e (by have := limits_no_address (vs := []) g'; simpa using this)
    rw [ha]; exact limits_no_group (vs := []) ok₂ g' (by simpa using e₂)
  | @PAGE_SHARED _ _ as ls g g' =>
    obtain ⟨m₁, m₂, rfl, ok₂, e₂, ha⟩ := addrtype_cut ok (us := as) (vs := ls ++ ["shared"]) g (by rw [e]; simp) (limits_no_address g')
    rw [ha]; exact limits_no_group ok₂ g' e₂

/-- spec 016 FR2: the name of something that can be imported and exported is found, and that its contents add a segment. -/
theorem behind_slots (ok : OkAll ns) (h : Behind J s c name k (wordsOf ns) es) : slotsOf es = (k.slot, name) :: segmentIn k ns := by
  obtain ⟨_, okd, xs, fs, rfl, hx, hf⟩ := dots_found ok h
  have exports : slotsOf xs = [] := List.flatMap_eq_nil_iff.mpr fun e he => by obtain ⟨_, _, rfl⟩ := hx e he; rfl
  rw [slotsOf_append, exports, List.nil_append]
  unfold segmentIn
  generalize behindDots ns = ms at okd hf
  have none_ {word : String} {ms : List Node} (h : group? word ms = none) : ¬(group? word ms).isSome = true := by rw [h]; decide
  have alone {slot : Slot} {d : Decl} (hd : slotOf d = some slot) (no : ¬(k = .memory ∧ (group? "data" (addrtype ms).2).isSome = true)) (no' : ¬(k = .table ∧ (group? "elem" ((addrtype ms).2.drop 1)).isSome = true)) (e : slot = k.slot) :
      slotsOf [Entry.one d name] = (k.slot, name) :: (if k = .memory ∧ (group? "data" (addrtype ms).2).isSome = true then [(.data, none)] else if k = .table ∧ (group? "elem" ((addrtype ms).2.drop 1)).isSome = true then [(.elem, none)] else []) := by
    rw [ite_eq_right no, ite_eq_right no', slotsOf_one, one_slots d slot hd, e]
  rcases hf with ⟨nm_1, nm_2, xt, g, rfl⟩ | g
  · have hk : externIn xt = k := by cases k <;> simp only [External] at g <;> obtain ⟨_, h⟩ := g <;> first | (obtain ⟨_, rfl⟩ := h; rfl) | (obtain ⟨_, _, rfl⟩ := h; rfl)
    refine alone (slot := (externIn xt).slot) rfl ?_ ?_ (by rw [hk])
    · rintro ⟨rfl, h'⟩; obtain ⟨_, g, _⟩ := g; exact none_ (memtype_no_group okd g) h'
    · rintro ⟨rfl, h'⟩; obtain ⟨_, g, _⟩ := g; exact none_ (tabletype_no_group (vs := []) okd g (by simp)) h'
  · cases k with
    | tag => obtain ⟨_, _, rfl⟩ := g; exact alone rfl (by simp) (by simp) rfl
    | global => obtain ⟨_, _, _, _, _, _, _, rfl⟩ := g; exact alone rfl (by simp) (by simp) rfl
    | func =>
      generalize wordsOf ms = us at g
      cases g with | mk _ _ _ _ _ => exact alone rfl (by simp) (by simp) rfl
    | memory =>
      rcases g with ⟨_, g, rfl⟩ | ⟨us, vs, a, bytes, n, x, e, g, g', _, _, rfl⟩
      · exact alone rfl (fun h => none_ (memtype_no_group okd g) h.2) (by simp) rfl
      · obtain ⟨m₁, m₂, rfl, ok₂, e₂, ha⟩ := addrtype_cut okd g e (fun more => ⟨by simp, by simp⟩)
        obtain ⟨inside, rest, hg, _, _, _, _⟩ := group_here (word := "data") (inner := vs) (more := []) ok₂ (by decide) (strings_balanced g') e₂
        rw [ha]
        have h : (group? "data" m₂).isSome = true := by rw [hg]; rfl
        rw [ite_eq_left ⟨rfl, h⟩]; rfl
    | table =>
      have no : ¬(Extern.table = Extern.memory ∧ (group? "data" (addrtype ms).2).isSome = true) := by simp
      generalize e : wordsOf ms = us at g
      cases g with
      | init g _ _ => exact alone rfl no (fun h => none_ (tabletype_no_group okd g e) h.2) rfl
      | alone g => exact alone rfl no (fun h => none_ (tabletype_no_group (vs := []) okd g (by simpa using e)) h.2) rfl
      | @elems us vs ws a rt xs n x g g' g'' _ _ =>
        have first : ∀ more, vs ++ "(" :: "elem" :: (ws ++ [")"]) ≠ "i32" :: more ∧ vs ++ "(" :: "elem" :: (ws ++ [")"]) ≠ "i64" :: more := by
          intro more
          rcases reference_first g' with ⟨t, rfl, _⟩ | ⟨more', rfl⟩
          · have short := short_iff.mpr g'
            constructor
            · intro h'; have := (List.cons.inj h').1; subst this; cases short
            · intro h'; have := (List.cons.inj h').1; subst this; cases short
          · exact ⟨fun h => absurd (List.cons.inj h).1 (by decide), fun h => absurd (List.cons.inj h).1 (by decide)⟩
        obtain ⟨m₁, m₂, rfl, ok₂, e₂, ha⟩ := addrtype_cut okd g e first
        obtain ⟨m₃, m₄, rfl, e₃, e₄⟩ := nodes_cut ok₂ (ref_one g').1 e₂
        obtain ⟨ok₃, ok₄⟩ := okAll_append.mp ok₂
        obtain ⟨n₁, rfl⟩ := (ref_one g').2.2 m₃ ok₃ e₃
        have bal : Balanced ws := by
          rcases g'' with g'' | ⟨_, _, g'', _⟩
          · exact list_whole item_whole g''
          · exact list_whole funcidx_whole g''
        obtain ⟨inside, rest, hg, _, _, _, _⟩ := group_here (word := "elem") (inner := ws) (more := []) ok₄ (by decide) bal e₄
        rw [ha]
        have h : (group? "elem" (([n₁] ++ m₄).drop 1)).isSome = true := by rw [show ([n₁] ++ m₄).drop 1 = m₄ from rfl, hg]; rfl
        rw [ite_eq_right (by simp), ite_eq_left ⟨rfl, h⟩]; rfl

/-- The name of an external type is found. -/
theorem extern_names (ok : OkAll ns) {xt : ExternType} (g : ExternalIs J (wordsOf ns) name xt) : externNames ns = [((externIn xt).slot, name)] := by
  obtain ⟨n, rfl, _⟩ := one_node ok (externalIs_whole g) rfl
  cases n with
  | atom t => exact absurd (externalIs_first g) (by rintro ⟨more, e⟩; exact ok.1.2.1 (List.cons.inj e).1)
  | list source inside =>
    generalize eu : wordsOf [Node.list source inside] = us at g
    cases g with
    | @mk k ids vs _ _ h g =>
      cases inside with
      | nil => rw [words_list] at eu; exact absurd (List.cons.inj (List.cons.inj eu).2).1.symm k.noBracket.2
      | cons n rest =>
        have oki : OkAll (n :: rest) := ok.1
        cases n with
        | list source' inner => rw [words_list, words_list] at eu; exact absurd (List.cons.inj (List.cons.inj eu).2).1.symm k.noBracket.1
        | atom t =>
          have eu' : "(" :: t.text :: (wordsOf rest ++ [")"]) = "(" :: k.word :: (ids ++ (vs ++ [")"])) := by rw [← eu, words_list, words_atom, words_nil]; rfl
          obtain ⟨ew, e⟩ := words_split eu'
          obtain ⟨en, _, _⟩ := (id_split oki.2 (calm_external g).noId).mp ⟨e, h⟩
          have hk : externIn xt = k := by cases k <;> simp only [External] at g <;> obtain ⟨_, h⟩ := g <;> first | (obtain ⟨_, rfl⟩ := h; rfl) | (obtain ⟨_, _, rfl⟩ := h; rfl)
          show externName (externOf? t.text) (Text.id? rest).1 = _
          rw [extern_word.mpr ew, ← en, hk]; rfl

theorem items_slots {nm_1 : Name} {iss : List (List Node)} (ok : ∀ i ∈ iss, OkAll i) (h : Each (fun i e => ItemIs J nm_1 (wordsOf i) e) iss es) : slotsOf es = iss.flatMap fun inside => externNames (inside.drop 1) := by
  induction h with
  | nil => rfl
  | @cons i e iss es g _ ih =>
    have oki := ok i (List.mem_cons_self ..)
    rw [List.flatMap_cons, ← ih fun j hj => ok j (List.mem_cons_of_mem _ hj)]
    show e.slots ++ slotsOf es = _
    congr 1
    generalize eu : wordsOf i = us at g
    cases g with
    | @mk w us nm_2 name xt g gx =>
      obtain ⟨t, m, rfl, _, okm, rfl, rfl⟩ := cut_token oki (name_word g) eu
      exact (extern_names okm gx).symm

theorem names_slots {nm_1 : Name} {xt : ExternType} {iss : List (List Node)} (h : Each (fun i e => NamedIs nm_1 xt (wordsOf i) e) iss es) : slotsOf es = iss.flatMap fun _ => [((externIn xt).slot, none)] := by
  induction h with
  | nil => rfl
  | @cons i e iss es g _ ih =>
    rw [List.flatMap_cons, ← ih]
    show e.slots ++ slotsOf es = _
    congr 1
    generalize wordsOf i = us at g
    cases g with | mk _ => rfl

/-- spec 016 FR2: the names of a declaration are found without reading what else it says. -/
theorem names_in (once : Once J.TYPES) {d : Declaration} (ok : OkAll d.nodes) (h : DeclIs J s c d.words es) : namesIn d = slotsOf es := by
  rw [words_keyword] at h
  generalize eu : "(" :: d.word :: (wordsOf d.nodes ++ [")"]) = us at h
  have step : namesIn d = match externOf? d.word with
    | some k => (k.slot, (Text.id? d.nodes).1) :: segmentIn k (Text.id? d.nodes).2
    | none =>
      if d.word = "type" ∨ d.word = "rec" then (typedefs d).map fun nodes => (.type, (Text.id? nodes).1)
      else if d.word = "import" then
        if isCompact d.nodes then
          if (itemsOf (d.nodes.drop 1)).2.isEmpty then (itemsOf (d.nodes.drop 1)).1.flatMap fun inside => externNames (inside.drop 1)
          else (itemsOf (d.nodes.drop 1)).1.flatMap fun _ => (externNames (itemsOf (d.nodes.drop 1)).2).map fun p => (p.1, none)
        else externNames (d.nodes.drop 2)
      else if d.word = "data" then [(.data, (Text.id? d.nodes).1)]
      else if d.word = "elem" then [(.elem, (Text.id? d.nodes).1)]
      else [] := rfl
  obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇⟩ := extern_others
  have okr : OkAll (Text.id? d.nodes).2 := by obtain ⟨_, _, _, _, h⟩ := id_taken ok; exact h
  cases h with
  | @behind k ids vs name _ hi b =>
    obtain ⟨ew, e⟩ := words_split eu
    obtain ⟨en, ev, _⟩ := (id_split ok b.noId).mp ⟨e, hi⟩
    rw [step, extern_word.mpr ew]
    rw [← ev] at b
    rw [behind_slots okr b, en]
  | @type _ rt names fields g l =>
    have hw : d.word = "type" ∨ d.word = "rec" := by
      obtain ⟨w, inner, e, hw, _⟩ := rectype_shape once g
      rw [e] at eu; rw [(words_one eu).1]; exact hw
    have no : externOf? d.word = none := by rcases hw with h | h <;> rw [h] <;> assumption
    rw [step, no]
    dsimp only
    rw [ite_eq_left hw, slotsOf_one]
    -- The names are those that the reader gives to the types.
    obtain ⟨fields', _, e'⟩ := (rectype_iff (s := { types := J.TYPES, tags := [], globals := [], mems := [], tables := [], funcs := [], datas := [], elems := [] }) rfl once ok hw).mp (by rw [show d.words = us from eu]; exact g)
    have e₁ : names = d.typeNames := congrArg IdCtxt.TYPES e'
    rw [e₁]; show _ = d.typeNames.map _; unfold Declaration.typeNames; rw [List.map_map]; rfl
  | export_ _ _ =>
    have ew : d.word = "export" := (List.cons.inj (List.cons.inj eu).2).1
    rw [step, ew, n₄]; rfl
  | start _ =>
    have ew : d.word = "start" := (words_one eu).1
    rw [step, ew, n₅]; rfl
  | data hi g =>
    obtain ⟨ew, e⟩ := words_split eu
    obtain ⟨en, _, _⟩ := (id_split ok (noId_strings g)).mp ⟨e, hi⟩
    rw [step, ew, n₆, ← en]; rfl
  | dataAt hi g g' g'' =>
    obtain ⟨ew, e⟩ := data_split eu
    obtain ⟨en, _, _⟩ := (id_split ok (noId_data g g')).mp ⟨e, hi⟩
    rw [step, ew, n₆, ← en]; rfl
  | elem hi g =>
    obtain ⟨ew, e⟩ := words_split eu
    obtain ⟨en, _, _⟩ := (id_split ok (noId_segment g)).mp ⟨e, hi⟩
    rw [step, ew, n₇, ← en]; rfl
  | import_ g =>
    obtain ⟨ew, e⟩ := words_one eu
    rw [step, ew, n₃]
    show (if isCompact d.nodes then _ else _) = _
    generalize d.nodes = ns at ok e
    cases g with
    | @one w us nm_1 e₁ g i =>
      obtain ⟨hc, t, m, rfl, rfl, em, okm⟩ := isCompact_words ok e (name_word g)
      have no : ¬isCompact (.atom t :: m) = true := fun h => by
        obtain ⟨w, more, e', hw⟩ := itemIs_first i
        rcases hc.mp h with h | ⟨_, h⟩ <;> rw [e'] at h
        · cases h
        · exact hw (List.cons.inj h).1
      rw [ite_eq_right no]
      cases i with
      | @mk w' us' nm_2 name xt g' gx =>
        obtain ⟨t', m', rfl, _, okm', rfl, rfl⟩ := cut_token okm (name_word g') em
        exact extern_names okm' gx
    | @items w us nm_1 es g is =>
      obtain ⟨hc, t, m, rfl, rfl, em, okm⟩ := isCompact_words ok e (name_word g)
      rw [ite_eq_left (hc.mpr (itemsAre_first is))]
      obtain ⟨h₁, h₂, h₃, h₄⟩ := items_cut m okm
      have ⟨e₁, each⟩ := items_each itemIs_balanced h₂ h₄ is (y := []) (by rw [← h₁, em, List.append_nil]) nofun
      have none_ : (itemsOf m).2 = [] := no_words e₁
      show (if (itemsOf m).2.isEmpty then _ else _) = _
      rw [none_, items_slots h₂ each]; rfl
    | @names w us vs nm_1 xt es g is gx =>
      obtain ⟨hc, t, m, rfl, rfl, em, okm⟩ := isCompact_words ok e (name_word g)
      have compact : us ++ vs = [] ∨ ∃ more, us ++ vs = "(" :: more := by
        rcases itemsAre_first is with rfl | ⟨more, rfl⟩
        · obtain ⟨more, rfl⟩ := externalIs_first gx; exact .inr ⟨more, rfl⟩
        · exact .inr ⟨more ++ vs, rfl⟩
      rw [ite_eq_left (hc.mpr compact)]
      obtain ⟨h₁, h₂, h₃, h₄⟩ := items_cut m okm
      have ⟨e₁, each⟩ := items_each namedIs_balanced h₂ h₄ is (y := vs) (by rw [← h₁, em]) (externalIs_no_item gx)
      have some_ : (itemsOf m).2.isEmpty = false := by
        cases hm : (itemsOf m).2 with
        | nil => rw [hm] at e₁; obtain ⟨more, rfl⟩ := externalIs_first gx; cases e₁
        | cons _ _ => rfl
      show (if (itemsOf m).2.isEmpty then _ else (itemsOf m).1.flatMap fun _ => (externNames (itemsOf m).2).map fun p => (p.1, none)) = _
      rw [some_, names_slots each, extern_names h₃ (e₁ ▸ gx)]; rfl

/-! ## All names -/

theorem all_names (once : Once J.TYPES) {ds : List Declaration} (ok : ∀ d ∈ ds, d.Ok) (h : DeclsAre J s c (wordsOfAll ds) es) : ds.flatMap namesIn = slotsOf es := by
  induction ds generalizing c es with
  | nil =>
    generalize eu : wordsOfAll [] = us at h
    cases h with
    | nil => rfl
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
      rw [List.flatMap_cons, slotsOf_append, names_in once okd.2 g, ih (fun d hd => ok d (List.mem_cons_of_mem _ hd)) h]

/-- The names of a context, as the reader has them. -/
structure Scope.Has (s : Scope) (J : IdCtxt) : Prop where
  types : s.types = J.TYPES
  tags : s.tags = J.TAGS
  globals : s.globals = J.GLOBALS
  mems : s.mems = J.MEMS
  tables : s.tables = J.TABLES
  funcs : s.funcs = J.FUNCS
  datas : s.datas = J.DATAS
  elems : s.elems = J.ELEMS

/-- No name is there twice in one list. -/
structure OnceEach (J : IdCtxt) : Prop where
  types : Once J.TYPES
  tags : Once J.TAGS
  globals : Once J.GLOBALS
  mems : Once J.MEMS
  tables : Once J.TABLES
  funcs : Once J.FUNCS
  datas : Once J.DATAS
  elems : Once J.ELEMS

/-- spec 016 FR2: the names of a module are read where none is there twice. -/
theorem scopeOf_iff {ds : List Declaration} : Reads (scopeOf ds) s ↔ s.Has (ctxOf (ds.flatMap namesIn)) ∧ s.fields = [] ∧ s.defs = #[] ∧ OnceEach (ctxOf (ds.flatMap namesIn)) := by
  have step : scopeOf ds = unique "type" (namesFor .type (ds.flatMap namesIn)) ((ds.getLast?.map (·.source)).getD []) >>= fun _ => unique "tag" (namesFor .tag (ds.flatMap namesIn)) ((ds.getLast?.map (·.source)).getD []) >>= fun _ =>
      unique "global" (namesFor .global (ds.flatMap namesIn)) ((ds.getLast?.map (·.source)).getD []) >>= fun _ => unique "memory" (namesFor .memory (ds.flatMap namesIn)) ((ds.getLast?.map (·.source)).getD []) >>= fun _ =>
      unique "table" (namesFor .table (ds.flatMap namesIn)) ((ds.getLast?.map (·.source)).getD []) >>= fun _ => unique "function" (namesFor .func (ds.flatMap namesIn)) ((ds.getLast?.map (·.source)).getD []) >>= fun _ =>
      unique "data segment" (namesFor .data (ds.flatMap namesIn)) ((ds.getLast?.map (·.source)).getD []) >>= fun _ => unique "element segment" (namesFor .elem (ds.flatMap namesIn)) ((ds.getLast?.map (·.source)).getD []) >>= fun _ =>
      pure ⟨namesFor .type (ds.flatMap namesIn), namesFor .tag (ds.flatMap namesIn), namesFor .global (ds.flatMap namesIn), namesFor .memory (ds.flatMap namesIn), namesFor .table (ds.flatMap namesIn), namesFor .func (ds.flatMap namesIn), namesFor .data (ds.flatMap namesIn),
        namesFor .elem (ds.flatMap namesIn), [], #[]⟩ := rfl
  rw [step]
  simp only [reads_bind, reads_unique, reads_pure, exists_const]
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, rfl⟩
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩
  · rintro ⟨⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈⟩, e₉, e₁₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩
    refine ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, ?_⟩
    obtain ⟨a, b, c, d, e, f, g, h, i, j⟩ := s
    dsimp only at *
    rw [e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, e₁₀]; rfl

end Wasm.Text
