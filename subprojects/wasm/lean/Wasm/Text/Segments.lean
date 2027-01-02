import Wasm.Text.Parts

/-!
# The parts of segments

Where a segment begins, and its elements: each part is read as what the grammar derives from its words (spec 016 FR2).
-/

namespace Wasm.Text

variable {I : Around} {J : IdCtxt} {s : Scope} {ns ms rest : List Node} {us vs : List String} {w : String}

/-! ## Words that begin no instruction -/

/-- Words that stand in the brackets of other things. -/
def notStarts : List String := ["offset", "item", "memory", "table", "ref", "func", "elem", "data", "export", "import", "declare", "type", "param", "result", "local", "mut", "extern", "null", "final", "sub", "then"]

theorem no_start (h : w ∈ notStarts) : isStart w = false := by
  have rows : ∀ n ∈ notStarts.map numberOf, ¬n ∈ plainRows.map fun p => numberOf p.1 := by decide +kernel
  have rest : ∀ v ∈ notStarts, keywordsByHand.contains v = false ∧ isBlockWord v = false := by decide +kernel
  have row : rowOf[w]? = none := by
    refine Std.HashMap.getElem?_ofList_of_contains_eq_false ?_
    cases hc : (plainRows.map Prod.fst).contains w with
    | false => rfl
    | true =>
      obtain ⟨p, hp, e⟩ := List.mem_map.mp (List.contains_iff_mem.mp hc)
      exact absurd (List.mem_map.mpr ⟨p, hp, by rw [e]⟩) (rows _ (List.mem_map.mpr ⟨w, h, rfl⟩))
  simp only [isStart, isInstr, row, rest w h, Option.isSome_none, Bool.or_self]

theorem fold_word {us : List String} {is : List Instr} (g : Spec.Tfoldedinstr_ J us is) : ∃ v more, us = "(" :: v :: more ∧ isStart v = true := by
  obtain ⟨v, more, rfl, _, hv⟩ := fold_group g; exact ⟨v, more ++ [")"], rfl, hv⟩

/-! ## Groups -/

theorem group_here {word : String} (ok : OkAll ns) (letter : (word.toList.head?.any fun c => 'a' ≤ c && c ≤ 'z') = true) {inner more : List String} (balanced : Balanced inner) (e : wordsOf ns = "(" :: word :: (inner ++ ")" :: more)) :
    ∃ inside rest, group? word ns = some (inside, rest) ∧ wordsOf inside = inner ∧ wordsOf rest = more ∧ OkAll inside ∧ OkAll rest := by
  obtain ⟨source, u, inside, rest, rfl, rfl, rfl, rfl⟩ := cut_group ok letter balanced e
  refine ⟨inside, rest, ?_, rfl, rfl, ok.1.2, ok.2⟩
  show (if u.text = u.text then some (inside, rest) else none) = _
  rw [ite_eq_left rfl]

theorem group_words {word : String} {inside : List Node} (ok : OkAll ns) (h : group? word ns = some (inside, rest)) : ∃ n, ns = n :: rest ∧ n.words = "(" :: word :: (wordsOf inside ++ [")"]) ∧ wordsOf ns = "(" :: word :: (wordsOf inside ++ ")" :: wordsOf rest) ∧ OkAll inside ∧ OkAll rest := by
  obtain ⟨n, rfl, e, oks⟩ := group_some h
  exact ⟨n, rfl, e, by show n.words ++ wordsOf rest = _; rw [e]; simp, oks ok⟩

theorem group_not {word : String} (ok : OkAll ns) (letter : (word.toList.head?.any fun c => 'a' ≤ c && c ≤ 'z') = true) (h : ∀ more, wordsOf ns ≠ "(" :: word :: more) : group? word ns = none :=
  (group_none ok letter).mpr fun ⟨r, e⟩ => h r e.symm

/-! ## Offsets, and expressions of elements -/

theorem instrs_unique (f : I.Fits J) (ok : OkAll ns) {is js : List Instr} (g : Spec.Tinstrs_ J (wordsOf ns) is) (h : Spec.Tinstrs_ J (wordsOf ns) js) : is = js := seq_unique f ok (derived_seq g _ _ f ok rfl) (derived_seq h _ _ f ok rfl)

theorem fold_alone {us : List String} {is : List Instr} (g : Spec.Tfoldedinstr_ J us is) : Spec.Tinstrs_ J us is := by simpa using Spec.Tinstrs_.instrs g derived_nil

/-- An expression in brackets behind this word, or one folded instruction in its place: what the two grammars have that say so. -/
def Within (J : IdCtxt) (word : String) (G : List String → Expr → Prop) : Prop :=
  ∀ {us : List String} {e : Expr}, G us e ↔ (∃ bs, us = "(" :: word :: (bs ++ [")"]) ∧ Spec.Texpr_ J bs e) ∨ ∃ is, Spec.Tfoldedinstr_ J us is ∧ G ("(" :: word :: (us ++ [")"])) e

theorem within_offset : Within J "offset" (Spec.Toffsetexpr_ J) := fun {us e} => by
  constructor
  · intro g
    cases g with
    | mk g => exact .inl ⟨_, by simp, g⟩
    | abbrev_foldedinstr g h => exact .inr ⟨_, g, by simpa using h⟩
  · rintro (⟨bs, rfl, g⟩ | ⟨is, g, h⟩)
    · simpa using Spec.Toffsetexpr_.mk g
    · exact .abbrev_foldedinstr g (by simpa using h)

theorem within_item : Within J "item" (Spec.Telemexpr_ J) := fun {us e} => by
  constructor
  · intro g
    cases g with
    | mk g => exact .inl ⟨_, by simp, g⟩
    | abbrev_foldedinstr g h => exact .inr ⟨_, g, by simpa using h⟩
  · rintro (⟨bs, rfl, g⟩ | ⟨is, g, h⟩)
    · simpa using Spec.Telemexpr_.mk g
    · exact .abbrev_foldedinstr g (by simpa using h)

theorem group_inner {w : String} {a b : List String} (e : "(" :: w :: (a ++ [")"]) = "(" :: w :: (b ++ [")"])) : a = b := List.append_cancel_right (List.cons.inj (List.cons.inj e).2).2

variable {word : String} {G : List String → Expr → Prop}

/-- What stands in brackets there is the expression in them, as a folded instruction's own brackets are none of these. -/
theorem Within.group (g : Within J word G) (hw : word ∈ notStarts) {us : List String} {e : Expr} : G ("(" :: word :: (us ++ [")"])) e ↔ Spec.Texpr_ J us e := by
  rw [g]
  constructor
  · rintro (⟨bs, e', h⟩ | ⟨is, h, _⟩)
    · exact group_inner e' ▸ h
    · obtain ⟨v, more, e', hv⟩ := fold_word h
      obtain ⟨rfl, _⟩ := List.cons.inj (List.cons.inj e').2
      rw [no_start hw] at hv; cases hv
  · intro h; exact .inl ⟨us, rfl, h⟩

/-- A folded instruction alone is an expression with what it stands for. -/
theorem Within.fold (g : Within J word G) (hw : word ∈ notStarts) {n : Node} {e : Expr} (h : Spec.Tfoldedinstr_ J n.words e) : G n.words e :=
  g.mpr (.inr ⟨_, h, (g.group hw).mpr (.mk (fold_alone h))⟩)

theorem Within.fold' (g : Within J word G) (hw : word ∈ notStarts) {us : List String} {e : Expr} (h : Spec.Tfoldedinstr_ J us e) : G us e := g.mpr (.inr ⟨_, h, (g.group hw).mpr (.mk (fold_alone h))⟩)

theorem Within.whole (g : Within J word G) (hw : word ≠ "(" ∧ word ≠ ")") {us : List String} {e : Expr} (h : G us e) : Whole us := by
  rcases g.mp h with ⟨bs, rfl, ⟨s⟩⟩ | ⟨is, s, _⟩
  · exact .inr ⟨word :: bs, by simp, (balanced_word hw).append (all_closed s).closed.balanced⟩
  · obtain ⟨v, more, rfl, b, _⟩ := fold_group s
    exact .inr ⟨v :: more, rfl, b⟩

theorem exprIn_eq : exprIn I word ns = match group? word ns with | some (inside, rest) => expr I inside >>= fun e => pure (e, rest) | none => oneFolded I ns := by
  unfold exprIn; split <;> rename_i h <;> simp only [h] <;> rfl

/-- spec 016 FR2: where a segment begins, and its elements, are read as the grammar has them. -/
theorem exprIn_iff (f : I.Fits J) (g : Within J word G) (hw : word ∈ notStarts) (letter : (word.toList.head?.any fun c => 'a' ≤ c && c ≤ 'z') = true) (ok : OkAll ns) {e : Expr} : Reads (exprIn I word ns) (e, rest) ↔ ∃ n, ns = n :: rest ∧ G n.words e := by
  rw [exprIn_eq]
  cases hg : group? word ns with
  | some p =>
    obtain ⟨inside, more⟩ := p
    obtain ⟨n, rfl, words, _, oki, _⟩ := group_words ok hg
    show Reads (expr I inside >>= fun e => pure (e, more)) (e, rest) ↔ _
    rw [reads_bind]
    constructor
    · rintro ⟨e', h, h'⟩; cases reads_pure.mp h'
      exact ⟨n, rfl, by rw [words]; exact (g.group hw).mpr ((expr_iff f oki).mp h)⟩
    · rintro ⟨n', same, h⟩; cases same
      rw [words, g.group hw] at h
      exact ⟨e, (expr_iff f oki).mpr h, reads_pure.mpr rfl⟩
  | none =>
    show Reads (oneFolded I ns) (e, rest) ↔ _
    rw [folded_iff f ok]
    constructor
    · rintro ⟨n, rfl, h⟩; exact ⟨n, rfl, g.fold hw h⟩
    · rintro ⟨n, rfl, h⟩
      refine ⟨n, rfl, ?_⟩
      rcases g.mp h with ⟨bs, e', _⟩ | ⟨is, s, h'⟩
      · refine absurd (show wordsOf (n :: rest) = "(" :: word :: (bs ++ ")" :: wordsOf rest) from ?_) (fun e => (group_none ok letter).mp hg ⟨_, e.symm⟩)
        show n.words ++ wordsOf rest = _; rw [e']; simp
      · obtain ⟨x⟩ := (g.group hw).mp h'
        have one : OkAll [n] := ⟨ok.1, trivial⟩
        have := instrs_unique f one (is := is) (js := e) (by simpa [wordsOf] using fold_alone s) (by simpa [wordsOf] using x)
        exact this ▸ s

/-! ## Lists -/

/-- A list of things that are one node each. -/
theorem list_nodes {β : Type} {G : List String → β → Prop} (one : ∀ {us : List String} {b : β}, G us b → Whole us) (ok : OkAll ns) {bs : List β} : Spec.Tlist G (wordsOf ns) bs ↔ ns.length = bs.length ∧ (∀ n b, (n, b) ∈ List.zip ns bs → G n.words b) ∧ bs.length < 2 ^ 32 := by
  have zip_words {n : Node} {b : β} {bs : List β} (h : (n, b) ∈ List.zip ns bs) : (b, n.words) ∈ List.zip bs (ns.map (·.words)) := by
    obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp h
    have hi' : i < (List.zip ns bs).length := hi
    rw [List.length_zip] at hi'
    have e : ns[i] = n ∧ bs[i] = b := by simpa using e
    exact List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp [e.1, e.2]⟩
  constructor
  · intro g
    generalize e : wordsOf ns = us at g
    obtain ⟨same, each, small⟩ := g
    rename_i bss
    have := wholes_nodes ok (all_whole one (bs := bs) same.symm fun us b hm => each b us (mem_zip_swap hm)) e.symm
    subst this
    exact ⟨by simpa using same.symm, fun n b hm => each b n.words (zip_words hm), small⟩
  · rintro ⟨same, each, small⟩
    rw [words_flatten]
    refine .mk (by simpa using same.symm) (fun b us hm => ?_) small
    obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp hm
    have hi' : i < (List.zip bs (ns.map (·.words))).length := hi
    rw [List.length_zip, List.length_map] at hi'
    have e : bs[i] = b ∧ (ns[i]).words = us := by simpa using e
    rw [← e.1, ← e.2]
    exact each _ _ (List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩)

theorem list_whole {β : Type} {G : List String → β → Prop} (one : ∀ {us : List String} {b : β}, G us b → Whole us) {us : List String} {bs : List β} (g : Spec.Tlist G us bs) : Balanced us := by
  obtain ⟨same, each, _⟩ := g
  exact flatten_balanced (all_whole one same.symm fun us b hm => each b us (mem_zip_swap hm))

theorem item_whole {us : List String} {e : Expr} (g : Spec.Telemexpr_ J us e) : Whole us := within_item.whole (by decide) g
theorem funcidx_whole {us : List String} {x : Idx} (g : Spec.Tfuncidx_ J us x) : Whole us := by obtain ⟨g⟩ := g; obtain ⟨w, e, hw⟩ := index_words g; exact .inl ⟨w, e, hw⟩

/-- The elements of a segment. -/
theorem elements_iff' (f : I.Fits J) (ok : OkAll ns) {es : List Expr} : Reads (elements I ns) es ↔ Spec.Tlist (Spec.Telemexpr_ J) (wordsOf ns) es := by
  have step : elements I ns = allOf (exprIn I "item") ns.length [] ns >>= fun es => few es ns >>= fun _ => pure es := rfl
  rw [step, list_nodes item_whole ok]
  constructor
  · intro h
    obtain ⟨es', h, h'⟩ := reads_bind.mp h
    obtain ⟨_, small, h'⟩ := reads_bind.mp h'
    cases reads_pure.mp h'
    obtain ⟨more, rfl, same, each⟩ := (allOf_iff (fun ok => exprIn_iff f within_item (by decide) (by decide) ok) ok (Nat.le_refl _)).mp h
    exact ⟨by simpa using same, by simpa using each, reads_few.mp small⟩
  · rintro ⟨same, each, small⟩
    refine reads_bind.mpr ⟨es, (allOf_iff (fun ok => exprIn_iff f within_item (by decide) (by decide) ok) ok (Nat.le_refl _)).mpr ⟨es, by simp, same, each⟩, reads_bind.mpr ⟨(), reads_few.mpr small, reads_pure.mpr rfl⟩⟩

theorem funcidx_iff (f : I.Fits J) (ok : OkAll ns) {x : Idx} : Reads (I.index .funcidx ns) (x, rest) ↔ ∃ n, ns = n :: rest ∧ Spec.Tfuncidx_ J n.words x := by
  rw [aroundIndex_iff f ok]
  constructor
  · rintro ⟨t, rfl, g⟩; exact ⟨_, rfl, g⟩
  · rintro ⟨n, rfl, g⟩
    have g' := g
    obtain ⟨g'⟩ := g'
    obtain ⟨w, e, hw⟩ := index_words g'
    cases n with
    | atom t => exact ⟨t, rfl, g⟩
    | list source inside => exact absurd (List.cons.inj (show "(" :: _ = w :: [] from e)).1.symm hw.1

/-- Functions as elements: each index alone is the instruction that gives the function. -/
theorem functions_iff (f : I.Fits J) (ok : OkAll ns) {es : List Expr} : Reads (functions I ns) es ↔ ∃ xs, Spec.Tlist (Spec.Tfuncidx_ J) (wordsOf ns) xs ∧ es = xs.map fun x => [.REF_FUNC x] := by
  have step : functions I ns = allOf (I.index .funcidx) ns.length [] ns >>= fun xs => few xs ns >>= fun _ => pure (xs.map fun x => [.REF_FUNC x]) := rfl
  rw [step]
  constructor
  · intro h
    obtain ⟨xs, h, h'⟩ := reads_bind.mp h
    obtain ⟨_, small, h'⟩ := reads_bind.mp h'
    obtain ⟨more, e, same, each⟩ := (allOf_iff (fun ok => funcidx_iff f ok) ok (Nat.le_refl _)).mp h
    rw [List.reverse_nil, List.nil_append] at e; subst e
    exact ⟨xs, (list_nodes funcidx_whole ok).mpr ⟨same, each, reads_few.mp small⟩, (reads_pure.mp h').symm⟩
  · rintro ⟨xs, g, rfl⟩
    obtain ⟨same, each, small⟩ := (list_nodes funcidx_whole ok).mp g
    exact reads_bind.mpr ⟨xs, (allOf_iff (fun ok => funcidx_iff f ok) ok (Nat.le_refl _)).mpr ⟨xs, by simp, same, each⟩, reads_bind.mpr ⟨(), reads_few.mpr small, reads_pure.mpr rfl⟩⟩

/-! ## Lists of elements with their type -/

/-- Each function of a list, written as the instruction that gives it. -/
def written_ (bss : List (List String)) : List String := (bss.map fun bs => "(" :: "ref.func" :: (bs ++ [")"])).flatten

theorem func_item {us : List String} {x : Idx} (g : Spec.Tfuncidx_ J us x) : Spec.Telemexpr_ J ("(" :: "ref.func" :: (us ++ [")"])) [.REF_FUNC x] := by
  have plain : Spec.Tplaininstr_ J ("ref.func" :: us) (.REF_FUNC x) := .REF_FUNC g
  have fold : Spec.Tfoldedinstr_ J ("(" :: "ref.func" :: (us ++ [")"])) [.REF_FUNC x] := by
    have := Spec.Tfoldedinstr_.abbrev_plaininstr (bs := "ref.func" :: us) (bs_1 := []) (instrs := []) (instrs_1 := [.REF_FUNC x]) plain derived_nil (by simpa using derived_one (.plaininstr plain))
    simpa using this
  exact within_item.mpr (.inr ⟨_, fold, (within_item.group (by decide)).mpr (.mk (fold_alone fold))⟩)

/-- What an element says that is such an instruction. -/
theorem item_func (f : I.Fits J) {us : List String} {x : Idx} (g : Spec.Tfuncidx_ J us x) {n : Node} (ok : n.Ok) (e : n.words = "(" :: "ref.func" :: (us ++ [")"])) {is : Expr} (h : Spec.Telemexpr_ J n.words is) : is = [.REF_FUNC x] := by
  have one : OkAll [n] := ⟨ok, trivial⟩
  have a := (exprIn_iff (rest := []) f within_item (by decide) (by decide) one).mpr ⟨n, rfl, h⟩
  have b := (exprIn_iff (rest := []) f within_item (by decide) (by decide) one).mpr ⟨n, rfl, by rw [e]; exact func_item g⟩
  unfold Reads at a b; rw [a] at b; exact (Prod.mk.inj (Except.ok.inj b)).1

/-- A list of functions, as a list of the instructions that give them, is a list of elements and says the same. -/
theorem list_func (f : I.Fits J) {bss : List (List String)} {xs : List Idx} (same : xs.length = bss.length) (each : ∀ x bs, (x, bs) ∈ List.zip xs bss → Spec.Tfuncidx_ J bs x) {ns : List Node} (ok : OkAll ns) (e : wordsOf ns = written_ bss) {es : List Expr} :
    Spec.Tlist (Spec.Telemexpr_ J) (wordsOf ns) es ↔ es = xs.map (fun x => [.REF_FUNC x]) ∧ xs.length < 2 ^ 32 := by
  rw [list_nodes item_whole ok]
  have whole : ∀ u ∈ bss.map fun bs => "(" :: "ref.func" :: (bs ++ [")"]), Whole u := by
    intro u hu
    obtain ⟨bs, hb, rfl⟩ := List.mem_map.mp hu
    obtain ⟨x, hx⟩ := mem_zip_of same hb
    obtain ⟨g⟩ := each x bs hx
    obtain ⟨w, rfl, hw⟩ := index_words g
    exact .inr ⟨["ref.func", w], rfl, (balanced_word (by decide)).append (balanced_word hw)⟩
  have words := wholes_nodes ok whole e.symm
  have len : ns.length = bss.length := by have := congrArg List.length words; simpa using this.symm
  have at_ (i : Nat) (h : i < ns.length) : ns[i].words = "(" :: "ref.func" :: (bss[i] ++ [")"]) ∧ Spec.Tfuncidx_ J bss[i] (xs[i]'(by omega)) := by
    refine ⟨?_, each _ _ (List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩)⟩
    have := congrArg (·[i]?) words
    simp only [List.getElem?_map, List.getElem?_eq_getElem h, List.getElem?_eq_getElem (show i < bss.length by omega), Option.map_some, Option.some.injEq] at this
    exact this.symm
  constructor
  · rintro ⟨same', each', small⟩
    refine ⟨List.ext_getElem (by simp; omega) fun i h₁ h₂ => ?_, by omega⟩
    have hi : i < ns.length := by omega
    have g := each' ns[i] es[i] (List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩)
    rw [item_func f (at_ i hi).2 (ok_mem ok _ (List.getElem_mem hi)) (at_ i hi).1 g]; simp
  · rintro ⟨rfl, small⟩
    refine ⟨by simp; omega, fun n b hm => ?_, by simpa using small⟩
    obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp hm
    have hi' : i < (List.zip ns (xs.map fun x => [Instr.REF_FUNC x])).length := hi
    rw [List.length_zip, List.length_map] at hi'
    have e : ns[i] = n ∧ [Instr.REF_FUNC xs[i]] = b := by simpa using e
    rw [← e.1, ← e.2, (at_ i (by omega)).1]; exact func_item (at_ i (by omega)).2

/-! ## Writing what the grammar writes -/

/-- The node `(ref.func x)`. -/
def funcNode (n : Node) : Node := .list [] [.atom ⟨"ref.func", .word, []⟩, n]

theorem funcNode_words (n : Node) : (funcNode n).words = "(" :: "ref.func" :: (n.words ++ [")"]) := by simp [funcNode, Node.words, wordsOf]
theorem funcNode_ok {n : Node} (ok : n.Ok) : (funcNode n).Ok := ⟨keyword_node (by decide), ok, trivial⟩

/-- Nodes that give what such a list says, from the nodes of the indices. -/
theorem written_nodes (ok : OkAll ns) : OkAll (ns.map funcNode) ∧ wordsOf (ns.map funcNode) = written_ (ns.map (·.words)) := by
  induction ns with
  | nil => exact ⟨trivial, rfl⟩
  | cons n ns ih =>
    have ih := ih ok.2
    refine ⟨⟨funcNode_ok ok.1, ih.1⟩, ?_⟩
    show (funcNode n).words ++ wordsOf (ns.map funcNode) = _
    rw [funcNode_words, ih.2]; simp [written_]

/-! ## `Telemlist_` -/

theorem isAt_iff (ok : OkAll ns) (hw : w ≠ "(" ∧ w ≠ ")") : isAt w ns = true ↔ ∃ more, wordsOf ns = w :: more := by
  constructor
  · intro h
    cases ns with
    | nil => cases h
    | cons n ns =>
      cases n with
      | list _ _ => cases h
      | atom t => exact ⟨wordsOf ns, by rw [words_atom, beq_iff_eq.mp (show (t.text == w) = true from h)]⟩
  · rintro ⟨more, e⟩
    obtain ⟨t, m, rfl, _, _, rfl, _⟩ := cut_token ok hw e
    exact beq_self_eq_true _

theorem reference_func : Spec.Treftype_ J ["(", "ref", "func", ")"] (.REF none .FUNC) := by
  have := Spec.Treftype_.mk (I := J) (null? := none) (bs? := none) (bs_1 := ["func"]) rfl (by simp [zip?]) (.absheaptype .FUNC)
  simpa using this

/-- Elements with their type: what stands behind the type is read by what stands there, so an index isn't one. -/
theorem elemlist_words (f : I.Fits J) (ok : OkAll ns) {rt : RefType} {es : List Expr} :
    Spec.Telemlist_ J (wordsOf ns) (rt, es) ↔ (∃ n ms, ns = n :: ms ∧ Spec.Treftype_ J n.words rt ∧ Spec.Tlist (Spec.Telemexpr_ J) (wordsOf ms) es) ∨
      ∃ t ms xs, ns = .atom t :: ms ∧ t.text = "func" ∧ Spec.Tlist (Spec.Tfuncidx_ J) (wordsOf ms) xs ∧ rt = .REF none .FUNC ∧ es = xs.map fun x => [.REF_FUNC x] := by
  constructor
  · intro g
    generalize e : wordsOf ns = us at g
    cases g with
    | mk g h =>
      obtain ⟨m₁, m₂, rfl, ok₁, ok₂, rfl, rfl⟩ := cut_list ok (ref_one g).1 e
      obtain ⟨n, rfl⟩ := (ref_one g).2.2 _ ok₁ rfl
      exact .inl ⟨n, m₂, rfl, by simpa [wordsOf] using g, h⟩
    | @abbrev_func xs bss v same each h =>
      obtain ⟨t, m, rfl, okt, okm, ht, e'⟩ := cut_token (w := "func") ok (by decide) (by simpa using e)
      have words := wholes_nodes okm (all_whole (G := Spec.Tfuncidx_ J) funcidx_whole same.symm fun us x hm => each x us (mem_zip_swap hm)) e'.symm
      subst words
      obtain ⟨ok', e''⟩ := written_nodes okm
      -- What the abbreviation writes, as nodes.
      have okw : OkAll (Node.list [] [.atom ⟨"ref", .word, []⟩, .atom ⟨"func", .word, []⟩] :: m.map funcNode) := ⟨⟨keyword_node (by decide), keyword_node (by decide), trivial⟩, ok'⟩
      have ew : wordsOf (Node.list [] [.atom ⟨"ref", .word, []⟩, .atom ⟨"func", .word, []⟩] :: m.map funcNode) = ["(", "ref", "func", ")"] ++ ((m.map (·.words)).map fun bs_1 => ["(", "ref.func"] ++ bs_1 ++ [")"]).flatten := by
        show "(" :: "ref" :: "func" :: ")" :: wordsOf (m.map funcNode) = _
        rw [e'']; simp [written_]
      generalize eu : ["(", "ref", "func", ")"] ++ ((m.map (·.words)).map fun bs_1 => ["(", "ref.func"] ++ bs_1 ++ [")"]).flatten = us at h
      rw [eu] at ew
      cases h with
      | mk g h =>
        obtain ⟨m₁, m₂, em, ok₁, ok₂, rfl, rfl⟩ := cut_list okw (ref_one g).1 ew
        obtain ⟨n, rfl⟩ := (ref_one g).2.2 _ ok₁ rfl
        obtain ⟨rfl, rfl⟩ := List.cons.inj em
        have hr := ref_unique (f.once .typeidx) (by simpa [wordsOf, Node.words] using g) (reference_func (J := J))
        obtain ⟨rfl, small⟩ := (list_func f same each ok' e'').mp h
        refine .inr ⟨t, m, xs, rfl, ht, ?_, hr, rfl⟩
        rw [words_flatten]; exact .mk same each small
      | abbrev_func _ _ _ => simp at eu
  · rintro (⟨n, ms, rfl, g, h⟩ | ⟨t, ms, xs, rfl, ht, g, rfl, rfl⟩)
    · exact .mk g h
    · obtain ⟨same, each, small⟩ := (list_nodes funcidx_whole ok.2).mp g
      have same : xs.length = (ms.map (·.words)).length := by simpa using same.symm
      have each : ∀ x bs, (x, bs) ∈ List.zip xs (ms.map (·.words)) → Spec.Tfuncidx_ J bs x := by
        intro x bs hm
        obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp hm
        have hi' : i < (List.zip xs (ms.map (·.words))).length := hi
        rw [List.length_zip] at hi'; simp only [List.length_map] at hi' same
        have e : xs[i] = x ∧ (ms[i]).words = bs := by simpa using e
        rw [← e.1, ← e.2]
        exact each _ _ (List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩)
      obtain ⟨ok', e'⟩ := written_nodes ok.2
      have elems := (list_func f same each ok' e' (es := xs.map fun x => [.REF_FUNC x])).mpr ⟨rfl, small⟩
      rw [e'] at elems
      have := Spec.Telemlist_.abbrev_func (v := (.REF none .FUNC, xs.map fun x => [.REF_FUNC x])) same each (by
        have := Spec.Telemlist_.mk (reference_func (J := J)) elems
        simpa [written_] using this)
      rw [words_flatten]
      simpa [Node.words, ht] using this

/-- spec 016 FR2: the elements of a segment with their type are read as the grammar has them, also where they are only functions. -/
theorem elemlist_iff (f : I.Fits J) (ok : OkAll ns) {rt : RefType} {es : List Expr} : Reads (elemlist I ns) (rt, es) ↔ Spec.Telemlist_ J (wordsOf ns) (rt, es) := by
  rw [elemlist_words f ok]
  unfold elemlist
  by_cases h : isAt "func" ns = true
  · rw [ite_eq_left h]
    obtain ⟨more, e⟩ := (isAt_iff ok (by decide)).mp h
    obtain ⟨t, m, rfl, okt, okm, ht, _⟩ := cut_token ok (by decide) e
    show Reads (functions I m >>= fun es => pure (.REF none .FUNC, es)) (rt, es) ↔ _
    rw [reads_bind]
    constructor
    · rintro ⟨es', h, h'⟩; cases reads_pure.mp h'
      obtain ⟨xs, g, rfl⟩ := (functions_iff f okm).mp h
      exact .inr ⟨t, m, xs, rfl, ht, g, rfl, rfl⟩
    · rintro (⟨n, ms, e', g, _⟩ | ⟨t', ms, xs, e', _, g, rfl, rfl⟩)
      · cases e'
        have g : Spec.Treftype_ J [t.text] rt := g
        have := short_iff.mpr g
        rw [ht] at this; cases this
      · cases e'; exact ⟨_, (functions_iff f okm).mpr ⟨xs, g, rfl⟩, reads_pure.mpr rfl⟩
  · rw [ite_eq_right h]
    show Reads (reftype I.scope ns >>= fun p => elements I p.2 >>= fun es => pure (p.1, es)) (rt, es) ↔ _
    rw [reads_bind]
    constructor
    · rintro ⟨⟨rt', rest⟩, hr, h'⟩
      obtain ⟨es', he, h'⟩ := reads_bind.mp h'
      cases reads_pure.mp h'
      obtain ⟨n, rfl, g⟩ := (reftype_iff f.types (f.once .typeidx) ok).mp hr
      exact .inl ⟨n, rest, rfl, g, (elements_iff' f ok.2).mp he⟩
    · rintro (⟨n, ms, rfl, g, g'⟩ | ⟨t, ms, xs, rfl, ht, _⟩)
      · exact ⟨(rt, ms), (reftype_iff f.types (f.once .typeidx) ok).mpr ⟨n, rfl, g⟩, reads_bind.mpr ⟨es, (elements_iff' f ok.2).mpr g', reads_pure.mpr rfl⟩⟩
      · exact absurd ((isAt_iff ok (by decide)).mpr ⟨wordsOf ms, by rw [words_atom, ht]⟩) h

/-! ## The memory or the table of a segment -/

/-- An index in brackets, or 0. -/
theorem memuse_words {us : List String} {x : Idx} : Spec.Tmemuse_ J us x ↔ (∃ bs, us = "(" :: "memory" :: (bs ++ [")"]) ∧ Indexed J .memidx bs x) ∨ us = [] ∧ x = 0 := by
  constructor
  · intro g
    cases g with
    | mk g => exact .inl ⟨_, by simp, g⟩
    | «abbrev» g =>
      generalize e : ["(", "memory", "0", ")"] = us at g
      cases g with
      | mk g =>
        have e := group_inner (w := "memory") (a := ["0"]) (by simpa using e)
        subst e
        exact .inr ⟨rfl, (Indexed.zero (I := J) (s := .memidx) (b := []) g rfl).1⟩
      | «abbrev» _ => cases e
  · rintro (⟨bs, rfl, g⟩ | ⟨rfl, rfl⟩)
    · simpa using Spec.Tmemuse_.mk g
    · exact Spec.Tmemuse_.abbrev (.mk (bs := ["0"]) (zero_read (I := J) .memidx))

theorem tableuse_words {us : List String} {x : Idx} : Spec.Ttableuse_ J us x ↔ (∃ bs, us = "(" :: "table" :: (bs ++ [")"]) ∧ Indexed J .tableidx bs x) ∨ us = [] ∧ x = 0 := by
  constructor
  · intro g
    cases g with
    | mk g => exact .inl ⟨_, by simp, g⟩
    | «abbrev» g =>
      generalize e : ["(", "table", "0", ")"] = us at g
      cases g with
      | mk g =>
        have e := group_inner (w := "table") (a := ["0"]) (by simpa using e)
        subst e
        exact .inr ⟨rfl, (Indexed.zero (I := J) (s := .tableidx) (b := []) g rfl).1⟩
      | «abbrev» _ => cases e
  · rintro (⟨bs, rfl, g⟩ | ⟨rfl, rfl⟩)
    · simpa using Spec.Ttableuse_.mk g
    · exact Spec.Ttableuse_.abbrev (.mk (bs := ["0"]) (zero_read (I := J) .tableidx))

theorem useOr0_eq {word : String} {sp : Space} : useOr0 I word sp ns = match group? word ns with | some (inside, rest) => I.index sp inside >>= fun p => done p.2 >>= fun _ => pure (p.1, rest) | none => pure (0, ns) := by
  unfold useOr0; split <;> rename_i h <;> simp only [h] <;> rfl

/-- Which memory or table a segment is for, in front of what begins with something else. -/
theorem useOr0_iff (f : I.Fits J) {word : String} {sp : Space} (letter : (word.toList.head?.any fun c => 'a' ≤ c && c ≤ 'z') = true) (ok : OkAll ns) {x : Idx} :
    Reads (useOr0 I word sp ns) (x, rest) ↔ ∃ ms, ns = ms ++ rest ∧ ((∃ bs, wordsOf ms = "(" :: word :: (bs ++ [")"]) ∧ Indexed J sp bs x) ∨ ms = [] ∧ x = 0 ∧ group? word ns = none) := by
  rw [useOr0_eq]
  cases hg : group? word ns with
  | none =>
    show Reads (pure (0, ns)) (x, rest) ↔ _
    rw [reads_pure]
    constructor
    · intro e; cases e; exact ⟨[], rfl, .inr ⟨rfl, rfl, rfl⟩⟩
    · rintro ⟨ms, rfl, ⟨bs, e, g⟩ | ⟨rfl, rfl, _⟩⟩
      · refine absurd ?_ ((group_none ok letter).mp hg)
        rw [wordsOf_append, e]; exact ⟨_, rfl⟩
      · rfl
  | some p =>
    obtain ⟨inside, more⟩ := p
    obtain ⟨n, rfl, words, _, oki, _⟩ := group_words ok hg
    show Reads (I.index sp inside >>= fun p => done p.2 >>= fun _ => pure (p.1, more)) (x, rest) ↔ _
    rw [reads_bind]
    constructor
    · rintro ⟨⟨y, left⟩, h, h'⟩
      obtain ⟨_, hd, h'⟩ := reads_bind.mp h'
      obtain rfl : left = [] := reads_done.mp hd
      cases reads_pure.mp h'
      obtain ⟨t, rfl, g⟩ := (aroundIndex_iff f oki).mp h
      exact ⟨[n], rfl, .inl ⟨[t.text], by simpa [wordsOf, Node.words] using words, g⟩⟩
    · rintro ⟨ms, e, ⟨bs, e', g⟩ | ⟨rfl, rfl, h⟩⟩
      · obtain ⟨w, rfl, hw⟩ := g.word
        have okm : OkAll ms := by rw [e] at ok; exact (okAll_append.mp ok).1
        obtain ⟨source, src, r, rfl, _⟩ := group_node okm letter (balanced_word hw) e'
        obtain ⟨rfl, rfl⟩ := List.cons.inj e
        have words' : wordsOf inside = [w] := group_inner (w := word) (by rw [← words]; simpa [wordsOf] using e')
        obtain ⟨t, rfl, rfl, _⟩ := atom_of oki words'
        exact ⟨(x, []), (aroundIndex_iff f oki).mpr ⟨t, rfl, g⟩, reads_bind.mpr ⟨(), reads_done.mpr rfl, reads_pure.mpr rfl⟩⟩
      · cases h

/-! ## Data segments -/

/-- What begins as a segment with a place begins with a bracket. -/
theorem offset_first {us : List String} {e : Expr} (g : Spec.Toffsetexpr_ J us e) : ∃ w more, us = "(" :: w :: more ∧ (w = "offset" ∨ isStart w = true) := by
  rcases within_offset.mp g with ⟨bs, rfl, _⟩ | ⟨is, h, _⟩
  · exact ⟨_, _, rfl, .inl rfl⟩
  · obtain ⟨v, more, rfl, hv⟩ := fold_word h; exact ⟨v, more, rfl, .inr hv⟩

theorem offset_no_group {us vs : List String} {e : Expr} (g : Spec.Toffsetexpr_ J us e) {word : String} (hw : word ∈ notStarts) (no : word ≠ "offset") {more : List String} : us ++ vs ≠ "(" :: word :: more := by
  obtain ⟨w, m, rfl, h⟩ := offset_first g
  intro e; cases e
  rcases h with rfl | h
  · exact no rfl
  · rw [no_start hw] at h; cases h

/-- spec 016 FR2: a data segment, behind its name. -/
theorem dataOf_iff (f : I.Fits J) (ok : OkAll ns) {name : Option Name} {e : Entry} : Reads (dataOf I name ns) e ↔
    (∃ bytes, Spec.Tdatastring (wordsOf ns) bytes ∧ e = { decl := .DATA bytes .PASSIVE, names := [name] }) ∨
      ∃ us vs ws x ex bytes, wordsOf ns = us ++ (vs ++ ws) ∧ Spec.Tmemuse_ J us x ∧ Spec.Toffsetexpr_ J vs ex ∧ Spec.Tdatastring ws bytes ∧ e = { decl := .DATA bytes (.ACTIVE x ex), names := [name] } := by
  have passive {bytes : List Byte} (g : Spec.Tdatastring (wordsOf ns) bytes) : ns = [] ∨ ∃ t m, ns = .atom t :: m := by
    cases ns with
    | nil => exact .inl rfl
    | cons n m =>
      cases n with
      | atom t => exact .inr ⟨t, m, rfl⟩
      | list source inside =>
        generalize e : wordsOf (.list source inside :: m) = us at g
        rw [words_list] at e
        cases datastring_words.mp g with
        | nil => cases e
        | cons first _ => cases e; exact absurd rfl (string_word first).1
  have reading (h : ns = [] ∨ ∃ t m, ns = .atom t :: m) : Reads (dataOf I name ns) e ↔ ∃ bytes, Spec.Tdatastring (wordsOf ns) bytes ∧ e = { decl := .DATA bytes .PASSIVE, names := [name] } := by
    have step : dataOf I name ns = strings ns >>= fun bytes => pure { decl := .DATA bytes .PASSIVE, names := [name] } := by
      rcases h with rfl | ⟨t, m, rfl⟩ <;> rfl
    rw [step, reads_bind]
    constructor
    · rintro ⟨bytes, h, h'⟩; exact ⟨bytes, (strings_iff ok).mp h, (reads_pure.mp h').symm⟩
    · rintro ⟨bytes, g, rfl⟩; exact ⟨bytes, (strings_iff ok).mpr g, reads_pure.mpr rfl⟩
  have place {us vs ws : List String} {x : Idx} {ex : Expr} (e : wordsOf ns = us ++ (vs ++ ws)) (g : Spec.Tmemuse_ J us x) (g' : Spec.Toffsetexpr_ J vs ex) : ∃ source inside m, ns = .list source inside :: m := by
    have first : ∃ more, wordsOf ns = "(" :: more := by
      rcases memuse_words.mp g with ⟨bs, rfl, _⟩ | ⟨rfl, _⟩
      · exact ⟨_, e⟩
      · obtain ⟨w, m, rfl, _⟩ := offset_first g'; exact ⟨_, e⟩
    obtain ⟨more, e⟩ := first
    cases ns with
    | nil => cases e
    | cons n m =>
      cases n with
      | atom t => exact absurd (List.cons.inj (show t.text :: wordsOf m = "(" :: more from e)).1 ok.1.2.1
      | list source inside => exact ⟨source, inside, m, rfl⟩
  by_cases h : ns = [] ∨ ∃ t m, ns = .atom t :: m
  · rw [reading h]
    refine ⟨.inl, ?_⟩
    rintro (g | ⟨us, vs, ws, x, ex, bytes, e', g, g', _⟩)
    · exact g
    · obtain ⟨_, _, _, rfl⟩ := place e' g g'
      rcases h with h | ⟨_, _, h⟩ <;> cases h
  · have list_ : ∃ source inside m, ns = .list source inside :: m := by
      cases ns with
      | nil => exact absurd (.inl rfl) h
      | cons n m => cases n with
        | atom t => exact absurd (.inr ⟨t, m, rfl⟩) h
        | list source inside => exact ⟨source, inside, m, rfl⟩
    have step : dataOf I name ns = useOr0 I "memory" .memidx ns >>= fun p => exprIn I "offset" p.2 >>= fun q => strings q.2 >>= fun bytes => pure { decl := .DATA bytes (.ACTIVE p.1 q.1), names := [name] } := by
      obtain ⟨_, _, _, rfl⟩ := list_; rfl
    rw [step, reads_bind]
    constructor
    · rintro ⟨⟨x, more⟩, h₁, h'⟩
      obtain ⟨⟨ex, more'⟩, h₂, h'⟩ := reads_bind.mp h'
      obtain ⟨bytes, h₃, h'⟩ := reads_bind.mp h'
      obtain ⟨ms, rfl, g⟩ := (useOr0_iff f (by decide) ok).mp h₁
      have okm := okAll_append.mp ok
      obtain ⟨n, rfl, g'⟩ := (exprIn_iff f within_offset (by decide) (by decide) okm.2).mp h₂
      refine .inr ⟨wordsOf ms, n.words, wordsOf more', x, ex, bytes, by rw [wordsOf_append]; rfl, memuse_words.mpr ?_, g', (strings_iff okm.2.2).mp h₃, (reads_pure.mp h').symm⟩
      rcases g with g | ⟨rfl, rfl, _⟩
      · exact .inl g
      · exact .inr ⟨rfl, rfl⟩
    · rintro (⟨bytes, g, _⟩ | ⟨us, vs, ws, x, ex, bytes, e', g, g', g'', rfl⟩)
      · exact absurd (passive g) h
      · have bu : Balanced us := by
          rcases memuse_words.mp g with ⟨bs, rfl, h⟩ | ⟨rfl, _⟩
          · obtain ⟨w, rfl, hw⟩ := h.word; exact group_part (by decide) (balanced_word hw)
          · exact balanced_nil
        obtain ⟨m₁, m₂, rfl, ok₁, ok₂, rfl, e₂⟩ := cut_list ok bu e'
        obtain ⟨m₂, m₃, rfl, ok₂', ok₃, rfl, rfl⟩ := cut_list ok₂ (within_offset.whole (by decide) g').balanced e₂
        have one : ∃ n, m₂ = [n] := by
          have := wholes_nodes ok₂' (uss := [wordsOf m₂]) (by simpa using within_offset.whole (by decide) g') (by simp)
          have := congrArg List.length this
          match m₂, this with | [n], _ => exact ⟨n, rfl⟩
        obtain ⟨n, rfl⟩ := one
        refine ⟨(x, [n] ++ m₃), (useOr0_iff f (by decide) ok).mpr ⟨m₁, rfl, ?_⟩, reads_bind.mpr ⟨(ex, m₃), (exprIn_iff f within_offset (by decide) (by decide) ok₂).mpr ⟨n, rfl, by simpa [wordsOf] using g'⟩, reads_bind.mpr ⟨bytes, (strings_iff ok₃).mpr g'', reads_pure.mpr rfl⟩⟩⟩
        rcases memuse_words.mp g with h | ⟨h, rfl⟩
        · exact .inl h
        · obtain rfl := no_words h
          exact .inr ⟨rfl, rfl, group_not ok (by decide) fun more => by rw [List.nil_append, wordsOf_append]; exact offset_no_group g' (by decide) (by decide)⟩

/-! ## Element segments -/

/-- A node alone is its words. -/
theorem one_node {us : List String} (ok : OkAll ns) (w : Whole us) (e : wordsOf ns = us) : ∃ n, ns = [n] ∧ n.words = us := by
  have := congrArg List.length (wholes_nodes ok (uss := [us]) (by simpa using w) (by simpa using e.symm))
  match ns, this with
  | [n], _ => exact ⟨n, rfl, by simpa [wordsOf] using e⟩

/-- Whether an element segment begins with its elements. -/
theorem elemlist_first {us : List String} {v : RefType × List Expr} (g : Spec.Telemlist_ J us v) : (∃ vs rt, us = vs ∧ (∃ a b, us = a ++ b ∧ Spec.Treftype_ J a rt)) ∨ ∃ more, us = "func" :: more := by
  cases g with
  | mk g _ => exact .inl ⟨_, _, rfl, _, _, rfl, g⟩
  | abbrev_func _ _ _ => exact .inr ⟨_, rfl⟩

theorem reference_first {us : List String} {rt : RefType} (g : Spec.Treftype_ J us rt) : (∃ t, us = [t] ∧ (t.toList.head?.any fun c => 'a' ≤ c && c ≤ 'z') = true) ∨ ∃ more, us = "(" :: "ref" :: more := by
  rcases value_whole (.reftype g) with ⟨t, rfl, _⟩ | ⟨inner, rfl, _⟩
  · exact .inl ⟨t, rfl, short_letter g⟩
  · obtain ⟨_, _, _, _, e, _⟩ := reftype_long g; exact .inr ⟨_, by rw [e]⟩

theorem isElemlist_iff (ok : OkAll ns) {us vs : List String} {v : RefType × List Expr} (e : wordsOf ns = us ++ vs) (g : Spec.Telemlist_ J us v) : isElemlist ns = true := by
  have first : (∃ t more, wordsOf ns = t :: more ∧ t ≠ "(") ∨ ∃ more, wordsOf ns = "(" :: "ref" :: more := by
    rcases elemlist_first g with ⟨_, rt, _, a, b, rfl, h⟩ | ⟨more, rfl⟩
    · rcases reference_first h with ⟨t, rfl, letter⟩ | ⟨more, rfl⟩
      · exact .inl ⟨t, _, e, by rintro rfl; exact absurd letter (by decide)⟩
      · exact .inr ⟨_, e⟩
    · exact .inl ⟨_, _, e, by decide⟩
  cases ns with
  | nil => rfl
  | cons n m =>
    cases n with
    | atom t => rfl
    | list source inside =>
      rw [words_list] at first
      rcases first with ⟨t, more, e, no⟩ | ⟨more, e⟩
      · exact absurd (List.cons.inj e).1.symm no
      · have e := (List.cons.inj e).2
        cases inside with
        | nil => exact absurd (List.cons.inj (show ")" :: wordsOf m = "ref" :: more from e)).1 (by decide)
        | cons n' inside =>
          cases n' with
          | atom t => exact beq_iff_eq.mpr (List.cons.inj (show t.text :: _ = "ref" :: more from e)).1
          | list _ _ => exact absurd (List.cons.inj (show "(" :: _ = "ref" :: more from e)).1 (by decide)

/-- A segment with a place doesn't begin with its elements. -/
theorem placed_first (ok : OkAll ns) {us vs ws : List String} {x : Idx} {ex : Expr} (e : wordsOf ns = us ++ (vs ++ ws)) (g : Spec.Ttableuse_ J us x) (g' : Spec.Toffsetexpr_ J vs ex) : isElemlist ns = false ∧ isAt "declare" ns = false := by
  have first : ∃ w more, wordsOf ns = "(" :: w :: more ∧ w ≠ "ref" := by
    rcases tableuse_words.mp g with ⟨bs, rfl, _⟩ | ⟨rfl, _⟩
    · exact ⟨_, _, e, by decide⟩
    · obtain ⟨w, m, rfl, h⟩ := offset_first g'
      refine ⟨_, _, e, ?_⟩
      rintro rfl
      rcases h with h | h
      · exact absurd h (by decide)
      · rw [no_start (by decide)] at h; cases h
  obtain ⟨w, more, e, no⟩ := first
  cases ns with
  | nil => cases e
  | cons n m =>
    cases n with
    | atom t => exact absurd (List.cons.inj (show t.text :: wordsOf m = "(" :: w :: more from e)).1 ok.1.2.1
    | list source inside =>
      refine ⟨?_, rfl⟩
      rw [words_list] at e
      have e := (List.cons.inj e).2
      cases inside with
      | nil => rfl
      | cons n' inside =>
        cases n' with
        | list _ _ => rfl
        | atom t =>
          obtain ⟨rfl, _⟩ := List.cons.inj (show t.text :: _ = w :: more from e)
          exact beq_eq_false_iff_ne.mpr no

/-- What an element segment is, behind its name: passive, for a declaration, or with a place, where functions can stand by themselves if no table does. -/
inductive Segment (J : IdCtxt) : List String → Elem → Prop where
  | passive {us : List String} {rt : RefType} {es : List Expr} : Spec.Telemlist_ J us (rt, es) → Segment J us (.ELEM rt es .PASSIVE)
  | declare {us : List String} {rt : RefType} {es : List Expr} : Spec.Telemlist_ J us (rt, es) → Segment J ("declare" :: us) (.ELEM rt es .DECLARE)
  | active {us vs ws : List String} {x : Idx} {ex : Expr} {rt : RefType} {es : List Expr} : Spec.Ttableuse_ J us x → Spec.Toffsetexpr_ J vs ex → Spec.Telemlist_ J ws (rt, es) → Segment J (us ++ (vs ++ ws)) (.ELEM rt es (.ACTIVE x ex))
  | short {vs ws : List String} {ex : Expr} {xs : List Idx} : Spec.Toffsetexpr_ J vs ex → Spec.Tlist (Spec.Tfuncidx_ J) ws xs → Segment J (vs ++ ws) (.ELEM (.REF none .FUNC) (xs.map fun x => [.REF_FUNC x]) (.ACTIVE 0 ex))

theorem elemOf_eq {name : Option Name} : elemOf I name ns = if isAt "declare" ns then elemlist I (ns.drop 1) >>= fun p => pure { decl := .ELEM p.1 p.2 .DECLARE, names := [name] }
    else if isElemlist ns then elemlist I ns >>= fun p => pure { decl := .ELEM p.1 p.2 .PASSIVE, names := [name] }
    else useOr0 I "table" .tableidx ns >>= fun p => exprIn I "offset" p.2 >>= fun q =>
      if (group? "table" ns).isNone ∧ (q.2.isEmpty ∨ isIndex q.2) then functions I q.2 >>= fun es => pure { decl := .ELEM (.REF none .FUNC) es (.ACTIVE p.1 q.1), names := [name] }
      else elemlist I q.2 >>= fun r => pure { decl := .ELEM r.1 r.2 (.ACTIVE p.1 q.1), names := [name] } := rfl

/-- A list of functions alone is empty or begins with an index. -/
theorem functions_first (ok : OkAll ns) {xs : List Idx} (g : Spec.Tlist (Spec.Tfuncidx_ J) (wordsOf ns) xs) : ns = [] ∨ isIndex ns = true := by
  cases ns with
  | nil => exact .inl rfl
  | cons n m =>
    obtain ⟨same, each, _⟩ := (list_nodes funcidx_whole ok).mp g
    cases xs with
    | nil => cases same
    | cons x xs =>
      obtain ⟨g⟩ := each n x (List.mem_cons_self ..)
      obtain ⟨w, e, hw⟩ := index_words g
      cases n with
      | atom t => exact .inr (index_first ok.1.1 g m)
      | list source inside => exact absurd (List.cons.inj (show "(" :: _ = w :: [] from e)).1.symm hw.1

theorem letter_no_index {t : Token} (h : (t.text.toList.head?.any fun c => 'a' ≤ c && c ≤ 'z') = true) (ok : t.Ok) (rest : List Node) : isIndex (.atom t :: rest) = false := by
  have hk := letter_kind ok h
  obtain ⟨text, kind, source⟩ := t
  obtain rfl : kind = .word := hk
  show (nat? text.toList).isSome = false
  cases hn : nat? text.toList with
  | none => rfl
  | some n =>
    obtain ⟨d, cs, e, hd⟩ : ∃ d cs, text.toList = d :: cs ∧ (digit? d).isSome := by
      have g : Spec.TuN (n + 1) text.toList (BitVec.ofNat (n + 1) n) := uN_iff.mpr (by rw [hn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_succ_self n) Nat.lt_two_pow_self)])
      exact uN_head g
    have h : ('a' ≤ d && d ≤ 'z') = true := by have h := h; rw [show (⟨text, .word, source⟩ : Token).text = text from rfl, e] at h; simpa using h
    exfalso
    have hd' : digit? d ≠ none := by intro e; rw [e] at hd; cases hd
    simp only [digit?] at hd'
    split at hd'
    · next r =>
      have l : 'a'.toNat ≤ d.toNat := (Bool.and_eq_true_iff.mp h).1 |> of_decide_eq_true
      have : ('a' : Char).toNat = 0x61 := rfl
      omega
    · exact hd' rfl

/-- And one with a type does not. -/
theorem elemlist_not (ok : OkAll ns) {v : RefType × List Expr} (g : Spec.Telemlist_ J (wordsOf ns) v) : ¬(ns = [] ∨ isIndex ns = true) := by
  have first : (∃ t more, wordsOf ns = t :: more ∧ (t.toList.head?.any fun c => 'a' ≤ c && c ≤ 'z') = true) ∨ ∃ more, wordsOf ns = "(" :: "ref" :: more := by
    rcases elemlist_first g with ⟨_, rt, _, a, b, e, h⟩ | ⟨more, e⟩
    · rcases reference_first h with ⟨t, rfl, letter⟩ | ⟨more, rfl⟩
      · exact .inl ⟨t, b, by assumption, letter⟩
      · exact .inr ⟨more ++ b, by assumption⟩
    · exact .inl ⟨_, _, e, by decide⟩
  rcases first with ⟨t, more, e, letter⟩ | ⟨more, e⟩
  · have hw : t ≠ "(" ∧ t ≠ ")" := by constructor <;> (rintro rfl; exact absurd letter (by decide))
    obtain ⟨u, m, rfl, okt, _, rfl, _⟩ := cut_token ok hw e
    rintro (h | h)
    · cases h
    · rw [letter_no_index letter okt.1] at h; cases h
  · rintro (rfl | h)
    · cases e
    · rw [bracket_no_index e ok] at h; cases h

/-- spec 016 FR2: an element segment, behind its name. -/
theorem elemOf_iff (f : I.Fits J) (ok : OkAll ns) {name : Option Name} {e : Entry} : Reads (elemOf I name ns) e ↔ ∃ el, Segment J (wordsOf ns) el ∧ e = { decl := el.toDecl, names := [name] } := by
  rw [elemOf_eq]
  have short_no {vs ws : List String} {ex : Expr} (e' : wordsOf ns = vs ++ ws) (g : Spec.Toffsetexpr_ J vs ex) : isElemlist ns = false ∧ isAt "declare" ns = false :=
    placed_first ok (us := []) (x := 0) e' (tableuse_words.mpr (.inr ⟨rfl, rfl⟩)) g
  by_cases hd : isAt "declare" ns = true
  · rw [ite_eq_left hd]
    obtain ⟨more, ew⟩ := (isAt_iff ok (by decide)).mp hd
    obtain ⟨t, m, rfl, okt, okm, ht, _⟩ := cut_token ok (by decide) ew
    show Reads (elemlist I m >>= fun p => pure { decl := .ELEM p.1 p.2 .DECLARE, names := [name] }) e ↔ _
    rw [reads_bind]
    constructor
    · rintro ⟨⟨rt, es⟩, h, h'⟩
      exact ⟨.ELEM rt es .DECLARE, by rw [words_atom, ht]; exact .declare ((elemlist_iff f okm).mp h), (reads_pure.mp h').symm⟩
    · rintro ⟨el, g, rfl⟩
      generalize eu : wordsOf (.atom t :: m) = us at g
      cases g with
      | passive g =>
        rcases elemlist_first g with ⟨_, rt, _, a, b, rfl, h⟩ | ⟨more, rfl⟩
        · rcases reference_first h with ⟨t', rfl, _⟩ | ⟨more, rfl⟩
          · obtain ⟨rfl, _⟩ := List.cons.inj (show t.text :: wordsOf m = t' :: b from eu)
            have := short_iff.mpr h
            rw [ht] at this; cases this
          · have := (List.cons.inj (show t.text :: wordsOf m = "(" :: _ from eu)).1
            rw [ht] at this; exact absurd this (by decide)
        · have := (List.cons.inj (show t.text :: wordsOf m = "func" :: more from eu)).1
          rw [ht] at this; exact absurd this (by decide)
      | declare g =>
        obtain ⟨_, rfl⟩ := List.cons.inj (show t.text :: wordsOf m = "declare" :: _ from eu)
        exact ⟨_, (elemlist_iff f okm).mpr g, reads_pure.mpr rfl⟩
      | active g g' _ => rw [(placed_first ok eu g g').2] at hd; cases hd
      | short g _ => rw [(short_no eu g).2] at hd; cases hd
  rw [ite_eq_right hd]
  by_cases hl : isElemlist ns = true
  · rw [ite_eq_left hl, reads_bind]
    constructor
    · rintro ⟨⟨rt, es⟩, h, h'⟩; exact ⟨.ELEM rt es .PASSIVE, .passive ((elemlist_iff f ok).mp h), (reads_pure.mp h').symm⟩
    · rintro ⟨el, g, rfl⟩
      generalize eu : wordsOf ns = us at g
      cases g with
      | passive g => exact ⟨_, (elemlist_iff f ok).mpr (eu ▸ g), reads_pure.mpr rfl⟩
      | declare g => exact absurd ((isAt_iff ok (by decide)).mpr ⟨_, eu⟩) hd
      | active g g' _ => rw [(placed_first ok eu g g').1] at hl; cases hl
      | short g _ => rw [(short_no eu g).1] at hl; cases hl
  rw [ite_eq_right hl, reads_bind]
  constructor
  · rintro ⟨⟨x, more⟩, h₁, all⟩
    obtain ⟨⟨ex, left⟩, h₂, last⟩ := reads_bind.mp all
    clear all
    obtain ⟨ms, rfl, g⟩ := (useOr0_iff f (by decide) ok).mp h₁
    have okm := okAll_append.mp ok
    obtain ⟨n, rfl, g'⟩ := (exprIn_iff f within_offset (by decide) (by decide) okm.2).mp h₂
    have words : wordsOf (ms ++ n :: left) = wordsOf ms ++ (n.words ++ wordsOf left) := by rw [wordsOf_append]; rfl
    split at last
    · next c =>
      obtain ⟨es, h₃, h'⟩ := reads_bind.mp last
      obtain ⟨xs, g'', rfl⟩ := (functions_iff f okm.2.2).mp h₃
      have none_ : ms = [] ∧ x = 0 := by
        rcases g with ⟨bs, e', h⟩ | ⟨rfl, rfl, _⟩
        · obtain ⟨w, rfl, hw⟩ := h.word
          obtain ⟨source, src, r, rfl, _⟩ := group_node okm.1 (by decide) (balanced_word hw) e'
          exact absurd c.1 (by simp [group?])
        · exact ⟨rfl, rfl⟩
      obtain ⟨rfl, rfl⟩ := none_
      exact ⟨.ELEM (.REF none .FUNC) (xs.map fun x => [.REF_FUNC x]) (.ACTIVE 0 ex), by rw [words]; exact Segment.short (vs := n.words) g' g'', (reads_pure.mp h').symm⟩
    · obtain ⟨⟨rt, es⟩, h₃, h'⟩ := reads_bind.mp last
      have use : Spec.Ttableuse_ J (wordsOf ms) x := by
        refine tableuse_words.mpr ?_
        rcases g with g | ⟨rfl, rfl, _⟩
        · exact .inl g
        · exact .inr ⟨rfl, rfl⟩
      exact ⟨.ELEM rt es (.ACTIVE x ex), by rw [words]; exact .active use g' ((elemlist_iff f okm.2.2).mp h₃), (reads_pure.mp h').symm⟩
  · rintro ⟨el, seg, rfl⟩
    -- Where the table, the place and the elements are.
    have cut {us vs ws : List String} {x : Idx} {ex : Expr} (eu : wordsOf ns = us ++ (vs ++ ws)) (g : Spec.Ttableuse_ J us x) (g' : Spec.Toffsetexpr_ J vs ex) :
        ∃ left, OkAll left ∧ wordsOf left = ws ∧ (us = [] → (group? "table" ns).isNone = true) ∧ (us ≠ [] → (group? "table" ns).isNone = false) ∧ ∃ more, Reads (useOr0 I "table" .tableidx ns) (x, more) ∧ Reads (exprIn I "offset" more) (ex, left) := by
      have bu : Balanced us := by
        rcases tableuse_words.mp g with ⟨bs, rfl, h⟩ | ⟨rfl, _⟩
        · obtain ⟨w, rfl, hw⟩ := h.word; exact group_part (by decide) (balanced_word hw)
        · exact balanced_nil
      obtain ⟨m₁, m₂, rfl, ok₁, ok₂, rfl, e₂⟩ := cut_list ok bu eu
      obtain ⟨m₂, m₃, rfl, ok₂', ok₃, e₃, rfl⟩ := cut_list ok₂ (within_offset.whole (by decide) g').balanced e₂
      obtain ⟨n, rfl, rfl⟩ := one_node ok₂' (within_offset.whole (by decide) g') e₃
      have no (h : wordsOf m₁ = []) : group? "table" (m₁ ++ ([n] ++ m₃)) = none := by
        obtain rfl := no_words h
        exact group_not ok (by decide) fun more => offset_no_group g' (by decide) (by decide)
      refine ⟨m₃, ok₃, rfl, fun h => by rw [no h]; rfl, fun h => ?_, n :: m₃, (useOr0_iff f (by decide) ok).mpr ⟨m₁, rfl, ?_⟩, (exprIn_iff f within_offset (by decide) (by decide) ok₂).mpr ⟨n, rfl, g'⟩⟩
      · rcases tableuse_words.mp g with ⟨bs, e', h'⟩ | ⟨h', _⟩
        · obtain ⟨w, rfl, hw⟩ := h'.word
          obtain ⟨source, src, r, rfl, _⟩ := group_node ok₁ (by decide) (balanced_word hw) e'
          rfl
        · exact absurd h' h
      · rcases tableuse_words.mp g with h | ⟨h, rfl⟩
        · exact .inl h
        · exact .inr ⟨no_words h, rfl, no h⟩
    generalize eu : wordsOf ns = us at seg
    cases seg with
    | passive g => exact absurd (isElemlist_iff (us := us) (vs := []) ok (by simpa using eu) g) hl
    | declare g => exact absurd ((isAt_iff ok (by decide)).mpr ⟨_, eu⟩) hd
    | active g g' g'' =>
      obtain ⟨left, okl, rfl, _, _, more, h₁, h₂⟩ := cut eu g g'
      refine ⟨_, h₁, reads_bind.mpr ⟨_, h₂, ?_⟩⟩
      rw [ite_eq_right (fun c => elemlist_not okl g'' (by simpa using c.2))]
      exact reads_bind.mpr ⟨_, (elemlist_iff f okl).mpr g'', reads_pure.mpr rfl⟩
    | short g' g'' =>
      obtain ⟨left, okl, rfl, h, _, more, h₁, h₂⟩ := cut (us := []) eu (tableuse_words.mpr (.inr ⟨rfl, rfl⟩)) g'
      refine ⟨_, h₁, reads_bind.mpr ⟨_, h₂, ?_⟩⟩
      rw [ite_eq_left ⟨h rfl, by simpa using functions_first okl g''⟩]
      exact reads_bind.mpr ⟨_, (functions_iff f okl).mpr ⟨_, g'', rfl⟩, reads_pure.mpr rfl⟩

end Wasm.Text
