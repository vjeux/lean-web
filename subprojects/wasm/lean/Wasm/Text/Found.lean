import Wasm.Text.Places

/-!
# What a module has is found before it is read

The names of a declaration, and its type uses without an index, are those of the declaration by its words (spec 016 FR2).
-/

namespace Wasm.Text

variable {J : IdCtxt} {s : Scope} {c : Counts} {name : Option Name} {ns ms rest : List Node} {ts us vs x y : List String} {w : String} {ps qs : List Place} {es : List Entry} {k : Extern}

/-! ## The type uses -/

/-- Where no exports and no import stand, nothing is passed over. -/
theorem dots_stop (ok : OkAll ns) (no : ∀ more, wordsOf ns ≠ "(" :: "export" :: more) (no' : ∀ more, wordsOf ns ≠ "(" :: "import" :: more) : behindDots ns = ns := by
  cases ns with
  | nil => rfl
  | cons n ns =>
    have not {word : String} (letter : (word.toList.head?.any fun c => 'a' ≤ c && c ≤ 'z') = true) (h : ∀ more, wordsOf (n :: ns) ≠ "(" :: word :: more) : ¬(group? word [n]).isSome = true := by
      intro h'
      have h₂ : (group? word (n :: ns)).isSome = true := by rw [group_step]; cases hg : group? word [n] with | none => rw [hg] at h'; cases h' | some _ => rfl
      obtain ⟨more, e⟩ := (type_there' ok letter).mp h₂
      exact h more e.symm
    have h₁ := not (word := "export") (by decide) no
    have h₂ := not (word := "import") (by decide) no'
    rw [behindDots, ite_eq_right fun h => h.elim h₁ h₂]

/-- What something is that can be imported and exported, without its exports. -/
def Core (J : IdCtxt) (s : Scope) (c : Counts) (name : Option Name) (k : Extern) (us : List String) (es : List Entry) : Prop :=
  (∃ nm_1 nm_2 xt, External J k us xt ∧ es = [Entry.one (.IMPORT nm_1 nm_2 xt) name]) ∨ DefinedAs J s c name k us es

/-- What stands behind the exports and the import in front of a definition, and what it is. -/
theorem dots_found (ok : OkAll ns) (h : Behind J s c name k (wordsOf ns) es) :
    BehindDots (wordsOf ns) (wordsOf (behindDots ns)) ∧ OkAll (behindDots ns) ∧ ∃ xs fs, es = xs ++ fs ∧ (∀ e ∈ xs, ∃ nm xx, e = { decl := .EXPORT nm xx }) ∧ Core J s c name k (wordsOf (behindDots ns)) fs := by
  generalize eu : wordsOf ns = us at h
  induction h generalizing ns with
  | @export_ w nm us x es g _ _ ih =>
    cases ns with
    | nil => cases eu
    | cons n ns =>
      obtain ⟨inside, rest, hg, e, er, _, okr⟩ := group_here (word := "export") (inner := [w]) ok (by decide) (balanced_word (name_word g)) (by simpa using eu)
      obtain ⟨n', e', _, _, _, _⟩ := group_words ok hg
      obtain ⟨rfl, rfl⟩ := List.cons.inj e'
      have h₁ : (group? "export" [n]).isSome = true := by rw [group_step] at hg; cases h : group? "export" [n] with | none => rw [h] at hg; cases hg | some _ => rfl
      obtain ⟨h, okd, xs, fs, rfl, hx, hf⟩ := ih okr er
      have step : behindDots (n :: ns) = behindDots ns := by rw [behindDots, ite_eq_left (.inl h₁)]
      rw [step]; exact ⟨.export_ ⟨nm, g⟩ h, okd, _ :: xs, fs, rfl, fun e he => (List.mem_cons.mp he).elim (fun e' => ⟨nm, k.idx x, e'⟩) (hx e), hf⟩
  | @import_ w_1 w_2 nm_1 nm_2 us xt g g' gx =>
    cases ns with
    | nil => cases eu
    | cons n ns =>
      obtain ⟨inside, rest, hg, e, er, _, okr⟩ := group_here (word := "import") (inner := [w_1, w_2]) ok (by decide) ((balanced_word (name_word g)).append (balanced_word (name_word g'))) (by simpa using eu)
      obtain ⟨n', e', _, _, _, _⟩ := group_words ok hg
      obtain ⟨rfl, rfl⟩ := List.cons.inj e'
      have h₁ : (group? "import" [n]).isSome = true := by rw [group_step] at hg; cases h : group? "import" [n] with | none => rw [h] at hg; cases hg | some _ => rfl
      have step : behindDots (n :: ns) = behindDots ns := by rw [behindDots, ite_eq_left (.inr h₁)]
      -- Behind an import there is no other one, and no export.
      obtain ⟨no, no'⟩ := (calm_external gx).no_dots
      rw [step, dots_stop okr (er ▸ no) (er ▸ no'), er]; exact ⟨.import_ ⟨nm_1, g⟩ ⟨nm_2, g'⟩, okr, [], _, rfl, nofun, .inl ⟨nm_1, nm_2, xt, gx, rfl⟩⟩
  | define g =>
    obtain ⟨no, no'⟩ := (defined_calm g).no_dots
    rw [dots_stop ok (eu ▸ no) (eu ▸ no'), eu]
    exact ⟨.none (fun ⟨more, e⟩ => no more e.symm) (fun ⟨more, e⟩ => no' more e.symm), ok, [], _, rfl, nofun, .inr g⟩

theorem uses_reversed (ok : OkAll ns) : Uses (wordsOf ns) ((usesAll [] ns).reverse.map place) := by
  obtain ⟨us, e, h⟩ := all_found ns ok []
  rw [e, List.append_nil]; exact h

/-- What the reader takes for an import's items, and what stands behind them: each item with its words. -/
theorem items_cut : (ns : List Node) → OkAll ns → wordsOf ns = ((itemsOf ns).1.map fun inside => "(" :: "item" :: (wordsOf inside ++ [")"])).flatten ++ wordsOf (itemsOf ns).2 ∧ (∀ inside ∈ (itemsOf ns).1, OkAll inside) ∧ OkAll (itemsOf ns).2 ∧ ∀ more, wordsOf (itemsOf ns).2 ≠ "(" :: "item" :: more
  | [], _ => ⟨rfl, nofun, trivial, nofun⟩
  | n :: ns, ok => by
    have one : OkAll [n] := ⟨ok.1, trivial⟩
    rw [itemsOf_step]
    cases hg : group? "item" [n] with
    | none =>
      refine ⟨rfl, nofun, ok, fun more e => ?_⟩
      have : (group? "item" (n :: ns)).isSome = true := (type_there' ok (by decide)).mpr ⟨more, e.symm⟩
      rw [group_step, hg] at this; cases this
    | some p =>
      obtain ⟨inside, left⟩ := p
      obtain ⟨n', e, words, _, oki, _⟩ := group_words one hg
      obtain ⟨rfl, rfl⟩ := List.cons.inj e
      obtain ⟨h₁, h₂, h₃, h₄⟩ := items_cut ns ok.2
      refine ⟨?_, fun i hi => (List.mem_cons.mp hi).elim (fun e => e ▸ oki) (h₂ i), h₃, h₄⟩
      show n.words ++ wordsOf ns = _
      rw [words, h₁]; simp

/-- The type uses of the items of an import. -/
theorem itemUses_found {iss : List (List Node)} (ok : ∀ i ∈ iss, OkAll i) {nm_1 : Name} (h : ∀ i ∈ iss, ∃ e, ItemIs J nm_1 (wordsOf i) e) :
    ItemUses ((iss.map fun inside => "(" :: "item" :: (wordsOf inside ++ [")"])).flatten) ((iss.flatMap fun inside => externUse (inside.drop 1)).map place) := by
  induction iss with
  | nil => exact .nil
  | cons i iss ih =>
    obtain ⟨e, he⟩ := h i (List.mem_cons_self ..)
    have oki := ok i (List.mem_cons_self ..)
    have rest := ih (fun j hj => ok j (List.mem_cons_of_mem _ hj)) fun j hj => h j (List.mem_cons_of_mem _ hj)
    generalize eu : wordsOf i = us at he
    cases he with
    | @mk w us nm_2 name xt g gx =>
      obtain ⟨t, m, rfl, _, okm, rfl, rfl⟩ := cut_token oki (name_word g) eu
      have := ItemUses.cons ⟨nm_2, g⟩ (externUse_found okm gx) rest
      rw [List.flatMap_cons, List.map_append, List.map_cons, List.flatten_cons]
      have e₁ : ("(" :: "item" :: (wordsOf (.atom t :: m) ++ [")"])) ++ (iss.map fun inside => "(" :: "item" :: (wordsOf inside ++ [")"])).flatten = "(" :: "item" :: t.text :: (wordsOf m ++ ")" :: (iss.map fun inside => "(" :: "item" :: (wordsOf inside ++ [")"])).flatten) := by
        rw [words_atom]; simp
      rw [e₁]; exact this

theorem names_found {iss : List (List Node)} {nm_1 : Name} {xt : ExternType} (h : ∀ i ∈ iss, ∃ e, NamedIs nm_1 xt (wordsOf i) e) : Names ((iss.map fun inside => "(" :: "item" :: (wordsOf inside ++ [")"])).flatten) := by
  induction iss with
  | nil => exact .nil
  | cons i iss ih =>
    obtain ⟨e, he⟩ := h i (List.mem_cons_self ..)
    have rest := ih fun j hj => h j (List.mem_cons_of_mem _ hj)
    generalize eu : wordsOf i = us at he
    cases he with
    | @mk w nm_2 g => rw [List.map_cons, List.flatten_cons, eu]; exact .cons ⟨nm_2, g⟩ rest

/-- Each of these with the one at its place among the others. -/
inductive Each {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : Each R [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} : R a b → Each R as bs → Each R (a :: as) (b :: bs)

theorem Each.left {α β : Type} {R : α → β → Prop} {as : List α} {bs : List β} (h : Each R as bs) {a : α} (ha : a ∈ as) : ∃ b, b ∈ bs ∧ R a b := by
  induction h with
  | nil => cases ha
  | cons r _ ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨_, List.mem_cons_self .., r⟩
    · obtain ⟨b, hb, hr⟩ := ih ha; exact ⟨b, List.mem_cons_of_mem _ hb, hr⟩

/-- The entries of an import that brings several things, back to its items: whatever they are, each item has its words. -/
theorem items_each {G : List String → Entry → Prop} (one : ∀ {us : List String} {e : Entry}, G us e → Balanced us) {iss : List (List Node)} (ok : ∀ i ∈ iss, OkAll i) {us : List String} {rest : List String} (stop : ∀ more, rest ≠ "(" :: "item" :: more)
    (h : ItemsAre G us es) (e : (iss.map fun inside => "(" :: "item" :: (wordsOf inside ++ [")"])).flatten ++ rest = us ++ y) (stop' : ∀ more, y ≠ "(" :: "item" :: more) : rest = y ∧ Each (fun i e => G (wordsOf i) e) iss es := by
  induction h generalizing iss with
  | nil =>
    cases iss with
    | nil => exact ⟨e, .nil⟩
    | cons i iss => exact absurd e.symm (stop' _)
  | @cons us vs e₁ es g _ _ ih =>
    cases iss with
    | nil => exact absurd e (by simpa using stop _)
    | cons i iss =>
      have oki := ok i (List.mem_cons_self ..)
      have e₂ : wordsOf i ++ ")" :: ((iss.map fun inside => "(" :: "item" :: (wordsOf inside ++ [")"])).flatten ++ rest) = us ++ ")" :: (vs ++ y) := by
        have := (List.cons.inj (List.cons.inj (show "(" :: "item" :: (wordsOf i ++ ")" :: ((iss.map fun inside => "(" :: "item" :: (wordsOf inside ++ [")"])).flatten ++ rest)) = "(" :: "item" :: (us ++ ")" :: (vs ++ y)) by simpa using e)).2).2
        exact this
      obtain ⟨e₃, e₄⟩ := bracket_cut (balanced_all _ oki) (one g) e₂
      obtain ⟨h₁, h₂⟩ := ih (fun j hj => ok j (List.mem_cons_of_mem _ hj)) e₄
      exact ⟨h₁, .cons (e₃ ▸ g) h₂⟩

theorem itemIs_balanced {nm_1 : Name} {e : Entry} (g : ItemIs J nm_1 us e) : Balanced us := by
  cases g with | mk g h => exact (balanced_word (name_word g)).append (externalIs_whole h).balanced

theorem namedIs_balanced {nm_1 : Name} {xt : ExternType} {e : Entry} (g : NamedIs nm_1 xt us e) : Balanced us := by
  cases g with | mk g => exact balanced_word (name_word g)

theorem isCompact_words (ok : OkAll ns) {us : List String} (e : wordsOf ns = w :: us) (hw : w ≠ "(" ∧ w ≠ ")") : (isCompact ns = true ↔ us = [] ∨ ∃ more, us = "(" :: more) ∧ ∃ t ms, ns = .atom t :: ms ∧ t.text = w ∧ wordsOf ms = us ∧ OkAll ms := by
  obtain ⟨t, m, rfl, _, okm, rfl, rfl⟩ := cut_token ok hw e
  exact ⟨compact_iff ok, t, m, rfl, rfl, rfl, okm⟩

/-! ### Their nodes are those of the text -/

theorem useBehind_ok (ok : OkAll ns) : ∀ u ∈ (useBehind w ns).toList, OkAll u.2 := by
  have pick {isBlock : Bool} {ms : List Node} (ok : OkAll ms) : ∀ u ∈ (if (group? "type" ms).isSome then none else some (isBlock, ms) : Option Use).toList, OkAll u.2 := by
    intro u hu
    split at hu
    · cases hu
    · obtain rfl : u = (isBlock, ms) := List.mem_singleton.mp hu; exact ok
  unfold useBehind
  split
  · obtain ⟨_, _, _, ok'⟩ := index_optional ok; exact pick ok'
  · split
    · obtain ⟨_, _, _, ok'⟩ := id_optional ok; exact pick ok'
    · exact nofun

mutual
theorem node_ok : (n : Node) → n.Ok → (acc : List Use) → (∀ u ∈ acc, OkAll u.2) → ∀ u ∈ n.uses acc, OkAll u.2
  | .atom _, _, acc, h => by rw [Node.uses]; exact h
  | .list _ [], _, acc, h => by rw [Node.uses]; exact h
  | .list _ (.list source ns :: rest), ok, acc, h => by rw [Node.uses]; exact all_ok rest ok.2 _ (node_ok (.list source ns) ok.1 acc h)
  | .list _ (.atom t :: rest), ok, acc, h => by
    have own := useBehind_ok (w := t.text) ok.2
    have both {a b : List Use} (ha : ∀ u ∈ a, OkAll u.2) (hb : ∀ u ∈ b, OkAll u.2) : ∀ u ∈ a ++ b, OkAll u.2 := fun u hu => (List.mem_append.mp hu).elim (ha u) (hb u)
    have cut : rest.takeWhile isNoThen ++ rest.dropWhile isNoThen = rest := List.takeWhile_append_dropWhile
    obtain ⟨ok₁, ok₂⟩ := okAll_append.mp (cut.symm ▸ ok.2 : OkAll (rest.takeWhile isNoThen ++ rest.dropWhile isNoThen))
    rw [Node.uses]
    split
    · exact both own (all_ok rest ok.2 acc h)
    · split
      · exact all_ok _ ok₂ _ (both own (all_ok _ ok₁ acc h))
      · exact all_ok rest ok.2 _ (both own h)
termination_by n => sizeOf n
decreasing_by
  all_goals simp_wf
  all_goals have h₁ := takeWhile_size isNoThen rest
  all_goals have h₂ := dropWhile_size isNoThen rest
  all_goals omega
theorem all_ok : (ns : List Node) → OkAll ns → (acc : List Use) → (∀ u ∈ acc, OkAll u.2) → ∀ u ∈ usesAll acc ns, OkAll u.2
  | [], _, acc, h => by rw [usesAll]; exact h
  | .atom t :: ns, ok, acc, h => by rw [usesAll]; exact all_ok ns ok.2 _ fun u hu => (List.mem_append.mp hu).elim (useBehind_ok ok.2 u) (h u)
  | .list source inside :: ns, ok, acc, h => by rw [usesAll]; exact all_ok ns ok.2 _ (node_ok (.list source inside) ok.1 acc h)
termination_by ns => sizeOf ns
end

theorem useOf_ok (ok : OkAll ns) : ∀ u ∈ useOf ns, OkAll u.2 := by
  intro u hu
  unfold useOf at hu
  split at hu
  · cases hu
  · obtain rfl := List.mem_singleton.mp hu; exact ok

theorem behindId_ok (ok : OkAll ns) : OkAll (behindId ns) := by obtain ⟨_, _, _, h⟩ := id_optional ok; exact h

theorem behindDots_ok (ok : OkAll ns) : OkAll (behindDots ns) := by
  induction ns with
  | nil => trivial
  | cons n ns ih => rw [behindDots]; split; exact ih ok.2; exact ok

theorem externUse_ok (ok : OkAll ns) : ∀ u ∈ externUse ns, OkAll u.2 := by
  intro u hu
  unfold externUse at hu
  split at hu
  · split at hu
    · exact useOf_ok (behindId_ok ok.1.2) u hu
    · cases hu
  · cases hu

theorem drop_ok (ok : OkAll ns) (n : Nat) : OkAll (ns.drop n) := by
  have := ok; rw [← List.take_append_drop n ns] at this; exact (okAll_append.mp this).2

theorem usesOf_ok {d : Declaration} (ok : OkAll d.nodes) : ∀ u ∈ usesOf d, OkAll u.2 := by
  have all : ∀ u ∈ (usesAll [] d.nodes).reverse, OkAll u.2 := fun u hu => all_ok _ ok [] nofun u (List.mem_reverse.mp hu)
  have ok' := behindDots_ok (behindId_ok ok)
  obtain ⟨_, h₂, h₃, _⟩ := items_cut _ (drop_ok ok 1)
  intro u hu
  unfold usesOf at hu
  split at hu
  · exact (List.mem_append.mp hu).elim (useOf_ok ok' u) fun hu => all_ok _ ok' [] nofun u (List.mem_reverse.mp hu)
  · split at hu
    · split at hu
      · split at hu
        · obtain ⟨i, hi, hu⟩ := List.mem_flatMap.mp hu; exact externUse_ok (drop_ok (h₂ i hi) 1) u hu
        · exact externUse_ok h₃ u hu
      · exact externUse_ok (drop_ok ok 2) u hu
    · split at hu
      · exact all u hu
      · cases hu

/-- spec 016 FR2: the type uses without an index of a declaration are found. -/
theorem declUses_found (once : Once J.TYPES) {d : Declaration} (ok : OkAll d.nodes) (h : DeclIs J s c d.words es) : DeclUses d.words ((usesOf d).map place) := by
  rw [words_keyword] at h ⊢
  generalize eu : "(" :: d.word :: (wordsOf d.nodes ++ [")"]) = us at h
  have other {w : String} (hw : w ∈ ["type", "rec", "export", "start"]) (e : d.word = w) : DeclUses ("(" :: d.word :: (wordsOf d.nodes ++ [")"])) ((usesOf d).map place) := by
    have none_ : usesOf d = [] := by
      unfold usesOf; rw [e]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl | rfl | rfl <;> rfl
    rw [none_, e]; exact .none hw (balanced_all _ ok)
  have all {w : String} (hw : w ∈ ["global", "memory", "table", "data", "elem"]) (e : d.word = w) : DeclUses ("(" :: d.word :: (wordsOf d.nodes ++ [")"])) ((usesOf d).map place) := by
    have step : usesOf d = (usesAll [] d.nodes).reverse := by
      unfold usesOf; rw [e]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [step, e]; exact .other hw (uses_reversed ok)
  cases h with
  | @behind k ids vs name _ hi b =>
    obtain ⟨ew, e⟩ := words_split eu
    rw [← eu]
    obtain ⟨en, ev, _⟩ := (id_split ok b.noId).mp ⟨e, hi⟩
    have okr : OkAll (Text.id? d.nodes).2 := by obtain ⟨_, _, _, _, h⟩ := id_taken ok; exact h
    have func {w : String} (hw : w ∈ ["func", "tag"]) (e' : d.word = w) : DeclUses ("(" :: d.word :: (wordsOf d.nodes ++ [")"])) ((usesOf d).map place) := by
      have step : usesOf d = useOf (behindDots (behindId d.nodes)) ++ (usesAll [] (behindDots (behindId d.nodes))).reverse := by
        unfold usesOf; rw [ite_eq_left (by simpa [e'] using hw)]
      obtain ⟨x, ex, hx, _⟩ := id_optional ok
      have hb : Behind J s c name k (wordsOf (behindId d.nodes)) es := by show Behind J s c name k (wordsOf (Text.id? d.nodes).2) es; rw [ev]; exact b
      obtain ⟨hd, okd, _⟩ := dots_found okr hb
      rw [step, ex, List.map_append, e', List.append_assoc]
      exact .function hw hx hd (hasUse_found okd) (uses_reversed okd)
    cases k with
    | tag => exact func (by decide) ew
    | func => exact func (by decide) ew
    | global => exact all (by decide) ew
    | memory => exact all (by decide) ew
    | table => exact all (by decide) ew
  | type g _ =>
    obtain ⟨w, inner, rfl, hw, _⟩ := rectype_shape once g
    rw [← eu]; exact other (by rcases hw with rfl | rfl <;> decide) (words_one eu).1
  | export_ _ _ => rw [← eu]; exact other (w := "export") (by decide) (List.cons.inj (List.cons.inj eu).2).1
  | start _ => rw [← eu]; exact other (w := "start") (by decide) (words_one eu).1
  | data _ _ => rw [← eu]; exact all (w := "data") (by decide) (words_split eu).1
  | dataAt _ _ _ _ => rw [← eu]; exact all (w := "data") (by decide) (data_split eu).1
  | elem _ _ => rw [← eu]; exact all (w := "elem") (by decide) (words_split eu).1
  | import_ g =>
    obtain ⟨ew, e⟩ := words_one eu
    rw [← eu, ew]
    have step : usesOf d = if isCompact d.nodes then (if (itemsOf (d.nodes.drop 1)).2.isEmpty then (itemsOf (d.nodes.drop 1)).1.flatMap fun inside => externUse (inside.drop 1) else externUse (itemsOf (d.nodes.drop 1)).2) else externUse (d.nodes.drop 2) := by
      unfold usesOf; rw [ew]; rfl
    rw [step]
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
        exact .import_ ⟨nm_1, g⟩ ⟨nm_2, g'⟩ (externUse_found okm' gx)
    | @items w us nm_1 es g is =>
      obtain ⟨hc, t, m, rfl, rfl, em, okm⟩ := isCompact_words ok e (name_word g)
      rw [ite_eq_left (hc.mpr (itemsAre_first is))]
      obtain ⟨h₁, h₂, h₃, h₄⟩ := items_cut m okm
      have ⟨e₁, each⟩ := items_each itemIs_balanced h₂ h₄ is (y := []) (by rw [← h₁, em, List.append_nil]) nofun
      have none_ : (itemsOf m).2 = [] := no_words e₁
      show DeclUses _ (List.map place (if (itemsOf m).2.isEmpty then _ else _))
      rw [none_]
      have found := itemUses_found (J := J) (nm_1 := nm_1) h₂ fun i hi => by
        obtain ⟨e, _, he⟩ := each.left hi; exact ⟨e, he⟩
      rw [none_] at h₁
      rw [words_atom, h₁]
      have := DeclUses.items ⟨nm_1, g⟩ found
      simpa [wordsOf] using this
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
      show DeclUses _ (List.map place (if (itemsOf m).2.isEmpty then _ else _))
      rw [some_]
      have found := names_found (nm_1 := nm_1) (xt := xt) fun i hi => by
        obtain ⟨e, _, he⟩ := each.left hi; exact ⟨e, he⟩
      rw [← e₁] at gx
      have := DeclUses.shared ⟨nm_1, g⟩ found (externUse_found h₃ gx)
      rw [words_atom, h₁]
      simpa using this

/-- spec 016 FR2: and those of all declarations, in their order. -/
theorem allUses_found (once : Once J.TYPES) {ds : List Declaration} (ok : ∀ d ∈ ds, d.Ok) (h : DeclsAre J s c (wordsOfAll ds) es) : AllUses (wordsOfAll ds) ((ds.flatMap usesOf).map place) := by
  induction ds generalizing c es with
  | nil => exact .nil
  | cons d ds ih =>
    have okd := ok d (List.mem_cons_self ..)
    have words : wordsOfAll (d :: ds) = d.words ++ wordsOfAll ds := rfl
    rw [words] at h ⊢
    generalize eu : d.words ++ wordsOfAll ds = us at h
    cases h with
    | nil => cases eu
    | @cons _ us' vs' es₁ fs₁ g h =>
      obtain ⟨rfl, rfl⟩ := whole_cut okd.whole (declIs_whole once g) eu
      rw [← eu, List.flatMap_cons, List.map_append]
      exact .cons (declUses_found once okd.2 g) (ih (fun d hd => ok d (List.mem_cons_of_mem _ hd)) h)

end Wasm.Text
