import Wasm.Text.Parser
import Wasm.Text.Subtypes

/-!
# Definitions of types are read as the grammar has them

`(type …)` has a name and a sub type, and `(rec …)` any number of these. What is read of each is held against the grammar together with what it adds to the context: its name, and the names of its fields (spec 016 FR2).
-/

namespace Wasm.Text

variable {α β : Type}

/-! ## Names that can be there -/

/-- What definitions of types add to the context: their names, and the names of their fields. -/
def withTypes (names : List (Option Name)) (fields : List (List (Option Name))) : IdCtxt := { TYPES := names, TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], FIELDS := fields, TYPEDEFS := [] }

/-- An identifier that can be there, in front of what begins with a bracket. -/
theorem id_or_none {ns : List Node} (ok : OkAll ns) {id? : Option Name} {bs? : Option (List String)} {more : List String} (same : id?.isSome = bs?.isSome) (each : ∀ name bs, (name, bs) ∈ zip? id? bs? → Lexeme Spec.Tid bs name)
    (e : wordsOf ns = bs?.getD [] ++ more) (no : more.head? = some "(") : id? = (Text.id? ns).1 ∧ wordsOf (Text.id? ns).2 = more ∧ OkAll (Text.id? ns).2 := by
  rcases id_cases same each with ⟨rfl, hb⟩ | ⟨nm, t, rfl, hb, hid⟩
  · rw [hb, List.nil_append] at e
    have : Text.id? ns = (none, ns) := by
      refine id_rest ?_
      cases h : (Text.id? ns).1 with
      | none => rfl
      | some nm =>
        obtain ⟨t, e', g⟩ := (id_first (rest := (Text.id? ns).2) (nm := nm) ok).mp (by rw [← h])
        rw [e'] at e
        have h₁ : t.text = "(" := by rw [← e] at no; exact Option.some.inj no
        rw [e'] at ok
        exact absurd h₁ ok.1.2.1
    rw [this]; exact ⟨rfl, e, ok⟩
  · rw [hb] at e
    cases ns with
    | nil => cases e
    | cons n rest =>
      have e₁ : n.words ++ wordsOf rest = t :: more := e
      cases n with
      | list source inside => exact absurd (List.cons.inj e₁).1.symm (id_word hid).1
      | atom t' =>
        obtain ⟨rfl, e₂⟩ := List.cons.inj e₁
        have := (id_first (rest := rest) ok).mpr ⟨t', rfl, hid⟩
        rw [this]; exact ⟨rfl, e₂, ok.2⟩

/-- What the reader of an identifier takes, in the form in which the grammars have it. -/
theorem id_taken {ns : List Node} (ok : OkAll ns) : ∃ bs? : Option (List String), (Text.id? ns).1.isSome = bs?.isSome ∧ (∀ name bs, (name, bs) ∈ zip? (Text.id? ns).1 bs? → Lexeme Spec.Tid bs name) ∧ wordsOf ns = bs?.getD [] ++ wordsOf (Text.id? ns).2 ∧ OkAll (Text.id? ns).2 := by
  cases h : (Text.id? ns).1 with
  | none => rw [id_rest h]; exact ⟨none, rfl, by simp [zip?], rfl, ok⟩
  | some nm =>
    obtain ⟨t, e, g⟩ := (id_first (rest := (Text.id? ns).2) (nm := nm) ok).mp (by rw [← h])
    refine ⟨some [t.text], rfl, ?_, ?_, ?_⟩
    · intro name bs hm
      simp only [zip?, Option.mem_some_iff, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      exact id_lexeme g
    · conv => lhs; rw [e]
      rfl
    · have := ok; rw [e] at this; exact this.2

/-- A sub type begins with a bracket, and adds the names of its fields and nothing else. -/
theorem sub_start {I : IdCtxt} (once : Once I.TYPES) {us : List String} {st : SubType} {I' : IdCtxt} (g : Spec.Tsubtype_ I us (st, I')) : us.head? = some "(" ∧ ∃ names, I' = withFields names := by
  rcases sub_words once g with ⟨_, _, _, _, _, rfl, _, g', _⟩ | ⟨_, g', _⟩
  · exact ⟨rfl, comp_fields g'⟩
  · obtain ⟨_, _, rfl, _, _⟩ := comp_words once g'
    exact ⟨rfl, comp_fields g'⟩

/-- spec 016 FR2: `(type …)`, a name and a sub type. -/
theorem typedef_iff {s : Scope} {I : IdCtxt} (same : s.types = I.TYPES) (once : Once I.TYPES) {ns : List Node} (ok : OkAll ns) {st : SubType} {I' : IdCtxt} :
    Spec.Ttypedef_ I ("(" :: "type" :: (wordsOf ns ++ [")"])) (st, I') ↔ ∃ fields, Reads (subtype s (Text.id? ns).2) (st, fields) ∧ I' = withTypes [(Text.id? ns).1] [fields] := by
  constructor
  · intro g
    generalize e : "(" :: "type" :: (wordsOf ns ++ [")"]) = us at g
    generalize ev : (st, I') = v at g
    cases g with
    | @mk st' I'' id? bs? bs_1 same' each g =>
      cases ev
      have e : wordsOf ns = bs?.getD [] ++ bs_1 := List.append_cancel_right (bs := [")"]) (by simpa using e)
      obtain ⟨first, names, rfl⟩ := sub_start once g
      obtain ⟨rfl, e', ok'⟩ := id_or_none ok same' each e first
      exact ⟨names, (subtype_iff same once ok').mpr (by rw [e']; exact g), rfl⟩
  · rintro ⟨fields, h, rfl⟩
    obtain ⟨bs?, same', each, e, ok'⟩ := id_taken ok
    have := Spec.Ttypedef_.mk (I := I) same' each ((subtype_iff same once ok').mp h)
    rw [e]
    simpa [withTypes, withFields] using this

theorem reads_mapM {f : α → P β} {xs : List α} {ys : List β} : Reads (xs.mapM f) ys ↔ xs.length = ys.length ∧ ∀ x y, (x, y) ∈ List.zip xs ys → Reads (f x) y := by
  induction xs generalizing ys with
  | nil =>
    rw [List.mapM_nil]
    constructor
    · intro h; cases reads_pure.mp h; exact ⟨rfl, nofun⟩
    · rintro ⟨h, _⟩; exact reads_pure.mpr (List.length_eq_zero_iff.mp h.symm).symm
  | cons x xs ih =>
    rw [List.mapM_cons]
    constructor
    · intro h
      obtain ⟨y, h₁, h⟩ := reads_bind.mp h
      obtain ⟨ys', h₂, h⟩ := reads_bind.mp h
      cases reads_pure.mp h
      obtain ⟨l, each⟩ := ih.mp h₂
      refine ⟨by simp [l], fun a b hm => ?_⟩
      rcases List.mem_cons.mp hm with hm | hm
      · cases hm; exact h₁
      · exact each a b hm
    · rintro ⟨l, each⟩
      cases ys with
      | nil => cases l
      | cons y ys => exact reads_bind.mpr ⟨y, each x y (by simp), reads_bind.mpr ⟨ys, ih.mpr ⟨by simpa using l, fun a b hm => each a b (by simp [hm])⟩, reads_pure.mpr rfl⟩⟩

/-! ## The words of a definition -/

theorem typeNode_words {n : Node} {nodes : List Node} (h : typeNode n = some nodes) : n.words = "(" :: "type" :: (wordsOf nodes ++ [")"]) ∧ (n.Ok → OkAll nodes) := by
  unfold typeNode at h
  split at h
  · cases h; exact ⟨by simp [Node.words, wordsOf], fun ok => ok.2⟩
  · cases h

theorem typeNode_found {n : Node} (ok : n.Ok) {inner : List String} (bal : Balanced inner) (e : n.words = "(" :: "type" :: (inner ++ [")"])) : ∃ nodes, typeNode n = some nodes ∧ wordsOf nodes = inner := by
  obtain ⟨source, src, rest, e₁, e₂⟩ := group_node (ms := [n]) (w := "type") ⟨ok, trivial⟩ (by decide) bal (by simpa [wordsOf] using e)
  obtain rfl := (List.cons.inj e₁).1
  exact ⟨rest, rfl, e₂⟩

theorem sub_balanced {I : IdCtxt} (once : Once I.TYPES) {us : List String} {v : SubType × IdCtxt} (g : Spec.Tsubtype_ I us v) : Balanced us := by
  have comp {us : List String} {v : CompType × IdCtxt} (g : Spec.Tcomptype_ I us v) : Balanced us := by
    obtain ⟨w, inner, rfl, hw, hb⟩ := comp_words once g
    have hw : w ≠ "(" ∧ w ≠ ")" := by constructor <;> rintro rfl <;> exact absurd hw (by decide)
    simpa using balanced_group ((balanced_word hw).append hb)
  rcases sub_words once g with ⟨final?, ids, vs, xs, ct, rfl, l, g', _⟩ | ⟨_, g', _⟩
  · have balf : Balanced (if final? = none then [] else ["final"]) := by
      split
      · exact balanced_nil
      · exact balanced_word (by decide)
    simpa using balanced_group ((balanced_word (t := "sub") (by decide)).append ((balf.append (list_balanced l)).append (comp g')))
  · exact comp g'

/-- What a type definition is: a name that can be there, and a sub type. -/
theorem typedef_words {I : IdCtxt} (once : Once I.TYPES) {us : List String} {v : SubType × IdCtxt} (g : Spec.Ttypedef_ I us v) : ∃ inner, us = "(" :: "type" :: (inner ++ [")"]) ∧ Balanced inner := by
  cases g with
  | @mk st I' id? bs? bs_1 same each g =>
    refine ⟨bs?.getD [] ++ bs_1, by simp, ?_⟩
    rcases id_cases same each with ⟨_, hb⟩ | ⟨nm, t, _, hb, hid⟩
    · rw [hb]; exact sub_balanced once g
    · rw [hb]; exact (balanced_word (id_word hid)).append (sub_balanced once g)

theorem typedef_whole {I : IdCtxt} (once : Once I.TYPES) {us : List String} {v : SubType × IdCtxt} (g : Spec.Ttypedef_ I us v) : Whole us := by
  obtain ⟨inner, rfl, hb⟩ := typedef_words once g
  exact .inr ⟨"type" :: inner, by simp, by simpa using (balanced_word (t := "type") (by decide)).append hb⟩

theorem concat_types (xs : List (Option Name × List (Option Name))) : Spec.concat_idctxt (xs.map fun p => withTypes [p.1] [p.2]) = withTypes (xs.map (·.1)) (xs.map (·.2)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons, Spec.concat_idctxt, ih]; rfl

/-- What is read of a definition: its name, and its sub type with the names of its fields. -/
def Defined (s : Scope) (nodes : List Node) (p : Option Name × SubType × List (Option Name)) : Prop := p.1 = (Text.id? nodes).1 ∧ Reads (subtype s (Text.id? nodes).2) p.2

/-- spec 016 FR2: the definitions in `(rec …)`, each with what it adds to the context. -/
theorem typedefs_iff {s : Scope} {I : IdCtxt} (same : s.types = I.TYPES) (once : Once I.TYPES) {ns : List Node} (ok : OkAll ns) {vs : List (SubType × IdCtxt)} :
    Spec.Tlist (Spec.Ttypedef_ I) (wordsOf ns) vs ↔ ∃ nss ps, ns.map typeNode = nss.map some ∧ nss.length = ps.length ∧ (∀ nodes p, (nodes, p) ∈ List.zip nss ps → Defined s nodes p) ∧
      vs = ps.map (fun p => (p.2.1, withTypes [p.1] [p.2.2])) ∧ vs.length < 2 ^ 32 := by
  constructor
  · intro g
    generalize e : wordsOf ns = us at g
    obtain ⟨len, each, small⟩ := g
    rename_i bss
    have wholes : ∀ u ∈ bss, Whole u := by
      intro u hu
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
      exact typedef_whole once (each (vs[i]'(by omega)) bss[i] (by rw [List.mem_iff_getElem]; exact ⟨i, by simp; omega, by simp⟩))
    obtain rfl := wholes_nodes ok wholes e.symm
    clear e wholes
    induction ns generalizing vs with
    | nil => obtain rfl : vs = [] := List.length_eq_zero_iff.mp (by simpa using len); exact ⟨[], [], rfl, rfl, nofun, rfl, by simp⟩
    | cons n ns ih =>
      obtain ⟨v, vs, rfl⟩ : ∃ v vs', vs = v :: vs' := by cases vs with | nil => cases len | cons v vs => exact ⟨_, _, rfl⟩
      obtain ⟨nss, ps, h₁, h₂, h₃, rfl, _⟩ := ih (vs := vs) ok.2 (by simp at small; omega) (by simpa using len) (fun el bs h => each el bs (by simp [h]))
      obtain ⟨st, I'⟩ := v
      have g := each (st, I') n.words (by simp)
      obtain ⟨inner, ew, hb⟩ := typedef_words once g
      obtain ⟨nodes, hn, rfl⟩ := typeNode_found ok.1 hb ew
      have okn := (typeNode_words hn).2 ok.1
      rw [ew] at g
      obtain ⟨fields, h, rfl⟩ := (typedef_iff same once okn).mp g
      refine ⟨nodes :: nss, ((Text.id? nodes).1, st, fields) :: ps, by simp [hn, h₁], by simp [h₂], ?_, rfl, small⟩
      intro a b hm
      rcases List.mem_cons.mp hm with hm | hm
      · cases hm; exact ⟨rfl, h⟩
      · exact h₃ a b hm
  · rintro ⟨nss, ps, h₁, h₂, h₃, rfl, small⟩
    rw [words_flatten]
    refine .mk ?_ ?_ small
    · have := congrArg List.length h₁; simp at this ⊢; omega
    · clear small
      induction ns generalizing nss ps with
      | nil => obtain rfl : nss = [] := by simpa using h₁.symm
               obtain rfl : ps = [] := List.length_eq_zero_iff.mp h₂.symm
               exact nofun
      | cons n ns ih =>
        obtain ⟨nodes, nss, rfl⟩ : ∃ a b, nss = a :: b := by cases nss with | nil => cases h₁ | cons a b => exact ⟨_, _, rfl⟩
        obtain ⟨p, ps, rfl⟩ : ∃ a b, ps = a :: b := by cases ps with | nil => cases h₂ | cons a b => exact ⟨_, _, rfl⟩
        obtain ⟨hn, h₁⟩ := List.cons.inj h₁
        intro el bs hm
        rcases List.mem_cons.mp hm with hm | hm
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hm
          obtain ⟨ew, okn⟩ := typeNode_words hn
          obtain ⟨en, h⟩ := h₃ nodes p (by simp)
          show Spec.Ttypedef_ I n.words (p.2.1, withTypes [p.1] [p.2.2])
          rw [ew]
          exact (typedef_iff same once (okn ok.1)).mpr ⟨p.2.2, h, by rw [en]⟩
        · exact ih ok.2 nss ps h₁ (by simpa using h₂) (fun a b h => h₃ a b (by simp [h])) el bs hm

/-- `(rec …)` is the recursive type of its definitions. -/
theorem rectype_list {I : IdCtxt} (once : Once I.TYPES) {ns : List Node} {rt : RecType} {I' : IdCtxt} :
    Spec.Trectype_ I ("(" :: "rec" :: (wordsOf ns ++ [")"])) (rt, I') ↔ ∃ vs, Spec.Tlist (Spec.Ttypedef_ I) (wordsOf ns) vs ∧ rt = .REC (vs.map (·.1)) ∧ I' = Spec.concat_idctxt (vs.map (·.2)) := by
  constructor
  · intro g
    generalize e : "(" :: "rec" :: (wordsOf ns ++ [")"]) = us at g
    generalize ev : (rt, I') = v at g
    cases g with
    | @mk sts I's bs len g =>
      cases ev
      obtain rfl : wordsOf ns = bs := List.append_cancel_right (bs := [")"]) (by simpa using e)
      refine ⟨_, g, ?_, ?_⟩
      · rw [List.map_map, show ((·.1) ∘ fun (p : IdCtxt × SubType) => (p.2, p.1)) = Prod.snd from rfl, List.map_snd_zip (by omega)]
      · rw [List.map_map, show ((·.2) ∘ fun (p : IdCtxt × SubType) => (p.2, p.1)) = Prod.fst from rfl, List.map_fst_zip (by omega)]
    | abbrev_typedef g _ =>
      obtain ⟨inner, e', _⟩ := typedef_words once g
      rw [← e] at e'; simp at e'
  · rintro ⟨vs, g, rfl, rfl⟩
    have := Spec.Trectype_.mk (I := I) (sts := vs.map (·.1)) (I's := vs.map (·.2)) (bs := wordsOf ns) (by simp) (by
      have : (List.zip (vs.map (·.2)) (vs.map (·.1))).map (fun (I', st) => (st, I')) = vs := by
        clear g
        induction vs with
        | nil => rfl
        | cons v vs ih => simpa using ih
      rw [this]; exact g)
    simpa using this

/-- The words of a declaration. -/
def Declaration.words (d : Declaration) : List String := "(" :: d.word :: (wordsOf d.nodes ++ [")"])

/-- The names of the types that a declaration defines. -/
def Declaration.typeNames (d : Declaration) : List (Option Name) := (typedefs d).map fun nodes => (Text.id? nodes).1

theorem defined_list {s : Scope} {nss : List (List Node)} {ps : List (Option Name × SubType × List (Option Name))} (same : nss.length = ps.length) :
    (∀ nodes p, (nodes, p) ∈ List.zip nss ps → Defined s nodes p) ↔ ps.map (·.1) = nss.map (fun nodes => (Text.id? nodes).1) ∧ ∀ nodes q, (nodes, q) ∈ List.zip nss (ps.map (·.2)) → Reads (subtype s (Text.id? nodes).2) q := by
  induction nss generalizing ps with
  | nil => obtain rfl := List.length_eq_zero_iff.mp same.symm; simp
  | cons ns nss ih =>
    obtain ⟨p, ps, rfl⟩ : ∃ a b, ps = a :: b := by cases ps with | nil => cases same | cons a b => exact ⟨_, _, rfl⟩
    have ih := ih (ps := ps) (by simpa using same)
    constructor
    · intro h
      obtain ⟨e, r⟩ := ih.mp fun a b hm => h a b (by simp [hm])
      obtain ⟨e₁, r₁⟩ := h ns p (by simp)
      refine ⟨by simp [e, e₁], fun a q hm => ?_⟩
      rcases List.mem_cons.mp hm with hm | hm
      · cases hm; exact r₁
      · exact r a q hm
    · rintro ⟨e, r⟩
      obtain ⟨e₁, e₂⟩ := List.cons.inj e
      have := ih.mpr ⟨e₂, fun a q hm => r a q (by simp [hm])⟩
      intro a b hm
      rcases List.mem_cons.mp hm with hm | hm
      · cases hm; exact ⟨e₁, r ns p.2 (by simp)⟩
      · exact this a b hm

theorem recursive_eq {s : Scope} {d : Declaration} : recursive s d = (if d.word = "rec" ∧ (typedefs d).length ≠ d.nodes.length then unexpected (d.nodes.filter fun n => (typeNode n).isNone) else pure ()) >>= fun _ =>
    (typedefs d).mapM (fun nodes => subtype s (Text.id? nodes).2) >>= fun sts => few sts [.list d.source []] >>= fun _ => pure (.REC (sts.map (·.1)), sts.map (·.2)) := by
  unfold recursive
  split <;> rfl

theorem reads_recursive {s : Scope} {d : Declaration} {rt : RecType} {fields : List (List (Option Name))} : Reads (recursive s d) (rt, fields) ↔
    (d.word = "rec" → (typedefs d).length = d.nodes.length) ∧ ∃ sts, (typedefs d).length = sts.length ∧ (∀ nodes q, (nodes, q) ∈ List.zip (typedefs d) sts → Reads (subtype s (Text.id? nodes).2) q) ∧ sts.length < 2 ^ 32 ∧
      rt = .REC (sts.map (·.1)) ∧ fields = sts.map (·.2) := by
  rw [recursive_eq]
  constructor
  · intro h
    obtain ⟨_, h₁, h⟩ := reads_bind.mp h
    obtain ⟨sts, h₂, h⟩ := reads_bind.mp h
    obtain ⟨_, h₃, h⟩ := reads_bind.mp h
    obtain ⟨l, each⟩ := reads_mapM.mp h₂
    cases reads_pure.mp h
    refine ⟨fun hr => ?_, sts, l, each, reads_few.mp h₃, rfl, rfl⟩
    split at h₁
    · exact absurd h₁ reads_unexpected
    · next no => exact Classical.byContradiction fun e => no ⟨hr, e⟩
  · rintro ⟨all, sts, l, each, small, rfl, rfl⟩
    refine reads_bind.mpr ⟨(), ?_, reads_bind.mpr ⟨sts, reads_mapM.mpr ⟨l, each⟩, reads_bind.mpr ⟨(), reads_few.mpr small, reads_pure.mpr rfl⟩⟩⟩
    rw [ite_eq_right (fun h => h.2 (all h.1))]
    exact reads_pure.mpr rfl

/-- All of the nodes are definitions if as many of them are as there are. -/
theorem all_typeNodes {ns : List Node} : (ns.filterMap typeNode).length = ns.length ↔ ns.map typeNode = (ns.filterMap typeNode).map some := by
  induction ns with
  | nil => simp
  | cons n ns ih =>
    cases h : typeNode n with
    | none =>
      have := List.length_filterMap_le typeNode ns
      simp only [List.filterMap_cons, h, List.length_cons, List.map_cons]
      refine ⟨fun e => by omega, fun e => ?_⟩
      cases e' : ns.filterMap typeNode <;> rw [e'] at e <;> cases e
    | some nodes => simp [h, ih]

theorem type_ok : (Node.atom ⟨"type", .word, []⟩).Ok := by
  refine ⟨⟨by decide, by decide, fun nm g => ?_, fun bs g => ?_⟩, by decide, by decide⟩
  · obtain ⟨_, ⟨e, _⟩ | ⟨_, e, _⟩⟩ := id_iff.mp g <;> cases e
  · obtain ⟨_, e, _⟩ := string_cut g; cases e

/-- spec 016 FR2: a declaration of types, `(type …)` or `(rec …)`, is read as the grammar has it, with what it adds to the context. -/
theorem rectype_iff {s : Scope} {I : IdCtxt} (same : s.types = I.TYPES) (once : Once I.TYPES) {d : Declaration} (ok : OkAll d.nodes) (word : d.word = "type" ∨ d.word = "rec") {rt : RecType} {I' : IdCtxt} :
    Spec.Trectype_ I d.words (rt, I') ↔ ∃ fields, Reads (recursive s d) (rt, fields) ∧ I' = withTypes d.typeNames fields := by
  -- What both are: the definitions, one by one.
  have listed {ns : List Node} (ok : OkAll ns) {nss : List (List Node)} (h : ns.map typeNode = nss.map some) : Spec.Trectype_ I ("(" :: "rec" :: (wordsOf ns ++ [")"])) (rt, I') ↔
      ∃ sts, nss.length = sts.length ∧ (∀ nodes q, (nodes, q) ∈ List.zip nss sts → Reads (subtype s (Text.id? nodes).2) q) ∧ sts.length < 2 ^ 32 ∧ rt = .REC (sts.map (·.1)) ∧ I' = withTypes (nss.map fun nodes => (Text.id? nodes).1) (sts.map (·.2)) := by
    rw [rectype_list once]
    constructor
    · rintro ⟨vs, g, rfl, rfl⟩
      obtain ⟨nss', ps, h₁, h₂, h₃, rfl, small⟩ := (typedefs_iff same once ok).mp g
      obtain rfl : nss' = nss := by
        have := h₁.symm.trans h
        exact (List.map_inj_right fun _ _ e => Option.some.inj e).mp this
      obtain ⟨e, r⟩ := (defined_list h₂).mp h₃
      refine ⟨ps.map (·.2), by simpa using h₂, r, by simpa using small, by simp, ?_⟩
      rw [← e, List.map_map, List.map_map]
      have := concat_types (ps.map fun p => (p.1, p.2.2))
      simpa [Function.comp_def] using this
    · rintro ⟨sts, l, r, small, rfl, rfl⟩
      refine ⟨(List.zip (nss.map fun nodes => (Text.id? nodes).1) sts).map (fun p => (p.2.1, withTypes [p.1] [p.2.2])), (typedefs_iff same once ok).mpr ⟨nss, List.zip (nss.map fun nodes => (Text.id? nodes).1) sts, h, by simp [l], ?_, rfl, by simp; omega⟩, ?_, ?_⟩
      · refine (defined_list (by simp [l])).mpr ⟨List.map_fst_zip (by simp [l]), ?_⟩
        rw [show List.map (·.2) (List.zip (nss.map fun nodes => (Text.id? nodes).1) sts) = sts from List.map_snd_zip (by simp [l])]
        exact r
      · rw [List.map_map, show ((·.1) ∘ fun (p : Option Name × SubType × List (Option Name)) => (p.2.1, withTypes [p.1] [p.2.2])) = (·.1) ∘ (·.2) from rfl, ← List.map_map]
        rw [show List.map (·.2) (List.zip (nss.map fun nodes => (Text.id? nodes).1) sts) = sts from List.map_snd_zip (by simp [l])]
      · rw [List.map_map]
        have := concat_types ((List.zip (nss.map fun nodes => (Text.id? nodes).1) sts).map fun p => (p.1, p.2.2))
        rw [List.map_map, List.map_map, List.map_map] at this
        refine Eq.trans ?_ this.symm
        congr 1
        · exact (List.map_fst_zip (by simp [l])).symm
        · rw [show ((·.2) ∘ fun (p : Option Name × SubType × List (Option Name)) => (p.1, p.2.2)) = (·.2) ∘ (·.2) from rfl, ← List.map_map]
          rw [show List.map (·.2) (List.zip (nss.map fun nodes => (Text.id? nodes).1) sts) = sts from List.map_snd_zip (by simp [l])]
  obtain ⟨source, word_, nodes⟩ := d
  rcases word with rfl | rfl
  · -- One definition stands for a recursive type of its own.
    have one := listed (ns := [.list [] (.atom ⟨"type", .word, []⟩ :: nodes)]) ⟨⟨type_ok, ok⟩, trivial⟩ (nss := [nodes]) rfl
    have words : wordsOf [Node.list [] (.atom ⟨"type", .word, []⟩ :: nodes)] = "(" :: "type" :: (wordsOf nodes ++ [")"]) := by simp [wordsOf, Node.words]
    rw [words] at one
    have reads {fields : List (List (Option Name))} := reads_recursive (s := s) (d := ⟨source, "type", nodes⟩) (rt := rt) (fields := fields)
    constructor
    · intro g
      have g' : Spec.Trectype_ I ("(" :: "rec" :: (("(" :: "type" :: (wordsOf nodes ++ [")"])) ++ [")"])) (rt, I') := by
        have : ∀ us v, Spec.Trectype_ I us v → us = "(" :: "type" :: (wordsOf nodes ++ [")"]) → Spec.Trectype_ I ("(" :: "rec" :: (us ++ [")"])) v := by
          intro us v g e
          cases g with
          | mk _ _ => simp at e
          | abbrev_typedef _ g' => simpa using g'
        exact this _ _ g rfl
      obtain ⟨sts, l, r, small, rfl, rfl⟩ := one.mp g'
      exact ⟨_, reads.mpr ⟨fun e => absurd (show "type" = "rec" from e) (by decide), sts, l, r, small, rfl, rfl⟩, rfl⟩
    · rintro ⟨fields, h, rfl⟩
      obtain ⟨_, sts, l, r, small, rfl, rfl⟩ := reads.mp h
      have g := one.mpr ⟨sts, l, r, small, rfl, rfl⟩
      -- The definition itself is one, as the abbreviation asks.
      obtain ⟨q, rfl⟩ : ∃ q, sts = [q] := List.length_eq_one_iff.mp l.symm
      have t := (typedef_iff same once ok (st := q.1) (I' := withTypes [(Text.id? nodes).1] [q.2])).mpr ⟨q.2, r nodes q (by simp [typedefs]), rfl⟩
      exact .abbrev_typedef t (by simpa [Declaration.words] using g)
  · have reads {fields : List (List (Option Name))} := reads_recursive (s := s) (d := ⟨source, "rec", nodes⟩) (rt := rt) (fields := fields)
    constructor
    · intro g
      have all : nodes.map typeNode = (nodes.filterMap typeNode).map some := by
        obtain ⟨vs, g', _⟩ := (rectype_list once).mp g
        obtain ⟨nss, _, h₁, _⟩ := (typedefs_iff same once ok).mp g'
        rw [h₁]
        have : nodes.filterMap typeNode = nss := by
          have := congrArg (List.filterMap id) h₁
          simpa [List.filterMap_map] using this
        rw [this]
      obtain ⟨sts, l, r, small, rfl, rfl⟩ := (listed ok all).mp g
      exact ⟨_, reads.mpr ⟨fun _ => all_typeNodes.mpr all, sts, l, r, small, rfl, rfl⟩, rfl⟩
    · rintro ⟨fields, h, rfl⟩
      obtain ⟨all, sts, l, r, small, rfl, rfl⟩ := reads.mp h
      exact (listed ok (all_typeNodes.mp (all rfl))).mpr ⟨sts, l, r, small, rfl, rfl⟩

end Wasm.Text
