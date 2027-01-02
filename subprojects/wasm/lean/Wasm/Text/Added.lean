import Wasm.Text.Later

/-!
# The declarations of inserted types

Each of them is a definition of a function type that is final and alone, without a name, and the grammar derives it as it derives others (spec 016 FR2).
-/

namespace Wasm.Text

variable {J K : IdCtxt} {s : Scope} {c : Counts} {us : List String} {vs : List (Decl × IdCtxt)} {es : List Entry}

/-- No identifier stands at a bracket. -/
theorem id_bracket {w : String} {more : List String} {ns : List Node} (e : wordsOf ns = w :: more) (hw : w = "(") (ok : OkAll ns) : id? ns = (none, ns) := by
  refine id_rest ?_
  cases h : (id? ns).1 with
  | none => rfl
  | some nm =>
    obtain ⟨t, e', g⟩ := (id_first (rest := (id? ns).2) ok).mp (Prod.ext h rfl)
    rw [e'] at e
    have e₁ : t.text = "(" := (List.cons.inj e).1.trans hw
    exact absurd e₁ (id_word g).1

/-- The recursive type of an inserted function type. -/
def aloneRec (t_1s t_2s : List ValType) : RecType := .REC [.SUB (some .FINAL) [] (.FUNC t_1s t_2s)]

/-- What an inserted type adds. -/
def addedEntry (rt : RecType) : Entry := { decl := .TYPE rt, names := [none], fields := [noFields] }

theorem signature_use_balanced (once : Once J.TYPES) {use behind : List String} {t_1s t_2s : List ValType} (h : Signature J use behind t_1s t_2s) : Balanced use := by
  obtain ⟨⟨us, vs, ps, rfl, g, g', _⟩, _, _⟩ := h
  exact (param_balanced once g).append (result_balanced once g')

/-- spec 016 FR2: the declaration of an inserted type is read as its definition, where it has less than 2^32 parameters and results. -/
theorem added_iff (once : Once J.TYPES) {use behind : List String} {t_1s t_2s : List ValType} (h : Signature J use behind t_1s t_2s) :
    DeclIs J s c (typeOf use) es ↔ es = [addedEntry (aloneRec t_1s t_2s)] ∧ t_1s.length < 2 ^ 32 ∧ t_2s.length < 2 ^ 32 := by
  have bal := signature_use_balanced once h
  obtain ⟨⟨us, vs, ps, rfl, g, g', rfl⟩, _, _⟩ := h
  have swapped (ps : List (ValType × Option Name)) : (List.zip (ps.map (·.2)) (ps.map (·.1))).map (fun (id?, t_1) => (t_1, id?)) = ps := zip_names ps
  -- The definition by the grammar, one layer in the other.
  have comp (small : ps.length < 2 ^ 32) (small' : t_2s.length < 2 ^ 32) : Spec.Tcomptype_ J ("(" :: "func" :: (us ++ vs ++ [")"])) (.FUNC (ps.map (·.1)) t_2s, withFields noFields) := by
    have := Spec.Tcomptype_.FUNC (I := J) (t_1s := ps.map (·.1)) (id?s := ps.map (·.2)) (bs := us) (bs_1 := vs) (by simp) (by rw [swapped]; exact g) (by rw [swapped]; exact small) g' small'
    exact of_words this (by simp) rfl
  have sub (small : ps.length < 2 ^ 32) (small' : t_2s.length < 2 ^ 32) : Spec.Tsubtype_ J ("(" :: "func" :: (us ++ vs ++ [")"])) (.SUB (some .FINAL) [] (.FUNC (ps.map (·.1)) t_2s), withFields noFields) := by
    have inner := Spec.Tsubtype_.mk (I := J) (fin? := some .FINAL) (bs? := some ["final"]) (xs := []) (bs_1 := []) rfl final_is_read (.mk (bss := []) rfl (by simp) (by decide)) (comp small small')
    exact .abbrev_comptype (comp small small') (of_words inner (by simp) rfl)
  have def_ (small : ps.length < 2 ^ 32) (small' : t_2s.length < 2 ^ 32) : Spec.Ttypedef_ J (typeOf (us ++ vs)) (.SUB (some .FINAL) [] (.FUNC (ps.map (·.1)) t_2s), withTypes [none] [noFields]) :=
    of_words (Spec.Ttypedef_.mk (I := J) (id? := none) (bs? := none) rfl (by simp [zip?]) (sub small small')) (by simp [typeOf]) rfl
  have whole (small : ps.length < 2 ^ 32) (small' : t_2s.length < 2 ^ 32) : Spec.Trectype_ J (typeOf (us ++ vs)) (aloneRec (ps.map (·.1)) t_2s, withTypes [none] [noFields]) := by
    have inner := Spec.Trectype_.mk (I := J) (sts := [.SUB (some .FINAL) [] (.FUNC (ps.map (·.1)) t_2s)]) (I's := [withTypes [none] [noFields]]) rfl (.mk (bss := [typeOf (us ++ vs)]) rfl (by
      intro el bs hm
      simp only [List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      obtain ⟨rfl, rfl⟩ := hm; exact def_ small small') (by show 1 < 2 ^ 32; decide))
    exact .abbrev_typedef (def_ small small') (of_words inner (by simp) rfl)
  constructor
  · intro d
    -- What is in the brackets is one definition, and its type is the function type.
    have ofDecl {ws : List String} (e : ws = typeOf (us ++ vs)) (d : DeclIs J s c ws es) : ∃ rt names fields, es = [{ decl := .TYPE rt, names, fields }] ∧ Spec.Trectype_ J ws (rt, withTypes names fields) := by
      cases d with
      | type g _ => exact ⟨_, _, _, rfl, g⟩
      | @behind k ids vs' _ _ _ _ => exact absurd (List.cons.inj (List.cons.inj e).2).1 (by cases k <;> decide)
      | import_ _ => exact absurd (List.cons.inj (List.cons.inj e).2).1 (by decide)
      | export_ _ _ => exact absurd (List.cons.inj (List.cons.inj e).2).1 (by decide)
      | start _ => exact absurd (List.cons.inj (List.cons.inj e).2).1 (by decide)
      | data _ _ => exact absurd (List.cons.inj (List.cons.inj e).2).1 (by decide)
      | dataAt _ _ _ _ => exact absurd (List.cons.inj (List.cons.inj e).2).1 (by decide)
      | elem _ _ => exact absurd (List.cons.inj (List.cons.inj e).2).1 (by decide)
    obtain ⟨rt, names, fields, rfl, gr⟩ := ofDecl rfl d
    obtain ⟨ns, ok, ew⟩ := nodes_for (us := "(" :: "func" :: (us ++ vs ++ [")"])) (group_part (by decide) bal)
    let t : Scope := { types := J.TYPES, tags := [], globals := [], mems := [], tables := [], funcs := [], datas := [], elems := [] }
    obtain ⟨fields', r, e'⟩ := (rectype_iff (s := t) (d := ⟨[], "type", ns⟩) rfl once ok (.inl rfl)).mp (by
      rw [show Declaration.words ⟨[], "type", ns⟩ = typeOf (us ++ vs) by show "(" :: "type" :: (wordsOf ns ++ [")"]) = _; rw [ew]; simp [typeOf]]; exact gr)
    have ei := id_bracket ew rfl ok
    have e₁ : names = [none] := (congrArg IdCtxt.TYPES e').trans (by show [(Text.id? ns).1] = _; rw [ei])
    have e₂ : fields = fields' := congrArg IdCtxt.FIELDS e'
    subst e₁ e₂
    obtain ⟨_, sts, l, each, _, rfl, rfl⟩ := reads_recursive.mp r
    obtain ⟨q, rfl⟩ : ∃ q, sts = [q] := List.length_eq_one_iff.mp l.symm
    have r₁ := each ns q (by simp [typedefs])
    rw [ei] at r₁
    obtain ⟨st, nms⟩ := q
    obtain ⟨source, src, inside, rfl, e₃⟩ := group_node (w := "func") ok (by decide) bal (by simpa using ew)
    have step : subtype t [.list source (.atom ⟨"func", .word, src⟩ :: inside)] = comptype t [.list source (.atom ⟨"func", .word, src⟩ :: inside)] >>= fun p => pure (.SUB (some .FINAL) [] p.1, p.2) := rfl
    rw [step, comp_func] at r₁
    obtain ⟨p, r₂, e₄⟩ := reads_bind.mp r₁
    obtain ⟨⟨ps', ts', rest⟩, r₃, r₄⟩ := reads_bind.mp r₂
    obtain ⟨_, hd, r₅⟩ := reads_bind.mp r₄
    obtain ⟨_, few₁, r₆⟩ := reads_bind.mp r₅
    obtain ⟨_, few₂, r₇⟩ := reads_bind.mp r₆
    obtain rfl : rest = [] := reads_done.mp hd
    have oki : OkAll inside := ok.1.2
    -- And the signature that is read there is this one.
    obtain ⟨use, eu, sig⟩ := signature_found (s := t) rfl once oki r₃
    have mine : Signature J (us ++ vs) [] (ps.map (·.1)) t_2s := { read := ⟨us, vs, ps, rfl, g, g', rfl⟩, params := (by rintro ⟨_, h⟩; cases h), results := (by rintro ⟨_, h⟩; cases h) }
    obtain ⟨_, e₅, e₆⟩ := signature_same once sig mine (by rw [← e₃, eu, List.append_nil])
    have h₁ := reads_few.mp few₁
    have h₂ := reads_few.mp few₂
    cases reads_pure.mp r₇
    cases reads_pure.mp e₄
    dsimp only at h₁ h₂ e₅ e₆ ⊢
    subst e₆
    refine ⟨?_, by rw [← e₅]; simpa using h₁, h₂⟩
    rw [e₅]; rfl
  · rintro ⟨rfl, small, small'⟩
    exact .type (whole (by simpa using small) small') rfl

end Wasm.Text
