import Wasm.Text.Groups

/-!
# The definitions of types are read as the grammars have them

`(type …)` and `(rec …)`, with the sub types and composite types in them (spec 016 FR2). A composite type brings the names of its fields, for which a second reader goes over the same text.
-/

namespace Wasm.Text

/-- What a declaration of a type adds to the context by itself: the names of its fields. -/
def withFields (names : List (Option Name)) : IdCtxt := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], FIELDS := [names], TYPEDEFS := [] }

/-- The reader of parameters and results. -/
theorem steady_signature {s : Scope} {ns : List Node} : Steady (signature s ns) := by
  unfold signature
  refine (steady_groups fun _ => steady_valtype).bind fun _ => (steady_groups fun _ => steady_valtype).bind fun _ => ?_
  dsimp only
  split
  · exact steady_unexpected
  · split
    · exact steady_unexpected
    · exact steady_pure

/-- What a signature is: parameters, then results without names, and neither of them follows. -/
theorem signature_iff {s : Scope} {I : IdCtxt} (same : s.types = I.TYPES) (once : Once I.TYPES) {ns rest : List Node} (ok : OkAll ns) {ps : List (ValType × Option Name)} {ts : List ValType} :
    Reads (signature s ns) (ps, ts, rest) ↔ ∃ ms ms', ns = ms ++ ms' ++ rest ∧ Spec.Tparam_.many I (wordsOf ms) ps ∧ Spec.Tresult_.many I (wordsOf ms') ts ∧ group? "param" rest = none ∧ group? "result" rest = none := by
  have unfolded : signature s ns = groups "param" (valtype s) ns.length [] ns >>= fun p => groups "result" (valtype s) p.2.length [] p.2 >>= fun q =>
      if q.1.any (·.2.isSome) then unexpected p.2 else if (group? "param" q.2).isSome then unexpected q.2 else pure (p.1, q.1.map (·.1), q.2) := rfl
  have none_ {qs : List (ValType × Option Name)} (h : ¬qs.any (·.2.isSome) = true) : qs = (qs.map (·.1)).map (·, none) := by
    induction qs with
    | nil => rfl
    | cons q qs ih =>
      obtain ⟨t, x⟩ := q
      have h : x = none ∧ ¬qs.any (·.2.isSome) = true := by simpa using h
      obtain ⟨rfl, h⟩ := h
      simp only [List.map_cons]; rw [← ih h]
  rw [unfolded, reads_bind (steady_groups fun _ => steady_valtype)]
  constructor
  · rintro ⟨⟨ps', r⟩, h, h'⟩
    obtain ⟨⟨qs, r'⟩, h', h''⟩ := (reads_bind (steady_groups fun _ => steady_valtype)).mp h'
    obtain ⟨ms, rfl, g, _⟩ := (values_iff (by decide) same once ok).mp h
    obtain ⟨ms', e, g', no'⟩ := (values_iff (by decide) same once (okAll_append.mp ok).2).mp h'
    have e : r = ms' ++ r' := e
    split at h''
    · exact absurd h'' reads_unexpected
    · next named =>
      split at h''
      · exact absurd h'' reads_unexpected
      · next more =>
        cases reads_pure.mp h''
        subst e
        refine ⟨ms, ms', by simp, (param_grouped once).mpr g, (result_grouped once).mpr (by rw [← none_ named]; exact g'), by simpa using more, no'⟩
  · rintro ⟨ms, ms', rfl, g, g', no, no'⟩
    have ok₁ := (okAll_append.mp (by rw [List.append_assoc] at ok; exact ok)).2
    have noResult : group? "param" (ms' ++ rest) = none := by
      -- What a result begins with is no parameter.
      cases h : group? "param" (ms' ++ rest) with
      | none => rfl
      | some p =>
        obtain ⟨n, e, words, _⟩ := group_some h
        have g' := (result_grouped once).mp g'
        generalize ts.map (·, (none : Option Name)) = qs at g'
        cases ms' with
        | nil => rw [List.nil_append] at h; rw [no] at h; cases h
        | cons m ms' =>
          obtain rfl : m = n := (List.cons.inj e).1
          generalize ew : wordsOf (m :: ms') = us at g'
          have first : us.take 2 = ["(", "param"] := by rw [← ew]; simp [wordsOf, words]
          cases g' with
          | nil => simp at first
          | named _ _ _ => simp at first
          | plain _ _ _ => simp at first
    refine ⟨(ps, ms' ++ rest), (values_iff (by decide) same once ok).mpr ⟨ms, by simp, (param_grouped once).mp g, noResult⟩, (reads_bind (steady_groups fun _ => steady_valtype)).mpr ⟨(ts.map (·, none), rest), ?_, ?_⟩⟩
    · exact (values_iff (by decide) same once ok₁).mpr ⟨ms', rfl, (result_grouped once).mp g', no'⟩
    · show Reads (if (ts.map (·, (none : Option Name))).any (·.2.isSome) then _ else if (group? "param" rest).isSome then _ else pure (ps, (ts.map (·, (none : Option Name))).map (·.1), rest)) _
      rw [no]
      have h₁ : (ts.map (·, (none : Option Name))).any (·.2.isSome) = false := by simp
      have h₂ : (ts.map (·, (none : Option Name))).map (·.1) = ts := by rw [List.map_map, show ((·.1) ∘ fun t : ValType => (t, (none : Option Name))) = id from rfl, List.map_id]
      rw [h₁, h₂]
      exact reads_pure.mpr rfl

/-! ## Composite types -/

theorem steady_few {α : Type} {xs : List α} {ns : List Node} : Steady (few xs ns) := by unfold few; split <;> first | exact steady_pure | exact steady_fail

theorem reads_few {α : Type} {xs : List α} {ns : List Node} {u : Unit} : Reads (few xs ns) u ↔ xs.length < 2 ^ 32 := by
  unfold few
  split
  · next h => exact ⟨fun _ => h, fun _ => reads_pure.mpr rfl⟩
  · next h => exact ⟨fun r => absurd r reads_fail, fun r => absurd r h⟩

theorem steady_comptype {s : Scope} {ns : List Node} : Steady (comptype s ns) := by
  unfold comptype
  split
  · exact (steady_groups fun _ => steady_fieldtype).bind fun _ => steady_done.bind fun _ => steady_few.bind fun _ => steady_pure
  · exact steady_fieldtype.bind fun _ => steady_done.bind fun _ => steady_pure
  · exact steady_signature.bind fun _ => steady_done.bind fun _ => steady_few.bind fun _ => steady_few.bind fun _ => steady_pure
  · exact steady_unexpected

/-- Groups of well-nested things are well nested. -/
theorem grouped_balanced {word : String} (hw : word ≠ "(" ∧ word ≠ ")") {β : Type} {G : List String → β → Prop} (one : ∀ {us : List String} {b : β}, G us b → Whole us) {us : List String} {ps : List (β × Option Name)} (h : Grouped word G us ps) : Balanced us := by
  induction h with
  | nil => exact balanced_nil
  | named hid g _ ih =>
    have := (balanced_group ((balanced_word hw).append ((balanced_word (id_word hid)).append (one g).balanced))).append ih
    simpa using this
  | plain same each _ ih =>
    have := (balanced_group ((balanced_word hw).append (flatten_balanced (all_whole one same each)))).append ih
    simpa using this

theorem param_balanced {I : IdCtxt} (once : Once I.TYPES) {us : List String} {ps : List (ValType × Option Name)} (g : Spec.Tparam_.many I us ps) : Balanced us := grouped_balanced (by decide) value_whole ((param_grouped once).mp g)
theorem result_balanced {I : IdCtxt} (once : Once I.TYPES) {us : List String} {ts : List ValType} (g : Spec.Tresult_.many I us ts) : Balanced us := grouped_balanced (by decide) value_whole ((result_grouped once).mp g)
theorem fields_balanced {I : IdCtxt} (once : Once I.TYPES) {us : List String} {fs : List (FieldType × Option Name)} (g : Spec.Tfield_.many I us fs) : Balanced us := grouped_balanced (by decide) field_whole ((field_grouped once).mp g)

/-- The names of fields that are read of a type, and behind them those that the grammar gives it: for a structure the same, and for any other type one that no identifier is. -/
def FieldsOf : CompType → List (Option Name) → List (Option Name) → Prop
  | .STRUCT _, names, names' => names' = names
  | _, names, names' => names = [] ∧ names' = [some []]

theorem comp_struct {s : Scope} {source src : List Char} {inside : List Node} : comptype s [.list source (.atom ⟨"struct", .word, src⟩ :: inside)] = groups "field" (fieldtype s) inside.length [] inside >>= fun p =>
    done p.2 >>= fun _ => few p.1 [.list source (.atom ⟨"struct", .word, src⟩ :: inside)] >>= fun _ => pure (.STRUCT (p.1.map (·.1)), p.1.map (·.2)) := rfl
theorem comp_array {s : Scope} {source src : List Char} {inside : List Node} : comptype s [.list source (.atom ⟨"array", .word, src⟩ :: inside)] = fieldtype s inside >>= fun p => done p.2 >>= fun _ => pure (.ARRAY p.1, []) := rfl
theorem comp_func {s : Scope} {source src : List Char} {inside : List Node} : comptype s [.list source (.atom ⟨"func", .word, src⟩ :: inside)] = signature s inside >>= fun p =>
    done p.2.2 >>= fun _ => few p.1 [.list source (.atom ⟨"func", .word, src⟩ :: inside)] >>= fun _ => few p.2.1 [.list source (.atom ⟨"func", .word, src⟩ :: inside)] >>= fun _ => pure (.FUNC (p.1.map (·.1)) p.2.1, []) := rfl

/-- spec 016 FR2: a composite type is read as the grammar has it, with the names of its fields. -/
theorem comptype_iff {s : Scope} {I : IdCtxt} (same : s.types = I.TYPES) (once : Once I.TYPES) {ns : List Node} (ok : OkAll ns) {ct : CompType} {names : List (Option Name)} :
    Reads (comptype s ns) (ct, names) ↔ ∃ names', FieldsOf ct names names' ∧ Spec.Tcomptype_ I (wordsOf ns) (ct, withFields names') := by
  have pairs {α β : Type} (ps : List (α × β)) : (List.zip (ps.map (·.1)) (ps.map (·.2))).map (fun (a, b) => (a, b)) = ps := by
    induction ps with
    | nil => rfl
    | cons p ps ih => simpa using ih
  have swapped {α β : Type} (ps : List (α × β)) : (List.zip (ps.map (·.2)) (ps.map (·.1))).map (fun (b, a) => (a, b)) = ps := by
    induction ps with
    | nil => rfl
    | cons p ps ih => simpa using ih
  constructor
  · intro h
    unfold comptype at h
    split at h
    · next source src inside =>
      obtain ⟨⟨fs, r⟩, h₁, h⟩ := (reads_bind (steady_groups fun _ => steady_fieldtype)).mp h
      obtain ⟨_, h₂, h⟩ := (reads_bind steady_done).mp h
      obtain ⟨_, h₃, h⟩ := (reads_bind steady_few).mp h
      cases reads_pure.mp h
      obtain rfl : r = [] := reads_done.mp h₂
      obtain ⟨ms, e, g, _⟩ := (fields_iff same once ok.1.2).mp h₁
      rw [List.append_nil] at e; subst e
      have g := (field_grouped once).mpr g
      have given : FieldsOf (.STRUCT (fs.map (·.1))) (fs.map (·.2)) (fs.map (·.2)) := rfl
      refine ⟨_, given, ?_⟩
      have := Spec.Tcomptype_.STRUCT (I := I) (fts := fs.map (·.1)) (id?s := fs.map (·.2)) (bs := wordsOf inside) (by simp) (by rw [pairs]; exact g) (by rw [pairs]; exact reads_few.mp h₃)
      simpa [wordsOf, Node.words, withFields] using this
    · next source src inside =>
      obtain ⟨⟨ft, r⟩, h₁, h⟩ := (reads_bind steady_fieldtype).mp h
      obtain ⟨_, h₂, h⟩ := (reads_bind steady_done).mp h
      cases reads_pure.mp h
      obtain rfl : r = [] := reads_done.mp h₂
      obtain ⟨n, e, g⟩ := (fieldtype_iff same once ok.1.2).mp h₁
      subst e
      refine ⟨[some []], ⟨rfl, rfl⟩, ?_⟩
      have := Spec.Tcomptype_.ARRAY g
      simpa [wordsOf, Node.words, withFields] using this
    · next source src inside =>
      obtain ⟨⟨ps, ts, r⟩, h₁, h⟩ := (reads_bind steady_signature).mp h
      obtain ⟨_, h₂, h⟩ := (reads_bind steady_done).mp h
      obtain ⟨_, h₃, h⟩ := (reads_bind steady_few).mp h
      obtain ⟨_, h₄, h⟩ := (reads_bind steady_few).mp h
      cases reads_pure.mp h
      obtain rfl : r = [] := reads_done.mp h₂
      obtain ⟨ms, ms', e, g, g', _⟩ := (signature_iff same once ok.1.2).mp h₁
      rw [List.append_nil] at e; subst e
      refine ⟨[some []], ⟨rfl, rfl⟩, ?_⟩
      have := Spec.Tcomptype_.FUNC (I := I) (t_1s := ps.map (·.1)) (id?s := ps.map (·.2)) (bs := wordsOf ms) (bs_1 := wordsOf ms') (by simp) (by rw [swapped]; exact g) (by rw [swapped]; exact reads_few.mp h₃) g' (reads_few.mp h₄)
      simpa [wordsOf, Node.words, withFields, wordsOf_append] using this
    · exact absurd h reads_unexpected
  · rintro ⟨names', hn, g⟩
    generalize e : wordsOf ns = us at g
    generalize ew : withFields names' = I' at g
    cases g with
    | STRUCT hl g small =>
      rename_i fts ids bs
      obtain ⟨source, src, inside, rfl, e'⟩ := group_node (w := "struct") ok (by decide) (fields_balanced once g) (by simpa using e)
      obtain rfl : names' = ids := by have := congrArg IdCtxt.FIELDS ew; simpa [withFields] using this
      obtain rfl : names' = names := hn
      generalize hp : (List.zip fts names').map (fun (ft, id?) => (ft, id?)) = ps at g small
      have h₁ : ps.map (·.1) = fts := by rw [← hp, List.map_map, show ((·.1) ∘ fun (p : FieldType × Option Name) => (p.1, p.2)) = Prod.fst from rfl, List.map_fst_zip (by omega)]
      have h₂ : ps.map (·.2) = names' := by rw [← hp, List.map_map, show ((·.2) ∘ fun (p : FieldType × Option Name) => (p.1, p.2)) = Prod.snd from rfl, List.map_snd_zip (by omega)]
      rw [comp_struct]
      refine (reads_bind (steady_groups fun _ => steady_fieldtype)).mpr ⟨(ps, []), (fields_iff same once ok.1.2).mpr ⟨inside, by simp, (field_grouped once).mp (by rw [e']; exact g), rfl⟩, (reads_bind steady_done).mpr ⟨(), reads_done.mpr rfl, (reads_bind steady_few).mpr ⟨(), reads_few.mpr small, ?_⟩⟩⟩
      exact reads_pure.mpr (by rw [h₁, h₂])
    | ARRAY g =>
      obtain ⟨source, src, inside, rfl, e'⟩ := group_node (w := "array") ok (by decide) (field_whole g).balanced (by simpa using e)
      obtain ⟨rfl, _⟩ := hn
      rw [comp_array]
      obtain ⟨n, rfl⟩ : ∃ n, inside = [n] := by
        cases inside with
        | nil => exact absurd e'.symm (field_whole g).some
        | cons n inside =>
          obtain ⟨_, e''⟩ := whole_cut (x := wordsOf inside) (y := []) (node_is_whole ok.1.2.1) (field_whole g) (by simpa [wordsOf] using e')
          rw [no_words e'']; exact ⟨n, rfl⟩
      exact (reads_bind steady_fieldtype).mpr ⟨(_, []), (fieldtype_iff same once ok.1.2).mpr ⟨n, rfl, by simpa [wordsOf, ← e'] using g⟩, (reads_bind steady_done).mpr ⟨(), reads_done.mpr rfl, reads_pure.mpr rfl⟩⟩
    | FUNC hl g small g' small' =>
      rename_i t_1s t_2s ids bs bs_1
      obtain ⟨source, src, inside, rfl, e'⟩ := group_node (w := "func") ok (by decide) ((param_balanced once g).append (result_balanced once g')) (by simpa using e)
      obtain ⟨rfl, _⟩ := hn
      generalize hp : (List.zip ids t_1s).map (fun (id?, t_1) => (t_1, id?)) = ps at g small
      have h₁ : ps.map (·.1) = t_1s := by rw [← hp, List.map_map, show ((·.1) ∘ fun (p : Option Name × ValType) => (p.2, p.1)) = Prod.snd from rfl, List.map_snd_zip (by omega)]
      obtain ⟨ms, ms', rfl, e₁, e₂⟩ := nodes_cut ok.1.2 (param_balanced once g) e'
      rw [comp_func]
      refine (reads_bind steady_signature).mpr ⟨(ps, t_2s, []), (signature_iff same once ok.1.2).mpr ⟨ms, ms', by simp, by rw [e₁]; exact g, by rw [e₂]; exact g', rfl, rfl⟩, (reads_bind steady_done).mpr ⟨(), reads_done.mpr rfl, (reads_bind steady_few).mpr ⟨(), reads_few.mpr small, (reads_bind steady_few).mpr ⟨(), reads_few.mpr small', ?_⟩⟩⟩⟩
      exact reads_pure.mpr (by rw [h₁])

end Wasm.Text
