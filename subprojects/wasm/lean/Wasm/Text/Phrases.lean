import Wasm.Text.Derived

/-!
# What a sequence of instructions looks like in any context

An abbreviation of the grammar reads its instructions once in a context that it doesn't name. So what is said here of a phrase holds in every context: it is well nested, blocks in it are closed, and it begins with an instruction
(spec 016 FR2).
-/

namespace Wasm.Text

variable {J J' : IdCtxt} {ns ms rest : List Node} {name : Option Name} {t : Token} {us vs : List String}

/-! ## Words that neither begin nor divide nor end a block -/

structure Fine (us : List String) : Prop where
  balanced : Balanced us
  quiet : ∀ w ∈ us, w ∉ structure_

theorem fine_nil : Fine [] := ⟨balanced_nil, nofun⟩
theorem Fine.append (h : Fine us) (h' : Fine vs) : Fine (us ++ vs) := ⟨h.balanced.append h'.balanced, fun w hw => (List.mem_append.mp hw).elim (h.quiet w) (h'.quiet w)⟩
theorem fine_word {w : String} (h : w ≠ "(" ∧ w ≠ ")") (q : w ∉ structure_) : Fine [w] := ⟨balanced_word h, fun v hv => by rw [List.mem_singleton.mp hv]; exact q⟩
theorem Fine.group (h : Fine us) : Fine ("(" :: (us ++ [")"])) := by
  refine ⟨balanced_group h.balanced, fun w hw => ?_⟩
  simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | hw | rfl
  · decide
  · exact h.quiet w hw
  · decide
theorem Fine.flatten {uss : List (List String)} (h : ∀ us ∈ uss, Fine us) : Fine uss.flatten := by
  induction uss with
  | nil => exact fine_nil
  | cons us uss ih => exact (h us (List.mem_cons_self ..)).append (ih fun vs hm => h vs (List.mem_cons_of_mem _ hm))

theorem number_fine {w : String} (h : isNumber w.toList = true) : Fine [w] := by
  obtain ⟨c, cs, e, _, _, a, b⟩ := number_first_sign h
  refine fine_word ⟨by rintro rfl; cases e; exact a rfl, by rintro rfl; cases e; exact b rfl⟩ fun hw => ?_
  have := structure_next w hw
  simp [isNext, h] at this

theorem id_fine {us : List String} {nm : Name} (g : Lexeme Spec.Tid us nm) : Fine us := by
  cases g with
  | nothing g => obtain ⟨_, ⟨e, _⟩ | ⟨_, e, _⟩⟩ := id_iff.mp g <;> cases e
  | @token w _ _ g =>
    have first : ∃ cs, w.toList = '$' :: cs := by obtain ⟨_, ⟨e, _⟩ | ⟨_, e, _⟩⟩ := id_iff.mp g <;> exact ⟨_, e⟩
    obtain ⟨cs, e⟩ := first
    refine fine_word ⟨(by rintro rfl; cases e), (by rintro rfl; cases e)⟩ fun hw => ?_
    have all : ∀ w ∈ structure_, w.toList.head? ≠ some '$' := by decide
    exact all w hw (by rw [e]; rfl)

theorem unsigned_fine {N : Nat} {c : uN N} {w : String} (g : Spec.TuN N w.toList c) : Fine [w] := number_fine (natural_number g)

theorem idx_fine {names : List (Option Name)} {x : Idx} (g : Spec.Tidx_ names us x) : Fine us := by
  cases g with
  | u32 g => cases g with
    | nothing g => obtain ⟨g⟩ := g; obtain ⟨_, _, e, _⟩ := uN_head g; cases e
    | token _ g => obtain ⟨g⟩ := g; exact unsigned_fine g
  | id g _ => exact id_fine g

theorem indexed_fine {s : Space} {x : Idx} (g : Indexed J s us x) : Fine us := by obtain ⟨_, g⟩ := g.names; exact idx_fine g

theorem heap_fine {ht : HeapType} (g : Spec.Theaptype_ J us ht) : Fine us := by
  cases g with
  | absheaptype g => cases g <;> exact fine_word (by decide) (by decide)
  | IDX g => exact indexed_fine (s := .typeidx) g

theorem ref_fine {rt : RefType} (g : Spec.Treftype_ J us rt) : Fine us := by
  cases g with
  | @mk null? ht bs? bs_1 same each g =>
    have null : Fine (bs?.getD []) := by
      cases bs? with
      | none => exact fine_nil
      | some bs =>
        cases null? with
        | none => cases same
        | some n => have := each n bs (by simp [zip?]); cases this; exact fine_word (by decide) (by decide)
    have := ((fine_word (w := "ref") (by decide) (by decide)).append (null.append (heap_fine g))).group
    simpa using this
  | _ => exact fine_word (by decide) (by decide)

theorem value_fine {v : ValType} (g : Spec.Tvaltype_ J us v) : Fine us := by
  cases g with
  | numtype g => cases g <;> exact fine_word (by decide) (by decide)
  | vectype g => cases g <;> exact fine_word (by decide) (by decide)
  | reftype g => exact ref_fine g

/-- Groups that are written as one are as fine as each alone. -/
theorem groups_fine {α : Type} {G : List String → α → Prop} {word : String} (hw : word ≠ "(" ∧ word ≠ ")") (q : word ∉ structure_) (one : ∀ {us a}, G us a → Fine us) {bss : List (List String)} {as : List α} {rest : List String} (same : bss.length = as.length)
    (each : ∀ bs a, (bs, a) ∈ List.zip bss as → G bs a) (h : Fine ((bss.map fun bs => ["(", word] ++ bs ++ [")"]).flatten ++ rest)) : Fine (["(", word] ++ bss.flatten ++ [")"] ++ rest) := by
  have all : ∀ bs ∈ bss, Fine bs := by
    intro bs hm
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm
    exact one (each bss[i] (as[i]'(by omega)) (List.mem_iff_getElem.mpr ⟨i, by rw [List.length_zip]; omega, by rw [List.getElem_zip]⟩))
  have front : Fine (bss.map fun bs => ["(", word] ++ bs ++ [")"]).flatten := Fine.flatten fun us hm => by
    obtain ⟨bs, hb, rfl⟩ := List.mem_map.mp hm
    simpa using ((fine_word hw q).append (all bs hb)).group
  have behind : Fine rest := ⟨balanced_cut h.balanced front.balanced, fun w hw => h.quiet w (List.mem_append_right _ hw)⟩
  have := (((fine_word hw q).append (Fine.flatten all)).group).append behind
  simpa using this

theorem option_fine {α : Type} {G : List String → α → Prop} (one : ∀ {us a}, G us a → Fine us) {a? : Option α} {bs? : Option (List String)} (same : a?.isSome = bs?.isSome) (each : ∀ a bs, (a, bs) ∈ zip? a? bs? → G bs a) : Fine (bs?.getD []) := by
  cases bs? with
  | none => exact fine_nil
  | some bs =>
    cases a? with
    | none => cases same
    | some a => exact one (each a bs (by simp [zip?]))

theorem param_fine {ps : List (ValType × Option Name)} (g : Spec.Tparam_.many J us ps) : Fine us := by
  induction g using Spec.Tparam_.many.rec (motive_1 := fun us _ _ => Fine us) with
  | mk same each g => simpa using ((fine_word (w := "param") (by decide) (by decide)).append ((option_fine id_fine same each).append (value_fine g))).group
  | nil => exact fine_nil
  | cons _ _ h h' => exact h.append h'
  | abbrev_param same each _ h => exact groups_fine (by decide) (by decide) value_fine same each h

theorem result_fine {ts : List ValType} (g : Spec.Tresult_.many J us ts) : Fine us := by
  induction g using Spec.Tresult_.many.rec (motive_1 := fun us _ _ => Fine us) with
  | mk g => simpa using ((fine_word (w := "result") (by decide) (by decide)).append (value_fine g)).group
  | nil => exact fine_nil
  | cons _ _ h h' => exact h.append h'
  | abbrev_result same each _ h => exact groups_fine (by decide) (by decide) value_fine same each h

theorem use_fine {u : TypeIdx × IdCtxt} (g : Spec.Ttypeuse_ J us u) : Fine us := by
  have typed {bs bs_1 bs_2 : List String} {x : Idx} {ps : List (ValType × Option Name)} {ts : List ValType} (g : Spec.Ttypeidx_ J bs x) (h : Spec.Tparam_.many J bs_1 ps) (h' : Spec.Tresult_.many J bs_2 ts) : Fine (["(", "type"] ++ bs ++ [")"] ++ bs_1 ++ bs_2) := by
    have := ((fine_word (w := "type") (by decide) (by decide)).append (indexed_fine (s := .typeidx) g)).group.append ((param_fine h).append (result_fine h'))
    simpa using this
  cases g with
  | result g h h' _ _ _ => exact typed g h h'
  | result_2 g _ h h' _ _ _ => exact typed g h h'
  | result_3 g h h' _ => exact typed g h h'
  | result_4 g h h' _ _ => exact typed g h h'
  | result_5 g h h' _ _ => exact typed g h h'
  | abbrev_param _ h h' _ _ _ _ => exact (param_fine h).append (result_fine h')

theorem block_fine {bt : BlockType} (g : Spec.Tblocktype_ J us bt) : Fine us := by
  cases g with
  | RESULT h h' => exact (param_fine h).append (result_fine h')
  | IDX g _ _ _ => exact use_fine g

theorem label_fine (g : Spec.Tlabel_ J us (name, J')) : Fine us := by
  cases g with
  | mk _ => exact fine_nil
  | id g _ => exact id_fine g
  | id_2 g _ _ => exact id_fine g

theorem lane_fine {i : LaneIdx} (g : Spec.Tlaneidx us i) : Fine us := by
  obtain ⟨g⟩ := g
  cases g with
  | nothing g => obtain ⟨g⟩ := g; obtain ⟨_, _, e, _⟩ := uN_head g; cases e
  | token _ g => obtain ⟨g⟩ := g; exact unsigned_fine g

theorem memarg_fine {k : Nat} {ao : MemArg} (g : Spec.Tmemarg_ k us ao) : Fine us := by
  refine ⟨memarg_balanced g, fun w hw hs => ?_⟩
  have place {w : String} (h : (∃ ds, w.toList = "offset=".toList ++ ds) ∨ ∃ ds, w.toList = "align=".toList ++ ds) : w ∉ structure_ := by
    intro hw
    have := structure_next w hw
    rcases h with ⟨ds, e⟩ | ⟨ds, e⟩ <;> simp [isNext, behind_iff.mpr e] at this
  obtain ⟨g, g'⟩ := g
  rename_i c m bs bs_1
  have g' : Lexeme (Spec.Talign_ k) bs_1 (BitVec.ofNat 32 c.toNat) := by simpa using g'
  rcases List.mem_append.mp hw with hw | hw
  · rcases offset_lexeme g with ⟨v, ds, rfl, e, _⟩ | ⟨rfl, _⟩
    · obtain rfl := List.mem_singleton.mp hw; exact place (.inl ⟨ds, e⟩) hs
    · cases hw
  · rcases align_lexeme c.isLt g' with ⟨v, ds, _, rfl, e, _⟩ | ⟨rfl, _⟩
    · obtain rfl := List.mem_singleton.mp hw; exact place (.inr ⟨ds, e⟩) hs
    · cases hw

theorem literal_fine {α : Type} {G : List Char → α → Prop} (number : ∀ {s c}, G s c → isNumber s = true) {c : α} (g : Lexeme G us c) : Fine us := by
  cases g with
  | nothing g => obtain ⟨_, _, e, _⟩ := number_first_sign (number g); cases e
  | token _ g => exact number_fine (number g)

/-- The operands of a plain instruction. -/
theorem Found.fine {w : String} {v : Instr} (h : Found J (w :: us) v) : Fine us := by
  have number_ {α : Type} {G : List Char → α → Prop} {uss : List (List String)} {cs : List α} (number : ∀ {s c}, G s c → isNumber s = true) (same : cs.length = uss.length) (each : ∀ c vs, (c, vs) ∈ List.zip cs uss → Lexeme G vs c) : Fine uss.flatten :=
    Fine.flatten fun us hm => by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm
      exact literal_fine number (each (cs[i]'(by omega)) uss[i] (List.mem_iff_getElem.mpr ⟨i, by rw [List.length_zip]; omega, by rw [List.getElem_zip]⟩))
  generalize e : w :: us = ws at h
  cases h with
  | row _ d =>
    cases e
    cases d with
    | alone => exact fine_nil
    | index g => exact indexed_fine g
    | noIndex _ => exact fine_nil
    | indices g g' => exact (indexed_fine g).append (indexed_fine g')
    | second _ _ g => exact indexed_fine g
    | noIndices _ => exact fine_nil
    | field g g' =>
      refine (indexed_fine (s := .typeidx) g).append ?_
      rcases g' with ⟨_, g⟩ | ⟨g, _⟩
      · exact idx_fine g
      · exact idx_fine (names := []) (.u32 g)
    | lane g => exact lane_fine g
    | memory g g' => exact (indexed_fine (s := .memidx) g).append (memarg_fine g')
    | noMemory g => exact memarg_fine g
    | memoryLane g g' g'' => exact ((indexed_fine (s := .memidx) g).append (memarg_fine g')).append (lane_fine g'')
    | noMemoryLane g g' => exact (memarg_fine g).append (lane_fine g')
  | hand d =>
    cases e
    have table {x : TableIdx} {us : List String} (h : Spec.Ttableidx_ J us x ∨ us = [] ∧ x = 0) : Fine us := by
      rcases h with g | ⟨rfl, _⟩
      · exact indexed_fine (s := .tableidx) g
      · exact fine_nil
    cases d with
    | select => exact fine_nil
    | selectTypes _ g => exact result_fine g
    | @br_table uss ls us l same each g =>
      refine (Fine.flatten fun us hm => ?_).append (indexed_fine (s := .labelidx) g)
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm
      exact indexed_fine (s := .labelidx) (each (ls[i]'(by omega)) uss[i] (List.mem_iff_getElem.mpr ⟨i, by rw [List.length_zip]; omega, by rw [List.getElem_zip]⟩))
    | br_on_cast g g' g'' => exact ((indexed_fine (s := .labelidx) g).append (ref_fine g')).append (ref_fine g'')
    | br_on_cast_fail g g' g'' => exact ((indexed_fine (s := .labelidx) g).append (ref_fine g')).append (ref_fine g'')
    | call_indirect g g' _ => exact (table g).append (use_fine g')
    | return_call_indirect g g' _ => exact (table g).append (use_fine g')
    | null g => exact heap_fine g
    | test g => exact ref_fine g
    | cast g => exact ref_fine g
    | new_fixed g g' => exact (indexed_fine (s := .typeidx) g).append (literal_fine (fun ⟨g⟩ => natural_number g) g')
    | i32 g => exact literal_fine (fun g => integer_number (number_32.mpr g)) g
    | i64 g => exact literal_fine (fun g => integer_number (number_64.mpr g)) g
    | f32 g => exact literal_fine (fun g => float_number (float_32.mpr g)) g
    | f64 g => exact literal_fine (fun g => float_number (float_64.mpr g)) g
    | i8x16 _ all _ _ => obtain ⟨uss, rfl, same, each⟩ := all; exact (fine_word (w := "i8x16") (by decide) (by decide)).append (number_ (fun g => integer_number (number_8.mpr g)) same each)
    | i16x8 _ all _ _ => obtain ⟨uss, rfl, same, each⟩ := all; exact (fine_word (w := "i16x8") (by decide) (by decide)).append (number_ (fun g => integer_number (number_16.mpr g)) same each)
    | i32x4 _ all _ _ => obtain ⟨uss, rfl, same, each⟩ := all; exact (fine_word (w := "i32x4") (by decide) (by decide)).append (number_ (fun g => integer_number (number_32.mpr g)) same each)
    | i64x2 _ all _ _ => obtain ⟨uss, rfl, same, each⟩ := all; exact (fine_word (w := "i64x2") (by decide) (by decide)).append (number_ (fun g => integer_number (number_64.mpr g)) same each)
    | f32x4 _ all _ _ => obtain ⟨uss, rfl, same, each⟩ := all; exact (fine_word (w := "f32x4") (by decide) (by decide)).append (number_ (fun g => float_number (float_32.mpr g)) same each)
    | f64x2 _ all _ _ => obtain ⟨uss, rfl, same, each⟩ := all; exact (fine_word (w := "f64x2") (by decide) (by decide)).append (number_ (fun g => float_number (float_64.mpr g)) same each)
    | @shuffle uss is _ _ same each =>
      refine Fine.flatten fun us hm => ?_
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm
      exact lane_fine (each (is[i]'(by omega)) uss[i] (List.mem_iff_getElem.mpr ⟨i, by rw [List.length_zip]; omega, by rw [List.getElem_zip]⟩))

end Wasm.Text
