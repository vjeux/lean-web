import Wasm.Validation.Branches

/-!
# Instructions that look at the stack

`drop`, `select`, the instructions on a reference whatever it is, casts, and the locals (spec 016 FR16).
-/

namespace Wasm.Validation

open Types

variable {C : Wasm.Context} {cs : List DefType} {K : Context}

theorem okAll_one {t : ValType} : OkAll C [t] ↔ Spec.Valtype_ok C t := ⟨fun h => h t (by simp), fun h u m => by rw [List.mem_singleton.mp m]; exact h⟩

theorem step_drop : CompleteIn C cs K .DROP ∧ SoundIn C cs K .DROP := by
  have run (st : Stack) : instr K .DROP st = (st.top >>= fun p => pure p.2) := rfl
  constructor
  · intro st c n pre ts us xs o has
    cases o with
    | drop ok =>
      obtain ⟨a, st₁, e, _, _, c₁, has₁, i₁⟩ := top_complete c has
      exact complete_plain (st₁ := st₁) okAll_nil (by rw [run, e]; rfl) c₁ (by simpa using has₁) (n.inits i₁)
  · intro st st₁ c n e
    rw [run, do_ok] at e
    obtain ⟨⟨a, st₂⟩, e₁, e₂⟩ := e
    cases pure_ok.mp e₂
    obtain ⟨ca, c₁, i₁, all⟩ := top_sound c e₁
    refine sound_plain c₁ (n.inits i₁) fun out g => ⟨out ++ [a], all _ g, ?_⟩
    have := instr_framed (C := C) (pre := out) (.drop ca.ok) no_locals (g.ok c₁) (okAll_one.mpr ca.ok) okAll_nil (subs_refl _) subs_nil
    simpa using this

/-! ## Selections -/

/-- What a selection with a list of types takes and gives. -/
def selects (K : Context) : List ValType → V (List ValType × List ValType)
  | [t] => valtype K t >>= fun t => pure ([t, t, .I32], [t])
  | _ => throw .arity

theorem step_select_expl (s : Stands C cs K) {ts : List ValType} (w : ∀ t ∈ ts, t.Every WrittenHeap) : CompleteIn C cs K (.SELECT (some ts)) ∧ SoundIn C cs K (.SELECT (some ts)) := by
  refine fixed_step s (p := selects K ts) ⟨fun ts' us' e => ?_, fun as xs us o => ?_⟩ fun st => ?_
  · rcases ts with _ | ⟨t, _ | ⟨u, ts⟩⟩
    · exact (throw_ok.mp e).elim
    · obtain ⟨_, e₁, e₂⟩ := do_ok.mp e
      have w' := (w t (by simp)).imp fun _ h => h.1
      obtain ⟨ok, rfl⟩ := (valtype_eq s w').mp e₁
      cases pure_ok.mp e₂
      have g := goodVal_written s.ready w' ok
      exact ⟨_, _, .select_expl ok, good_cons g (good_two g trivial), good_one g, rfl, rfl⟩
    · exact (throw_ok.mp e).elim
  · cases o with
    | @select_expl _ t ok =>
      have w' := (w t (by simp)).imp fun _ h => h.1
      have g := goodVal_written s.ready w' ok
      have g₃ : ∀ u ∈ [t, t, ValType.I32], Good C u := good_cons g (good_two g trivial)
      exact ⟨rfl, (goodAll s.ready g₃).1, okAll_one.mpr ok, _, _, g₃, good_one g, do_ok.mpr ⟨_, (valtype_eq s w').mpr ⟨ok, rfl⟩, rfl⟩, subs_refl _, subs_refl _⟩
  · rcases ts with _ | ⟨t, _ | ⟨u, ts⟩⟩
    · rfl
    · show (valtype K t >>= fun t => st.take [t, t, .I32] >>= fun st => pure (st.give [t])) = ((valtype K t >>= fun t => pure ([t, t, .I32], [t])) >>= fun (ts, us) => st.take ts >>= fun st => pure (st.give us))
      cases valtype K t <;> rfl
    · rfl

/-- A type of numbers or vectors, or one that nobody knows. -/
def isValue : ValType → Bool
  | .REF _ _ => false
  | _ => true

theorem value_iff {t : ValType} : isValue t = true ↔ ∀ n ht, t ≠ .REF n ht := by
  cases t <;> simp [isValue]

/-- What `select` without a type is for. -/
theorem select_rule {t : ValType} (ok : Spec.Valtype_ok C t) : (∃ (t' : ValType) (nt : NumType) (vt : VecType), Spec.Valtype_sub C t t' ∧ (t' = nt.toValType ∨ t' = vt.toValType)) ↔ isValue t = true := by
  constructor
  · rintro ⟨t', nt, vt, sub, h⟩
    have plain : ∀ n ht, t' ≠ .REF n ht := by rintro n ht rfl; rcases h with h | h <;> cases nt <;> cases vt <;> cases h
    rcases below_plain sub plain with rfl | rfl
    · rfl
    · exact value_iff.mpr plain
  · intro h
    cases t with
    | REF => cases h
    | BOT => exact ⟨.I32, .I32, .V128, .bot, .inl rfl⟩
    | I32 => exact ⟨.I32, .I32, .V128, val_refl, .inl rfl⟩
    | I64 => exact ⟨.I64, .I64, .V128, val_refl, .inl rfl⟩
    | F32 => exact ⟨.F32, .F32, .V128, val_refl, .inl rfl⟩
    | F64 => exact ⟨.F64, .F64, .V128, val_refl, .inl rfl⟩
    | V128 => exact ⟨.V128, .I32, .V128, val_refl, .inr rfl⟩

theorem value_ok {t : ValType} (h : isValue t = true) : Spec.Valtype_ok C t := valtype_of_every (by cases t <;> first | trivial | cases h)

theorem value_closed {t : ValType} (h : isValue t = true) : ClosedVal C cs t := by cases t <;> first | trivial | cases h

theorem step_select (s : Stands C cs K) : CompleteIn C cs K (.SELECT none) ∧ SoundIn C cs K (.SELECT none) := by
  have r := s.ready
  have run (st : Stack) : instr K (.SELECT none) st = (st.take [.I32] >>= fun st => st.top >>= fun (t_2, st) => st.top >>= fun (t_1, st) =>
      if isValue t_1 = true ∧ isValue t_2 = true ∧ (t_1 = t_2 ∨ t_1 = .BOT ∨ t_2 = .BOT) then pure (st.give [if t_1 = .BOT then t_2 else t_1])
      else throw (.mismatch s!"two numbers or vectors of one type are needed, and {listText [t_1, t_2]} is there")) := by
    have same : (fun | .REF _ _ => false | _ => true : ValType → Bool) = isValue := by funext t; cases t <;> rfl
    show (st.take [.I32] >>= fun st => st.top >>= fun (t_2, st) => st.top >>= fun (t_1, st) =>
      if (fun | .REF _ _ => false | _ => true : ValType → Bool) t_1 = true ∧ (fun | .REF _ _ => false | _ => true : ValType → Bool) t_2 = true ∧ (t_1 = t_2 ∨ t_1 = .BOT ∨ t_2 = .BOT) then
        pure (st.give [if t_1 = .BOT then t_2 else t_1])
      else throw (.mismatch s!"two numbers or vectors of one type are needed, and {listText [t_1, t_2]} is there")) = _
    rw [same]
  have i32 : ∀ t ∈ [ValType.I32], Good C t := good_one trivial
  obtain ⟨ok32, c32, _, from32⟩ := goodAll r i32
  constructor
  · intro st c n pre ts us xs o has
    cases o with
    | @select_impl _ t t' nt vt ok sub h =>
      have v := (select_rule ok).mp ⟨t', nt, vt, sub, h⟩
      have plain := value_iff.mp v
      obtain ⟨st₁, e₁, c₁, has₁, i₁⟩ := take_complete r c (pre := pre ++ [t, t]) (by simpa using has) ok32 (subs_refl _) c32
      obtain ⟨a, st₂, e₂, _, s₂, c₂, has₂, i₂⟩ := top_complete (pre := pre ++ [t]) c₁ (by simpa using has₁)
      obtain ⟨b, st₃, e₃, _, s₃, c₃, has₃, i₃⟩ := top_complete c₂ has₂
      have both : isValue b = true ∧ isValue a = true ∧ (b = a ∨ b = .BOT ∨ a = .BOT) := by
        rcases below_plain s₂ plain with rfl | rfl <;> rcases below_plain s₃ plain with rfl | rfl <;> first | simp [isValue] | simp [v, isValue]
      have res : ClosedVal C cs (if b = .BOT then a else b) ∧ Spec.Valtype_sub C (if b = .BOT then a else b) t := by
        split
        · exact ⟨value_closed both.2.1, s₂⟩
        · exact ⟨value_closed both.1, s₃⟩
      refine complete_plain (okAll_one.mpr ok) ?_ (give_closed c₃ (us := [if b = .BOT then a else b]) fun u m => by rw [List.mem_singleton.mp m]; exact res.1) (give_complete has₃ (subs_one.mpr res.2)) (n.inits (i₃.trans (i₂.trans i₁)))
      rw [run]
      simp only [do_ok]
      exact ⟨st₁, e₁, _, e₂, _, e₃, by rw [ite_eq_left both]; rfl⟩
  · intro st st₄ c n e
    rw [run] at e
    simp only [do_ok] at e
    obtain ⟨st₁, e₁, ⟨a, st₂⟩, e₂, ⟨b, st₃⟩, e₃, e₄⟩ := e
    obtain ⟨⟨vb, va, same⟩, rfl⟩ := if_ok.mp e₄
    obtain ⟨c₁, i₁, _, sub₁, back₁⟩ := take_sound r c c32 e₁
    obtain ⟨ca, c₂, i₂, back₂⟩ := top_sound c₁ e₂
    obtain ⟨cb, c₃, i₃, back₃⟩ := top_sound c₂ e₃
    generalize et : (if b = .BOT then a else b) = t at e₄ ⊢
    have vt : isValue t = true := by rw [← et]; split <;> assumption
    have sa : Spec.Valtype_sub C a t := by
      rw [← et]
      split
      · exact val_refl
      · rcases same with rfl | rfl | rfl
        · exact val_refl
        · rename_i h; exact absurd rfl h
        · exact .bot
    have sb : Spec.Valtype_sub C b t := by
      rw [← et]
      split
      · rename_i h; rw [h]; exact .bot
      · exact val_refl
    have okt := value_ok (C := C) vt
    have ct : ClosedAll C cs [t] := fun u m => by rw [List.mem_singleton.mp m]; exact value_closed vt
    refine sound_plain (give_closed c₃ ct) (n.inits (i₃.trans (i₂.trans i₁))) fun out g => ?_
    obtain ⟨below, rfl, g₃⟩ := give_sound g
    have g' := back₁ _ (back₂ _ (back₃ _ g₃))
    have okin := g'.ok c
    obtain ⟨t', nt, vt', sub, h⟩ := (select_rule okt).mpr vt
    obtain ⟨okh, ok32'⟩ := okAll_append.mp okin
    obtain ⟨okh, oka⟩ := okAll_append.mp okh
    obtain ⟨okb, okb'⟩ := okAll_append.mp okh
    refine ⟨_, g', ?_⟩
    have := instr_framed (C := C) (pre := below) (.select_impl okt sub h) no_locals okb (okAll_append.mpr ⟨okb', okAll_append.mpr ⟨oka, ok32'⟩⟩) (okAll_one.mpr okt)
      (subs_append (cs := [t]) (subs_one.mpr sb) (subs_append (cs := [t]) (subs_one.mpr sa) sub₁)) (subs_refl _)
    simpa using this

/-! ## References, whatever they are to -/

theorem step_ref_is_null : CompleteIn C cs K .REF_IS_NULL ∧ SoundIn C cs K .REF_IS_NULL := by
  have run (st : Stack) : instr K .REF_IS_NULL st = (st.topRef >>= fun p => pure (p.2.give [.I32])) := rfl
  have c32 : ClosedAll C cs [.I32] := fun u m => by rw [List.mem_singleton.mp m]; trivial
  have o32 : OkAll C [.I32] := okAll_one.mpr (valtype_of_every trivial)
  constructor
  · intro st c n pre ts us xs o has
    cases o with
    | ref_is_null ok =>
      obtain ⟨m, k, st₁, e, _, _, _, c₁, has₁, i₁, _⟩ := topRef_complete c has
      exact complete_plain o32 (by rw [run, e]; rfl) (give_closed c₁ c32) (give_complete has₁ (subs_refl _)) (n.inits i₁)
  · intro st st₁ c n e
    rw [run, do_ok] at e
    obtain ⟨⟨⟨m, k⟩, st₂⟩, e₁, e₂⟩ := e
    cases pure_ok.mp e₂
    obtain ⟨ck, c₁, i₁, a, back, sub⟩ := topRef_sound c e₁
    refine sound_plain (give_closed c₁ c32) (n.inits i₁) fun out g => ?_
    obtain ⟨below, rfl, g₁⟩ := give_sound g
    have g' := back _ g₁
    obtain ⟨okb, oka⟩ := okAll_append.mp (g'.ok c)
    exact ⟨_, g', instr_framed (.ref_is_null ck.ok) no_locals okb oka o32 (subs_one.mpr (sub _ (.inr (by simp)))) (subs_refl _)⟩

theorem closed_one {t : ValType} (h : ClosedVal C cs t) : ClosedAll C cs [t] := fun u m => by rw [List.mem_singleton.mp m]; exact h

theorem step_ref_as_non_null : CompleteIn C cs K .REF_AS_NON_NULL ∧ SoundIn C cs K .REF_AS_NON_NULL := by
  have run (st : Stack) : instr K .REF_AS_NON_NULL st = (st.topRef >>= fun p => pure (p.2.give [.REF none p.1.heaptype])) := rfl
  constructor
  · intro st c n pre ts us xs o has
    cases o with
    | @ref_as_non_null _ ht ok =>
      obtain ⟨m, k, st₁, e, ck, sk, _, c₁, has₁, i₁, _⟩ := topRef_complete c has
      refine complete_plain (okAll_one.mpr (ref_ok.mpr ok)) (by rw [run, e]; rfl) (give_closed c₁ (closed_one (t := .REF none k) ck)) (give_complete has₁ (subs_one.mpr (val_cases.mpr (.inr (.inr ⟨_, _, _, _, rfl, rfl, .inl rfl, sk⟩))))) (n.inits i₁)
  · intro st st₁ c n e
    rw [run, do_ok] at e
    obtain ⟨⟨⟨m, k⟩, st₂⟩, e₁, e₂⟩ := e
    cases pure_ok.mp e₂
    obtain ⟨ck, c₁, i₁, a, back, sub⟩ := topRef_sound c e₁
    refine sound_plain (give_closed c₁ (closed_one (t := .REF none k) ck)) (n.inits i₁) fun out g => ?_
    obtain ⟨below, rfl, g₁⟩ := give_sound g
    have g' := back _ g₁
    obtain ⟨okb, oka⟩ := okAll_append.mp (g'.ok c)
    exact ⟨_, g', instr_framed (.ref_as_non_null ck.ok) no_locals okb oka (okAll_one.mpr (ref_ok.mpr ck.ok)) (subs_one.mpr (sub _ (.inr (by simp)))) (subs_refl _)⟩

theorem step_br_on_null (s : Stands C cs K) (l : LabelIdx) : CompleteIn C cs K (.BR_ON_NULL l) ∧ SoundIn C cs K (.BR_ON_NULL l) := by
  have r := s.ready
  have run (st : Stack) : instr K (.BR_ON_NULL l) st = (label K l >>= fun ts => st.topRef >>= fun p => p.2.take ts >>= fun st => pure (st.give (ts ++ [.REF none p.1.heaptype]))) := rfl
  constructor
  · intro st c n pre ts us xs o has
    cases o with
    | @br_on_null _ _ ts ht here ok =>
      have g := s.goodLabels _ (List.mem_of_getElem? here)
      obtain ⟨okt, ct, to, fr⟩ := goodAll r g
      obtain ⟨m, k, st₁, e, ck, sk, _, c₁, has₁, i₁, _⟩ := topRef_complete (pre := pre ++ ts) c (by simpa using has)
      obtain ⟨st₂, e₂, c₂, has₂, i₂⟩ := take_complete r c₁ has₁ okt to ct
      have kt : Spec.Valtype_sub C (.REF none k) (.REF none ht) := val_cases.mpr (.inr (.inr ⟨_, _, _, _, rfl, rfl, .inl rfl, sk⟩))
      refine complete_plain (okAll_append.mpr ⟨okt, okAll_one.mpr (ref_ok.mpr ok)⟩) ?_ (give_closed c₂ (closedAll_append.mpr ⟨ct, closed_one (t := .REF none k) ck⟩)) (give_complete has₂ (subs_append fr (subs_one.mpr kt))) (n.inits (i₂.trans i₁))
      rw [run]
      simp only [do_ok]
      exact ⟨_, s.label.mpr ⟨ts, here, g, rfl⟩, _, e, _, e₂, rfl⟩
  · intro st st₃ c n e
    rw [run] at e
    simp only [do_ok] at e
    obtain ⟨_, e₀, ⟨⟨m, k⟩, st₁⟩, e₁, st₂, e₂, e₃⟩ := e
    obtain ⟨ts, here, g, rfl⟩ := s.label.mp e₀
    cases pure_ok.mp e₃
    obtain ⟨okt, ct, to, fr⟩ := goodAll r g
    obtain ⟨ck, c₁, i₁, a, back, sub⟩ := topRef_sound c e₁
    obtain ⟨c₂, i₂, _, sub₂, back₂⟩ := take_sound r c₁ ct e₂
    have cr := closedAll_append.mpr ⟨ct, closed_one (cs := cs) (t := .REF none k) ck⟩
    refine sound_plain (give_closed c₂ cr) (n.inits (i₂.trans i₁)) fun out g => ?_
    obtain ⟨below, rfl, g₂⟩ := give_sound g
    have g' := back _ (back₂ _ g₂)
    obtain ⟨okh, oka⟩ := okAll_append.mp (g'.ok c)
    obtain ⟨okb, oko⟩ := okAll_append.mp okh
    refine ⟨_, g', ?_⟩
    have := instr_framed (pre := below) (.br_on_null here ck.ok) no_locals okb (okAll_append.mpr ⟨oko, oka⟩) cr.ok (subs_append (subs_trans ct.ok sub₂ fr) (subs_one.mpr (sub _ (.inr (by simp))))) (subs_append to (subs_refl _))
    simpa using this

theorem step_convert (s : Stands C cs K) {a b : HeapType} {i : Instr} (ha : isAbstract a = true) (hb : isAbstract b = true) (rule : ∀ n, Spec.Instr_ok C i ⟨[.REF n a], [], [.REF n b]⟩)
    (only : ∀ ts xs us, Spec.Instr_ok C i ⟨ts, xs, us⟩ → ∃ n, ts = [.REF n a] ∧ xs = [] ∧ us = [.REF n b])
    (run : ∀ st, instr K i st = (st.topRef >>= fun p => st.take [.REF p.1.null? a] >>= fun st => pure (st.give [.REF p.1.null? b]))) : CompleteIn C cs K i ∧ SoundIn C cs K i := by
  have r := s.ready
  have ca (n : Option Null) : ClosedAll C cs [.REF n a] := closed_one (t := .REF n a) (closed_abstract ha)
  have cb (n : Option Null) : ClosedAll C cs [.REF n b] := closed_one (t := .REF n b) (closed_abstract hb)
  constructor
  · intro st c n pre ts us xs o has
    obtain ⟨n', rfl, rfl, rfl⟩ := only _ _ _ o
    obtain ⟨m, k, st₁, e, ck, sk, nn, _, has₁, _, again⟩ := topRef_complete c has
    obtain ⟨t, et, st'⟩ := again m a (by cases m <;> simp) sk ck.ok
    have has' : Has C st (pre ++ [.REF m a]) := has_top et has₁ st'
    obtain ⟨st₂, e₂, c₂, has₂, i₂⟩ := take_complete r c has' (ca m).ok (subs_refl _) (ca m)
    have up : Spec.Valtype_sub C (.REF m b) (.REF n' b) := val_cases.mpr (.inr (.inr ⟨_, _, _, _, rfl, rfl, nn, .refl⟩))
    exact complete_plain (cb n').ok (by rw [run]; simp only [do_ok]; exact ⟨_, e, _, e₂, rfl⟩) (give_closed c₂ (cb m)) (give_complete has₂ (subs_one.mpr up)) (n.inits i₂)
  · intro st st₃ c n e
    rw [run] at e
    simp only [do_ok] at e
    obtain ⟨⟨⟨m, k⟩, st₁⟩, e₁, st₂, e₂, e₃⟩ := e
    cases pure_ok.mp e₃
    obtain ⟨c₂, i₂, _, sub₂, back₂⟩ := take_sound r c (ca m) e₂
    refine sound_plain (give_closed c₂ (cb m)) (n.inits i₂) fun out g => ?_
    obtain ⟨below, rfl, g₂⟩ := give_sound g
    have g' := back₂ _ g₂
    obtain ⟨okb, oko⟩ := okAll_append.mp (g'.ok c)
    exact ⟨_, g', instr_framed (rule m) no_locals okb oko (cb m).ok sub₂ (subs_refl _)⟩

theorem step_extern_convert_any (s : Stands C cs K) : CompleteIn C cs K .EXTERN_CONVERT_ANY ∧ SoundIn C cs K .EXTERN_CONVERT_ANY :=
  step_convert s (a := .ANY) (b := .EXTERN) rfl rfl (fun _ => .extern_convert_any rfl) (fun _ _ _ o => by cases o with | extern_convert_any e => subst e; exact ⟨_, rfl, rfl, rfl⟩) fun _ => rfl

theorem step_any_convert_extern (s : Stands C cs K) : CompleteIn C cs K .ANY_CONVERT_EXTERN ∧ SoundIn C cs K .ANY_CONVERT_EXTERN :=
  step_convert s (a := .EXTERN) (b := .ANY) rfl rfl (fun _ => .any_convert_extern rfl) (fun _ _ _ o => by cases o with | any_convert_extern e => subst e; exact ⟨_, rfl, rfl, rfl⟩) fun _ => rfl

/-! ## Casts: the rule picks a type above, and the algorithm takes the top of the hierarchy -/

theorem top_sub (r : Ready C cs) {rt rt' : RefType} (w : WrittenHeap rt.heaptype) (ok : Spec.Reftype_ok C rt) (ok' : Spec.Reftype_ok C rt') (sub : Spec.Reftype_sub C rt rt') :
    Spec.Valtype_sub C rt'.toValType (.REF (some .NULL) (topOf (rt.heaptype.subst (closing cs)))) := by
  obtain ⟨n, a⟩ := rt; obtain ⟨n', b⟩ := rt'
  have g := good_written r w.1 (ref_ok'.mp ok)
  have h : Spec.Heaptype_sub C a b := by cases sub <;> assumption
  exact val_cases.mpr (.inr (.inr ⟨_, _, _, _, rfl, rfl, .inr (by simp), (above_below_top r g w.2).2.2 b (ref_ok'.mp ok') h⟩))

theorem step_ref_test (s : Stands C cs K) {rt : RefType} (w : WrittenHeap rt.heaptype) : CompleteIn C cs K (.REF_TEST rt) ∧ SoundIn C cs K (.REF_TEST rt) := by
  have r := s.ready
  refine fixed_step s (p := plain K (.REF_TEST rt)) ⟨fun ts' us' e => ?_, fun ts xs us o => ?_⟩ fun st => rfl
  · obtain ⟨_, e₁, e₂⟩ := do_ok.mp (show (reftype K rt >>= fun rt => pure ([ValType.REF (some .NULL) (topOf rt.heaptype)], [ValType.I32])) = _ from e)
    obtain ⟨ok, rfl⟩ := (reftype_eq s w.1).mp e₁
    cases pure_ok.mp e₂
    obtain ⟨n, a⟩ := rt
    have g := good_written r w.1 (ref_ok'.mp ok)
    obtain ⟨abs, up, _⟩ := above_below_top r g w.2
    exact ⟨_, _, .ref_test (rt' := .REF (some .NULL) _) ok (.mk (abstract_ok abs)) (.null up), good_one (good_abs abs), good_one trivial, by simp [RefType.toValType, close_abs abs], rfl⟩
  · cases o with
    | @ref_test _ _ rt' ok ok' sub =>
      have g := good_written r w.1 (ref_ok'.mp ok)
      obtain ⟨abs, _, _⟩ := above_below_top r g w.2
      refine ⟨rfl, okAll_one.mpr ?_, okAll_one.mpr (valtype_of_every trivial), _, _, good_one (good_abs (n := some .NULL) abs), good_one (show Good C .I32 from trivial), ?_, subs_one.mpr (top_sub r w ok ok' sub), subs_refl _⟩
      · obtain ⟨⟩ := rt'; exact ref_ok.mpr (ref_ok'.mp ok')
      · show (reftype K rt >>= fun rt => pure ([ValType.REF (some .NULL) (topOf rt.heaptype)], [ValType.I32])) = _
        rw [do_ok]
        exact ⟨_, (reftype_eq s w.1).mpr ⟨ok, rfl⟩, by simp [pure, Except.pure, close_abs abs]⟩

theorem step_ref_cast (s : Stands C cs K) {rt : RefType} (w : WrittenHeap rt.heaptype) : CompleteIn C cs K (.REF_CAST rt) ∧ SoundIn C cs K (.REF_CAST rt) := by
  have r := s.ready
  refine fixed_step s (p := plain K (.REF_CAST rt)) ⟨fun ts' us' e => ?_, fun ts xs us o => ?_⟩ fun st => rfl
  · obtain ⟨_, e₁, e₂⟩ := do_ok.mp (show (reftype K rt >>= fun rt => pure ([ValType.REF (some .NULL) (topOf rt.heaptype)], [rt.toValType])) = _ from e)
    obtain ⟨ok, rfl⟩ := (reftype_eq s w.1).mp e₁
    cases pure_ok.mp e₂
    obtain ⟨n, a⟩ := rt
    have g := good_written r w.1 (ref_ok'.mp ok)
    obtain ⟨abs, up, _⟩ := above_below_top r g w.2
    exact ⟨_, _, .ref_cast (rt' := .REF (some .NULL) _) ok (.mk (abstract_ok abs)) (.null up), good_one (good_abs abs), good_one g, by simp [RefType.toValType, close_abs abs], rfl⟩
  · cases o with
    | @ref_cast _ _ rt' ok ok' sub =>
      have g := good_written r w.1 (ref_ok'.mp ok)
      obtain ⟨abs, _, _⟩ := above_below_top r g w.2
      refine ⟨rfl, okAll_one.mpr ?_, (goodAll r (good_one (good_ref g))).1, _, _, good_one (good_abs (n := some .NULL) abs), good_one (good_ref g), ?_, subs_one.mpr (top_sub r w ok ok' sub), subs_refl _⟩
      · obtain ⟨⟩ := rt'; exact ref_ok.mpr (ref_ok'.mp ok')
      · show (reftype K rt >>= fun rt => pure ([ValType.REF (some .NULL) (topOf rt.heaptype)], [rt.toValType])) = _
        rw [do_ok]
        exact ⟨_, (reftype_eq s w.1).mpr ⟨ok, rfl⟩, by simp [pure, Except.pure, close_abs abs, close_refval]⟩

/-! ## Locals -/

theorem step_local_get (s : Stands C cs K) (x : LocalIdx) : CompleteIn C cs K (.LOCAL_GET x) ∧ SoundIn C cs K (.LOCAL_GET x) := by
  have r := s.ready
  have run (st : Stack) : instr K (.LOCAL_GET x) st = (look "local" K.locals x >>= fun t => if (st.inits[x.toNat]?).getD false = true then pure (st.give [t]) else throw (.uninitialized x.toNat)) := rfl
  constructor
  · intro st c n pre ts us xs o has
    cases o with
    | @local_get _ _ t here =>
      have g := s.goodLocals _ (List.mem_of_getElem? here)
      refine complete_plain (okAll_one.mpr g.ok) ?_ (give_closed c (closed_one (g.closed r))) (give_complete (by simpa using has) (subs_one.mpr (g.from r))) (n.inits rfl)
      rw [run, do_ok]
      exact ⟨_, s.local_.mpr ⟨_, _, here, g, rfl⟩, by rw [n.2 _ _ here]; rfl⟩
  · intro st st₁ c n e
    rw [run, do_ok] at e
    obtain ⟨_, e₁, e₂⟩ := e
    obtain ⟨i, t, here, g, rfl⟩ := s.local_.mp e₁
    obtain ⟨m, rfl⟩ := if_ok.mp e₂
    have m' : st.inits[x.toNat]? = some true := by
      cases h : st.inits[x.toNat]? with
      | none => rw [h] at m; cases m
      | some b => rw [h] at m; exact congrArg some m
    obtain ⟨t', here'⟩ := n _ m'
    cases here.symm.trans here'
    refine sound_plain (give_closed c (closed_one (g.closed r))) (n.inits rfl) fun out g' => ?_
    obtain ⟨below, rfl, g₁⟩ := give_sound g'
    refine ⟨below, g₁, ?_⟩
    have := instr_framed (pre := below) (.local_get here) no_locals (g₁.ok c) okAll_nil (okAll_one.mpr (g.closed r).ok) subs_nil (subs_one.mpr (g.to r))
    simpa using this

theorem setLocal_ok (s : Stands C cs K) {x : LocalIdx} {st st₁ : Stack} {t' : ValType} : setLocal K x st = .ok (t', st₁) ↔
    ∃ i t st₂, C.LOCALS[x.toNat]? = some ⟨i, t⟩ ∧ Good C t ∧ t' = close cs t ∧ st.take [close cs t] = .ok st₂ ∧ st₁ = { st₂ with inits := st₂.inits.setIfInBounds x.toNat true } := by
  show (look "local" K.locals x >>= fun t => st.take [t] >>= fun st => pure (t, { st with inits := st.inits.setIfInBounds x.toNat true })) = _ ↔ _
  simp only [do_ok]
  constructor
  · rintro ⟨_, e₁, st₂, e₂, e₃⟩; obtain ⟨i, t, here, g, rfl⟩ := s.local_.mp e₁; cases pure_ok.mp e₃; exact ⟨i, t, st₂, here, g, rfl, e₂, rfl⟩
  · rintro ⟨i, t, st₂, here, g, rfl, e₂, rfl⟩; exact ⟨_, s.local_.mpr ⟨i, t, here, g, rfl⟩, st₂, e₂, rfl⟩

theorem sets_one {st st₂ : Stack} {x : LocalIdx} (n : Sets C st) (i : st₂.inits = st.inits) (bound : x.toNat < C.LOCALS.length) : Sets (after C [x]) { st₂ with inits := st₂.inits.setIfInBounds x.toNat true } := by
  refine ⟨by simp [i, n.1, mark_length], fun y t e => ?_⟩
  simp only [mark_get, Option.map_eq_some_iff] at e
  obtain ⟨lt, here, e⟩ := e
  rw [Array.getElem?_setIfInBounds]
  by_cases h : x.toNat = y
  · subst h; simp [i, n.1, bound]
  · have h' : ¬y = x.toNat := fun e => h e.symm
    simp only [List.map_cons, List.map_nil, List.mem_singleton, h', ite_false] at e
    subst e
    rw [ite_eq_right h, i]; exact n.2 y t here

theorem only_one {st st₂ : Stack} {x : LocalIdx} (n : Only C st) (i : st₂.inits = st.inits) (bound : x.toNat < C.LOCALS.length) : Only (after C [x]) { st₂ with inits := st₂.inits.setIfInBounds x.toNat true } := by
  intro y e
  rw [Array.getElem?_setIfInBounds] at e
  simp only [mark_get]
  by_cases h : x.toNat = y
  · subst h; exact ⟨C.LOCALS[x.toNat].valtype, by rw [List.getElem?_eq_getElem bound]; simp⟩
  · have h' : ¬y = x.toNat := fun e => h e.symm
    rw [ite_eq_right h, i] at e
    obtain ⟨t, here⟩ := n y e
    exact ⟨t, by rw [here]; simp [h']⟩

theorem one_bound {x : LocalIdx} (bound : x.toNat < C.LOCALS.length) : ∀ y ∈ [x], y.toNat < C.LOCALS.length := fun y m => by rw [List.mem_singleton.mp m]; exact bound

theorem step_local_set (s : Stands C cs K) (x : LocalIdx) : CompleteIn C cs K (.LOCAL_SET x) ∧ SoundIn C cs K (.LOCAL_SET x) := by
  have r := s.ready
  have run (st : Stack) : instr K (.LOCAL_SET x) st = (setLocal K x st >>= fun p => pure p.2) := rfl
  constructor
  · intro st c n pre ts us xs o has
    cases o with
    | @local_set _ _ t i here =>
      have g := s.goodLocals _ (List.mem_of_getElem? here)
      obtain ⟨st₂, e₂, c₂, has₂, i₂⟩ := take_complete r c has (okAll_one.mpr g.ok) (subs_one.mpr (g.to r)) (closed_one (g.closed r))
      refine ⟨okAll_nil, { st₂ with inits := st₂.inits.setIfInBounds x.toNat true }, by rw [run, do_ok]; exact ⟨_, (setLocal_ok s).mpr ⟨i, t, st₂, here, g, rfl, e₂, rfl⟩, rfl⟩, c₂, by rw [List.append_nil]; exact has₂, sets_one n i₂ (List.getElem?_eq_some_iff.mp here).1⟩
  · intro st st₁ c n e
    rw [run, do_ok] at e
    obtain ⟨⟨_, _⟩, e₁, e₂⟩ := e
    obtain ⟨i, t, st₂, here, g, rfl, e₃, rfl⟩ := (setLocal_ok s).mp e₁
    cases pure_ok.mp e₂
    have bound := (List.getElem?_eq_some_iff.mp here).1
    obtain ⟨c₂, i₂, _, sub₂, back₂⟩ := take_sound r c (closed_one (g.closed r)) e₃
    refine ⟨c₂, [x], one_bound bound, only_one n i₂ bound, fun out g' => ?_⟩
    have g₁ := back₂ out g'
    obtain ⟨okb, oko⟩ := okAll_append.mp (g₁.ok c)
    refine ⟨_, g₁, ?_⟩
    have := instr_framed (pre := out) (.local_set here) (one_bound bound) okb oko okAll_nil (subs_trans (okAll_one.mpr (g.closed r).ok) sub₂ (subs_one.mpr (g.from r))) subs_nil
    simpa using this

theorem step_local_tee (s : Stands C cs K) (x : LocalIdx) : CompleteIn C cs K (.LOCAL_TEE x) ∧ SoundIn C cs K (.LOCAL_TEE x) := by
  have r := s.ready
  have run (st : Stack) : instr K (.LOCAL_TEE x) st = (setLocal K x st >>= fun p => pure (p.2.give [p.1])) := rfl
  constructor
  · intro st c n pre ts us xs o has
    cases o with
    | @local_tee _ _ t i here =>
      have g := s.goodLocals _ (List.mem_of_getElem? here)
      obtain ⟨st₂, e₂, c₂, has₂, i₂⟩ := take_complete r c has (okAll_one.mpr g.ok) (subs_one.mpr (g.to r)) (closed_one (g.closed r))
      refine ⟨okAll_one.mpr g.ok, Stack.give { st₂ with inits := st₂.inits.setIfInBounds x.toNat true } [close cs t], by rw [run, do_ok]; exact ⟨_, (setLocal_ok s).mpr ⟨i, t, st₂, here, g, rfl, e₂, rfl⟩, rfl⟩,
        give_closed (st := { st₂ with inits := st₂.inits.setIfInBounds x.toNat true }) c₂ (closed_one (g.closed r)), give_complete (st := { st₂ with inits := st₂.inits.setIfInBounds x.toNat true }) has₂ (subs_one.mpr (g.from r)), sets_one n i₂ (List.getElem?_eq_some_iff.mp here).1⟩
  · intro st st₁ c n e
    rw [run, do_ok] at e
    obtain ⟨⟨_, _⟩, e₁, e₂⟩ := e
    obtain ⟨i, t, st₂, here, g, rfl, e₃, rfl⟩ := (setLocal_ok s).mp e₁
    cases pure_ok.mp e₂
    have bound := (List.getElem?_eq_some_iff.mp here).1
    obtain ⟨c₂, i₂, _, sub₂, back₂⟩ := take_sound r c (closed_one (g.closed r)) e₃
    refine ⟨give_closed (st := { st₂ with inits := st₂.inits.setIfInBounds x.toNat true }) c₂ (closed_one (g.closed r)), [x], one_bound bound, only_one n i₂ bound, fun out g' => ?_⟩
    obtain ⟨below, rfl, g''⟩ := give_sound g'
    have g₁ := back₂ below g''
    obtain ⟨okb, oko⟩ := okAll_append.mp (g₁.ok c)
    exact ⟨_, g₁, instr_framed (.local_tee here) (one_bound bound) okb oko (okAll_one.mpr (g.closed r).ok) (subs_trans (okAll_one.mpr (g.closed r).ok) sub₂ (subs_one.mpr (g.from r))) (subs_one.mpr (g.to r))⟩

end Wasm.Validation
