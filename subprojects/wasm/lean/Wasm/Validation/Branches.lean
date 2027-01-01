import Wasm.Validation.Simple

/-!
# Branches, calls in the place of this one, and throws

The instructions behind which nothing is reached, and the branches that depend on a condition, on a reference or on a cast (spec 016 FR16).
-/

namespace Wasm.Validation

open Types

variable {C : Wasm.Context} {cs : List DefType} {K : Context}

theorem outs_ok {ts us : List ValType} {xs : List LocalIdx} (h : Spec.Instrtype_ok C ⟨ts, xs, us⟩) : OkAll C ts ∧ OkAll C us := by cases h with | mk a b _ _ => exact ⟨okAll_iff.mp a, okAll_iff.mp b⟩

theorem out_ok {ts us : List ValType} (ht : OkAll C ts) (hu : OkAll C us) : Spec.Instrtype_ok C ⟨ts, [], us⟩ := instrtype_ok ht hu no_locals

/-! ## Nothing is reached behind these -/

theorem step_unreachable : CompleteIn C cs K .UNREACHABLE ∧ SoundIn C cs K .UNREACHABLE := by
  constructor
  · intro st c n pre ts us xs o _
    cases o with
    | unreachable ok => exact complete_plain (st₁ := st.cut) (outs_ok ok).2 rfl (cut_closed st) (cut_complete st _) (n.inits rfl)
  · intro st st₁ c n e
    cases e
    refine sound_plain (cut_closed st) (n.inits rfl) fun out g => ⟨st.types, gives_types st, ?_⟩
    exact .instr (.unreachable (out_ok c.ok (cut_sound g)))

theorem step_br (s : Stands C cs K) (l : LabelIdx) : CompleteIn C cs K (.BR l) ∧ SoundIn C cs K (.BR l) := by
  refine cut_step s (p := label K l) ⟨fun ts' e => ?_, fun ts xs us o => ?_⟩ fun st => rfl
  · obtain ⟨ts, here, g, rfl⟩ := s.label.mp e
    exact ⟨ts, g, rfl, fun as us oka oku => .br here (out_ok oka oku)⟩
  · cases o with
    | @br _ _ as ts _ here ok =>
      have g := s.goodLabels ts (List.mem_of_getElem? here)
      exact ⟨rfl, (outs_ok ok).2, as, ts, ts, rfl, (goodAll s.ready g).1, g, s.label.mpr ⟨ts, here, g, rfl⟩, subs_refl _⟩

theorem results_ok (s : Stands C cs K) {rs' : List ValType} : K.results = some rs' ↔ ∃ rs, C.RETURN = some rs ∧ (∀ t ∈ rs, Good C t) ∧ rs' = rs.map (close cs) := by
  rw [s.results]
  cases e : C.RETURN with
  | none => simp
  | some rs => simp only [Option.map_some, Option.some.injEq]; exact ⟨fun h => ⟨rs, rfl, s.goodResults rs e, h.symm⟩, fun ⟨_, h, _, h'⟩ => by rw [h', h]⟩

theorem step_return (s : Stands C cs K) : CompleteIn C cs K .RETURN ∧ SoundIn C cs K .RETURN := by
  refine cut_step s (p := match K.results with | some ts => .ok ts | none => .error (.mismatch "no function to return from")) ⟨fun ts' e => ?_, fun ts xs us o => ?_⟩ fun st => ?_
  · cases e' : K.results with
    | none => rw [e'] at e; cases e
    | some rs' =>
      rw [e'] at e; cases e
      obtain ⟨rs, here, g, rfl⟩ := (results_ok s).mp e'
      exact ⟨rs, g, rfl, fun as us oka oku => .return_ here (out_ok oka oku)⟩
  · cases o with
    | @return_ _ as ts _ here ok =>
      have g := s.goodResults ts here
      exact ⟨rfl, (outs_ok ok).2, as, ts, ts, rfl, (goodAll s.ready g).1, g, by rw [(results_ok s).mpr ⟨ts, here, g, rfl⟩], subs_refl _⟩
  · show (match K.results with | some ts => st.take ts >>= fun _ => pure st.cut | none => throw (Invalid.mismatch "no function to return from")) = _
    cases K.results <;> rfl

/-- The results of a function that is called in the place of this one match its own. -/
theorem tail_ok (s : Stands C cs K) {us : List ValType} (g : ∀ t ∈ us, Good C t) : tail K (us.map (close cs)) = .ok () ↔ ∃ rs, C.RETURN = some rs ∧ Spec.Resulttype_sub C us rs := by
  unfold tail
  cases e : K.results with
  | none =>
    refine ⟨fun h => (by cases h), fun ⟨rs, here, _⟩ => ?_⟩
    rw [(results_ok s).mpr ⟨rs, here, s.goodResults rs here, rfl⟩] at e; cases e
  | some rs' =>
    obtain ⟨rs, here, gr, rfl⟩ := (results_ok s).mp e
    have m : matchesAll (us.map (close cs)) (rs.map (close cs)) = true ↔ Spec.Resulttype_sub C us rs := by
      have := all_iff s.ready.valid.comparable s.ready.closed (fun t m => (g t m).fit) fun t m => (gr t m).fit
      rwa [valuesSubst_eq, valuesSubst_eq] at this
    show (if matchesAll (us.map (close cs)) (rs.map (close cs)) = true then pure () else throw _) = _ ↔ _
    rw [if_ok, m]
    exact ⟨fun h => ⟨rs, here, h.1⟩, fun ⟨rs', here', h⟩ => ⟨(by cases here.symm.trans here'; exact h), rfl⟩⟩

theorem step_return_call (s : Stands C cs K) (x : FuncIdx) : CompleteIn C cs K (.RETURN_CALL x) ∧ SoundIn C cs K (.RETURN_CALL x) := by
  refine cut_step s (p := plain K (.CALL x) >>= fun (ts, us) => tail K us >>= fun _ => pure ts) ⟨fun ts' e => ?_, fun ts xs us o => ?_⟩ fun st => ?_
  · simp only [do_ok] at e
    obtain ⟨⟨a, b⟩, e₁, _, e₂, e₃⟩ := e
    obtain ⟨d, ts, us, t, p, rfl, rfl⟩ := (plain_call s).mp e₁
    obtain ⟨rs, here, sub⟩ := (tail_ok s p.results).mp e₂
    cases pure_ok.mp e₃
    exact ⟨ts, p.params, rfl, fun as vs oka okv => .return_call t p.expand here sub (out_ok oka okv)⟩
  · cases o with
    | @return_call _ _ as ts _ _ _ d t e here sub ok =>
      obtain ⟨_, ts₁, us₁, e', p, q, _⟩ := s.funcs _ _ t
      cases expand_unique e e'
      refine ⟨rfl, (outs_ok ok).2, as, ts, ts, rfl, (goodAll s.ready p).1, p, ?_, subs_refl _⟩
      simp only [do_ok]
      exact ⟨_, (plain_call s).mpr ⟨_, _, _, t, ⟨e, p, q⟩, rfl, rfl⟩, _, (tail_ok s q).mpr ⟨_, here, sub⟩, rfl⟩
  · show (plain K (.CALL x) >>= fun (ts, us) => tail K us >>= fun _ => st.take ts >>= fun _ => pure st.cut) = _
    cases plain K (.CALL x) with
    | error _ => rfl
    | ok p => obtain ⟨a, b⟩ := p; simp only [bind, Except.bind]; cases tail K b <;> rfl

theorem step_return_call_ref (s : Stands C cs K) (x : TypeIdx) : CompleteIn C cs K (.RETURN_CALL_REF (.IDX x)) ∧ SoundIn C cs K (.RETURN_CALL_REF (.IDX x)) := by
  refine cut_step s (p := plain K (.CALL_REF (.IDX x)) >>= fun (ts, us) => tail K us >>= fun _ => pure ts) ⟨fun ts' e => ?_, fun ts xs us o => ?_⟩ fun st => ?_
  · simp only [do_ok] at e
    obtain ⟨⟨a, b⟩, e₁, _, e₂, e₃⟩ := e
    obtain ⟨d, ts, us, t, p, rfl, rfl⟩ := (plain_call_ref s).mp e₁
    obtain ⟨rs, here, sub⟩ := (tail_ok s p.results).mp e₂
    cases pure_ok.mp e₃
    exact ⟨_, good_append p.params (good_one (show Good C (.REF (some .NULL) (.IDX x)) from good_index s.ready t)), rfl, fun as vs oka okv => .return_call_ref t p.expand here sub (out_ok oka okv)⟩
  · cases o with
    | @return_call_ref _ _ as ts _ _ _ d t e here sub ok =>
      have p := parts_of s t e
      have g := good_append p.params (good_one (show Good C (.REF (some .NULL) (.IDX x)) from good_index s.ready t))
      refine ⟨rfl, (outs_ok ok).2, as, _, _, rfl, (goodAll s.ready g).1, g, ?_, subs_refl _⟩
      simp only [do_ok]
      exact ⟨_, (plain_call_ref s).mpr ⟨_, _, _, t, p, rfl, rfl⟩, _, (tail_ok s p.results).mpr ⟨_, here, sub⟩, rfl⟩
  · show (plain K (.CALL_REF (.IDX x)) >>= fun (ts, us) => tail K us >>= fun _ => st.take ts >>= fun _ => pure st.cut) = _
    cases plain K (.CALL_REF (.IDX x)) with
    | error _ => rfl
    | ok p => obtain ⟨a, b⟩ := p; simp only [bind, Except.bind]; cases tail K b <;> rfl

theorem step_return_call_indirect (s : Stands C cs K) (x : TableIdx) (y : TypeIdx) : CompleteIn C cs K (.RETURN_CALL_INDIRECT x (.IDX y)) ∧ SoundIn C cs K (.RETURN_CALL_INDIRECT x (.IDX y)) := by
  refine cut_step s (p := plain K (.CALL_INDIRECT x (.IDX y)) >>= fun (ts, us) => tail K us >>= fun _ => pure ts) ⟨fun ts' e => ?_, fun ts xs us o => ?_⟩ fun st => ?_
  · simp only [do_ok] at e
    obtain ⟨⟨a, b⟩, e₁, _, e₂, e₃⟩ := e
    obtain ⟨at_, lim, rt, d, ts, us, t, m, t', p, rfl, rfl⟩ := (plain_call_indirect s).mp e₁
    obtain ⟨rs, here, sub⟩ := (tail_ok s p.results).mp e₂
    cases pure_ok.mp e₃
    exact ⟨_, good_append p.params (good_one (good_addr _)), rfl, fun as vs oka okv => .return_call_indirect t m t' p.expand here sub (out_ok oka okv)⟩
  · cases o with
    | @return_call_indirect _ _ _ _ _ at_ _ _ _ _ _ _ t m t' e here sub ok =>
      have p := parts_of s t' e
      have g := good_append p.params (good_one (good_addr at_))
      refine ⟨rfl, (outs_ok ok).2, _, _, _, rfl, (goodAll s.ready g).1, g, ?_, subs_refl _⟩
      simp only [do_ok]
      exact ⟨_, (plain_call_indirect s).mpr ⟨_, _, _, _, _, _, t, m, t', p, rfl, rfl⟩, _, (tail_ok s p.results).mpr ⟨_, here, sub⟩, rfl⟩
  · show (plain K (.CALL_INDIRECT x (.IDX y)) >>= fun (ts, us) => tail K us >>= fun _ => st.take ts >>= fun _ => pure st.cut) = _
    cases plain K (.CALL_INDIRECT x (.IDX y)) with
    | error _ => rfl
    | ok p => obtain ⟨a, b⟩ := p; simp only [bind, Except.bind]; cases tail K b <;> rfl

theorem step_throw (s : Stands C cs K) (x : TagIdx) : CompleteIn C cs K (.THROW x) ∧ SoundIn C cs K (.THROW x) := by
  refine cut_step s (p := look "tag" K.tags x) ⟨fun ts' e => ?_, fun ts xs us o => ?_⟩ fun st => rfl
  · obtain ⟨tu, d, ts, t, a, ex, g, rfl⟩ := s.tag.mp e
    exact ⟨ts, g, rfl, fun as us oka oku => .throw t a ex (out_ok oka oku)⟩
  · cases o with
    | @throw _ _ as ts _ tu d t a e ok =>
      obtain ⟨d', ts', a', e', g, _⟩ := s.tags _ _ t
      cases a.symm.trans a'
      cases expand_unique e e'
      exact ⟨rfl, (outs_ok ok).2, as, ts, ts, rfl, (goodAll s.ready g).1, g, s.tag.mpr ⟨_, _, _, t, a, e, g, rfl⟩, subs_refl _⟩

theorem step_throw_ref (s : Stands C cs K) : CompleteIn C cs K .THROW_REF ∧ SoundIn C cs K .THROW_REF := by
  have g : ∀ t ∈ [ValType.REF (some .NULL) .EXN], Good C t := good_one (good_abs rfl)
  refine cut_step s (p := .ok [.REF (some .NULL) .EXN]) ⟨fun ts' e => ?_, fun ts xs us o => ?_⟩ fun st => rfl
  · cases e; exact ⟨_, g, rfl, fun as us oka oku => .throw_ref (out_ok oka oku)⟩
  · cases o with | throw_ref ok => exact ⟨rfl, (outs_ok ok).2, _, _, _, rfl, (goodAll s.ready g).1, g, rfl, subs_refl _⟩

theorem step_rethrow (s : Stands C cs K) (l : LabelIdx) : CompleteIn C cs K (.RETHROW l) ∧ SoundIn C cs K (.RETHROW l) := by
  have len : K.labels.length = C.LABELS.length := by rw [s.labels]; simp
  have run (st : Stack) : instr K (.RETHROW l) st = (label K l >>= fun _ => if K.catches.contains (K.labels.length - 1 - l.toNat) then pure st.cut else throw (.noCatch l.toNat)) := rfl
  constructor
  · intro st c n pre ts us xs o _
    cases o with
    | @rethrow _ _ _ _ k e m ok =>
      have here : C.LABELS[l.toNat]? = some C.LABELS[l.toNat] := List.getElem?_eq_getElem (by omega)
      refine complete_plain (st₁ := st.cut) (outs_ok ok).2 ?_ (cut_closed st) (cut_complete st _) (n.inits rfl)
      rw [run, do_ok]
      exact ⟨_, s.label.mpr ⟨_, here, s.goodLabels _ (List.mem_of_getElem? here), rfl⟩, if_ok.mpr ⟨by rw [s.catches, len, show C.LABELS.length - 1 - l.toNat = k by omega]; simpa using m, rfl⟩⟩
  · intro st st₁ c n e
    rw [run, do_ok] at e
    obtain ⟨_, e₁, e₂⟩ := e
    obtain ⟨m, rfl⟩ := if_ok.mp e₂
    obtain ⟨ts, here, _, _⟩ := s.label.mp e₁
    have bound := (List.getElem?_eq_some_iff.mp here).1
    refine sound_plain (cut_closed st) (n.inits rfl) fun out g => ⟨st.types, gives_types st, .instr (.rethrow (n := C.LABELS.length - 1 - l.toNat) (by omega) ?_ (out_ok c.ok (cut_sound g)))⟩
    rw [s.catches, len] at m; simpa using m

/-! ## A table of labels -/

theorem forM_labels (K : Context) (ts : List ValType) (st : Stack) (ls : List LabelIdx) (text : List ValType → Invalid) :
    (ls.forM fun l => label K l >>= fun us => if us.length ≠ ts.length then throw (text us) else st.take us >>= fun _ => pure ()) = .ok () ↔ ∀ l ∈ ls, ∃ us, label K l = .ok us ∧ us.length = ts.length ∧ ∃ st₁, st.take us = .ok st₁ := by
  rw [forM_ok]
  refine forall_congr' fun l => forall_congr' fun _ => ?_
  rw [do_ok]
  refine exists_congr fun us => and_congr_right fun _ => ?_
  by_cases h : us.length = ts.length
  · rw [ite_eq_right (fun n => n h), do_ok]
    exact ⟨fun ⟨st₁, e, _⟩ => ⟨h, st₁, e⟩, fun ⟨_, st₁, e⟩ => ⟨st₁, e, rfl⟩⟩
  · rw [ite_eq_left h, throw_ok]
    exact ⟨False.elim, fun e => h e.1⟩

/-- spec 016 FR16: for a table of labels the rule picks operands that are below the types of all its labels. Those that are on the stack are such, with `BOT` for the ones that nobody knows. -/
theorem step_br_table (s : Stands C cs K) (ls : List LabelIdx) (l : LabelIdx) : CompleteIn C cs K (.BR_TABLE ls l) ∧ SoundIn C cs K (.BR_TABLE ls l) := by
  have r := s.ready
  have run (st : Stack) : instr K (.BR_TABLE ls l) st = (label K l >>= fun ts => st.take [.I32] >>= fun st => ((l :: ls).forM fun l => label K l >>= fun us =>
      if us.length ≠ ts.length then throw (Invalid.mismatch s!"labels take {listText ts} and {listText us}") else st.take us >>= fun _ => pure ()) >>= fun _ => pure st.cut) := rfl
  have i32 : ∀ t ∈ [ValType.I32], Good C t := good_one trivial
  obtain ⟨ok32, c32, to32, from32⟩ := goodAll r i32
  constructor
  · intro st c n pre ts us xs o has
    cases o with
    | @br_table _ _ _ as ts _ rs is_ subs here sub ok =>
      obtain ⟨okin, oko⟩ := outs_ok ok
      have okt : OkAll C ts := (okAll_append.mp (okAll_append.mp okin).2).1
      obtain ⟨st₁, e₁, c₁, has₁, i₁⟩ := take_complete r c (pre := pre ++ (as ++ ts)) (by simpa using has) ok32 (subs_refl _) c32
      refine complete_plain (st₁ := st₁.cut) oko ?_ (cut_closed st₁) (cut_complete st₁ _) (n.inits i₁)
      have each (l' : LabelIdx) (rs' : ResultType) (h : C.LABELS[l'.toNat]? = some rs') (sb : Spec.Resulttype_sub C ts rs') : ∃ us, label K l' = .ok us ∧ us.length = ts.length ∧ ∃ st₂, st₁.take us = .ok st₂ := by
        have g := s.goodLabels _ (List.mem_of_getElem? h)
        obtain ⟨okr, cr, tr, _⟩ := goodAll r g
        obtain ⟨st₂, e₂, _⟩ := take_complete r c₁ (pre := pre ++ as) (by simpa using has₁) okt (subs_trans okr sb tr) cr
        exact ⟨_, s.label.mpr ⟨_, h, g, rfl⟩, by simpa using (subs_length sb).symm, st₂, e₂⟩
      obtain ⟨us₀, e₀, len₀, _⟩ := each l rs here sub
      rw [run]
      simp only [do_ok]
      refine ⟨us₀, e₀, st₁, e₁, (), (forM_labels K us₀ st₁ (l :: ls) _).mpr fun l' m => ?_, rfl⟩
      obtain ⟨us', e', len', h'⟩ : ∃ us, label K l' = .ok us ∧ us.length = ts.length ∧ ∃ st₂, st₁.take us = .ok st₂ := by
        rcases List.mem_cons.mp m with rfl | m
        · exact each l' rs here sub
        · obtain ⟨rs', h⟩ := Option.isSome_iff_exists.mp (is_ l' m)
          exact each l' rs' h (subs l' m rs' h)
      exact ⟨us', e', by rw [len', len₀], h'⟩
  · intro st st₂ c n e
    rw [run] at e
    simp only [do_ok] at e
    obtain ⟨us₀, e₀, st₁, e₁, _, all, e₂⟩ := e
    cases pure_ok.mp e₂
    obtain ⟨c₁, i₁, _, sub₁, back₁⟩ := take_sound r c c32 e₁
    have all := (forM_labels K us₀ st₁ (l :: ls) _).mp all
    have each (l' : LabelIdx) (m : l' ∈ l :: ls) : ∃ rs, C.LABELS[l'.toNat]? = some rs ∧ Spec.Resulttype_sub C (st₁.operands us₀.length) rs ∧ ∃ rest, Gives C st₁ (rest ++ st₁.operands us₀.length) := by
      obtain ⟨us', e', len', st₃, e₃⟩ := all l' m
      obtain ⟨rs, h, g, rfl⟩ := s.label.mp e'
      obtain ⟨okr, cr, _, fr⟩ := goodAll r g
      obtain ⟨_, _, _, sub, back⟩ := take_sound r c₁ cr e₃
      rw [len'] at sub back
      exact ⟨rs, h, subs_trans cr.ok sub fr, st₃.types, back _ (gives_types st₃)⟩
    obtain ⟨rs, here, sub, rest, g₁⟩ := each l (by simp)
    refine sound_plain (cut_closed st₁) (n.inits i₁) fun out g => ?_
    have oko := cut_sound g
    have g' := back₁ _ g₁
    have okin := g'.ok c
    obtain ⟨okr, _⟩ := okAll_append.mp okin
    have rule : Spec.Instr_ok C (.BR_TABLE ls l) ⟨rest ++ (st₁.operands us₀.length ++ [.I32]), [], out⟩ :=
      .br_table (fun l' m => by obtain ⟨_, h, _⟩ := each l' (by simp [m]); rw [h]; rfl) (fun l' m rs' h => by obtain ⟨_, h', sb, _⟩ := each l' (by simp [m]); cases h.symm.trans h'; exact sb) here sub
        (out_ok (by rw [← List.append_assoc]; exact okAll_append.mpr ⟨okr, ok32⟩) oko)
    refine ⟨_, g', ?_⟩
    have := instr_framed (pre := []) rule no_locals okAll_nil okin oko (by rw [← List.append_assoc]; exact subs_append (subs_refl _) sub₁) (subs_refl _)
    simpa using this

/-! ## Branches that go on -/

theorem step_br_if (s : Stands C cs K) (l : LabelIdx) : CompleteIn C cs K (.BR_IF l) ∧ SoundIn C cs K (.BR_IF l) := by
  refine fixed_step s (p := label K l >>= fun ts => pure (ts ++ [.I32], ts)) ⟨fun ts' us' e => ?_, fun ts xs us o => ?_⟩ fun st => ?_
  · obtain ⟨_, e₁, e₂⟩ := do_ok.mp e
    obtain ⟨ts, here, g, rfl⟩ := s.label.mp e₁
    cases pure_ok.mp e₂
    exact ⟨_, _, .br_if here, good_append g (good_one trivial), g, by simp, rfl⟩
  · cases o with
    | br_if here =>
      have g := s.goodLabels _ (List.mem_of_getElem? here)
      have g' : ∀ t ∈ us ++ [.I32], Good C t := good_append g (good_one trivial)
      exact ⟨rfl, (goodAll s.ready g').1, (goodAll s.ready g).1, _, _, g', g, by rw [do_ok]; exact ⟨_, s.label.mpr ⟨_, here, g, rfl⟩, by simp [pure, Except.pure]⟩, subs_refl _, subs_refl _⟩
  · show (label K l >>= fun ts => st.take (ts ++ [.I32]) >>= fun st => pure (st.give ts)) = _
    cases label K l <;> rfl

theorem refLabel_ok (s : Stands C cs K) {l : LabelIdx} {word : String} {ts' : List ValType} {rt' : RefType} : refLabel K l word = .ok (ts', rt') ↔
    ∃ ts n ht, C.LABELS[l.toNat]? = some (ts ++ [.REF n ht]) ∧ (∀ t ∈ ts, Good C t) ∧ GoodHeap C ht ∧ ts' = ts.map (close cs) ∧ rt' = .REF n (ht.subst (closing cs)) := by
  have run : refLabel K l word = (label K l >>= fun us => match us.reverse with | .REF n ht :: ts => pure (ts.reverse, .REF n ht) | _ => throw (Invalid.mismatch s!"{word} needs a label that takes a reference")) := rfl
  rw [run, do_ok]
  constructor
  · rintro ⟨_, e, h⟩
    obtain ⟨us, here, g, rfl⟩ := s.label.mp e
    rcases List.eq_nil_or_concat us with rfl | ⟨ts, t, e⟩
    · simp [throw_ok] at h
    · obtain rfl : us = ts ++ [t] := by simpa using e
      rw [List.map_append, List.map_singleton, List.reverse_append] at h
      cases t with
      | REF n ht =>
        have h := pure_ok.mp (show (pure (((ts.map (close cs)).reverse).reverse, RefType.REF n (ht.subst (closing cs))) : V _) = _ from h)
        rw [List.reverse_reverse] at h
        cases h
        exact ⟨ts, n, ht, here, fun t m => g t (by simp [m]), g (.REF n ht) (by simp), rfl, rfl⟩
      | _ => exact (throw_ok.mp h).elim
  · rintro ⟨ts, n, ht, here, g, gh, rfl, rfl⟩
    refine ⟨_, s.label.mpr ⟨_, here, good_append g (good_one gh), rfl⟩, ?_⟩
    rw [List.map_append, List.map_singleton, List.reverse_append]
    show (pure (((ts.map (close cs)).reverse).reverse, RefType.REF n (ht.subst (closing cs))) : V _) = _
    rw [List.reverse_reverse]; rfl

theorem step_br_on_non_null (s : Stands C cs K) (l : LabelIdx) : CompleteIn C cs K (.BR_ON_NON_NULL l) ∧ SoundIn C cs K (.BR_ON_NON_NULL l) := by
  refine fixed_step s (p := refLabel K l "br_on_non_null" >>= fun (ts, rt) => pure (ts ++ [.REF (some .NULL) rt.heaptype], ts)) ⟨fun ts' us' e => ?_, fun ts xs us o => ?_⟩ fun st => ?_
  · obtain ⟨⟨_, _⟩, e₁, e₂⟩ := do_ok.mp e
    obtain ⟨ts, n, ht, here, g, gh, rfl, rfl⟩ := (refLabel_ok s).mp e₁
    cases pure_ok.mp e₂
    exact ⟨_, _, .br_on_non_null here, good_append g (good_one (show Good C (.REF (some .NULL) ht) from gh)), g, by simp; rfl, rfl⟩
  · cases o with
    | @br_on_non_null _ _ _ ht n here =>
      have gl := s.goodLabels _ (List.mem_of_getElem? here)
      have g : ∀ t ∈ us, Good C t := fun t m => gl t (by simp [m])
      have gh : GoodHeap C ht := gl (.REF n ht) (by simp)
      have g' : ∀ t ∈ us ++ [.REF (some .NULL) ht], Good C t := good_append g (good_one gh)
      refine ⟨rfl, (goodAll s.ready g').1, (goodAll s.ready g).1, _, _, g', g, ?_, subs_refl _, subs_refl _⟩
      rw [do_ok]
      exact ⟨_, (refLabel_ok s).mpr ⟨_, n, ht, here, g, gh, rfl, rfl⟩, by simp [pure, Except.pure]; rfl⟩
  · show (refLabel K l "br_on_non_null" >>= fun (ts, rt) => match rt with | .REF _ ht => st.take (ts ++ [.REF (some .NULL) ht]) >>= fun st => pure (st.give ts)) = _
    cases refLabel K l "br_on_non_null" with
    | error _ => rfl
    | ok p => obtain ⟨ts, n, ht⟩ := p; rfl

theorem diff_close (a b : RefType) (σ : Subst) : Spec.diffrt (.REF a.null? (a.heaptype.subst σ)) (.REF b.null? (b.heaptype.subst σ)) = .REF (Spec.diffrt a b).null? ((Spec.diffrt a b).heaptype.subst σ) := by
  obtain ⟨n, a⟩ := a; obtain ⟨m, b⟩ := b; cases m <;> rfl

theorem diff_heap (a b : RefType) : (Spec.diffrt a b).heaptype = a.heaptype := by obtain ⟨n, a⟩ := a; obtain ⟨m, b⟩ := b; cases m <;> rfl

theorem ref_ok' {rt : RefType} : Spec.Reftype_ok C rt ↔ Spec.Heaptype_ok C rt.heaptype := by obtain ⟨n, ht⟩ := rt; exact ⟨fun h => (by cases h with | mk h => exact h), .mk⟩

theorem close_refval (rt : RefType) : (RefType.REF rt.null? (rt.heaptype.subst (closing cs))).toValType = close cs rt.toValType := by obtain ⟨⟩ := rt; rfl

theorem step_br_on_cast (s : Stands C cs K) (l : LabelIdx) {a b : RefType} (wa : WrittenHeap a.heaptype) (wb : WrittenHeap b.heaptype) : CompleteIn C cs K (.BR_ON_CAST l a b) ∧ SoundIn C cs K (.BR_ON_CAST l a b) := by
  have r := s.ready
  refine fixed_step s (p := refLabel K l "br_on_cast" >>= fun (ts, rt) => reftype K a >>= fun a => reftype K b >>= fun b =>
    if ¬matchesRef b a then throw (Invalid.mismatch "cast to a type that is not below the one before") else if ¬matchesRef b rt then throw (Invalid.mismatch "label takes another type") else
      pure (ts ++ [a.toValType], ts ++ [(Spec.diffrt a b).toValType])) ⟨fun ts' us' e => ?_, fun ts xs us o => ?_⟩ fun st => ?_
  · simp only [do_ok] at e
    obtain ⟨⟨_, _⟩, e₁, _, e₂, _, e₃, e⟩ := e
    obtain ⟨ts, n, ht, here, g, gh, rfl, rfl⟩ := (refLabel_ok s).mp e₁
    obtain ⟨oka, rfl⟩ := (reftype_eq s wa.1).mp e₂
    obtain ⟨okb, rfl⟩ := (reftype_eq s wb.1).mp e₃
    have ga := good_written r wa.1 (ref_ok'.mp oka)
    have gb := good_written r wb.1 (ref_ok'.mp okb)
    split at e
    · exact (throw_ok.mp e).elim
    · rename_i m₁
      split at e
      · exact (throw_ok.mp e).elim
      · rename_i m₂
        cases pure_ok.mp e
        have m₁ := (ref_sub_iff r gb ga).mp (Decidable.not_not.mp m₁)
        have m₂ := (ref_sub_iff r gb gh).mp (Decidable.not_not.mp m₂)
        exact ⟨_, _, .br_on_cast (rt := .REF n ht) here oka okb m₁ m₂, good_append g (good_one (good_ref ga)), good_append g (good_one (good_ref (by rw [diff_heap]; exact ga))),
          by simp [close_refval], by rw [diff_close, close_refval]; simp⟩
  · cases o with
    | @br_on_cast _ _ _ _ ts rt here oka okb m₁ m₂ =>
      obtain ⟨n, ht⟩ := rt
      have gl := s.goodLabels _ (List.mem_of_getElem? here)
      have g : ∀ t ∈ ts, Good C t := fun t m => gl t (by simp [m])
      have gh : GoodHeap C ht := gl (.REF n ht) (by simp [RefType.toValType])
      have ga := good_written r wa.1 (ref_ok'.mp oka)
      have gb := good_written r wb.1 (ref_ok'.mp okb)
      have gt : ∀ t ∈ ts ++ [a.toValType], Good C t := good_append g (good_one (good_ref ga))
      have gu : ∀ t ∈ ts ++ [(Spec.diffrt a b).toValType], Good C t := good_append g (good_one (good_ref (by rw [diff_heap]; exact ga)))
      refine ⟨rfl, (goodAll r gt).1, (goodAll r gu).1, _, _, gt, gu, ?_, subs_refl _, subs_refl _⟩
      simp only [do_ok]
      refine ⟨_, (refLabel_ok s).mpr ⟨ts, n, ht, here, g, gh, rfl, rfl⟩, _, (reftype_eq s wa.1).mpr ⟨oka, rfl⟩, _, (reftype_eq s wb.1).mpr ⟨okb, rfl⟩, ?_⟩
      rw [ite_eq_right (fun n => n ((ref_sub_iff r gb ga).mpr m₁)), ite_eq_right (fun n => n ((ref_sub_iff r gb gh).mpr m₂)), diff_close, close_refval, close_refval]
      simp [pure, Except.pure]
  · show (refLabel K l "br_on_cast" >>= fun (ts, rt) => reftype K a >>= fun a => reftype K b >>= fun b => if ¬matchesRef b a then throw (Invalid.mismatch "cast to a type that is not below the one before") else
      if ¬matchesRef b rt then throw (Invalid.mismatch "label takes another type") else st.take (ts ++ [a.toValType]) >>= fun st => pure (st.give (ts ++ [(Spec.diffrt a b).toValType]))) = _
    cases refLabel K l "br_on_cast" with
    | error _ => rfl
    | ok p =>
      obtain ⟨ts, rt⟩ := p
      cases reftype K a with
      | error _ => rfl
      | ok a' => cases reftype K b with
        | error _ => rfl
        | ok b' =>
          simp only [bind, Except.bind]
          split
          · rfl
          · split <;> rfl

theorem step_br_on_cast_fail (s : Stands C cs K) (l : LabelIdx) {a b : RefType} (wa : WrittenHeap a.heaptype) (wb : WrittenHeap b.heaptype) : CompleteIn C cs K (.BR_ON_CAST_FAIL l a b) ∧ SoundIn C cs K (.BR_ON_CAST_FAIL l a b) := by
  have r := s.ready
  refine fixed_step s (p := refLabel K l "br_on_cast_fail" >>= fun (ts, rt) => reftype K a >>= fun a => reftype K b >>= fun b =>
    if ¬matchesRef b a then throw (Invalid.mismatch "cast to a type that is not below the one before") else if ¬matchesRef (Spec.diffrt a b) rt then throw (Invalid.mismatch "label takes another type") else
      pure (ts ++ [a.toValType], ts ++ [b.toValType])) ⟨fun ts' us' e => ?_, fun ts xs us o => ?_⟩ fun st => ?_
  · simp only [do_ok] at e
    obtain ⟨⟨_, _⟩, e₁, _, e₂, _, e₃, e⟩ := e
    obtain ⟨ts, n, ht, here, g, gh, rfl, rfl⟩ := (refLabel_ok s).mp e₁
    obtain ⟨oka, rfl⟩ := (reftype_eq s wa.1).mp e₂
    obtain ⟨okb, rfl⟩ := (reftype_eq s wb.1).mp e₃
    have ga := good_written r wa.1 (ref_ok'.mp oka)
    have gb := good_written r wb.1 (ref_ok'.mp okb)
    have gd : GoodHeap C (Spec.diffrt a b).heaptype := by rw [diff_heap]; exact ga
    split at e
    · exact (throw_ok.mp e).elim
    · rename_i m₁
      split at e
      · exact (throw_ok.mp e).elim
      · rename_i m₂
        cases pure_ok.mp e
        have m₁ := (ref_sub_iff r gb ga).mp (Decidable.not_not.mp m₁)
        have m₂ := Decidable.not_not.mp m₂
        rw [diff_close] at m₂
        have m₂ := (ref_sub_iff r gd gh).mp m₂
        exact ⟨_, _, .br_on_cast_fail (rt := .REF n ht) here oka okb m₁ m₂, good_append g (good_one (good_ref ga)), good_append g (good_one (good_ref gb)), by simp [close_refval], by simp [close_refval]⟩
  · cases o with
    | @br_on_cast_fail _ _ _ _ ts rt here oka okb m₁ m₂ =>
      obtain ⟨n, ht⟩ := rt
      have gl := s.goodLabels _ (List.mem_of_getElem? here)
      have g : ∀ t ∈ ts, Good C t := fun t m => gl t (by simp [m])
      have gh : GoodHeap C ht := gl (.REF n ht) (by simp [RefType.toValType])
      have ga := good_written r wa.1 (ref_ok'.mp oka)
      have gb := good_written r wb.1 (ref_ok'.mp okb)
      have gd : GoodHeap C (Spec.diffrt a b).heaptype := by rw [diff_heap]; exact ga
      have gt : ∀ t ∈ ts ++ [a.toValType], Good C t := good_append g (good_one (good_ref ga))
      have gu : ∀ t ∈ ts ++ [b.toValType], Good C t := good_append g (good_one (good_ref gb))
      refine ⟨rfl, (goodAll r gt).1, (goodAll r gu).1, _, _, gt, gu, ?_, subs_refl _, subs_refl _⟩
      simp only [do_ok]
      refine ⟨_, (refLabel_ok s).mpr ⟨ts, n, ht, here, g, gh, rfl, rfl⟩, _, (reftype_eq s wa.1).mpr ⟨oka, rfl⟩, _, (reftype_eq s wb.1).mpr ⟨okb, rfl⟩, ?_⟩
      rw [ite_eq_right (fun n => n ((ref_sub_iff r gb ga).mpr m₁)), diff_close, ite_eq_right (fun n => n ((ref_sub_iff r gd gh).mpr m₂)), close_refval, close_refval]
      simp [pure, Except.pure]
  · show (refLabel K l "br_on_cast_fail" >>= fun (ts, rt) => reftype K a >>= fun a => reftype K b >>= fun b => if ¬matchesRef b a then throw (Invalid.mismatch "cast to a type that is not below the one before") else
      if ¬matchesRef (Spec.diffrt a b) rt then throw (Invalid.mismatch "label takes another type") else st.take (ts ++ [a.toValType]) >>= fun st => pure (st.give (ts ++ [b.toValType]))) = _
    cases refLabel K l "br_on_cast_fail" with
    | error _ => rfl
    | ok p =>
      obtain ⟨ts, rt⟩ := p
      cases reftype K a with
      | error _ => rfl
      | ok a' => cases reftype K b with
        | error _ => rfl
        | ok b' =>
          simp only [bind, Except.bind]
          split
          · rfl
          · split <;> rfl

end Wasm.Validation
