import Wasm.Validation.PlainRefs

/-!
# Each instruction without others in it

An instruction with fixed types takes them from the stack and gives its results (`plain_step`). The others look at the stack themselves: `drop` and `select` at a type that may be unknown, the branches at their labels, the
instructions on references at the reference that is there, and those on locals at which have a value (spec 016 FR16).
-/

namespace Wasm.Validation

open Types

variable {C : Wasm.Context} {cs : List DefType} {K : Context}

/-- What is shown of an instruction in one context. -/
def CompleteIn (C : Wasm.Context) (cs : List DefType) (K : Context) (i : Instr) : Prop := ∀ {st : Stack}, st.Closed C cs → Sets C st → ∀ {pre ts us : List ValType} {xs : List LocalIdx},
  Spec.Instr_ok C i ⟨ts, xs, us⟩ → Has C st (pre ++ ts) → OkAll C us ∧ ∃ st₁, instr K i st = .ok st₁ ∧ st₁.Closed C cs ∧ Has C st₁ (pre ++ us) ∧ Sets (after C xs) st₁

def SoundIn (C : Wasm.Context) (cs : List DefType) (K : Context) (i : Instr) : Prop := ∀ {st st₁ : Stack}, st.Closed C cs → Only C st → instr K i st = .ok st₁ →
  st₁.Closed C cs ∧ ∃ xs, (∀ x ∈ xs, x.toNat < C.LOCALS.length) ∧ Only (after C xs) st₁ ∧ ∀ out, Gives C st₁ out → ∃ in_, Gives C st in_ ∧ Spec.Instrs_ok C [i] ⟨in_, xs, out⟩

theorem Sets.inits {st st₁ : Stack} (h : Sets C st) (e : st₁.inits = st.inits) : Sets C st₁ := ⟨by rw [e]; exact h.1, fun x t m => by rw [e]; exact h.2 x t m⟩

theorem Only.inits {st st₁ : Stack} (h : Only C st) (e : st₁.inits = st.inits) : Only C st₁ := fun x m => h x (by rw [← e]; exact m)

/-- What an instruction that sets no local leaves. -/
theorem complete_plain {i : Instr} {st st₁ : Stack} {pre us : List ValType} (ok : OkAll C us) (e : instr K i st = .ok st₁) (c : st₁.Closed C cs) (h : Has C st₁ (pre ++ us)) (n : Sets C st₁) :
    OkAll C us ∧ ∃ st₁, instr K i st = .ok st₁ ∧ st₁.Closed C cs ∧ Has C st₁ (pre ++ us) ∧ Sets (after C []) st₁ := ⟨ok, st₁, e, c, h, by rw [after_nil]; exact n⟩

theorem sound_plain {i : Instr} {st st₁ : Stack} (c : st₁.Closed C cs) (n : Only C st₁) (h : ∀ out, Gives C st₁ out → ∃ in_, Gives C st in_ ∧ Spec.Instrs_ok C [i] ⟨in_, [], out⟩) :
    st₁.Closed C cs ∧ ∃ xs, (∀ x ∈ xs, x.toNat < C.LOCALS.length) ∧ Only (after C xs) st₁ ∧ ∀ out, Gives C st₁ out → ∃ in_, Gives C st in_ ∧ Spec.Instrs_ok C [i] ⟨in_, xs, out⟩ :=
  ⟨c, [], fun x m => absurd m List.not_mem_nil, (by rw [after_nil]; exact n), h⟩

theorem no_locals : ∀ x ∈ ([] : List LocalIdx), x.toNat < C.LOCALS.length := fun _ m => absurd m List.not_mem_nil

/-! ## Instructions that take and give fixed types -/

/-- What an instruction takes and gives is found without the stack, by `p`: a derivation of its rule has operands that are below these, and results above. -/
structure FixedBy (C : Wasm.Context) (cs : List DefType) (p : V (List ValType × List ValType)) (i : Instr) : Prop where
  sound : ∀ ts' us', p = .ok (ts', us') → ∃ ts us, Spec.Instr_ok C i ⟨ts, [], us⟩ ∧ (∀ t ∈ ts, Good C t) ∧ (∀ t ∈ us, Good C t) ∧ ts' = ts.map (close cs) ∧ us' = us.map (close cs)
  complete : ∀ ts xs us, Spec.Instr_ok C i ⟨ts, xs, us⟩ → xs = [] ∧ OkAll C ts ∧ OkAll C us ∧ ∃ ts₀ us₀, (∀ t ∈ ts₀, Good C t) ∧ (∀ t ∈ us₀, Good C t) ∧ p = .ok (ts₀.map (close cs), us₀.map (close cs)) ∧
    Spec.Resulttype_sub C ts ts₀ ∧ Spec.Resulttype_sub C us₀ us

/-- spec 016 FR16: such an instruction is accepted exactly where its rule derives it. -/
theorem fixed_step (s : Stands C cs K) {i : Instr} {p : V (List ValType × List ValType)} (f : FixedBy C cs p i) (run : ∀ st, instr K i st = (p >>= fun (ts, us) => st.take ts >>= fun st => pure (st.give us))) :
    CompleteIn C cs K i ∧ SoundIn C cs K i := by
  have r := s.ready
  constructor
  · intro st c n pre ts us xs o has
    obtain ⟨rfl, okt, oku, ts₀, us₀, gt, gu, e, st₀, su₀⟩ := f.complete _ _ _ o
    obtain ⟨okt₀, ct, st', _⟩ := goodAll r gt
    obtain ⟨okt₁, cu, _, su'⟩ := goodAll r gu
    obtain ⟨st₁, e₁, c₁, has₁, i₁⟩ := take_complete r c has okt (subs_trans okt₀ st₀ st') ct
    exact complete_plain (st₁ := st₁.give (us₀.map (close cs))) oku (by rw [run, e]; simp only [bind, Except.bind, e₁]; rfl) (give_closed c₁ cu) (give_complete has₁ (subs_trans okt₁ su' su₀)) (n.inits i₁)
  · intro st st₁ c n e
    rw [run, do_ok] at e
    obtain ⟨⟨ts', us'⟩, e₀, e⟩ := e
    obtain ⟨ts, us, o, gt, gu, rfl, rfl⟩ := f.sound _ _ e₀
    obtain ⟨st₂, e₁, e₂⟩ := do_ok.mp e
    cases pure_ok.mp e₂
    obtain ⟨okt, ct, _, st'⟩ := goodAll r gt
    obtain ⟨oku, cu, su', _⟩ := goodAll r gu
    obtain ⟨c₁, i₁, _, sub, all⟩ := take_sound r c ct e₁
    refine sound_plain (give_closed c₁ cu) (n.inits i₁) fun out g => ?_
    obtain ⟨below, rfl, g₁⟩ := give_sound g
    have g' := all below g₁
    obtain ⟨okb, okin⟩ := okAll_append.mp (g'.ok c)
    exact ⟨_, g', instr_framed o no_locals okb okin cu.ok (subs_trans ct.ok sub st') su'⟩

/-- Most instructions have `plain`, and a rule whose types are good ones. -/
theorem fixedBy_plain {i : Instr} (p : Plain C cs K i) (h : ∀ ts xs us, Spec.Instr_ok C i ⟨ts, xs, us⟩ → xs = [] ∧ (∀ t ∈ ts, Good C t) ∧ ∀ t ∈ us, Good C t) : FixedBy C cs (plain K i) i where
  sound ts' us' e := (p ts' us').mp e
  complete ts xs us o := by
    obtain ⟨rfl, gt, gu⟩ := h ts xs us o
    exact ⟨rfl, fun t m => (gt t m).ok, fun t m => (gu t m).ok, ts, us, gt, gu, (p _ _).mpr ⟨ts, us, o, gt, gu, rfl, rfl⟩, subs_refl _, subs_refl _⟩

/-! ## Instructions after which nothing is reached -/

/-- An instruction that takes fixed types, and behind which the stack has any. -/
structure CutBy (C : Wasm.Context) (cs : List DefType) (p : V (List ValType)) (i : Instr) : Prop where
  sound : ∀ ts', p = .ok ts' → ∃ ts, (∀ t ∈ ts, Good C t) ∧ ts' = ts.map (close cs) ∧ ∀ as us, OkAll C as → OkAll C us → Spec.Instr_ok C i ⟨as ++ ts, [], us⟩
  complete : ∀ ts xs us, Spec.Instr_ok C i ⟨ts, xs, us⟩ → xs = [] ∧ OkAll C us ∧ ∃ as ts₁ ts₀, ts = as ++ ts₁ ∧ OkAll C ts₁ ∧ (∀ t ∈ ts₀, Good C t) ∧ p = .ok (ts₀.map (close cs)) ∧ Spec.Resulttype_sub C ts₁ ts₀

theorem cut_step (s : Stands C cs K) {i : Instr} {p : V (List ValType)} (f : CutBy C cs p i) (run : ∀ st, instr K i st = (p >>= fun ts => st.take ts >>= fun _ => pure st.cut)) : CompleteIn C cs K i ∧ SoundIn C cs K i := by
  have r := s.ready
  constructor
  · intro st c n pre ts us xs o has
    obtain ⟨rfl, oku, as, ts₁, ts₀, rfl, okt, gt, e, sub⟩ := f.complete _ _ _ o
    obtain ⟨okt₀, ct, st', _⟩ := goodAll r gt
    obtain ⟨st₁, e₁, _⟩ := take_complete r c (pre := pre ++ as) (by simpa using has) okt (subs_trans okt₀ sub st') ct
    exact complete_plain (st₁ := st.cut) oku (by rw [run, e]; simp only [bind, Except.bind, e₁]; rfl) (cut_closed st) (cut_complete st _) (n.inits rfl)
  · intro st st₁ c n e
    rw [run, do_ok] at e
    obtain ⟨ts', e₀, e⟩ := e
    obtain ⟨ts, gt, rfl, rule⟩ := f.sound _ e₀
    obtain ⟨st₂, e₁, e₂⟩ := do_ok.mp e
    cases pure_ok.mp e₂
    obtain ⟨okt, ct, _, st'⟩ := goodAll r gt
    obtain ⟨c₁, _, _, sub, all⟩ := take_sound r c ct e₁
    refine sound_plain (cut_closed st) (n.inits rfl) fun out g => ?_
    have oko := cut_sound g
    have g' := all _ (gives_types st₂)
    obtain ⟨okb, okin⟩ := okAll_append.mp (g'.ok c)
    exact ⟨_, g', by
      have := instr_framed (pre := []) (rule st₂.types out okb oko) no_locals okAll_nil (okAll_append.mpr ⟨okb, okin⟩) oko (subs_append (subs_refl _) (subs_trans ct.ok sub st')) (subs_refl _)
      simpa using this⟩

end Wasm.Validation
