import EcmaEngine.Buffers

/-!
# How long a TypedArray is (§10.4.5.10, §10.4.5.13 to §10.4.5.17)

What the operations answer that say whether a TypedArray is out of bounds, how many elements it has (`roomIn`) and whether a Number is the index of one (`IsValid`). They only read, where its buffer is
no growable SharedArrayBuffer (`IsSeated`): the length of any other buffer is a slot.
-/

namespace EcmaEngine.Invariants

open Ecma Ecma.Machine EcmaEngine.ShortcutCorrect EcmaEngine.Additions KernelTest

variable {M : Model} {H : HostOps M} {P : Machine.Program} {a : AlgId} {L₀ L L' : Locals M} {σ₀ b b' σ σ₁ σ₂ σ' : M.Store} {pc pc' n m : Nat} {E : Env M}

/-! ## Expressions -/

/-- A field of a Record. -/
theorem eval_of_record {e : Exp} {r : Ref} {f : Name} {v : Value M} (he : Machine.eval E L e σ = .ok (.record r) σ) (hf : M.field σ r f = v) (hv : v ≠ .absent) :
    Machine.eval E L (.field e f) σ = .ok v σ := by
  show getField E f (Machine.eval E L e σ) = _
  rw [he]
  show (match M.field σ r f with | .absent => Res.fail (.stuck f) σ | v => Res.ok v σ) = _
  rw [hf]
  split <;> first | exact absurd rfl hv | rfl

/-- An internal slot of an object, where no ordinary object has a method of that name. -/
theorem eval_slot_there {e : Exp} {o : Ref} {f : Name} {v : Value M} (he : Machine.eval E L e σ = .ok (.obj o) σ) (hf : M.field σ o f = v) (hv : v ≠ .absent) :
    Machine.eval E L (.field e f) σ = .ok v σ := by
  show getField E f (Machine.eval E L e σ) = _
  rw [he]
  show (match internalMethodOf E σ o f with | .absent => Res.fail (.stuck f) σ | v => Res.ok v σ) = _
  have : internalMethodOf E σ o f = v := by unfold internalMethodOf; rw [hf]; split <;> first | exact absurd rfl hv | rfl
  rw [this]
  split <;> first | exact absurd rfl hv | rfl

section
variable (s : Setting M P H)
include s

/-! ## Questions about a buffer -/

/-- IsDetachedBuffer (§25.1.3.4). -/
theorem isDetachedBuffer_returns (hl : PassesOn P H (specs P) n%"IsDetachedBuffer") : ReturnsWell P H (specs P) n%"IsDetachedBuffer" := by
  refine s.returns (by decide) rfl hl fun ws σ₀ hlen n => ?_
  obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 hlen
  have at_ := s.has.fetch (a := n%"IsDetachedBuffer") (by decide)
  have post_ {r : Value M} (h : ∀ o, v = .obj o → (r = .bool true ∧ M.field σ₀ o n%"ArrayBufferData" = .null) ∨ (r = .bool false ∧ ¬M.field σ₀ o n%"ArrayBufferData" = .null)) :
      (specs P).post n%"IsDetachedBuffer" (initialLocals [v] 1) σ₀ r σ₀ := s.post (a := n%"IsDetachedBuffer") (by decide) rfl rfl ⟨rfl, fun o e => h o (List.cons.inj e).1⟩
  have read {E : Env M} {t : Bool} (hE : E.prog = P) {o : Ref} (e : v = .obj o) (ht : test E (initialLocals [v] 1) (.is (.field (.var 0) n%"ArrayBufferData") (.lit .null)) σ₀ = .ok t σ₀) : t = true ↔ M.field σ₀ o n%"ArrayBufferData" = .null := by
    obtain ⟨w, u, h₁, h₂, rfl⟩ := is_ok rfl rfl ht
    obtain ⟨rfl, _⟩ := s.has.slot_ok hE (x := 0) (o := o) (by rw [e]; rfl) rfl h₁
    cases h₂
    exact ⟨isSame_null, fun e => by rw [e]; rfl⟩
  refine .ask s.answers (at_ 0) rfl (fun E hE ht => .gives (at_ 1) rfl fun _ _ _ he _ _ => by cases he; exact post_ fun o e => .inl ⟨rfl, (read hE e ht).1 rfl⟩)
    fun E hE ht => .gives (at_ 2) rfl fun _ _ _ he _ _ => by cases he; exact post_ fun o e => .inr ⟨rfl, fun h => nomatch (read hE e ht).2 h⟩

/-- IsFixedLengthArrayBuffer (§25.1.3.9). -/
theorem isFixedLengthArrayBuffer_returns (hl : PassesOn P H (specs P) n%"IsFixedLengthArrayBuffer") : ReturnsWell P H (specs P) n%"IsFixedLengthArrayBuffer" := by
  refine s.returns (by decide) rfl hl fun ws σ₀ hlen n => ?_
  obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 hlen
  have at_ := s.has.fetch (a := n%"IsFixedLengthArrayBuffer") (by decide)
  have post_ {r : Value M} (h : ∀ o, v = .obj o → (r = .bool true ∧ M.field σ₀ o n%"ArrayBufferMaxByteLength" = .absent) ∨ (r = .bool false ∧ ¬M.field σ₀ o n%"ArrayBufferMaxByteLength" = .absent)) :
      (specs P).post n%"IsFixedLengthArrayBuffer" (initialLocals [v] 1) σ₀ r σ₀ := s.post (a := n%"IsFixedLengthArrayBuffer") (by decide) rfl rfl ⟨rfl, fun o e => h o (List.cons.inj e).1⟩
  have read {E : Env M} {t : Bool} {o : Ref} (e : v = .obj o) (ht : test E (initialLocals [v] 1) (.hasSlot (.var 0) n%"ArrayBufferMaxByteLength") σ₀ = .ok t σ₀) : t = isThere (M.field σ₀ o n%"ArrayBufferMaxByteLength") := by
    subst e; injection (show Res.ok (isThere (M.field σ₀ o n%"ArrayBufferMaxByteLength")) σ₀ = .ok t σ₀ from ht) with h; exact h.symm
  refine .ask s.answers (at_ 0) rfl (fun E hE ht => .gives (at_ 1) rfl fun _ _ _ he _ _ => by cases he; exact post_ fun o e => .inr ⟨rfl, fun h => by have := read e ht; rw [h] at this; cases this⟩)
    fun E hE ht => .gives (at_ 2) rfl fun _ _ _ he _ _ => by cases he; exact post_ fun o e => .inl ⟨rfl, by have := read e ht; cases hm : M.field σ₀ o n%"ArrayBufferMaxByteLength" <;> first | rfl | (rw [hm] at this; cases this)⟩

/-- IsSharedArrayBuffer (§25.2.2.2). -/
theorem isSharedArrayBuffer_returns (hl : PassesOn P H (specs P) n%"IsSharedArrayBuffer") : ReturnsWell P H (specs P) n%"IsSharedArrayBuffer" := by
  refine s.returns (by decide) rfl hl fun ws σ₀ hlen n => ?_
  obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 hlen
  have at_ := s.has.fetch (a := n%"IsSharedArrayBuffer") (by decide)
  have post_ {t : Bool} (h : ∀ o, v = .obj o → IsOwnBlock σ₀ (M.field σ₀ o n%"ArrayBufferData") → t = false) : (specs P).post n%"IsSharedArrayBuffer" (initialLocals [v] 1) σ₀ (.bool t) σ₀ :=
    s.post (a := n%"IsSharedArrayBuffer") (by decide) rfl rfl ⟨rfl, fun o e => ⟨⟨t, rfl⟩, fun hb => by rw [h o (List.cons.inj e).1 hb]⟩⟩
  refine .ask s.answers (at_ 0) rfl (fun E hE ht => .gives (at_ 1) rfl fun _ _ _ he _ _ => ?_) fun E hE ht => .gives (at_ 2) rfl fun _ _ _ he _ _ => (by cases he; exact post_ fun _ _ _ => rfl)
  cases he
  refine post_ fun o e hb => ?_
  exfalso
  have ht : about (fun v σ => .ok (isRecordOf E σ n%"Shared Data Block" v)) (Machine.eval E (initialLocals [v] 1) (.field (.var 0) n%"ArrayBufferData") σ₀) = .ok true σ₀ := ht
  cases hv : Machine.eval E (initialLocals [v] 1) (.field (.var 0) n%"ArrayBufferData") σ₀ with
  | fail _ _ => rw [hv] at ht; cases ht
  | ok w σ₁ =>
    obtain rfl := eval_same rfl hv
    obtain ⟨rfl, _⟩ := s.has.slot_ok hE (x := 0) (o := o) (by rw [e]; rfl) rfl hv
    rw [hv] at ht
    rcases hb with h | ⟨r, h, hk⟩
    · rw [h] at ht; cases ht
    · rw [h] at ht
      have ht : Res.ok (match M.kind σ₁ r with | some k => isSubschema E n%"Shared Data Block" 8 k | none => false) σ₁ = .ok true σ₁ := ht
      rw [hk] at ht
      have : isSubschema E n%"Shared Data Block" 8 n%"Data Block" = false := by unfold isSubschema; rw [hE, s.has.blocks]
      have ht : Res.ok (isSubschema E n%"Shared Data Block" 8 n%"Data Block") σ₁ = .ok true σ₁ := ht
      rw [this] at ht; cases ht

/-- IsGrowableSharedArrayBuffer (§25.2.2.3). -/
theorem isGrowableSharedArrayBuffer_returns (hl : PassesOn P H (specs P) n%"IsGrowableSharedArrayBuffer") : ReturnsWell P H (specs P) n%"IsGrowableSharedArrayBuffer" := by
  refine s.returns (by decide) rfl hl fun ws σ₀ hlen n => ?_
  obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 hlen
  have at_ := s.has.fetch (a := n%"IsGrowableSharedArrayBuffer") (by decide)
  have post_ {r : Value M} {σ' : M.Store} (h : ∀ u, v = .obj u → M.field σ₀ u n%"ArrayBufferByteLengthData" = .absent → σ' = σ₀ ∧ r = .bool false) : (specs P).post n%"IsGrowableSharedArrayBuffer" (initialLocals [v] 2) σ₀ r σ' :=
    s.post (a := n%"IsGrowableSharedArrayBuffer") (by decide) rfl rfl fun u e => h u (List.cons.inj e).1
  by_cases hv : ∃ u, v = .obj u ∧ M.field σ₀ u n%"ArrayBufferByteLengthData" = .absent
  case neg => exact .anything fun _ _ => post_ fun u e h => absurd ⟨u, e, h⟩ hv
  obtain ⟨u, rfl, hu⟩ := hv
  refine s.named (at_ 0) (by decide) rfl rfl rfl rfl (vs := [.obj u]) (fun E => rfl) fun r σ₁ b₁ _ _ h => ?_
  obtain ⟨rfl, _⟩ : σ₁ = σ₀ ∧ _ := h.elim (fun h => nomatch h.2) fun h => ⟨h.1, h.2 u rfl⟩
  refine .ask s.answers (at_ 1) rfl (fun E _ ht => ?_) fun _ _ _ => .gives (at_ 3) rfl fun _ _ _ he _ _ => by cases he; exact post_ fun _ _ _ => ⟨rfl, rfl⟩
  -- it has no such slot
  have ht := (and_ok rfl ht).resolve_right fun h => nomatch h.1
  have ht : Res.ok (isThere (M.field σ₁ u n%"ArrayBufferByteLengthData")) σ₁ = .ok true σ₁ := ht.2.2
  rw [hu] at ht; cases ht

omit s in
/-- A slot of what a local has, be it an object or a Record. -/
theorem HasKeeping.either_ok (has : HasKeeping P) {E : Env M} (hE : E.prog = P) {x : Nat} {o : Ref} {f : Name} {v : Value M} (hx : recordIn (local? L x) = some o)
    (hf : (Es2026.objects.find? n%"ordinary object").bind (find? f) = none) (h : Machine.eval E L (.field (.var x) f) σ = .ok v σ') : v = M.field σ o f ∧ v ≠ .absent := by
  cases hl : local? L x with
  | obj r => rw [hl] at hx; cases hx; exact has.slot_ok hE hl hf h
  | record r => rw [hl] at hx; cases hx; exact field_ok hl h
  | _ => rw [hl] at hx; cases hx

/-- IsTypedArrayFixedLength (§10.4.5.15). -/
theorem isTypedArrayFixedLength_returns (hl : PassesOn P H (specs P) n%"IsTypedArrayFixedLength") : ReturnsWell P H (specs P) n%"IsTypedArrayFixedLength" := by
  refine s.returns (by decide) rfl hl fun ws σ₀ hlen n => ?_
  obtain ⟨w, rfl⟩ := List.length_eq_one_iff.1 hlen
  have at_ := s.has.fetch (a := n%"IsTypedArrayFixedLength") (by decide)
  have post_ {r : Value M} (h : ∀ o, recordIn w = some o → IsSeated P σ₀ o → r = .bool false ∨ HasFixedLength σ₀ o) : (specs P).post n%"IsTypedArrayFixedLength" (initialLocals [w] 5) σ₀ r σ₀ :=
    s.post (a := n%"IsTypedArrayFixedLength") (by decide) rfl rfl ⟨rfl, fun w' o e h' hs => by cases e; exact h o h' hs⟩
  refine .ask s.answers (at_ 0) rfl (fun _ _ _ => .gives (at_ 1) rfl fun _ _ _ he _ _ => by cases he; exact post_ fun _ _ _ => .inl rfl) fun E hE ht => ?_
  have hauto {o : Ref} (ho : recordIn w = some o) : M.field σ₀ o n%"ArrayLength" ≠ .enum n%"auto" := by
    obtain ⟨v, v', h₁, h₂, h₃⟩ := is_ok rfl rfl ht
    obtain ⟨rfl, _⟩ := s.has.either_ok hE (L := initialLocals [w] 5) (x := 0) (o := o) ho rfl h₁
    cases h₂
    intro e; rw [e] at h₃; exact absurd (h₃.trans (show isSame (.enum n%"auto" : Value M) (.enum n%"auto") = true from Nat.beq_refl _)) nofun
  refine .read s.answers (at_ 2) rfl fun E v hE he => ?_
  have hbuf {o : Ref} (ho : recordIn w = some o) : v = M.field σ₀ o n%"ViewedArrayBuffer" := (s.has.either_ok hE (L := initialLocals [w] 5) (x := 0) (o := o) ho rfl he).1
  refine s.named (at_ 3) (by decide) rfl rfl rfl rfl (vs := [v]) (fun E => rfl) fun r σ₁ b₁ _ _ h => ?_
  obtain ⟨rfl, hr⟩ : σ₁ = σ₀ ∧ _ := h.elim (fun h => nomatch h.2) id
  -- a buffer that can be resized is none that another agent sees
  have no {n : Nat} {b : M.Store} {L : Locals M} (pc : Nat) (hf : ∃ p, Machine.fetch P n%"IsTypedArrayFixedLength" pc = some ⟨p, .ret (.lit (.bool false))⟩) :
      FineFor P H (specs P) n%"IsTypedArrayFixedLength" False (initialLocals [w] 5) σ₁ n b pc L σ₁ := by obtain ⟨p, hf⟩ := hf; exact .gives hf rfl fun _ _ _ he _ _ => by cases he; exact post_ fun _ _ _ => .inl rfl
  have yes {n : Nat} {b : M.Store} {L : Locals M} (h : ∀ o, recordIn w = some o → IsSeated P σ₁ o → HasFixedLength σ₁ o) :
      FineFor P H (specs P) n%"IsTypedArrayFixedLength" False (initialLocals [w] 5) σ₁ n b 14 L σ₁ := .gives (at_ 14) rfl fun _ _ _ he _ _ => by cases he; exact post_ fun o ho hs => .inr (h o ho hs)
  refine .ask s.answers (at_ 4) rfl (fun _ _ h₁ => ?_) fun _ _ h₁ => ?_
  · refine s.named (at_ 5) (by decide) rfl rfl rfl rfl (vs := [v]) (fun E => rfl) fun r' σ₂ b₂ _ _ h => ?_
    obtain ⟨rfl, hr'⟩ : σ₂ = σ₁ ∧ _ := h.elim (fun h => nomatch h.2) id
    refine .ask s.answers (at_ 6) rfl (fun _ _ _ => .evals s.answers (at_ 7) (v := .bool true) (fun _ _ => rfl) (.jump (at_ 8) (.jump (at_ 10) (.yes s.answers (at_ 12) (fun _ _ => rfl) (no 13 ⟨_, at_ 13⟩))))) fun _ _ h₂ => ?_
    refine .evals s.answers (at_ 9) (v := .bool false) (fun _ _ => rfl) (.jump (at_ 10) (.no s.answers (at_ 12) (fun _ _ => rfl) (yes fun o ho hs => ?_)))
    obtain ⟨u, hu, hou, _, _, hb⟩ := hs.buffer
    obtain rfl := (hbuf ho).trans hu
    rcases hr u rfl with ⟨rfl, hm⟩ | ⟨rfl, hm⟩
    · exact ⟨hauto ho, u, hu, hou, hm⟩
    · rw [(hr' u rfl).2 (hb.resolve_left hm)] at h₂
      have := test_bool_ok (x := 3) rfl h₂; cases this
  · refine .evals s.answers (at_ 11) (v := .bool false) (fun _ _ => rfl) (.no s.answers (at_ 12) (fun _ _ => rfl) (yes fun o ho hs => ?_))
    obtain ⟨u, hu, hou, _, _, hb⟩ := hs.buffer
    obtain rfl := (hbuf ho).trans hu
    rcases hr u rfl with ⟨rfl, hm⟩ | ⟨rfl, hm⟩
    · exact ⟨hauto ho, u, hu, hou, hm⟩
    · have := test_bool_ok (x := 2) rfl h₁; cases this

/-- ArrayBufferByteLength (§25.1.3.2). -/
theorem arrayBufferByteLength_returns (hl : PassesOn P H (specs P) n%"ArrayBufferByteLength") : ReturnsWell P H (specs P) n%"ArrayBufferByteLength" := by
  refine s.returns (by decide) rfl hl fun ws σ₀ hlen n => ?_
  obtain ⟨v, w, rfl⟩ := two hlen
  have at_ := s.has.fetch (a := n%"ArrayBufferByteLength") (by decide)
  have post_ {r : Value M} {σ' : M.Store} (h : ∀ u, v = .obj u → M.field σ₀ u n%"ArrayBufferByteLengthData" = .absent → σ' = σ₀ ∧ r = M.field σ₀ u n%"ArrayBufferByteLength") :
      (specs P).post n%"ArrayBufferByteLength" (initialLocals [v, w] 8) σ₀ r σ' := s.post (a := n%"ArrayBufferByteLength") (by decide) rfl rfl fun u w' e => h u (List.cons.inj e).1
  by_cases hv : ∃ u, v = .obj u ∧ M.field σ₀ u n%"ArrayBufferByteLengthData" = .absent
  case neg => exact .anything fun _ _ => post_ fun u e h => absurd ⟨u, e, h⟩ hv
  obtain ⟨u, rfl, hu⟩ := hv
  refine s.named (at_ 0) (by decide) rfl rfl rfl rfl (vs := [.obj u]) (fun E => rfl) fun r σ₁ b₁ _ _ h => ?_
  obtain ⟨rfl, rfl⟩ : σ₁ = σ₀ ∧ r = .bool false := h.elim (fun h => nomatch h.2) fun h => h u rfl hu
  refine .no s.answers (at_ 1) (fun _ _ => rfl) ?_
  refine s.named (at_ 8) (by decide) rfl rfl rfl rfl (vs := [.obj u]) (fun E => rfl) fun r σ₂ b₂ _ _ h => ?_
  obtain ⟨rfl, _⟩ : σ₂ = σ₁ ∧ _ := h.elim (fun h => nomatch h.2) fun h => ⟨h.1, h.2 u rfl⟩
  refine .sure s.answers (at_ 9) rfl fun _ _ _ => .gives (at_ 10) rfl fun E r' hE he _ _ => post_ fun u' e _ => ?_
  cases e
  exact ⟨rfl, (s.has.slot_ok hE (x := 0) (o := u) rfl rfl he).1⟩

omit s in
/-- What is in a new Record. -/
theorem field_made {k : Name} {fs : List (Name × Value M)} (f : Name) : M.field (M.alloc σ k fs).2 (M.alloc σ k fs).1 f = (find? f (present fs)).getD .absent := by
  rw [M.laws.fields_eq, show M.fields (M.alloc σ k fs).2 (M.alloc σ k fs).1 = present fs from congrArg Contents.fields ((M.laws.alloc_contents σ k fs _).trans (ite_eq_left rfl))]

omit s in
/-- What the steps know of a TypedArray with its buffer, in numbers. -/
theorem IsSeated.parts {o : Ref} (h : IsSeated P σ o) : ∃ (u : Ref) (start bytes : Nat) (t : M.Str), M.field σ o n%"ViewedArrayBuffer" = .obj u ∧ IsObject σ u ∧ M.field σ u n%"ArrayBufferByteLengthData" = .absent ∧
    M.field σ o n%"ByteOffset" = Prim.nat start ∧ M.field σ u n%"ArrayBufferByteLength" = Prim.nat bytes ∧ bytes ≤ Prim.blockCapacity ∧ M.field σ o n%"TypedArrayName" = .str t ∧ 0 < elementSize P (.str t : Value M) ∧
    (M.field σ o n%"ArrayLength" = .enum n%"auto" ∨ ∃ n : Nat, M.field σ o n%"ArrayLength" = Prim.nat n) := by
  obtain ⟨u, hu, hou, hp, ⟨bytes, hb, hle⟩, _⟩ := h.buffer
  obtain ⟨start, hst⟩ := h.start
  obtain ⟨t, ht, hsz⟩ := h.name
  exact ⟨u, start, bytes, t, hu, hou, hp, hst, hb, hle, ht, hsz, h.length⟩

/-- MakeTypedArrayWithBufferWitnessRecord (§10.4.5.10). -/
theorem makeWitness_returns (hl : PassesOn P H (specs P) n%"MakeTypedArrayWithBufferWitnessRecord") : ReturnsWell P H (specs P) n%"MakeTypedArrayWithBufferWitnessRecord" := by
  refine s.returns (by decide) rfl hl fun ws σ₀ hlen n => ?_
  obtain ⟨v, w, rfl⟩ := two hlen
  have at_ := s.has.fetch (a := n%"MakeTypedArrayWithBufferWitnessRecord") (by decide)
  have post_ {r : Value M} {σ' : M.Store} (h : ∀ o, v = .obj o → IsSeated P σ₀ o → Keeps σ₀ σ' ∧ ∃ x, r = .record x ∧ IsWitness σ' x o) :
      (specs P).post n%"MakeTypedArrayWithBufferWitnessRecord" (initialLocals [v, w] 6) σ₀ r σ' := s.post (a := n%"MakeTypedArrayWithBufferWitnessRecord") (by decide) rfl rfl fun o w' e => h o (List.cons.inj e).1
  by_cases hv : ∃ o, v = .obj o ∧ IsSeated P σ₀ o
  case neg => exact .anything fun _ _ => post_ fun o e h => absurd ⟨o, e, h⟩ hv
  obtain ⟨o, rfl, hs⟩ := hv
  obtain ⟨u, start, bytes, t, hu, hou, hp, hst, hby, _, _, _, _⟩ := hs.parts
  have there : There σ₀ o := there_of_field (f := n%"ViewedArrayBuffer") (by rw [hu]; exact nofun)
  -- the Record that is made
  have done {n : Nat} {b : M.Store} {L : Locals M} {c : Value M} (h0 : local? L 0 = .obj o) (h3 : local? L 3 = c) (hc : c ≠ .absent)
      (h₁ : M.field σ₀ u n%"ArrayBufferData" = .null → c = .enum n%"detached") (h₂ : M.field σ₀ u n%"ArrayBufferData" ≠ .null → c = M.field σ₀ u n%"ArrayBufferByteLength") :
      FineFor P H (specs P) n%"MakeTypedArrayWithBufferWitnessRecord" False (initialLocals [.obj o, w] 6) σ₀ n b 6 L σ₀ := by
    refine .ret (at_ 6) fun E r σ' _ he _ _ => ?_
    have he' : Machine.eval E L (.record n%"TypedArray With Buffer Witness Record" [n%"Object", n%"CachedBufferByteLength"] [.var 0, .var 3]) σ₀ =
        .ok (.record (M.alloc σ₀ n%"TypedArray With Buffer Witness Record" [(n%"Object", .obj o), (n%"CachedBufferByteLength", c)]).1) (M.alloc σ₀ n%"TypedArray With Buffer Witness Record" [(n%"Object", .obj o), (n%"CachedBufferByteLength", c)]).2 :=
      Dates.eval_record (σ := σ₀) (E := E) (L := L) (schema := n%"TypedArray With Buffer Witness Record") (fs := [n%"Object", n%"CachedBufferByteLength"]) rfl
      (vs := [.obj o, c]) (es := [.var 0, .var 3]) (Dates.evalAll_cons (Dates.eval_var h0 nofun) (Dates.evalAll_cons (es := []) (vs := []) (Dates.eval_var h3 hc) rfl))
    rw [he'] at he
    cases he
    have hk := (alloc_keeps (M := M) (σ := σ₀) (k := n%"TypedArray With Buffer Witness Record") (fs := [(n%"Object", .obj o), (n%"CachedBufferByteLength", c)]) rfl).keeps
    have hf : present [(n%"Object", (.obj o : Value M)), (n%"CachedBufferByteLength", c)] = [(n%"Object", .obj o), (n%"CachedBufferByteLength", c)] := by
      have : c.isAbsent = false := by cases c <;> first | rfl | exact absurd rfl hc
      show (n%"Object", _) :: (match c.isAbsent with | true => _ | false => _) = _
      rw [this]; rfl
    refine post_ fun o' e _ => ?_
    cases e
    refine ⟨hk, _, rfl, ⟨(field_made _).trans (by rw [hf]; rfl), fun u' hu' hn => ?_, fun u' hu' hn => ?_⟩⟩
    all_goals
      rw [Properties.kept_field hk there, hu] at hu'; cases hu'
      rw [Properties.kept_field hk hou.there] at hn
      refine (field_made _).trans ((by rw [hf]; rfl : _ = c).trans ?_)
    · exact h₁ hn
    · rw [Properties.kept_field hk hou.there]; exact h₂ hn
  refine .read s.answers (at_ 0) rfl fun E v hE he => ?_
  obtain ⟨rfl, _⟩ := s.has.slot_ok hE (x := 0) (o := o) rfl rfl he
  rw [hu]
  refine s.named (at_ 1) (by decide) rfl rfl rfl rfl (vs := [.obj u]) (fun E => rfl) fun r σ₁ b₁ _ _ h => ?_
  obtain ⟨rfl, hr⟩ : σ₁ = σ₀ ∧ _ := h.elim (fun h => nomatch h.2) fun h => ⟨h.1, h.2 u rfl⟩
  rcases hr with ⟨rfl, hd⟩ | ⟨rfl, hd⟩
  · refine .yes s.answers (at_ 2) (fun _ _ => rfl) (.evals s.answers (at_ 3) (v := .enum n%"detached") (fun _ _ => rfl) (.jump (at_ 4) ?_))
    exact done rfl rfl nofun (fun _ => rfl) fun h => absurd hd h
  · refine .no s.answers (at_ 2) (fun _ _ => rfl) ?_
    refine s.named (at_ 5) (by decide) rfl rfl rfl rfl (vs := [.obj u, w]) (fun E => rfl) fun r σ₂ b₂ _ _ h => ?_
    obtain ⟨rfl, rfl⟩ : σ₂ = σ₁ ∧ _ := h.elim (fun h => nomatch h.2) fun h => h u w rfl hp
    exact done rfl rfl (by rw [hby]; exact nofun) (fun h => absurd h hd) fun _ => rfl

omit s in
/-- Table 67 gives an integer beside the name, where it gives a size. -/
theorem look_size {E : Env M} {t : M.Str} : ∀ {rows : List (Notation.Lit × Notation.Lit)} {v : Value M}, Prim.lookUp E (Machine.sameIn false (.str t)) σ rows = .ok v σ' → 0 < sizeIn t rows → σ' = σ ∧ v = Prim.nat (sizeIn t rows)
  | [], _, h, _ => by cases h
  | (k, w) :: rows, v, h, hs => by
    have h : (match Prim.literal E σ k with
      | .ok k => match isSame (.str t) k with
        | true => match Prim.literal E σ w with
          | .ok v => Prim.pure v σ
          | .error why => .fail why σ
        | false => Prim.lookUp E (Machine.sameIn false (.str t)) σ rows
      | .error why => .fail why σ) = .ok v σ' := h
    unfold sizeIn at hs ⊢
    split at hs
    · cases hs
    · next u n rest e =>
      cases e
      have hk : Prim.literal E σ (.string u : Notation.Lit) = .ok (.str (M.strLit u) : Value M) := rfl
      rw [hk] at h
      have hc : isSame (.str t : Value M) (.str (M.strLit u)) = M.strIs t (M.strLit u) := rfl
      simp only [hc] at h
      cases hb : M.strIs t (M.strLit u) with
      | true =>
        rw [hb] at h
        have h : Res.ok (.math (.int n) : Value M) σ = .ok v σ' := h
        cases h
        refine ⟨rfl, ?_⟩
        show Val.math (.int n) = .math (.int (n.toNat : Int))
        rw [hb] at hs
        rw [Int.toNat_of_nonneg (by have : 0 < n.toNat := hs; omega)]
      | false => rw [hb] at h hs; exact look_size h hs
    · cases hs

/-- TypedArrayElementSize (§23.2.4.5). -/
theorem typedArrayElementSize_returns (hl : PassesOn P H (specs P) n%"TypedArrayElementSize") : ReturnsWell P H (specs P) n%"TypedArrayElementSize" := by
  refine s.returns (by decide) rfl hl fun ws σ₀ hlen n => ?_
  obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 hlen
  have at_ := s.has.fetch (a := n%"TypedArrayElementSize") (by decide)
  have post_ {r : Value M} {σ' : M.Store} (h : ∀ o, v = .obj o → IsSeated P σ₀ o → σ' = σ₀ ∧ r = Prim.nat (elementSize P (M.field σ₀ o n%"TypedArrayName"))) :
      (specs P).post n%"TypedArrayElementSize" (initialLocals [v] 1) σ₀ r σ' := s.post (a := n%"TypedArrayElementSize") (by decide) rfl rfl fun o e => h o (List.cons.inj e).1
  refine .ret (at_ 0) fun E r σ' hE he _ _ => post_ fun o e hs => ?_
  subst e
  obtain ⟨u, start, bytes, t, _, _, _, _, _, _, ht, hsz, _⟩ := hs.parts
  obtain ⟨vs, σ₁, h₁, h₂⟩ := eval_prim_ok he
  have hargs : evalArgs E (initialLocals [.obj o] 1) [.lit (.enum n%"table-the-typedarray-constructors:1:3"), .field (.var 0) n%"TypedArrayName"] σ₀ = .ok [.enum n%"table-the-typedarray-constructors:1:3", .str t] σ₀ :=
    Dates.evalArgs_two rfl (eval_slot_there rfl ht nofun)
  rw [hargs] at h₁; cases h₁
  rw [ht]
  unfold elementSize at hsz ⊢
  have h₂ : (match E.prog.tables.find? n%"table-the-typedarray-constructors:1:3" with | some rows => Prim.lookUp E (Machine.sameIn false (.str t)) σ₀ rows | none => .fail (.unsupported n%"table-the-typedarray-constructors:1:3") σ₀) = .ok r σ' := h₂
  rw [hE] at h₂
  cases hr : P.tables.find? n%"table-the-typedarray-constructors:1:3" with
  | none => rw [hr] at h₂; cases h₂
  | some rows => rw [hr] at h₂ hsz; exact look_size h₂ hsz

omit s in
/-- How many elements there are, when the buffer is there. -/
theorem roomIn_is {o u : Ref} {start bytes : Nat} (hu : M.field σ o n%"ViewedArrayBuffer" = .obj u) (hd : M.field σ u n%"ArrayBufferData" ≠ .null) (hst : M.field σ o n%"ByteOffset" = Prim.nat start)
    (hb : M.field σ u n%"ArrayBufferByteLength" = Prim.nat bytes) : roomIn P σ o = match M.field σ o n%"ArrayLength" with
      | .math (.int (.ofNat n)) => if start + n * elementSize P (M.field σ o n%"TypedArrayName") ≤ bytes then some n else none
      | _ => if start ≤ bytes then some ((bytes - start) / elementSize P (M.field σ o n%"TypedArrayName")) else none := by
  unfold roomIn
  rw [hu]
  simp only
  rw [hst, hb]
  cases hv : M.field σ u n%"ArrayBufferData" <;> first | rfl | exact absurd hv hd

omit s in
theorem roomIn_detached {o u : Ref} (hu : M.field σ o n%"ViewedArrayBuffer" = .obj u) (hd : M.field σ u n%"ArrayBufferData" = .null) : roomIn P σ o = none := by unfold roomIn; rw [hu]; simp only; rw [hd]

/-- IsTypedArrayOutOfBounds (§10.4.5.14). -/
theorem isTypedArrayOutOfBounds_returns (hl : PassesOn P H (specs P) n%"IsTypedArrayOutOfBounds") : ReturnsWell P H (specs P) n%"IsTypedArrayOutOfBounds" := by
  refine s.returns (by decide) rfl hl fun ws σ₀ hlen n => ?_
  obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 hlen
  have at_ := s.has.fetch (a := n%"IsTypedArrayOutOfBounds") (by decide)
  have post_ {r : Value M} {σ' : M.Store} (h : ∀ x o, v = .record x → IsSeated P σ₀ o → IsWitness σ₀ x o → σ' = σ₀ ∧ r = .bool (roomIn P σ₀ o).isNone) :
      (specs P).post n%"IsTypedArrayOutOfBounds" (initialLocals [v] 8) σ₀ r σ' := s.post (a := n%"IsTypedArrayOutOfBounds") (by decide) rfl rfl fun x o e => h x o (List.cons.inj e).1
  by_cases hv : ∃ x o, v = .record x ∧ IsSeated P σ₀ o ∧ IsWitness σ₀ x o
  case neg => exact .anything fun _ _ => post_ fun x o e h h' => absurd ⟨x, o, e, h, h'⟩ hv
  obtain ⟨x, o, rfl, hs, hw⟩ := hv
  -- the object is that of the Record
  have same {o' : Ref} (h : IsWitness σ₀ x o') : o' = o := by have := h.object.symm.trans hw.object; cases this; rfl
  obtain ⟨u, start, bytes, t, hu, hou, hp, hst, hby, _, hname, hsz, hlenF⟩ := hs.parts
  refine .evals s.answers (at_ 0) (v := .obj o) (fun _ _ => Dates.eval_field rfl hw.object nofun) ?_
  refine .read s.answers (at_ 1) rfl fun E c _ hc => ?_
  obtain ⟨rfl, _⟩ := field_ok (d := x) rfl hc
  refine s.named (at_ 2) (by decide) rfl rfl rfl rfl (vs := [.obj u]) (fun E => Dates.evalArgs_one (eval_slot_there rfl hu nofun) rfl) fun r σ₁ b₁ _ _ h => ?_
  obtain ⟨rfl, hr⟩ : σ₁ = σ₀ ∧ _ := h.elim (fun h => nomatch h.2) fun h => ⟨h.1, h.2 u rfl⟩
  rcases hr with ⟨rfl, hd⟩ | ⟨rfl, hd⟩
  · refine .yes s.answers (at_ 3) (fun _ _ => rfl) (.sure s.answers (at_ 4) rfl fun _ _ _ => .gives (at_ 5) rfl fun _ _ _ he _ _ => ?_)
    cases he
    exact post_ fun x' o' e _ h => by cases e; rw [same h, roomIn_detached hu hd]; exact ⟨rfl, rfl⟩
  have hroom := roomIn_is (P := P) hu hd hst hby
  have hcached := (hw.bytes u hu hd).trans hby
  rw [hcached]
  refine .no s.answers (at_ 3) (fun _ _ => rfl) (.sure s.answers (at_ 6) rfl fun _ _ _ => ?_)
  refine .evals s.answers (at_ 7) (v := Prim.nat start) (fun _ _ => eval_slot_there rfl hst nofun) ?_
  -- whether both ends fit
  have ends {n : Nat} {b : M.Store} {K : Locals M} {last : Int} (h2 : local? K 2 = Prim.nat bytes) (h3 : local? K 3 = Prim.nat start) (h4 : local? K 4 = Dates.int last)
      (h : (decide ((bytes : Int) < start) || decide ((bytes : Int) < last)) = (roomIn P σ₁ o).isNone) :
      FineFor P H (specs P) n%"IsTypedArrayOutOfBounds" False (initialLocals [.record x] 8) σ₁ n b 14 K σ₁ := by
    have ht (E : Env M) : test E K (.or [.compare .gt (.var 3) (.var 2), .compare .gt (.var 4) (.var 2)]) σ₁ = .ok (roomIn P σ₁ o).isNone σ₁ := by
      rw [← h]
      have h₁ := Dates.test_compare (M := M) (E := E) (L := K) (σ := σ₁) (e := .var 3) (f := .var 2) (a := start) (b := bytes) .gt (Dates.eval_var h3 nofun) (Dates.eval_var h2 nofun)
      have h₂ := Dates.test_compare (M := M) (E := E) (L := K) (σ := σ₁) (e := .var 4) (f := .var 2) (a := last) (b := bytes) .gt (Dates.eval_var h4 nofun) (Dates.eval_var h2 nofun)
      unfold test testAny
      rw [h₁]
      cases hb : decide ((bytes : Int) < start) with
      | true => simp only; rfl
      | false =>
        simp only
        show testAny E K [_] σ₁ = _
        unfold testAny
        rw [h₂]
        cases decide ((bytes : Int) < last) <;> rfl
    cases hn : (roomIn P σ₁ o).isNone with
    | true => exact .yes s.answers (at_ 14) (fun E _ => by rw [ht, hn]) (.gives (at_ 15) rfl fun _ _ _ he _ _ => by cases he; exact post_ fun x' o' e _ h => by cases e; rw [same h, hn]; exact ⟨rfl, rfl⟩)
    | false => exact .no s.answers (at_ 14) (fun E _ => by rw [ht, hn]) (.gives (at_ 16) rfl fun _ _ _ he _ _ => by cases he; exact post_ fun x' o' e _ h => by cases e; rw [same h, hn]; exact ⟨rfl, rfl⟩)
  rcases hlenF with hauto | ⟨m, hm⟩
  · refine .yes s.answers (at_ 8) (fun E _ => ?_) (.evals s.answers (at_ 9) (v := Prim.nat bytes) (fun _ _ => rfl) (.jump (at_ 10) (ends rfl rfl (last := bytes) rfl ?_)))
    · rw [Dates.test_is (eval_slot_there rfl hauto nofun) rfl]; exact congrArg (Res.ok · σ₁) (Nat.beq_refl _)
    · rw [hroom, hauto]
      by_cases h : start ≤ bytes
      · simp only [ite_eq_left h]; simp; omega
      · simp only [ite_eq_right h]; simp; omega
  · refine .no s.answers (at_ 8) (fun E _ => ?_) ?_
    · rw [Dates.test_is (eval_slot_there rfl hm nofun) rfl]; rfl
    refine s.named (at_ 11) (by decide) rfl rfl rfl rfl (vs := [.obj o]) (fun E => rfl) fun r σ₂ b₂ _ _ h => ?_
    obtain ⟨rfl, rfl⟩ : σ₂ = σ₁ ∧ _ := h.elim (fun h => nomatch h.2) fun h => h o rfl hs
    refine .evals s.answers (at_ 12) (v := Dates.int ((m : Int) * elementSize P (M.field σ₂ o n%"TypedArrayName"))) (fun _ _ => Dates.eval_mul (eval_slot_there rfl hm nofun) rfl) ?_
    refine .evals s.answers (at_ 13) (v := Dates.int ((start : Int) + (m : Int) * elementSize P (M.field σ₂ o n%"TypedArrayName"))) (fun _ _ => Dates.eval_add rfl rfl) (ends rfl rfl rfl ?_)
    rw [hroom, hm]
    show _ = (if start + m * elementSize P (M.field σ₂ o n%"TypedArrayName") ≤ bytes then some m else none).isNone
    generalize elementSize P (M.field σ₂ o n%"TypedArrayName") = k
    have hk : ((m : Int) * (k : Int)) = ((m * k : Nat) : Int) := (Int.natCast_mul _ _).symm
    rw [hk]
    by_cases h : start + m * k ≤ bytes
    · rw [ite_eq_left h]; simp; omega
    · rw [ite_eq_right h]; simp; omega

/-- TypedArrayLength (§10.4.5.13). -/
theorem typedArrayLength_returns (hl : PassesOn P H (specs P) n%"TypedArrayLength") : ReturnsWell P H (specs P) n%"TypedArrayLength" := by
  refine s.returns (by decide) rfl hl fun ws σ₀ hlen n => ?_
  obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 hlen
  have at_ := s.has.fetch (a := n%"TypedArrayLength") (by decide)
  have post_ {r : Value M} {σ' : M.Store} (h : ∀ x o n, v = .record x → IsSeated P σ₀ o → IsWitness σ₀ x o → roomIn P σ₀ o = some n → σ' = σ₀ ∧ r = Prim.nat n) :
      (specs P).post n%"TypedArrayLength" (initialLocals [v] 6) σ₀ r σ' := s.post (a := n%"TypedArrayLength") (by decide) rfl rfl fun x o n e => h x o n (List.cons.inj e).1
  by_cases hv : ∃ x o n, v = .record x ∧ IsSeated P σ₀ o ∧ IsWitness σ₀ x o ∧ roomIn P σ₀ o = some n
  case neg => exact .anything fun _ _ => post_ fun x o n e h h' h'' => absurd ⟨x, o, n, e, h, h', h''⟩ hv
  obtain ⟨x, o, room, rfl, hs, hw, hroom⟩ := hv
  have same {o' : Ref} (h : IsWitness σ₀ x o') : o' = o := by have := h.object.symm.trans hw.object; cases this; rfl
  have post_ {r : Value M} (h : r = Prim.nat room) : (specs P).post n%"TypedArrayLength" (initialLocals [.record x] 6) σ₀ r σ₀ :=
    post_ fun x' o' n' e _ hw' hr => by cases e; rw [same hw', hroom] at hr; cases hr; exact ⟨rfl, h⟩
  obtain ⟨u, start, bytes, t, hu, hou, hp, hst, hby, _, hname, hsz, hlenF⟩ := hs.parts
  have hd : M.field σ₀ u n%"ArrayBufferData" ≠ .null := fun hd => by rw [roomIn_detached hu hd] at hroom; cases hroom
  have hr := hroom
  rw [roomIn_is (P := P) hu hd hst hby] at hr
  refine s.named (at_ 0) (by decide) rfl rfl rfl rfl (vs := [.record x]) (fun E => rfl) fun r σ₁ b₁ _ _ h => ?_
  obtain ⟨rfl, _⟩ : σ₁ = σ₀ ∧ _ := h.elim (fun h => nomatch h.2) fun h => h x o rfl hs hw
  refine .sure s.answers (at_ 1) rfl fun _ _ _ => .evals s.answers (at_ 2) (v := .obj o) (fun _ _ => Dates.eval_field rfl hw.object nofun) ?_
  rcases hlenF with hauto | ⟨m, hm⟩
  · refine .no s.answers (at_ 3) (fun E _ => ?_) ?_
    · show negate (test E _ _ σ₁) = _
      rw [Dates.test_is (eval_slot_there rfl hauto nofun) rfl]; exact congrArg (fun b => Res.ok (!b) σ₁) (Nat.beq_refl _)
    refine s.named (at_ 5) (by decide) rfl rfl rfl rfl (vs := [.obj u]) (fun E => Dates.evalArgs_one (eval_slot_there rfl hu nofun) rfl) fun r σ₂ b₂ _ _ h => ?_
    obtain ⟨rfl, _⟩ : σ₂ = σ₁ ∧ _ := h.elim (fun h => nomatch h.2) fun h => ⟨h.1, h.2 u rfl⟩
    refine .sure s.answers (at_ 6) rfl fun _ _ _ => .evals s.answers (at_ 7) (v := Prim.nat start) (fun _ _ => eval_slot_there rfl hst nofun) ?_
    refine s.named (at_ 8) (by decide) rfl rfl rfl rfl (vs := [.obj o]) (fun E => rfl) fun r σ₃ b₃ _ _ h => ?_
    obtain ⟨rfl, rfl⟩ : σ₃ = σ₂ ∧ _ := h.elim (fun h => nomatch h.2) fun h => h o rfl hs
    refine .evals s.answers (at_ 9) (v := Prim.nat bytes) (fun _ _ => Dates.eval_field rfl ((hw.bytes u hu hd).trans hby) nofun) (.sure s.answers (at_ 10) rfl fun _ _ _ => ?_)
    rw [hauto, hname] at hr
    rw [hname]
    have hsz' : (0 : Int) < (elementSize P (.str t : Value M) : Int) := Int.natCast_pos.2 hsz
    have gives {e : Exp} {K : Locals M} {v : Value M} {n pc : Nat} {b : M.Store} {p : Notation.StepPath} (hf : Machine.fetch P n%"TypedArrayLength" pc = some ⟨p, .ret e⟩) (he : ∀ E : Env M, Machine.eval E K e σ₃ = .ok v σ₃)
        (h : v = Prim.nat room) : FineFor P H (specs P) n%"TypedArrayLength" False (initialLocals [.record x] 6) σ₃ n b pc K σ₃ :=
      .ret hf fun E r σ' _ h' _ _ => by rw [he E] at h'; cases h'; exact post_ h
    refine gives (at_ 11) (v := Dates.int (((bytes : Int) - start) / (elementSize P (.str t : Value M) : Int))) (fun E => Dates.eval_floor hsz' (Dates.eval_sub rfl rfl) rfl) ?_
    by_cases h : start ≤ bytes
    · simp only [ite_eq_left h] at hr
      cases hr
      rw [show Prim.nat ((bytes - start) / elementSize P (.str t : Value M)) = (Dates.int (((bytes - start : Nat) : Int) / (elementSize P (.str t : Value M) : Int)) : Value M) from congrArg (fun i => Val.math (.int i)) (Int.natCast_ediv _ _),
        Int.ofNat_sub h]
    · simp only [ite_eq_right h] at hr; cases hr
  · refine .yes s.answers (at_ 3) (fun E _ => ?_) ?_
    · show negate (test E _ _ σ₁) = _
      rw [Dates.test_is (eval_slot_there rfl hm nofun) rfl]; rfl
    refine .gives (at_ 4) rfl fun E r hE he _ _ => ?_
    obtain ⟨rfl, _⟩ := s.has.slot_ok hE (x := 1) (o := o) rfl rfl he
    rw [hm] at hr ⊢
    have hr : (if start + m * elementSize P (M.field σ₁ o n%"TypedArrayName") ≤ bytes then some m else none) = some room := hr
    split at hr
    · cases hr; exact post_ rfl
    · cases hr

omit s in
/-- A TypedArray with its buffer is one after anything new has come. -/
theorem IsSeated.kept {o : Ref} (h : IsSeated P σ o) (ho : There σ o) (hk : Keeps σ σ') : IsSeated P σ' o ∧ roomIn P σ' o = roomIn P σ o := by
  obtain ⟨u, hu, hou, hb⟩ := h.buffer
  have field (f : Name) := Properties.kept_field hk ho f
  have field' (f : Name) := Properties.kept_field hk hou.there f
  have hou' : IsObject σ' u := (Properties.kept_kind hk hou.there).trans hou
  refine ⟨⟨h.numbers, h.indices, ?_, by rw [field]; exact h.name, by rw [field]; exact h.length, by rw [field]; exact h.start, u, (field _).trans hu, hou', by rw [field']; exact hb.1, by rw [field']; exact hb.2.1, ?_⟩, ?_⟩
  · have := h.typed; unfold IsTyped at this ⊢; simp only [field]; exact this
  · rw [field', field']; exact hb.2.2.imp id fun hb => hb.kinds fun r hr => Properties.kept_kind hk (there_of_kind hr)
  · unfold roomIn; simp only [field, hu, field']

/-- IsValidIntegerIndex (§10.4.5.16): yes for the indices of the elements, and for nothing else. -/
theorem isValidIntegerIndex_returns (hl : PassesOn P H (specs P) n%"IsValidIntegerIndex") : ReturnsWell P H (specs P) n%"IsValidIntegerIndex" := by
  refine s.returns (by decide) rfl hl fun ws σ₀ hlen n => ?_
  obtain ⟨v, c, rfl⟩ := two hlen
  have at_ := s.has.fetch (a := n%"IsValidIntegerIndex") (by decide)
  have post_ {r : Value M} {σ' : M.Store} (h : ∀ o, v = .obj o → IsSeated P σ₀ o → Keeps σ₀ σ' ∧ ((r = .bool true ∧ IsValid P σ₀ o c) ∨ (r = .bool false ∧ ¬IsValid P σ₀ o c))) :
      (specs P).post n%"IsValidIntegerIndex" (initialLocals [v, c] 5) σ₀ r σ' := s.post (a := n%"IsValidIntegerIndex") (by decide) rfl rfl fun o c' e => by cases e; exact h o rfl
  by_cases hv : ∃ o, v = .obj o ∧ IsSeated P σ₀ o
  case neg => exact .anything fun _ _ => post_ fun o e h => absurd ⟨o, e, h⟩ hv
  obtain ⟨o, rfl, hs⟩ := hv
  obtain ⟨u, start, bytes, t, hu, hou, hp, hst, hby, _, hname, hsz, _⟩ := hs.parts
  have there : There σ₀ o := there_of_field (f := n%"ViewedArrayBuffer") (by rw [hu]; exact nofun)
  have no {pc n : Nat} {b σ : M.Store} {L : Locals M} {p : Notation.StepPath} (hf : Machine.fetch P n%"IsValidIntegerIndex" pc = some ⟨p, .ret (.lit (.bool false))⟩) (hk : Keeps σ₀ σ) (h : ¬IsValid P σ₀ o c) :
      FineFor P H (specs P) n%"IsValidIntegerIndex" False (initialLocals [.obj o, c] 5) σ₀ n b pc L σ := .gives hf rfl fun _ _ _ he _ _ => by cases he; exact post_ fun o' e _ => by cases e; exact ⟨hk, .inr ⟨rfl, h⟩⟩
  have none_ (h : indexIn c = none) : ¬IsValid P σ₀ o c := fun ⟨i, hi, _⟩ => by rw [h] at hi; cases hi
  refine s.named (at_ 0) (by decide) rfl rfl rfl rfl (vs := [.obj u]) (fun E => Dates.evalArgs_one (eval_slot_there rfl hu nofun) rfl) fun r σ₁ b₁ _ _ h => ?_
  obtain ⟨rfl, hr⟩ : σ₁ = σ₀ ∧ _ := h.elim (fun h => nomatch h.2) fun h => ⟨h.1, h.2 u rfl⟩
  rcases hr with ⟨rfl, hd⟩ | ⟨rfl, hd⟩
  · refine .yes s.answers (at_ 1) (fun _ _ => rfl) (no (at_ 2) (.refl _) fun ⟨i, _, hi⟩ => ?_)
    rw [show elementsIn P σ₁ o = 0 by unfold elementsIn; rw [roomIn_detached hu hd]; rfl] at hi; cases hi
  refine .no s.answers (at_ 1) (fun _ _ => rfl) ?_
  -- whether the value is an integral Number
  by_cases hx : ∃ x i, c = .num x ∧ Prim.intOfNum x = some i
  case neg =>
    refine .ask s.answers (at_ 3) rfl (fun _ _ _ => no (at_ 4) (.refl _) (none_ ?_)) fun E _ ht => ?_
    · cases c <;> first | rfl | exact Option.eq_none_iff_forall_not_mem.2 fun i hi => hx ⟨_, _, rfl, (indexIn_num hi).2⟩
    · have ht : about (fun v σ => .ok (isA E σ (.kind .integralNumber) v)) (readLocal c σ₁) = .ok true σ₁ := not_ok ht
      exfalso
      cases c with
      | num x =>
        have ht : Res.ok (Prim.intOfNum x).isSome σ₁ = .ok true σ₁ := ht
        injection ht with ht
        exact hx ⟨x, _, rfl, (Option.isSome_iff_exists.1 ht).choose_spec⟩
      | _ => cases ht
  obtain ⟨x, i, rfl, hi⟩ := hx
  refine .no s.answers (at_ 3) (fun E _ => ?_) ?_
  · show Res.ok (!(Prim.intOfNum x).isSome) σ₁ = _
    rw [hi]; rfl
  -- "_index_ is *-0* or _index_ < *-0*"
  have negative {E : Env M} : test E (setLocal (initialLocals [.obj o, .num x] 5) 4 (.bool false)) (.or [.is (.var 1) (.lit (.number .negativeZero)), .compare .lt (.var 1) (.lit (.number .negativeZero))]) σ₁ =
      .ok (M.numIs x M.numNegZero || M.numLt x M.numNegZero) σ₁ := by
    have h₁ : test E (setLocal (initialLocals [.obj o, .num x] 5) 4 (.bool false)) (.is (.var 1) (.lit (.number .negativeZero))) σ₁ = .ok (M.numIs x M.numNegZero) σ₁ := rfl
    have h₂ : test E (setLocal (initialLocals [.obj o, .num x] 5) 4 (.bool false)) (.compare .lt (.var 1) (.lit (.number .negativeZero))) σ₁ = .ok (M.numLt x M.numNegZero) σ₁ := compare_is rfl rfl rfl
    unfold test testAny
    rw [h₁]
    cases M.numIs x M.numNegZero with
    | true => rfl
    | false =>
      show testAny _ _ [_] σ₁ = _
      unfold testAny
      rw [h₂]
      cases M.numLt x M.numNegZero <;> rfl
  rcases index_cases hi with ⟨_, hlt, hn⟩ | ⟨hz, hn⟩ | ⟨j, rfl, hz, hlt, hj, hm⟩
  · exact .yes s.answers (at_ 5) (fun E _ => by rw [negative, hlt, Bool.or_true]) (no (at_ 6) (.refl _) (none_ hn))
  · exact .yes s.answers (at_ 5) (fun E _ => by rw [negative, hz, Bool.true_or]) (no (at_ 6) (.refl _) (none_ hn))
  refine .no s.answers (at_ 5) (fun E _ => by rw [negative, hz, hlt]; rfl) ?_
  -- what has been seen of the object
  refine s.named (at_ 7) (by decide) rfl rfl rfl rfl (vs := [.obj o, .enum n%"unordered"]) (fun E => rfl) fun r σ₂ b₂ _ _ h => ?_
  obtain ⟨hk, w, rfl, hw⟩ : Keeps σ₁ σ₂ ∧ _ := h.elim (fun h => nomatch h.2) fun h => h o _ rfl hs
  obtain ⟨hs₂, hroom⟩ := hs.kept there hk
  refine s.named (at_ 8) (by decide) rfl rfl rfl rfl (vs := [.record w]) (fun E => rfl) fun r σ₃ b₃ _ _ h => ?_
  obtain ⟨rfl, rfl⟩ : σ₃ = σ₂ ∧ _ := h.elim (fun h => nomatch h.2) fun h => h w o rfl hs₂ hw
  rw [hroom]
  cases hr : roomIn P σ₁ o with
  | none =>
    refine .yes s.answers (at_ 9) (fun _ _ => rfl) (no (at_ 10) hk fun ⟨i, _, hi⟩ => ?_)
    rw [show elementsIn P σ₁ o = 0 by unfold elementsIn; rw [hr]; rfl] at hi; cases hi
  | some room =>
    refine .no s.answers (at_ 9) (fun _ _ => rfl) ?_
    refine s.named (at_ 11) (by decide) rfl rfl rfl rfl (vs := [.record w]) (fun E => rfl) fun r σ₄ b₄ _ _ h => ?_
    obtain ⟨rfl, rfl⟩ : σ₄ = σ₃ ∧ _ := h.elim (fun h => nomatch h.2) fun h => h w o room rfl hs₂ hw (hroom.trans hr)
    have hel : elementsIn P σ₁ o = room := by unfold elementsIn; rw [hr]; rfl
    have index {L : Locals M} {E : Env M} (h1 : local? L 1 = .num x) : Machine.eval E L (.prim .toMath [.var 1]) σ₄ = .ok (Dates.int j) σ₄ := by
      show runPrim .toMath E (prependTo (local? L 1) (.ok [] σ₄)) = _
      rw [h1]
      show Prim.defined (M.numMath x) σ₄ = _
      rw [hm]; rfl
    by_cases hlt : j < room
    · refine .no s.answers (at_ 12) (fun E _ => ?_) (.gives (at_ 14) rfl fun _ _ _ he _ _ => ?_)
      · rw [Dates.test_compare (a := j) (b := room) .ge (index rfl) rfl]; exact congrArg (Res.ok · σ₄) (decide_eq_false (by omega))
      · cases he
        exact post_ fun o' e _ => by cases e; exact ⟨hk, .inl ⟨rfl, j, hj, by rw [hel]; exact hlt⟩⟩
    · refine .yes s.answers (at_ 12) (fun E _ => ?_) (no (at_ 13) hk fun ⟨i, hi', hi⟩ => ?_)
      · rw [Dates.test_compare (a := j) (b := room) .ge (index rfl) rfl]; exact congrArg (Res.ok · σ₄) (decide_eq_true (by omega))
      · rw [hj] at hi'; cases hi'; rw [hel] at hi; exact hlt hi

/-! ## The value of an element -/

omit s in
/-- A primitive that gives a Number or a BigInt, if it gives anything. -/
theorem amount_of {p : Notation.Prim} {es : List Exp} {v : Value M} (hp : p = .numberOf ∨ p = .toBigInt ∨ p = .toNumber) (h : Machine.eval E L (.prim p es) σ = .ok v σ') : IsAmount v := by
  obtain ⟨vs, σ₁, _, h⟩ := eval_prim_ok h
  rcases hp with rfl | rfl | rfl
  · replace h : Prim.numberOf E vs σ₁ = .ok v σ' := h
    unfold Prim.numberOf at h
    split at h
    · cases h; exact .inl ⟨_, rfl⟩
    · cases h
  · replace h : Prim.toBigInt E vs σ₁ = .ok v σ' := h
    unfold Prim.toBigInt at h
    split at h
    · unfold Prim.bigOf at h
      split at h
      · cases h; exact .inr ⟨_, rfl⟩
      · cases h
    · cases h
    · cases h
  · replace h : Prim.toNumber E vs σ₁ = .ok v σ' := h
    unfold Prim.toNumber at h
    split at h
    · cases h; exact .inl ⟨_, rfl⟩
    · unfold Prim.nearestToReal at h
      split at h
      · cases h; exact .inl ⟨_, rfl⟩
      · split at h
        · cases h; exact .inl ⟨_, rfl⟩
        · cases h
      · cases h
    · cases h

omit s in
theorem amount_number {x : Notation.NumberLit} {v : Value M} (h : Machine.eval E L (.lit (.number x)) σ = .ok v σ') : IsAmount v := by
  cases x with
  | infinity neg => cases neg <;> (cases h; exact .inl ⟨_, rfl⟩)
  | _ => cases h; exact .inl ⟨_, rfl⟩

omit s in
/-- What a line of RawBytesToNumeric returns. -/
def returnsAmount : Instr → Bool
  | .ret (.lit (.number _)) | .ret (.prim .numberOf _) | .ret (.prim .toBigInt _) | .ret (.prim .toNumber _) => true
  | .ret _ | .returnIfAbrupt .. => false
  | _ => true

/-- RawBytesToNumeric (§25.1.3.14): whatever the bytes are. -/
theorem rawBytesToNumeric_returns (_ : PassesOn P H (specs P) n%"RawBytesToNumeric") : ReturnsWell P H (specs P) n%"RawBytesToNumeric" := by
  have hq := s.has.def? (a := n%"RawBytesToNumeric") (by decide) rfl
  have post_ {L₀ : Locals M} {σ₀ : M.Store} {v : Value M} {σ' : M.Store} (h : IsAmount v) : (specs P).post n%"RawBytesToNumeric" L₀ σ₀ v σ' :=
    ⟨fun _ _ _ _ _ => h, fun e => absurd e (by decide), fun e => absurd e (by decide)⟩
  have code {pc : Nat} {p : Notation.StepPath} {i : Instr} (h : Machine.fetch P n%"RawBytesToNumeric" pc = some ⟨p, i⟩) : returnsAmount i = true := by
    have := everyLine_at (t := fun _ i => returnsAmount i) (n := 0) (by rfl) (fetch_line hq h); exact this
  refine ⟨fun _ _ hi he => post_ ?_, fun _ _ hi _ _ => nomatch code hi⟩
  have hc := code hi
  unfold returnsAmount at hc
  split at hc
  · next x e =>
    cases e
    exact amount_number he
  · next e => cases e; exact amount_of (.inl rfl) he
  · next e => cases e; exact amount_of (.inr (.inl rfl)) he
  · next e => cases e; exact amount_of (.inr (.inr rfl)) he
  · cases hc
  · cases hc
  · next h _ => exact (h _ rfl).elim

omit s in
/-- What an algorithm returns that is known of each local that it returns. -/
theorem raw_said {E : Env M} {vs : List (Value M)} {v : Value M} (s : Setting M P H) (h : Comes P H (specs P) E (.alg n%"RawBytesToNumeric") vs σ v σ') : IsAmount v := by
  rcases h.said s.checked (s.has.def? (a := n%"RawBytesToNumeric") (by decide) rfl) with ⟨_, h⟩ | ⟨_, _, h⟩
  · cases h
  · exact h

/-- GetValueFromBuffer (§25.1.3.16), whatever it reads, and whoever writes there at the same time. -/
theorem getValueFromBuffer_returns (hl : PassesOn P H (specs P) n%"GetValueFromBuffer") : ReturnsWell P H (specs P) n%"GetValueFromBuffer" := by
  refine s.returns (by decide) rfl hl fun ws σ₀ hlen n => ?_
  have at_ := s.has.fetch (a := n%"GetValueFromBuffer") (by decide)
  have post_ {v : Value M} {σ' : M.Store} (h : IsAmount v) : (specs P).post n%"GetValueFromBuffer" (initialLocals ws 12) σ₀ v σ' := s.post (a := n%"GetValueFromBuffer") (by decide) rfl hlen h
  have size : (initialLocals ws 12).size = 12 := by rcases ws with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩ <;> first | rfl | cases hlen
  have quiet (g : AlgId) (hg : asksNothing g = true) : ∀ g', Callee.alg g = .alg g' → asksNothing g' = true := fun g' e => by cases e; exact hg
  -- the last call says what comes
  have last {n : Nat} {b : M.Store} {L : Locals M} {σ : M.Store} (hL : L.size = 12) : FineFor P H (specs P) n%"GetValueFromBuffer" False (initialLocals ws 12) σ₀ n b 15 L σ := by
    refine .calls s.answers s.host s.checked s.fit (at_ 15) (by decide) False.elim fun E vs σ₁ v σ' b' _ _ _ _ hc => .gives (at_ 16) rfl fun E r _ he _ _ => ?_
    obtain ⟨rfl, _⟩ := eval_var_ok he
    rw [local?_same v (by rw [hL]; decide)]; exact post_ (raw_said s hc)
  have bytes {n : Nat} {b : M.Store} {L : Locals M} {σ : M.Store} (hL : L.size = 12) : FineFor P H (specs P) n%"GetValueFromBuffer" False (initialLocals ws 12) σ₀ n b 11 L σ := by
    refine .assert s.answers (at_ 11) fun _ _ _ _ => .branch s.answers (at_ 12) (fun _ _ _ _ => .eval s.answers (at_ 13) fun _ _ _ _ _ => .eval s.answers (at_ 14) fun _ _ _ _ _ => last ?_) fun _ _ _ _ => last hL
    simp only [size_setLocal]; exact hL
  refine s.call (at_ 0) (quiet _ rfl) fun _ _ _ _ => .assert s.answers (at_ 1) fun _ _ _ _ => .assert s.answers (at_ 2) fun _ _ _ _ => .eval s.answers (at_ 3) fun _ _ _ _ _ => .eval s.answers (at_ 4) fun _ _ _ _ _ => ?_
  refine s.call (at_ 5) (quiet _ rfl) fun _ _ _ _ => .branch s.answers (at_ 6) (fun _ _ _ _ => ?_) fun _ _ _ _ => .eval s.answers (at_ 10) fun _ _ _ _ _ => bytes ?_
  · refine .assert s.answers (at_ 7) fun _ _ _ _ => s.call (at_ 8) (quiet _ rfl) fun _ _ _ _ => .jump (at_ 9) (bytes ?_)
    simp only [size_setLocal]; exact size
  · simp only [size_setLocal]; exact size

/-- TypedArrayGetElement (§10.4.5.17): a value for the index of an element, and *undefined* for everything else. -/
theorem typedArrayGetElement_returns (hl : PassesOn P H (specs P) n%"TypedArrayGetElement") : ReturnsWell P H (specs P) n%"TypedArrayGetElement" := by
  refine s.returns (by decide) rfl hl fun ws σ₀ hlen n => ?_
  obtain ⟨v, c, rfl⟩ := two hlen
  have at_ := s.has.fetch (a := n%"TypedArrayGetElement") (by decide)
  have post_ {r : Value M} {σ' : M.Store} (h : ∀ o, v = .obj o → IsSeated P σ₀ o → (IsValid P σ₀ o c ∧ IsAmount r) ∨ (¬IsValid P σ₀ o c ∧ r = .undefined ∧ Keeps σ₀ σ')) :
      (specs P).post n%"TypedArrayGetElement" (initialLocals [v, c] 7) σ₀ r σ' := s.post (a := n%"TypedArrayGetElement") (by decide) rfl rfl fun o c' e => by cases e; exact h o rfl
  by_cases hv : ∃ o, v = .obj o ∧ IsSeated P σ₀ o
  case neg => exact .anything fun _ _ => post_ fun o e h => absurd ⟨o, e, h⟩ hv
  obtain ⟨o, rfl, hs⟩ := hv
  refine s.named (at_ 0) (by decide) rfl rfl rfl rfl (vs := [.obj o, c]) (fun E => rfl) fun r σ₁ b₁ _ _ h => ?_
  obtain ⟨hk, hr⟩ : Keeps σ₀ σ₁ ∧ _ := h.elim (fun h => nomatch h.2) fun h => h o c rfl hs
  rcases hr with ⟨rfl, hval⟩ | ⟨rfl, hval⟩
  · refine .no s.answers (at_ 1) (fun _ _ => rfl) (.eval s.answers (at_ 3) fun _ _ _ _ _ => s.call (at_ 4) (fun g e => by cases e; rfl) fun _ _ _ _ => .eval s.answers (at_ 5) fun _ _ _ _ _ => ?_)
    refine s.call (at_ 6) (fun g e => by cases e; rfl) fun _ _ _ _ => ?_
    refine .calls s.answers s.host s.checked s.fit (at_ 7) (by decide) False.elim fun E vs σ₂ v σ' b' _ _ _ _ hc => .gives (at_ 8) rfl fun E r _ he _ _ => ?_
    obtain ⟨rfl, _⟩ := eval_var_ok he
    refine post_ fun o' e _ => by
      cases e
      rcases hc.said s.checked (s.has.def? (a := n%"GetValueFromBuffer") (by decide) rfl) with ⟨_, h⟩ | ⟨_, _, h⟩
      · cases h
      · exact .inl ⟨hval, h⟩
  · exact .yes s.answers (at_ 1) (fun _ _ => rfl) (.gives (at_ 2) rfl fun _ _ _ he _ _ => by cases he; exact post_ fun o' e _ => by cases e; exact .inr ⟨hval, rfl, hk⟩)

end

end EcmaEngine.Invariants
