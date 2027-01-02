import EcmaEngine.Arrays

/-!
# Buffers and their blocks (§6.2.9, §25.1, §25.2)

How many elements a TypedArray has is what its buffer says, so four algorithms have to see to what the invariants rest on there (`SlotsAt`, `IsOwnBlock`): AllocateArrayBuffer and
AllocateSharedArrayBuffer give an object its bytes that has none yet, for OrdinaryCreateFromConstructor has just made it (`IsRaw`). DetachArrayBuffer takes them away. `ArrayBuffer.prototype.resize`
gives a buffer others only when that has [[ArrayBufferMaxByteLength]], so the length of no other one changes.

What a program does in between is none of their business: making a block writes events to Lists (§29), and nothing that is there gets another field or property (`Rests`).
-/

namespace EcmaEngine.Invariants

open Ecma Ecma.Machine EcmaEngine.ShortcutCorrect EcmaEngine.Additions KernelTest

-- the names of the prototypes are long Strings
set_option exponentiation.threshold 1000

variable {M : Model} {H : HostOps M} {P : Machine.Program} {a : AlgId} {L₀ L L' : Locals M} {σ₀ b b' σ σ₁ σ₂ σ' : M.Store} {pc pc' n m : Nat} {E : Env M}

/-! ## Steps that leave everything else as it is -/

/-- A write to a List or a block changes no field and no property of anything. -/
theorem setElems_rests (σ : M.Store) (r : Ref) (vs : List (Value M)) : Rests σ (M.setElems σ r vs) := by
  by_cases hk : M.kind σ r = none
  · have h := (M.laws.written_nowhere σ r hk).2.1 vs
    exact .of_keeps fun s _ => h s
  · have h := M.laws.setElems_eq σ r vs hk
    have same {α : Type} (f : Contents M.toSorts → α) (hf : f { M.contents σ r with elems := vs } = f (M.contents σ r)) (s : Ref) : f (M.contents (M.setElems σ r vs) s) = f (M.contents σ s) := by
      rw [h s]; split
      · next e => subst e; exact hf
      · rfl
    exact ⟨fun s _ => same Contents.kind rfl s, fun s _ f => by rw [M.laws.fields_eq, M.laws.fields_eq]; exact congrArg (fun fs => (find? f fs).getD .absent) (same Contents.fields rfl s), fun s _ k => congrFun (same Contents.prop rfl s) k⟩

theorem push_rests (σ : M.Store) (r : Ref) (v : Value M) : Rests σ (M.push σ r v) := by
  by_cases hk : M.kind σ r = none
  · have h := (M.laws.written_nowhere σ r hk).2.2.2.2.1 v
    exact .of_keeps fun s _ => h s
  · have h := M.laws.push_eq σ r v hk
    have same {α : Type} (f : Contents M.toSorts → α) (hf : f { M.contents σ r with elems := M.elems σ r ++ [v] } = f (M.contents σ r)) (s : Ref) : f (M.contents (M.push σ r v) s) = f (M.contents σ s) := by
      rw [h s]; split
      · next e => subst e; exact hf
      · rfl
    exact ⟨fun s _ => same Contents.kind rfl s, fun s _ f => by rw [M.laws.fields_eq, M.laws.fields_eq]; exact congrArg (fun fs => (find? f fs).getD .absent) (same Contents.fields rfl s), fun s _ k => congrFun (same Contents.prop rfl s) k⟩

/-- An instruction that leaves everything as it is, but for Lists that get elements: it calculates, calls one that does no more, or puts something into a List or zeros into a block. -/
def isResting (resting : List AlgId) : Instr → Bool
  | .eval .. | .branch .. | .assert _ | .jump _ | .loop _ | .next .. | .mustBeNormal .. | .ret _ => true
  | .call _ (.alg g) _ => resting.any (Nat.beq g)
  | .act .append _ | .act .zeroBytes _ => true
  | _ => false

section
variable (s : Setting M P H)
include s

/-- What an algorithm returns whose every instruction is one of these: everything that was there is what it was. -/
theorem Setting.rests {g : AlgId} {q : Proc} {resting : List AlgId} (hg : g ∈ writing ++ keeping) (hq : Es2026.def? g = some (.proc q)) (hs : says P (M := M) g = fun _ σ _ σ' => Rests σ σ')
    (code : everyLine (fun _ i => isResting resting i) 0 q.code.toList = true) (calls : ∀ g' ∈ resting, says P (M := M) g' = fun _ σ _ σ' => Rests σ σ')
    (known : ∀ g' ∈ resting, g' ∈ writing ++ keeping ∧ asksNothing g' = true ∧ ∃ q', Es2026.def? g' = some (.proc q') ∧ q'.params.all (· == .required) = true ∧ q'.onLimit ≠ .throws)
    (h₁ : g ≠ n%"MakeBasicObject") (h₂ : g ≠ n%"ToPropertyDescriptor") (hl : PassesOn P H (specs P) g) : ReturnsWell P H (specs P) g := by
  refine s.returns hg hq hl fun ws σ₀ hlen n => ?_
  have hq' := s.has.def? hg hq
  have post_ {v : Value M} {σ' : M.Store} (h : Rests σ₀ σ') : (specs P).post g (initialLocals ws q.size) σ₀ v σ' := s.post hg hq hlen (by rw [hs]; exact h) h₁ h₂
  have all : ∀ n b pc L σ, Rests σ₀ σ → FineFor P H (specs P) g False (initialLocals ws q.size) σ₀ n b pc L σ := by
    intro n
    induction n with
    | zero => exact fun _ _ _ _ _ => trivial
    | succ n ih =>
      intro b pc L σ hr
      have grown {σ' : M.Store} (hg : Grows σ σ') : Rests σ₀ σ' := hr.trans (.of_keeps hg.keeps)
      -- the instruction that is there, or none
      cases hf : Machine.fetch P g pc with
      | none => exact fun _ _ p i h => by rw [hf] at h; cases h
      | some l =>
        obtain ⟨p, i⟩ := l
        have hi : isResting resting i = true := by have := everyLine_at (t := fun _ i => isResting resting i) code (fetch_line (q := { q with shortcut := none }) hq' hf); exact this
        cases i with
        | eval d e => exact .step hf rfl nofun nofun fun hl pc' L' σ' ⟨E, hE, v, he, e₁, e₂⟩ => ⟨False.elim, by subst e₁ e₂; exact ih _ _ _ _ (grown (grows_ok (eval_adds s.answers _ _ _ _) he))⟩
        | branch t skip =>
          exact .step hf rfl nofun nofun fun hl pc' L' σ' ⟨E, hE, e₂, h⟩ => ⟨False.elim, by
            subst e₂; rcases h with ⟨ht, rfl⟩ | ⟨ht, rfl⟩ <;> exact ih _ _ _ _ (grown (grows_ok (test_adds s.answers _ _ _ _) ht))⟩
        | assert t => exact .step hf rfl nofun nofun fun hl pc' L' σ' ⟨E, hE, ht, e₁, e₂⟩ => ⟨False.elim, by subst e₁ e₂; exact ih _ _ _ _ (grown (grows_ok (test_adds s.answers _ _ _ _) ht))⟩
        | jump skip => exact .step hf rfl nofun nofun fun hl pc' L' σ' ⟨E, hE, e₁, e₂, e₃⟩ => ⟨False.elim, by subst e₁ e₂ e₃; exact ih _ _ _ _ hr⟩
        | loop back => exact .step hf rfl nofun nofun fun hl pc' L' σ' ⟨E, hE, e₁, e₂, e₃⟩ => ⟨False.elim, by subst e₁ e₂ e₃; exact ih _ _ _ _ hr⟩
        | next x r skip => exact .step hf rfl nofun nofun fun hl pc' L' σ' ⟨E, hE, e₃, _⟩ => ⟨False.elim, by subst e₃; exact ih _ _ _ _ hr⟩
        | mustBeNormal d e => exact .step hf rfl nofun nofun fun hl pc' L' σ' ⟨E, hE, v, w, he, e₁, e₂⟩ => ⟨False.elim, by subst e₁ e₂; exact ih _ _ _ _ (grown (grows_ok (eval_adds s.answers _ _ _ _) he))⟩
        | ret e => exact .ret hf fun E v σ' _ he _ _ => post_ (grown (grows_ok (eval_adds s.answers _ _ _ _) he))
        | act x args =>
          refine .step hf (by cases x <;> first | rfl | cases hi) nofun (fun args e => by cases e; cases hi) fun hl pc' L' σ' ⟨E, hE, vs, σ₁, cx, cx', he, hr', e₁, e₂⟩ => ⟨False.elim, ?_⟩
          subst e₁ e₂
          have h₀ := grown (grows_ok (evalArgs_adds s.answers _ _ _ _) he)
          refine ih _ _ _ _ (h₀.trans ?_)
          cases x <;> first | cases hi | skip
          · replace hr' : Act.append E vs σ₁ cx = .ok σ' cx' := hr'
            unfold Act.append at hr'
            split at hr'
            · cases hr'; exact push_rests _ _ _
            · cases hr'
          · replace hr' : Act.zeroBytes E vs σ₁ cx = .ok σ' cx' := hr'
            unfold Act.zeroBytes at hr'
            split at hr'
            · cases hr'; exact setElems_rests _ _ _
            · cases hr'
        | call d f args =>
          cases f with
          | alg g' =>
            obtain ⟨g'', hm, e⟩ := List.any_eq_true.1 (show resting.any (Nat.beq g') = true from hi)
            obtain rfl := Nat.eq_of_beq_eq_true e
            obtain ⟨hk, hn, q', hq', hp, ht⟩ := known _ hm
            have hq'' := s.has.def? hk hq'
            refine .calls_step s.answers s.host s.checked s.fit hf (by intro e; injection e with e; subst e; cases hn) (fun h => h.elim) fun E vs σ₁ v σ' b' hE he _ _ _ hc => ?_
            have h₀ := grown (grows_ok (evalArgs_adds s.answers _ _ _ _) he)
            refine ih _ _ _ _ (h₀.trans ?_)
            -- it takes its arguments as they are
            rcases hc with ⟨q₁, L₁, σ₂, hb, _, hg₁⟩ | ⟨t, ht', hd⟩ | ⟨w, hm⟩
            · obtain ⟨rfl, us, hbi, rfl⟩ := canBegin_alg hq'' hb
              obtain ⟨rfl, rfl⟩ := bind_exact hp hbi
              rw [s.checked.ids _ _ hq''] at hg₁
              rcases hg₁ with ⟨_, q₂, hq₂, ht'⟩ | hpost
              · rw [hq''] at hq₂; cases hq₂; exact absurd ht' ht
              · have h := hpost.1.1 _ us hq'' (bindArgs_length hbi) rfl
                rw [calls _ hm] at h; exact h
            · cases ht'; rw [hq''] at hd; cases hd
            · cases hm
          | _ => cases hi
        | _ => cases hi
  exact all n _ _ _ _ (.refl _)

/-- AgentSignifier (§9.6.1) only reads, and CreateSharedByteDataBlock (§6.2.9.2) makes a block and an event for each of its bytes. -/
theorem agentSignifier_returns (hl : PassesOn P H (specs P) n%"AgentSignifier") : ReturnsWell P H (specs P) n%"AgentSignifier" :=
  s.rests (resting := []) (by decide) rfl rfl (by rfl) nofun nofun (by decide) (by decide) hl

theorem createSharedByteDataBlock_returns (hl : PassesOn P H (specs P) n%"CreateSharedByteDataBlock") : ReturnsWell P H (specs P) n%"CreateSharedByteDataBlock" :=
  s.rests (resting := [n%"AgentSignifier"]) (by decide) rfl rfl (by rfl) (fun g hg => by obtain rfl := List.mem_singleton.1 hg; rfl)
    (fun g hg => by obtain rfl := List.mem_singleton.1 hg; exact ⟨by decide, rfl, _, rfl, rfl, by decide⟩) (by decide) (by decide) hl

omit s in
/-- A throw that is written out is no normal completion. -/
theorem thrown {full : Prop} {schema : Name} {fs : List Name} {t : Name} {es : List Exp} {p : Notation.StepPath} (hf : Machine.fetch P a pc = some ⟨p, .ret (.record schema (n%"Type" :: fs) (.lit (.enum t) :: es))⟩)
    (hs : Nat.beq schema n%"Completion Record" = true) (ht : t ≠ n%"normal") (h : ∀ (v : Value M) σ', (∀ x y, v ≠ .completion n%"normal" x y) → (specs P).post a L₀ σ₀ v σ') :
    FineFor P H (specs P) a full L₀ σ₀ n b pc L σ :=
  .ret hf fun E v σ' _ he _ _ => h v σ' fun x y e => by
    obtain ⟨u, w, rfl⟩ := completion_record_ok hs he
    injection e with e _ _; exact ht e

/-- CreateByteDataBlock (§6.2.9.1). -/
theorem createByteDataBlock_returns (hl : PassesOn P H (specs P) n%"CreateByteDataBlock") : ReturnsWell P H (specs P) n%"CreateByteDataBlock" := by
  refine s.returns (by decide) rfl hl fun ws σ₀ hlen n => ?_
  obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 hlen
  have at_ := s.has.fetch (a := n%"CreateByteDataBlock") (by decide)
  have post_ {r : Value M} {σ' : M.Store} (h : normally makesBlock [v] σ₀ r σ') : (specs P).post n%"CreateByteDataBlock" (initialLocals [v] 2) σ₀ r σ' := s.post (a := n%"CreateByteDataBlock") (by decide) rfl rfl h
  have thrown_ (r : Value M) (σ' : M.Store) (h : ∀ x y, r ≠ .completion n%"normal" x y) : (specs P).post n%"CreateByteDataBlock" (initialLocals [v] 2) σ₀ r σ' := post_ fun x y e => absurd e (h x y)
  refine .branch s.answers (at_ 0) (fun _ _ _ _ => thrown (at_ 1) rfl (by decide) thrown_) fun _ σ₁ _ ht => ?_
  have h₁ : Rests σ₀ σ₁ := .of_keeps (grows_ok (test_adds s.answers _ _ _ _) ht).keeps
  refine .branch s.answers (at_ 2) (fun _ _ _ _ => thrown (at_ 3) rfl (by decide) thrown_) fun _ σ₂ _ ht => ?_
  have h₂ := h₁.trans (.of_keeps (grows_ok (test_adds s.answers _ _ _ _) ht).keeps)
  refine .eval s.answers (at_ 4) fun E r σ₃ _ he => ?_
  -- a block that is made has room
  obtain ⟨hsmall, hown, h₃⟩ : IsSmall v ∧ (∃ x, r = .record x ∧ M.kind σ₃ x = some n%"Data Block") ∧ Rests σ₂ σ₃ := by
    have h₃ : Rests σ₂ σ₃ := .of_keeps (grows_ok (eval_adds s.answers _ _ _ _) he).keeps
    have he : Prim.newBlock n%"Data Block" [v] σ₂ = .ok r σ₃ := (show runPrim .newDataBlock E (prependTo v (.ok [] σ₂)) = .ok r σ₃ from he)
    clear ‹Machine.eval _ _ _ _ = _›
    unfold Prim.newBlock at he
    split at he
    · next m e =>
      cases e
      split at he
      · next hb =>
        split at he
        next x σ₄ ha =>
        cases he
        refine ⟨⟨m, rfl, Nat.le_of_ble_eq_true hb⟩, ⟨x, rfl, ?_⟩, h₃⟩
        have hk : M.kind σ₄ x = some n%"Data Block" := by have := (alloc_fresh ha).2; exact this
        rw [(setElems_rests σ₄ x _).kind x (there_of_kind (by rw [hk]; exact nofun))]; exact hk
      · cases he
    · cases he
  obtain ⟨x, rfl, hk⟩ := hown
  refine .acts s.answers (at_ 5) nofun nofun (vs := [.record x]) (fun E => rfl) fun E cx σ₅ cx' hr _ => ⟨False.elim, ?_⟩
  have h₅ : Rests σ₃ σ₅ := by
    replace hr : Acted.ok (M.setElems σ₃ x (List.replicate (M.length σ₃ x) (Prim.nat 0))) cx = .ok σ₅ cx' := hr
    cases hr; exact setElems_rests _ _ _
  refine .gives (at_ 6) rfl fun _ r _ he _ _ => post_ fun w y e m hm => ?_
  subst e
  cases hm
  have he : toCompletion (.ok (.record x) σ₅) = .ok (.completion n%"normal" w y) σ₅ := he
  cases he
  exact ⟨((h₂.trans h₃).trans h₅), hsmall, .inr ⟨x, rfl, (h₅.kind x (there_of_kind (by rw [hk]; exact nofun))).trans hk⟩⟩

/-- RequireInternalSlot (§10.1.16). -/
theorem requireInternalSlot_returns (hl : PassesOn P H (specs P) n%"RequireInternalSlot") : ReturnsWell P H (specs P) n%"RequireInternalSlot" := by
  refine s.returns (by decide) rfl hl fun ws σ₀ hlen n => ?_
  obtain ⟨v, w, rfl⟩ := two hlen
  have at_ := s.has.fetch (a := n%"RequireInternalSlot") (by decide)
  have post_ {r : Value M} {σ' : M.Store} (h : normally requires [v, w] σ₀ r σ') : (specs P).post n%"RequireInternalSlot" (initialLocals [v, w] 2) σ₀ r σ' := s.post (a := n%"RequireInternalSlot") (by decide) rfl rfl h
  have thrown_ (r : Value M) (σ' : M.Store) (h : ∀ x y, r ≠ .completion n%"normal" x y) : (specs P).post n%"RequireInternalSlot" (initialLocals [v, w] 2) σ₀ r σ' := post_ fun x y e => absurd e (h x y)
  refine .ask s.answers (at_ 0) rfl (fun _ _ _ => thrown (at_ 1) rfl (by decide) thrown_) fun _ _ _ => ?_
  refine .ask s.answers (at_ 2) rfl (fun _ _ _ => thrown (at_ 3) rfl (by decide) thrown_) fun E _ h => ?_
  refine .gives (at_ 4) rfl fun _ _ _ _ _ _ => post_ fun _ _ _ v' f e => ?_
  cases e
  have h := not_ok h
  cases v with
  | obj o => exact ⟨o, rfl, by injection (show Res.ok (isThere (M.field σ₀ o f)) σ₀ = .ok true σ₀ from h)⟩
  | _ => cases h

/-- OrdinaryObjectCreate (§10.1.12): what MakeBasicObject makes, with a prototype. -/
theorem ordinaryObjectCreate_returns (hl : PassesOn P H (specs P) n%"OrdinaryObjectCreate") : ReturnsWell P H (specs P) n%"OrdinaryObjectCreate" := by
  refine s.returns (by decide) rfl hl fun ws σ₀ hlen n => ?_
  have at_ := s.has.fetch (a := n%"OrdinaryObjectCreate") (by decide)
  obtain ⟨v, w, rfl⟩ := two hlen
  have post_ {r : Value M} {σ' : M.Store} (h : ∃ o, r = .obj o ∧ IsRaw σ' o) : (specs P).post n%"OrdinaryObjectCreate" (initialLocals [v, w] 5) σ₀ r σ' := s.post (a := n%"OrdinaryObjectCreate") (by decide) rfl rfl h
  have rest {n : Nat} {b : M.Store} {L : Locals M} {σ : M.Store} (hL : 3 < L.size) : FineFor P H (specs P) n%"OrdinaryObjectCreate" False (initialLocals [v, w] 5) σ₀ n b 3 L σ := by
    refine .calls_part s.checked s.fit (at_ 3) ⟨_, s.has.def? (by decide) rfl⟩ fun E vs σ₁ q L₁ σ₂ r σ' b' _ _ _ hg => ?_
    have raw : r = .absent ∨ ∃ o, r = .obj o ∧ IsRaw σ' o := by
      rcases hg with ⟨_, ht⟩ | h
      · exact absurd ht s.checked.quick.1
      · exact (h.1.2.1 rfl).2
    refine .put s.answers (at_ 4) fun E u x σ₃ _ he _ => ⟨False.elim, ?_⟩
    refine .ret (at_ 5) fun _ r' _ _ he' _ _ => post_ ?_
    have he' : readLocal (local? (setLocal L 3 r) 3) (M.setField σ₃ x n%"Prototype" u) = .ok r' _ := he'
    rw [local?_same r hL] at he'
    have hk : Keeps σ' σ₃ := by rcases he with he | ⟨he, _⟩ <;> exact (grows_ok (evalAll_adds s.answers _ _ _ _) he).keeps
    rcases raw with rfl | ⟨o, rfl, raw⟩
    · cases he'
    · cases he'; exact ⟨o, rfl, (raw.keeps hk).put _ _ (by decide)⟩
  refine .eval s.answers (at_ 0) fun _ _ _ _ _ => .branch s.answers (at_ 1) (fun _ _ _ _ => .eval s.answers (at_ 2) fun _ _ _ _ _ => rest ?_) fun _ _ _ _ => rest ?_ <;> simp only [size_setLocal] <;> exact Nat.le_of_ble_eq_true rfl

omit s in
/-- What is known of an algorithm by its name, whatever it gets and wherever it begins. -/
theorem Comes.said {g : AlgId} {q : Proc} {vs : List (Value M)} {v : Value M} (hc : Checked P) (hq : P.def? g = some (.proc q)) (h : Comes P H (specs P) E (.alg g) vs σ v σ') :
    (IsLimit v ∧ q.onLimit = .throws) ∨ ∃ us σ₂, says P g us σ₂ v σ' := by
  rcases h with ⟨q₁, L₁, σ₂, hb, _, hg⟩ | ⟨t, ht, hd⟩ | ⟨w, hm⟩
  · obtain ⟨rfl, us, hbi, rfl⟩ := canBegin_alg hq hb
    rw [hc.ids _ _ hq] at hg
    rcases hg with ⟨hlim, q₂, hq₂, ht⟩ | hpost
    · rw [hq] at hq₂; cases hq₂; exact .inl ⟨hlim, ht⟩
    · exact .inr ⟨us, σ₂, hpost.1.1 _ us hq (bindArgs_length hbi) rfl⟩
  · cases ht; rw [hq] at hd; cases hd
  · cases hm

/-- OrdinaryCreateFromConstructor (§10.1.13). -/
theorem ordinaryCreateFromConstructor_returns (hl : PassesOn P H (specs P) n%"OrdinaryCreateFromConstructor") : ReturnsWell P H (specs P) n%"OrdinaryCreateFromConstructor" := by
  refine s.returns (by decide) rfl hl fun ws σ₀ hlen n => ?_
  have at_ := s.has.fetch (a := n%"OrdinaryCreateFromConstructor") (by decide)
  have post_ {r : Value M} {σ' : M.Store} (h : normally givesRaw ws σ₀ r σ') : (specs P).post n%"OrdinaryCreateFromConstructor" (initialLocals ws 6) σ₀ r σ' := s.post (a := n%"OrdinaryCreateFromConstructor") (by decide) rfl hlen h
  have rest {n : Nat} {b : M.Store} {L : Locals M} {σ : M.Store} (hL : 5 < L.size) : FineFor P H (specs P) n%"OrdinaryCreateFromConstructor" False (initialLocals ws 6) σ₀ n b 7 L σ := by
    refine .calls s.answers s.host s.checked s.fit (at_ 7) (by decide) False.elim fun E vs σ₁ r σ' b' hE he _ _ hc => ?_
    obtain ⟨o, rfl, raw⟩ : ∃ o, r = .obj o ∧ IsRaw σ' o := by
      rcases hc.said s.checked (s.has.def? (a := n%"OrdinaryObjectCreate") (by decide) rfl) with ⟨_, h⟩ | ⟨_, _, h⟩
      · cases h
      · exact h
    refine .gives (at_ 8) rfl fun _ r' _ he' _ _ => post_ fun w x e => ?_
    subst e
    rcases completion_ok he' (local?_same _ hL) with ⟨_, _, _, _, h⟩ | ⟨h, _⟩
    · cases h
    · injection h with _ h _; exact ⟨o, h, raw⟩
  have size : (initialLocals ws 6).size = 6 := by rcases ws with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;> first | rfl | cases hlen
  refine .assert s.answers (at_ 0) fun _ _ _ _ => s.call (at_ 1) (fun g e => by cases e; rfl) fun _ _ _ _ => ?_
  refine .ria s.answers (at_ 2) (fun _ _ _ _ _ _ => ?_) fun _ t _ _ _ _ _ ht => .inr (post_ fun _ _ e => by injection e with e _ _; exact absurd e ht)
  refine .branch s.answers (at_ 3) (fun _ _ _ _ => .eval s.answers (at_ 4) fun _ _ _ _ _ => .jump (at_ 5) (rest ?_)) fun _ _ _ _ => .eval s.answers (at_ 6) fun _ _ _ _ _ => rest ?_ <;>
    (simp only [size_setLocal, size]; decide)

omit s in
theorem three {vs : List (Value M)} (h : vs.length = 3) : ∃ u v w, vs = [u, v, w] := by
  rcases vs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;> first | exact ⟨_, _, _, rfl⟩ | cases h

omit s in
/-- What has a field is of some kind. -/
theorem there_kind {o : Ref} {f : Name} (h : M.field σ o f ≠ .absent) : M.kind σ o ≠ none := fun hk => h (field_nowhere hk)

/-! ## The slots for how long a buffer is -/

omit s in
/-- A write to one of these slots: one that an object hasn't got doesn't come, a buffer that can't be resized keeps its bytes or loses them, and a length that a block can have stays one. -/
theorem setBuffer_stays {o : Ref} {f : Name} {v : Value M} (hf : isBuffering f = true) (h : IsObject σ o →
    (f = n%"ArrayBufferMaxByteLength" ∨ f = n%"ArrayBufferByteLengthData" → (M.field σ o f = .absent ↔ v = .absent)) ∧
    (M.field σ o n%"ArrayBufferMaxByteLength" = .absent → IsMath (M.field σ o n%"ArrayBufferByteLength") →
      (f = n%"ArrayBufferData" ∧ v = .null) ∨ (f = n%"ArrayBufferByteLength" ∧ M.field σ o n%"ArrayBufferData" = .null ∧ IsMath v) ∨ f = n%"ArrayBufferMaxByteLength" ∨ f = n%"ArrayBufferByteLengthData") ∧
    (f = n%"ArrayBufferByteLength" → IsSmall (M.field σ o f) → IsSmall v) ∧ (f = n%"ArrayBufferData" → IsOwnBlock σ (M.field σ o f) → IsOwnBlock σ v)) : Stays P σ (M.setField σ o f v) := by
  refine setSlot_stays (.inr hf) fun ho => ?_
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h ho
  refine ⟨⟨fun u _ g hg => ite_eq_right fun e => ?_, ?_, fun e => ?_, fun hm hn => ?_, fun hs => ?_⟩, fun hb => ?_⟩
  · subst e; rw [buffer_no_seat g hf] at hg; cases hg
  · by_cases e : n%"ArrayBufferMaxByteLength" = f
    · subst e; rw [ite_eq_left rfl]; exact h₁ (.inl rfl)
    · rw [ite_eq_right e]
  · by_cases e' : n%"ArrayBufferByteLengthData" = f
    · subst e'; rw [ite_eq_left rfl]; exact (h₁ (.inr rfl)).1 e
    · rw [ite_eq_right e']; exact e
  · rcases h₂ hm hn with ⟨rfl, rfl⟩ | ⟨rfl, hd, hv⟩ | rfl | rfl
    · exact .inr ⟨ite_eq_left rfl, by rw [ite_eq_right (by decide)]; exact hn⟩
    · exact .inr ⟨(ite_eq_right (by decide)).trans hd, by rw [ite_eq_left rfl]; exact hv⟩
    · exact .inl ⟨ite_eq_right (by decide), ite_eq_right (by decide)⟩
    · exact .inl ⟨ite_eq_right (by decide), ite_eq_right (by decide)⟩
  · by_cases e : n%"ArrayBufferByteLength" = f
    · subst e; rw [ite_eq_left rfl]; exact h₃ rfl hs
    · rw [ite_eq_right e]; exact hs
  · by_cases e : n%"ArrayBufferData" = f
    · subst e; rw [ite_eq_left rfl]; exact h₄ rfl hb
    · rw [ite_eq_right e]; exact hb

omit s in
/-- A write to a slot of the object that a local has, of a value that is only read. -/
theorem FineFor.writes {S : Specs M} {full : Prop} {p : Notation.StepPath} {x : Nat} {f : Name} {e : Exp} (ha : Answers M) (hf : Machine.fetch P a pc = some ⟨p, .setField (.var x) f e⟩) (he : makesNothing e = true)
    (next : ∀ E v o, E.prog = P → Machine.eval E L e σ = .ok v σ → (local? L x = .record o ∨ local? L x = .obj o ∧ M.field σ o f ≠ .absent) → S.later b σ →
      (full → S.later b (M.setField σ o f v)) ∧ FineFor P H S a full L₀ σ₀ n b (pc + 1) L (M.setField σ o f v)) : FineFor P H S a full L₀ σ₀ n b pc L σ := by
  refine .put ha hf fun E v z σ₁ hE h hl => ?_
  have read {w v : Value M} (h : evalAll E L [.var x, e] σ = .ok [w, v] σ₁) : local? L x = w ∧ Machine.eval E L e σ = .ok v σ ∧ σ₁ = σ := by
    obtain ⟨w', σ₂, ws, h₁, h₂, e'⟩ := evalAll_cons_ok h
    obtain ⟨v', σ₃, ws', h₃, h₄, rfl⟩ := evalAll_cons_ok h₂
    obtain ⟨rfl, rfl⟩ := evalAll_nil_ok h₄
    cases e'
    obtain ⟨e₁, rfl⟩ := eval_var_ok h₁
    obtain rfl := eval_same he h₃
    exact ⟨e₁, h₃, rfl⟩
  rcases h with h | ⟨h, ht⟩
  · obtain ⟨e₁, h₃, rfl⟩ := read h; exact next E v z hE h₃ (.inl e₁) hl
  · obtain ⟨e₁, h₃, rfl⟩ := read h; exact next E v z hE h₃ (.inr ⟨e₁, fun e => by rw [e] at ht; cases ht⟩) hl

omit s in
/-- The same of a local that has an object, and the value of another one. -/
theorem FineFor.stores {S : Specs M} {full : Prop} {p : Notation.StepPath} {x y : Nat} {f : Name} {o : Ref} {v : Value M} (ha : Answers M) (hf : Machine.fetch P a pc = some ⟨p, .setField (.var x) f (.var y)⟩)
    (hx : local? L x = .obj o) (hy : local? L y = v) (next : M.field σ o f ≠ .absent → v ≠ .absent → S.later b σ →
      (full → S.later b (M.setField σ o f v)) ∧ FineFor P H S a full L₀ σ₀ n b (pc + 1) L (M.setField σ o f v)) : FineFor P H S a full L₀ σ₀ n b pc L σ :=
  .writes ha hf rfl fun E w z _ he h hl => by
    obtain ⟨rfl, _⟩ := eval_var_ok he
    subst hy
    rcases h with h | ⟨h, ht⟩
    · rw [hx] at h; cases h
    · rw [hx] at h; cases h
      refine next ht (fun e => ?_) hl
      have he : readLocal (local? L y) σ = .ok (local? L y) σ := he
      rw [e] at he; cases he

/-- What an algorithm passes on that asks for nothing, when its steps do so for every list of arguments. -/
theorem Setting.passing {g : AlgId} {q : Proc} (hg : g ∈ writing ++ keeping) (hq : Es2026.def? g = some (.proc q)) (h₁ : g ≠ n%"MakeBasicObject")
    (h : ∀ (ws : List (Value M)) σ₀, ws.length = q.params.length → ∀ n, FineFor P H (specs P) g True (initialLocals ws q.size) σ₀ n σ₀ 0 (initialLocals ws q.size) σ₀) : PassesOn P H (specs (M := M) P) g :=
  .of_fine s.answers s.plain h₁ fun L₀ σ₀ hpre n => by
    obtain ⟨ws, hl', rfl⟩ := begins_steps (s.has.def? hg hq) hpre.1
    exact h ws σ₀ hl' n

/-- Any call of these algorithms passes on what it has to, for they ask for nothing. -/
theorem Setting.goes {full : Prop} {p : Notation.StepPath} {d : Nat} {g : AlgId} {args : List Exp} (hf : Machine.fetch P a pc = some ⟨p, .call d (.alg g) args⟩) (hn : asksNothing g = true)
    (next : ∀ E vs σ₁ v σ' b', evalArgs E L args σ = .ok vs σ₁ → Grows σ σ₁ → Stays P σ₁ σ' → Comes P H (specs P) E (.alg g) vs σ₁ v σ' → FineFor P H (specs P) a full L₀ σ₀ n b' (pc + 1) (setLocal L d v) σ') :
    FineFor P H (specs P) a full L₀ σ₀ n b pc L σ :=
  .calls s.answers s.host s.checked s.fit hf (by intro e; injection e with e; subst e; cases hn) (fun _ E vs σ₁ q L₁ σ₂ hE _ hb => hb.free s.host s.checked s.fit hE fun g' e => by injection e with e; subst e; exact hn)
    fun E vs σ₁ v σ' b' _ he _ h₁ hc => next E vs σ₁ v σ' b' he (grows_ok (evalArgs_adds s.answers _ _ _ _) he) h₁ hc

omit s in
/-- A return of an algorithm of which nothing is known. -/
theorem nothing_known {g : AlgId} {v : Value M} (hs : says P (M := M) g = fun _ _ _ _ => True) (h₁ : g ≠ n%"MakeBasicObject") (h₂ : g ≠ n%"ToPropertyDescriptor") : (specs P).post g L₀ σ₀ v σ' :=
  post_leaves hs ⟨fun e => absurd e h₁, fun e => absurd e h₂⟩

/-- DetachArrayBuffer (§25.1.3.5): the bytes go, and with them the length. -/
theorem detachArrayBuffer_passes : PassesOn P H (specs (M := M) P) n%"DetachArrayBuffer" := by
  refine s.passing (by decide) rfl (by decide) fun ws σ₀ hlen n => ?_
  have at_ := s.has.fetch (a := n%"DetachArrayBuffer") (by decide)
  have any {v : Value M} {σ' : M.Store} {L₀ : Locals M} : (specs P).post n%"DetachArrayBuffer" L₀ σ₀ v σ' := nothing_known rfl (by decide) (by decide)
  refine s.call (at_ 0) (fun g e => by cases e; rfl) fun _ _ _ _ => .assert s.answers (at_ 1) fun _ _ _ _ => ?_
  have rest {n : Nat} {b : M.Store} {L : Locals M} {σ : M.Store} : FineFor P H (specs P) n%"DetachArrayBuffer" True (initialLocals ws 3) σ₀ n b 4 L σ := by
    refine .branch s.answers (at_ 4) (fun _ _ _ _ => .ret (at_ 5) fun _ _ _ _ _ _ _ => any) fun _ σ₁ _ _ => ?_
    refine .writes s.answers (at_ 6) rfl fun E v x _ he hx hl => ?_
    cases he
    have h₁ : Stays P σ₁ (M.setField σ₁ x n%"ArrayBufferData" .null) :=
      setBuffer_stays (by decide) fun _ => ⟨fun h => absurd h (by decide), fun _ _ => .inl ⟨rfl, rfl⟩, fun h => absurd h (by decide), fun _ _ => .inl rfl⟩
    refine ⟨fun _ => Stays.trans hl h₁, .writes s.answers (at_ 7) rfl fun E v y _ he hy hl' => ?_⟩
    cases he
    -- it is the same object, which has no bytes any more
    obtain rfl : y = x := by rcases hx with hx | ⟨hx, _⟩ <;> rcases hy with hy | ⟨hy, _⟩ <;> (rw [hx] at hy; cases hy) <;> rfl
    refine ⟨fun _ => Stays.trans hl' (setBuffer_stays (by decide) fun ho => ⟨fun h => absurd h (by decide), fun _ _ => .inr (.inl ⟨rfl, ?_, _, rfl⟩), fun _ _ => ⟨0, rfl, Nat.zero_le _⟩, fun h => absurd h (by decide)⟩), ?_⟩
    · have hk : M.kind σ₁ y ≠ none := fun hk => by
        have := (M.laws.written_nowhere σ₁ y hk).1 n%"ArrayBufferData" .null y
        rw [show M.kind σ₁ y = some n%"Object" from (congrArg Contents.kind this).symm.trans ho] at hk; cases hk
      rw [field_set, ite_eq_left ⟨rfl, rfl, hk⟩]
    · exact .ret (at_ 8) fun _ _ _ _ _ _ _ => any
  exact .branch s.answers (at_ 2) (fun _ _ _ _ => .eval s.answers (at_ 3) fun _ _ _ _ _ => rest) fun _ _ _ _ => rest

omit s in
/-- A raw object stays one while nothing that is there gets another field, and a write to one of its slots is no business of the invariants. -/
theorem IsRaw.rests {o : Ref} (h : IsRaw σ o) (hr : Rests σ σ') : IsRaw σ' o :=
  ⟨by rw [hr.kind o (there_of_kind h.there)]; exact h.there, fun f hf => by rw [hr.field o (there_of_kind h.there)]; exact h.slots f hf⟩

omit s in
theorem raw_stays {o : Ref} {f : Name} {v : Value M} (h : IsRaw σ o) (hf : isBuffering f = true) (there : M.field σ o f ≠ .absent) (hv : v ≠ .absent) : Stays P σ (M.setField σ o f v) := by
  have blank {g : Name} (hg : isBuffering g = true) {q : Value M → Prop} (h₁ : ¬q .undefined) (h₂ : ¬q .absent) : ¬q (M.field σ o g) := by rcases h.slots g hg with e | e <;> rw [e] <;> assumption
  refine setBuffer_stays hf fun _ => ⟨fun _ => ⟨fun e => absurd e there, fun e => absurd e hv⟩, fun _ hm => absurd hm (blank (by decide) (fun ⟨_, e⟩ => nomatch e) fun ⟨_, e⟩ => nomatch e), fun e hs => ?_, fun e hb => ?_⟩
  · subst e; exact absurd hs (blank (by decide) (fun ⟨_, e, _⟩ => nomatch e) fun ⟨_, e, _⟩ => nomatch e)
  · subst e; exact absurd hb (blank (by decide) (fun h => h.elim nofun fun ⟨_, e, _⟩ => nomatch e) fun h => h.elim nofun fun ⟨_, e, _⟩ => nomatch e)

omit s in
/-- What an object has after a write to another field of it. -/
theorem field_other {o : Ref} {f g : Name} {v : Value M} (h : g ≠ f) : M.field (M.setField σ o f v) o g = M.field σ o g := by rw [field_set, ite_eq_right fun e => h e.2.1]

omit s in
theorem field_same {o : Ref} {f : Name} {v : Value M} (h : M.kind σ o ≠ none) : M.field (M.setField σ o f v) o f = v := by rw [field_set, ite_eq_left ⟨rfl, rfl, h⟩]

omit s in
/-- The bytes of a raw object come first, and then it still has no length. -/
theorem IsRaw.length {o : Ref} {v w : Value M} (h : IsRaw σ o) : Stays P (M.setField σ o n%"ArrayBufferData" v) (M.setField (M.setField σ o n%"ArrayBufferData" v) o n%"ArrayBufferByteLength" w) := by
  have blank {q : Value M → Prop} (h₁ : ¬q .undefined) (h₂ : ¬q .absent) : ¬q (M.field (M.setField σ o n%"ArrayBufferData" v) o n%"ArrayBufferByteLength") := by
    rw [field_other (by decide)]; rcases h.slots n%"ArrayBufferByteLength" (by decide) with e | e <;> rw [e] <;> assumption
  exact setBuffer_stays (by decide) fun _ => ⟨fun h => absurd h (by decide), fun _ hm => absurd hm (blank (fun ⟨_, e⟩ => nomatch e) fun ⟨_, e⟩ => nomatch e),
    fun _ hs => absurd hs (blank (fun ⟨_, e, _⟩ => nomatch e) fun ⟨_, e, _⟩ => nomatch e), fun h => absurd h (by decide)⟩

omit s in
theorem append_stays {vs : List (Value M)} {cx cx' : List Ref} (h : Act.run .append E vs σ cx = .ok σ' cx') : Stays P σ σ' := by
  replace h : Act.append E vs σ cx = .ok σ' cx' := h
  unfold Act.append at h
  split at h
  · cases h; exact push_stays _ _ _
  · cases h

/-- AllocateArrayBuffer (§25.1.3.1). -/
theorem allocateArrayBuffer_passes : PassesOn P H (specs (M := M) P) n%"AllocateArrayBuffer" := by
  refine s.passing (by decide) rfl (by decide) fun ws σ₀ hlen n => ?_
  obtain ⟨c, len, max, rfl⟩ := three hlen
  have at_ := s.has.fetch (a := n%"AllocateArrayBuffer") (by decide)
  have any {v : Value M} {σ' : M.Store} {L₀ : Locals M} : (specs P).post n%"AllocateArrayBuffer" L₀ σ₀ v σ' := nothing_known rfl (by decide) (by decide)
  -- from the call that makes the object on, with the lists of slots and whether the buffer can be resized
  have rest {n : Nat} {b : M.Store} {L : Locals M} {σ : M.Store} {x y : Value M} (hL : L = setLocal (setLocal (initialLocals [c, len, max] 8) 3 x) 4 y) :
      FineFor P H (specs P) n%"AllocateArrayBuffer" True (initialLocals [c, len, max] 8) σ₀ n b 9 L σ := by
    subst hL
    refine s.goes (at_ 9) rfl fun E vs σ₁ r σ₂ b₂ _ _ _ hc => ?_
    refine .unwrap s.answers (at_ 10) (v := r) rfl (fun w t e => ?_) fun _ _ _ _ _ => .inr any
    subst e
    obtain ⟨o, rfl, raw⟩ : ∃ o, w = .obj o ∧ IsRaw σ₂ o := by
      rcases hc.said s.checked (s.has.def? (a := n%"OrdinaryCreateFromConstructor") (by decide) rfl) with ⟨h, _⟩ | ⟨us, σ₃, h⟩
      · exact absurd rfl (not_limit h)
      · exact h w t rfl
    refine s.named (at_ 11) (by decide) rfl rfl rfl rfl (vs := [len]) (fun E => rfl) fun r σ₃ b₃ _ _ h => ?_
    refine .unwrap s.answers (at_ 12) (v := r) rfl (fun u t' e => ?_) fun _ _ _ _ _ => .inr any
    subst e
    obtain ⟨hr, hsmall, hown⟩ : Rests σ₂ σ₃ ∧ IsSmall len ∧ IsOwnBlock σ₃ u := h.elim (fun h => absurd rfl (not_limit h.1)) fun h => h u t' rfl len rfl
    have raw := raw.rests hr
    -- the bytes, and how many there are
    refine .stores s.answers (at_ 13) (o := o) (v := u) rfl rfl fun h₁ h₂ hl => ⟨fun _ => Stays.trans hl (raw_stays raw (by decide) h₁ h₂), ?_⟩
    refine .stores s.answers (at_ 14) (o := o) (v := len) rfl rfl fun _ _ hl' => ⟨fun _ => Stays.trans hl' raw.length, ?_⟩
    refine .ask s.answers (at_ 15) rfl (fun _ _ _ => ?_) fun _ _ _ => .ret (at_ 19) fun _ _ _ _ _ _ _ => any
    refine .branch s.answers (at_ 16) (fun _ _ _ _ => .ret (at_ 17) fun _ _ _ _ _ _ _ => any) fun _ σ₄ _ ht' => ?_
    have hk := (grows_ok (test_adds s.answers _ _ _ _) ht').keeps
    refine .stores s.answers (at_ 18) (o := o) (v := max) rfl rfl fun h₁ h₂ hl => ⟨fun _ => Stays.trans hl ?_, .ret (at_ 19) fun _ _ _ _ _ _ _ => any⟩
    -- the slot is there, so this buffer can be resized
    refine setBuffer_stays (by decide) fun _ => ⟨fun _ => ⟨fun e => absurd e h₁, fun e => absurd e h₂⟩, fun e => absurd e h₁, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  refine .eval s.answers (at_ 0) fun _ x _ _ _ => .branch s.answers (at_ 1) (fun _ _ _ _ => .evals s.answers (at_ 2) (v := .bool true) (fun _ _ => rfl) (.jump (at_ 3) ?_)) fun _ _ _ _ =>
    .evals s.answers (at_ 4) (v := .bool false) (fun _ _ => rfl) ?_ <;>
    refine .branch s.answers (at_ 5) (fun _ _ _ _ => .branch s.answers (at_ 6) (fun _ _ _ _ => .ret (at_ 7) fun _ _ _ _ _ _ _ => any) fun _ _ _ _ => ?_) fun _ _ _ _ => rest rfl <;>
    exact .act s.answers (at_ 8) nofun nofun fun E vs σ₁ cx σ₂ cx' _ _ hr hl => ⟨fun _ => Stays.trans hl (append_stays hr), rest rfl⟩

/-- AllocateSharedArrayBuffer (§25.2.2.1). One that can grow has a slot for that, so the length of no other one changes. -/
theorem allocateSharedArrayBuffer_passes : PassesOn P H (specs (M := M) P) n%"AllocateSharedArrayBuffer" := by
  refine s.passing (by decide) rfl (by decide) fun ws σ₀ hlen n => ?_
  obtain ⟨c, len, max, rfl⟩ := three hlen
  have at_ := s.has.fetch (a := n%"AllocateSharedArrayBuffer") (by decide)
  have any {v : Value M} {σ' : M.Store} {L₀ : Locals M} : (specs P).post n%"AllocateSharedArrayBuffer" L₀ σ₀ v σ' := nothing_known rfl (by decide) (by decide)
  have rest {n : Nat} {b : M.Store} {L : Locals M} {σ : M.Store} {x y : Value M} (hL : L = setLocal (setLocal (initialLocals [c, len, max] 10) 3 x) 4 y) :
      FineFor P H (specs P) n%"AllocateSharedArrayBuffer" True (initialLocals [c, len, max] 10) σ₀ n b 12 L σ := by
    subst hL
    refine s.goes (at_ 12) rfl fun E vs σ₁ r σ₂ b₂ _ _ _ hc => ?_
    refine .unwrap s.answers (at_ 13) (v := r) rfl (fun w t e => ?_) fun _ _ _ _ _ => .inr any
    subst e
    obtain ⟨o, rfl, raw⟩ : ∃ o, w = .obj o ∧ IsRaw σ₂ o := by
      rcases hc.said s.checked (s.has.def? (a := n%"OrdinaryCreateFromConstructor") (by decide) rfl) with ⟨h, _⟩ | ⟨us, σ₃, h⟩
      · exact absurd rfl (not_limit h)
      · exact h w t rfl
    -- the block, whichever length it gets
    have block {n : Nat} {b : M.Store} {K : Locals M} {m : Value M} (hK : K = setLocal (setLocal (setLocal (setLocal (setLocal (initialLocals [c, len, max] 10) 3 x) 4 y) 9 (.completion n%"normal" (.obj o) t)) 5 (.obj o)) 6 m) :
        FineFor P H (specs P) n%"AllocateSharedArrayBuffer" True (initialLocals [c, len, max] 10) σ₀ n b 18 K σ₂ := by
      subst hK
      refine s.goes (at_ 18) rfl fun E vs σ₃ r σ₄ b₄ he hg _ hc => ?_
      refine .unwrap s.answers (at_ 19) (v := r) rfl (fun u t' e => ?_) fun _ _ _ _ _ => .inr any
      subst e
      have hr : Rests σ₂ σ₄ := by
        rcases hc with ⟨q₁, L₁, σ₅, hb, _, hg₁⟩ | ⟨t, ht', hd⟩ | ⟨w, hm⟩
        · have hq := s.has.def? (a := n%"CreateSharedByteDataBlock") (by decide) rfl
          obtain ⟨rfl, us, hbi, rfl⟩ := canBegin_alg hq hb
          have hg₂ := grows_ok (bindArgs_adds _ _ _) hbi
          rw [s.checked.ids _ _ hq] at hg₁
          rcases hg₁ with ⟨h, _⟩ | hpost
          · exact absurd rfl (not_limit h)
          · exact ((Rests.of_keeps hg.keeps).trans (.of_keeps hg₂.keeps)).trans (show Rests σ₅ σ₄ from hpost.1.1 _ us hq (bindArgs_length hbi) rfl)
        · cases ht'; rw [s.has.def? (a := n%"CreateSharedByteDataBlock") (by decide) rfl] at hd; cases hd
        · cases hm
      have raw := raw.rests hr
      refine .stores s.answers (at_ 20) (o := o) (v := u) rfl rfl fun h₁ h₂ hl => ⟨fun _ => Stays.trans hl (raw_stays raw (by decide) h₁ h₂), ?_⟩
      refine .ask s.answers (at_ 21) rfl (fun _ _ _ => ?_) fun _ _ _ => ?_
      · -- a buffer that can grow
        refine .assert s.answers (at_ 22) fun _ σ₅ _ _ => s.goes (at_ 23) rfl fun _ _ _ r σ₆ _ _ _ _ _ => ?_
        refine .unwrap s.answers (at_ 24) (v := r) rfl (fun u' t'' e => ?_) fun _ _ _ _ _ => .inr any
        refine s.goes (at_ 25) rfl fun _ _ _ r' σ₇ _ _ _ _ _ => ?_
        have slot {f : Name} {v : Value M} {σ : M.Store} (hf : f = n%"ArrayBufferMaxByteLength" ∨ f = n%"ArrayBufferByteLengthData") (h₁ : M.field σ o f ≠ .absent) (h₂ : v ≠ .absent) : Stays P σ (M.setField σ o f v) := by
          refine setBuffer_stays (by rcases hf with rfl | rfl <;> decide) fun _ => ⟨fun _ => ⟨fun e => absurd e h₁, fun e => absurd e h₂⟩, fun _ _ => ?_, fun e => ?_, fun e => ?_⟩
          · rcases hf with rfl | rfl
            · exact .inr (.inr (.inl rfl))
            · exact .inr (.inr (.inr rfl))
          · rcases hf with rfl | rfl <;> exact absurd e (by decide)
          · rcases hf with rfl | rfl <;> exact absurd e (by decide)
        refine .stores s.answers (at_ 26) (o := o) (v := u') rfl rfl fun h₁ h₂ hl => ⟨fun _ => Stays.trans hl (slot (.inr rfl) h₁ h₂), ?_⟩
        refine .stores s.answers (at_ 27) (o := o) (v := max) rfl rfl fun h₁ h₂ hl => ⟨fun _ => Stays.trans hl (slot (.inl rfl) h₁ h₂), .jump (at_ 28) (.ret (at_ 30) fun _ _ _ _ _ _ _ => any)⟩
      · exact .stores s.answers (at_ 29) (o := o) (v := len) rfl rfl fun _ _ hl' => ⟨fun _ => Stays.trans hl' raw.length, .ret (at_ 30) fun _ _ _ _ _ _ _ => any⟩
    refine .ask s.answers (at_ 14) rfl (fun _ _ _ => .eval s.answers (at_ 15) fun E m σ₃ _ he => ?_) fun _ _ _ => .eval s.answers (at_ 17) fun E m σ₃ _ he => ?_
    · obtain rfl := eval_same rfl he; exact .jump (at_ 16) (block rfl)
    · obtain rfl := eval_same rfl he; exact block rfl
  have grown {n : Nat} {b : M.Store} {σ : M.Store} {x y : Value M} (pc : Nat) (hp : pc = 9 ∨ pc = 11) :
      FineFor P H (specs P) n%"AllocateSharedArrayBuffer" True (initialLocals [c, len, max] 10) σ₀ n b pc (setLocal (setLocal (initialLocals [c, len, max] 10) 3 x) 4 y) σ := by
    rcases hp with rfl | rfl
    · exact .act s.answers (at_ 9) nofun nofun fun E vs σ₁ cx σ₂ cx' _ _ hr hl => ⟨fun _ => Stays.trans hl (append_stays hr), .jump (at_ 10) (rest rfl)⟩
    · exact .act s.answers (at_ 11) nofun nofun fun E vs σ₁ cx σ₂ cx' _ _ hr hl => ⟨fun _ => Stays.trans hl (append_stays hr), rest rfl⟩
  refine .eval s.answers (at_ 0) fun _ x _ _ _ => .branch s.answers (at_ 1) (fun _ _ _ _ => .evals s.answers (at_ 2) (v := .bool true) (fun _ _ => rfl) (.jump (at_ 3) ?_)) fun _ _ _ _ =>
    .evals s.answers (at_ 4) (v := .bool false) (fun _ _ => rfl) ?_ <;>
    refine .branch s.answers (at_ 5) (fun _ _ _ _ => .branch s.answers (at_ 6) (fun _ _ _ _ => .ret (at_ 7) fun _ _ _ _ _ _ _ => any) fun _ _ _ _ => ?_) fun _ _ _ _ => grown 11 (.inr rfl) <;>
    exact .act s.answers (at_ 8) nofun nofun fun E vs σ₁ cx σ₂ cx' _ _ hr hl => ⟨fun _ => Stays.trans hl (append_stays hr), grown 9 (.inl rfl)⟩

/-- `ArrayBuffer.prototype.resize` (§25.1.6.6), from CreateByteDataBlock on: the buffer gets another block, and a length that a block has. -/
theorem resize_writes {o : Ref} {m : Value M} (slot : ∀ {σ : M.Store}, Stays P σ₀ σ → IsObject σ o → M.field σ o n%"ArrayBufferMaxByteLength" ≠ .absent) (hs : Stays P σ₀ σ) (hL : L.size = 10) (h3 : local? L 3 = .obj o)
    (h4 : local? L 4 = m) : FineFor P H (specs P) n%"%ArrayBuffer.prototype.resize%" True L₀ σ₀ n b 18 L σ := by
  have at_ := s.has.fetch (a := n%"%ArrayBuffer.prototype.resize%") (by decide)
  have any {v : Value M} {σ' : M.Store} {L₀ : Locals M} : (specs P).post n%"%ArrayBuffer.prototype.resize%" L₀ σ₀ v σ' := nothing_known rfl (by decide) (by decide)
  refine s.named (at_ 18) (by decide) rfl rfl rfl rfl (vs := [m]) (fun E => (args_are [4]).trans (by rw [List.map, List.map, h4])) fun r₂ σ₇ b₇ _ h₇ h => ?_
  refine .unwrap s.answers (at_ 19) (v := r₂) (local?_same _ (by rw [hL]; decide)) (fun block t₂ e₂ => ?_) fun _ _ _ _ _ => .inr any
  subst e₂
  obtain ⟨_, hsmall, hown⟩ : Rests σ σ₇ ∧ IsSmall m ∧ IsOwnBlock σ₇ block := h.elim (fun h => absurd rfl (not_limit h.1)) fun h => h block t₂ rfl m rfl
  refine .eval s.answers (at_ 20) fun _ few σ₈ _ he => ?_
  have h₈ : Stays P σ₇ σ₈ := .of_grows (grows_ok (eval_adds s.answers _ _ _ _) he)
  refine s.call (at_ 21) (fun g e => by cases e; rfl) fun r σ₉ _ h₉ => ?_
  have hs : Stays P σ₀ σ₉ := (hs.trans h₇).trans (h₈.trans h₉)
  have hown := hown.kinds (h₈.trans h₉).kind
  -- the locals that are written from
  have other {K : Locals M} {i j : Nat} {u v : Value M} (hK : K.size = 10) (hi : i < 10) (hj : i ≠ j) (h : local? K j = u) : (setLocal K i v).size = 10 ∧ local? (setLocal K i v) j = u :=
    ⟨(size_setLocal _ _ _).trans hK, (local?_other _ (by omega) hj).trans h⟩
  have size₁ : (setLocal L 9 (.completion n%"normal" block t₂)).size = 10 := (size_setLocal _ _ _).trans hL
  have h7 : local? (setLocal (setLocal L 9 (.completion n%"normal" block t₂)) 7 block) 7 = block := local?_same _ (by omega)
  have a₁ := other (v := .completion n%"normal" block t₂) hL (i := 9) (by decide) (by decide) h3
  have a₂ := other (v := block) a₁.1 (i := 7) (by decide) (by decide) a₁.2
  have a₃ := other (v := few) a₂.1 (i := 8) (by decide) (by decide) a₂.2
  have a₄ := other (v := r) a₃.1 (i := 9) (by decide) (by decide) a₃.2
  have c₁ := other (v := .completion n%"normal" block t₂) hL (i := 9) (by decide) (by decide) h4
  have c₂ := other (v := block) c₁.1 (i := 7) (by decide) (by decide) c₁.2
  have c₃ := other (v := few) c₂.1 (i := 8) (by decide) (by decide) c₂.2
  have c₄ := other (v := r) c₃.1 (i := 9) (by decide) (by decide) c₃.2
  have d₃ := other (v := few) c₂.1 (i := 8) (by decide) (by decide) h7
  have d₄ := other (v := r) d₃.1 (i := 9) (by decide) (by decide) d₃.2
  refine .stores s.answers (at_ 22) (o := o) (v := block) a₄.2 d₄.2 fun _ _ hl => ?_
  have h₁₀ : Stays P σ₉ (M.setField σ₉ o n%"ArrayBufferData" block) :=
    setBuffer_stays (by decide) fun ho => ⟨fun h => absurd h (by decide), fun e => absurd e (slot hs ho), fun h => absurd h (by decide), fun _ _ => hown⟩
  refine ⟨fun _ => Stays.trans hl h₁₀, .stores s.answers (at_ 23) (o := o) (v := m) a₄.2 c₄.2 fun _ _ hl => ⟨fun _ => Stays.trans hl ?_, .ret (at_ 24) fun _ _ _ _ _ _ _ => any⟩⟩
  exact setBuffer_stays (by decide) fun ho => ⟨fun h => absurd h (by decide), fun e => absurd e (slot (hs.trans h₁₀) ho), fun _ _ => hsmall, fun h => absurd h (by decide)⟩

/-- So only a buffer that can be resized gets another length. -/
theorem resize_passes : PassesOn P H (specs (M := M) P) n%"%ArrayBuffer.prototype.resize%" := by
  refine s.passing (by decide) rfl (by decide) fun ws σ₀ hlen n => ?_
  obtain ⟨this, target, len, rfl⟩ := three hlen
  have at_ := s.has.fetch (a := n%"%ArrayBuffer.prototype.resize%") (by decide)
  have any {v : Value M} {σ' : M.Store} {L₀ : Locals M} : (specs P).post n%"%ArrayBuffer.prototype.resize%" L₀ σ₀ v σ' := nothing_known rfl (by decide) (by decide)
  refine .read s.answers (at_ 0) rfl fun _ o _ he => ?_
  obtain ⟨rfl, _⟩ := eval_var_ok he
  refine s.named (at_ 1) (by decide) rfl rfl rfl rfl (vs := [this, .enum n%"ArrayBufferMaxByteLength"]) (fun E => rfl) fun r σ₁ b₁ _ h₁ h => ?_
  refine .unwrap s.answers (at_ 2) (v := r) rfl (fun u t e => ?_) fun _ _ _ _ _ => .inr any
  subst e
  obtain ⟨o, rfl, hm⟩ : ∃ o, this = .obj o ∧ isThere (M.field σ₀ o n%"ArrayBufferMaxByteLength") = true := h.elim (fun h => absurd rfl (not_limit h.1)) fun h => h u t rfl _ _ rfl
  have hm : M.field σ₀ o n%"ArrayBufferMaxByteLength" ≠ .absent := fun e => by rw [e] at hm; cases hm
  -- so it has the slot as long as anything runs
  have slot {σ : M.Store} (hs : Stays P σ₀ σ) (ho : IsObject σ o) : M.field σ o n%"ArrayBufferMaxByteLength" ≠ .absent := by
    have hk : M.kind σ₀ o ≠ none := there_kind hm
    have ho := (hs.kind o hk).symm.trans ho
    exact fun e => hm ((hs.slots o ho).fixed.2 e)
  refine s.call (at_ 3) (fun g e => by cases e; rfl) fun _ σ₂ _ h₂ => .ask s.answers (at_ 4) rfl (fun _ _ _ => .ret (at_ 5) fun _ _ _ _ _ _ _ => any) fun _ _ _ => ?_
  refine s.call (at_ 6) (fun g e => by cases e; rfl) fun r σ₃ _ h₃ => .unwrap s.answers (at_ 7) (v := r) rfl (fun m t e => ?_) fun _ _ _ _ _ => .inr any
  refine s.call (at_ 8) (fun g e => by cases e; rfl) fun _ σ₄ _ h₄ => .ask s.answers (at_ 9) rfl (fun _ _ _ => .ret (at_ 10) fun _ _ _ _ _ _ _ => any) fun _ _ _ => ?_
  refine .branch s.answers (at_ 11) (fun _ _ _ _ => .ret (at_ 12) fun _ _ _ _ _ _ _ => any) fun _ σ₅ _ ht => ?_
  have h₅ : Stays P σ₄ σ₅ := .of_grows (grows_ok (test_adds s.answers _ _ _ _) ht)
  refine s.call (at_ 13) (fun g e => by cases e; rfl) fun r' σ₆ _ h₆ => .unwrap s.answers (at_ 14) (v := r') rfl (fun handled t' e' => ?_) fun _ _ _ _ _ => .inr any
  refine .ask s.answers (at_ 15) rfl (fun _ _ _ => .ret (at_ 16) fun _ _ _ _ _ _ _ => any) fun _ _ _ => ?_
  refine .read s.answers (at_ 17) rfl fun _ old _ _ => ?_
  exact resize_writes s slot (((((h₁.trans h₂).trans h₃).trans h₄).trans h₅).trans h₆) rfl rfl rfl

end

end EcmaEngine.Invariants
