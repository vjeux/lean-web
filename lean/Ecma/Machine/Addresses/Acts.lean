import Ecma.Machine.Act
import Ecma.Machine.Addresses.Realms

/-!
# Each action goes no further than what it has

`act_acts`: whatever an action puts into the store was in its operands or can be got to from there, and it makes no other object one of these (spec 013 FR5).
-/

namespace Ecma.Machine.Addresses.Reach

open Ecma Ecma.Machine

variable {M : Model} {G : Reach M} {σ τ : M.Store} {E : Env M}

/-- What an action comes to goes no further. -/
def Acts (G : Reach M) (σ : M.Store) : Acted M → Prop
  | .ok τ context => G.Good τ ∧ G.Later σ τ ∧ G.All τ context
  | .fail _ τ => G.Good τ ∧ G.Later σ τ

@[grind =] theorem acts_ok {cx : List Ref} : G.Acts σ (.ok τ cx) = (G.Good τ ∧ G.Later σ τ ∧ G.All τ cx) := rfl
@[grind =] theorem acts_fail {why : Fault} : G.Acts σ (.fail why τ : Acted M) = (G.Good τ ∧ G.Later σ τ) := rfl
@[grind ←] theorem acts_badArgs (hσ : G.Good σ) : G.Acts σ (Act.badArgs σ : Acted M) := ⟨hσ, .refl σ⟩
@[grind ←] theorem acts_notOfTheLanguage (hσ : G.Good σ) : G.Acts σ (Act.notOfTheLanguage σ : Acted M) := ⟨hσ, .refl σ⟩
@[grind ←] theorem acts_lowered (hσ : G.Good σ) {args : List (Value M)} {cx : List Ref} : G.Acts σ (Act.lowered E args σ cx) := ⟨hσ, .refl σ⟩

/-! ## What they are made of -/

@[grind ←] theorem without_in {is : Value M → Bool} : ∀ {vs : List (Value M)}, G.In σ vs → G.In σ (Act.without is vs)
  | [], h => h
  | v :: vs, h => by
    have ih := without_in (is := is) (vs := vs)
    unfold Act.without; gives

@[grind →] theorem inserted_in {v : Value M} (hv : G.In σ v) : ∀ {i : Nat} {ws vs : List (Value M)}, G.In σ ws → Act.inserted v i ws = some vs → G.In σ vs
  | 0, ws, vs, hw, h => by unfold Act.inserted at h; cases h; rw [in_cons]; exact ⟨hv, hw⟩
  | i + 1, [], _, _, h => by cases h
  | i + 1, w :: ws, vs, hw, h => by
    have ih := fun us => inserted_in hv (i := i) (ws := ws) (vs := us)
    unfold Act.inserted at h
    revert h; gives

theorem sortedByKey_in : ∀ {ws : List (Value M)} {sorted : List (List Nat × Value M)} {vs : List (Value M)}, G.In σ ws → (∀ p ∈ sorted, G.In σ p.2) →
    Act.sortedByKey σ ws sorted = some vs → G.In σ vs
  | [], sorted, vs, _, hs, h => by cases h; rw [in_map]; exact hs
  | w :: ws, sorted, vs, hw, hs, h => by
    rw [in_cons] at hw
    unfold Act.sortedByKey at h
    split at h
    · exact sortedByKey_in hw.2 (insertByKey_in hw.1 hs) h
    · cases h

@[grind →] theorem sortedByKey_in' {ws vs : List (Value M)} (hw : G.In σ ws) (h : Act.sortedByKey σ ws [] = some vs) : G.In σ vs := sortedByKey_in hw (by simp) h

theorem methods_goes {o : Ref} : ∀ {ms : List (Name × AlgId)} {σ : M.Store}, G.Good σ → G.Has σ o → G.Goes σ (Act.setFields o ms σ)
  | [], σ, hσ, _ => ⟨hσ, .refl σ⟩
  | (m, a) :: ms, σ, hσ, ho => by
    have h₁ := setField_goes (G := G) (f := m) (v := .alg a) hσ ho (by rw [in_alg]; trivial)
    have h₂ := methods_goes (ms := ms) h₁.1 (h₁.2.has ho)
    exact ⟨h₂.1, h₁.2.trans h₂.2⟩
grind_pattern methods_goes => G.Good σ, Act.setFields o ms σ

attribute [grind →] language_in key_in

@[grind =] theorem in_language {v : LanguageValue M.toSorts} : G.In σ v.val = G.In σ v := rfl
@[grind =] theorem in_propertyKey {k : Key M.toSorts} : G.In σ k.val = G.In σ k := rfl
@[grind .] theorem undefined_in : G.In σ (.undefined : LanguageValue M.toSorts) := by rw [in_lang]; exact in_undefined.mpr trivial

theorem fieldOr_in (hσ : G.Good σ) {d : Ref} {f : Name} {v w : LanguageValue M.toSorts} (hd : G.Has σ d) (hv : G.In σ v) (hf : G.V.hides f = false) (h : Act.fieldOr σ d f v = some w) : G.In σ w := by
  unfold Act.fieldOr at h
  revert h; gives

grind_pattern fieldOr_in => G.Good σ, Act.fieldOr σ d f v, some w

@[grind →] theorem written_in (hσ : G.Good σ) {d : Ref} {p q : Ecma.Property M.toSorts} (hd : G.Has σ d) (hp : G.In σ p) (h : Act.written σ d p = some q) : G.In σ q := by
  cases p with
  | data v w e c =>
    unfold Act.written at h
    simp only at h
    split at h
    · next hv => cases h; rw [in_data] at hp ⊢; exact fieldOr_in hσ hd hp (G.V.follows (by decide)) hv
    · cases h
  | accessor g s e c =>
    unfold Act.written at h
    simp only at h
    rw [in_accessor] at hp
    split at h
    · next hg hs => cases h; rw [in_accessor]; exact ⟨fieldOr_in hσ hd hp.1 (G.V.follows (by decide)) hg, fieldOr_in hσ hd hp.2 (G.V.follows (by decide)) hs⟩
    · cases h

theorem forgetDepth_goes {cx : List Ref} (hσ : G.Good σ) (hc : G.All σ cx) : G.Goes σ (Act.forgetDepth σ cx) := by
  unfold Act.forgetDepth
  split <;> grind
grind_pattern forgetDepth_goes => G.Good σ, Act.forgetDepth σ cx

theorem storeElems_goes {r : Ref} : ∀ {vs : List (Value M)} {i : Nat} {σ : M.Store}, G.Good σ → G.Has σ r → G.In σ vs → G.Goes σ (Machine.Memory.storeElems r i vs σ)
  | [], _, σ, hσ, _, _ => ⟨hσ, .refl σ⟩
  | v :: vs, i, σ, hσ, hr, hv => by
    rw [in_cons] at hv
    have h₁ := setElem_goes (G := G) (i := i) hσ hr hv.1
    have h₂ := storeElems_goes (vs := vs) (i := i + 1) h₁.1 (h₁.2.has hr) (h₁.2.in hv.2)
    exact ⟨h₂.1, h₁.2.trans h₂.2⟩
grind_pattern storeElems_goes => G.Good σ, Machine.Memory.storeElems r i vs σ

theorem bindArgs_gives {lenient : Bool} : ∀ {ps : List Notation.ParamMode} {args : List (Value M)} {σ : M.Store}, G.Good σ → G.In σ args → G.Gives σ (bindArgs lenient ps args σ)
  | [], [], σ, hσ, _ => ⟨hσ, .refl σ, by rw [in_nil]; trivial⟩
  | [], _ :: _, σ, hσ, _ => by unfold bindArgs; split <;> first | exact ⟨hσ, .refl σ⟩ | exact ⟨hσ, .refl σ, by rw [in_nil]; trivial⟩
  | .rest :: ps, args, σ, hσ, ha => by
    unfold bindArgs
    have h := newList_gives (G := G) (vs := args.take (args.length - ps.length)) hσ (in_take ha)
    split
    · next v τ hn =>
      rw [hn] at h
      exact (prependTo_gives (bindArgs_gives (ps := ps) h.1 (in_drop (h.2.1.in ha))) h.2.2).before h.2.1
    · trivial
  | .required :: ps, [], σ, hσ, ha => by
    unfold bindArgs
    split
    · exact prependTo_gives (bindArgs_gives hσ ha) (by rw [in_undefined]; trivial)
    · exact ⟨hσ, .refl σ⟩
  | .optional :: ps, [], σ, hσ, ha => by unfold bindArgs; exact prependTo_gives (bindArgs_gives hσ ha) (by rw [in_absent]; trivial)
  | .required :: ps, v :: args, σ, hσ, ha => by rw [in_cons] at ha; unfold bindArgs; exact prependTo_gives (bindArgs_gives hσ ha.2) ha.1
  | .optional :: ps, v :: args, σ, hσ, ha => by rw [in_cons] at ha; unfold bindArgs; exact prependTo_gives (bindArgs_gives hσ ha.2) ha.1

theorem pad_in : ∀ {vs : List (Value M)} {n : Nat}, G.In σ vs → G.In σ (initialLocals.pad vs n)
  | [], n, _ => by unfold initialLocals.pad; exact in_replicate (by rw [in_absent]; trivial)
  | v :: vs, n, h => by rw [in_cons] at h; unfold initialLocals.pad; rw [in_cons]; exact ⟨h.1, pad_in h.2⟩

theorem initialLocals_in {vs : List (Value M)} {n : Nat} (h : G.In σ vs) : G.In σ (initialLocals vs n).toList := pad_in h

@[grind ←] theorem startOf_acts {q : Proc} {c : Ref} {cx : List Ref} {r : Res M (List (Value M))} (h : G.Gives σ r) (hc : G.Has σ c) (hx : G.All σ cx) : G.Acts σ (Act.startOf q c cx r) := by
  cases r with
  | ok vs τ =>
    have := setSuspended_goes (G := G) (fs := [.alg q.id 0 (initialLocals vs q.size) 0]) h.1 (h.2.1.has hc) (kept_alg.2 ⟨fun i r hr _ => initialLocals_in h.2.2 r (mem_refs_vals.2 (mem_locals.2 ⟨i, hr⟩)), kept_nil⟩)
      fun f hf => by rw [List.mem_singleton.1 hf]; exact G.V.rests
    exact ⟨this.1, h.2.1.trans this.2, (h.2.1.trans this.2).all hx⟩
  | fail => trivial

/-! ## Memory events -/

@[grind .] theorem seenVal_in {ns : List Nat} : G.In σ (Machine.Memory.seenVal ns : Value M) := by
  unfold Machine.Memory.seenVal; rw [in_rest, in_map]; intro _ _; rw [in_nat]; trivial

theorem writesOf_in {ws : Ref} {i : Nat} (hσ : G.Good σ) (hr : G.Has σ ws) : G.In σ (Machine.Memory.writesOf σ ws i) := by
  unfold Machine.Memory.writesOf
  split
  · next h => have := elem_in hσ hr h; rw [in_rest] at this; exact this
  · rw [in_nil]; trivial

theorem stillLast_in {e : Machine.Memory.Access} {seen : List Nat} : ∀ {ws vs : List (Value M)}, G.In σ ws → Machine.Memory.stillLast σ e seen ws = some vs → G.In σ vs
  | [], vs, _, h => by unfold Machine.Memory.stillLast at h; cases h; rw [in_nil]; trivial
  | w :: ws, vs, hw, h => by
    rw [in_cons] at hw
    have ih := fun us => stillLast_in (e := e) (seen := seen) (ws := ws) (vs := us) hw.2
    unfold Machine.Memory.stillLast at h
    split at h
    · next heq =>
      cases heq
      split at h
      · exact ih _ h
      · next hr => cases h; rw [in_cons]; exact ⟨hw.1, ih _ hr⟩
      · next hr => cases h; rw [in_cons]; exact ⟨hw.1, ih _ hr⟩
      · cases h
    · cases h; rw [in_nil]; trivial

theorem writeBytes_goes {r ws : Ref} {e : Machine.Memory.Access} {seen : List Nat} : ∀ {n i : Nat} {σ τ : M.Store}, G.Good σ → G.Has σ r → G.Has σ ws →
    Machine.Memory.writeBytes r ws e seen n i σ = some τ → G.Goes σ τ
  | 0, _, σ, _, hσ, _, _, h => by cases h; exact ⟨hσ, .refl σ⟩
  | n + 1, i, σ, τ, hσ, hr, hw, h => by
    unfold Machine.Memory.writeBytes at h
    split at h
    · next us hs =>
      have h₁ := setElem_goes (G := G) (i := i) (v := .rest (.record r :: us)) hσ hw (by rw [in_rest, in_cons, in_record]; exact ⟨hr, stillLast_in (writesOf_in hσ hw) hs⟩)
      have h₂ := writeBytes_goes h₁.1 (h₁.2.has hr) (h₁.2.has hw) h
      exact ⟨h₂.1, h₁.2.trans h₂.2⟩
    · cases h

theorem addEvent_goes {record events e : Ref} (hσ : G.Good σ) (hr : G.Has σ record) (hs : G.Has σ events) (he : G.Has σ e) (h : Machine.Memory.add record events e σ = .ok τ) : G.Goes σ τ := by
  have h₁ := setField_goes (G := G) (f := n%"Index") hσ he (field_in (f := n%"Index") hσ hr (by decide))
  have h₂ := setField_goes (G := G) (f := n%"Position") (v := Machine.Prim.nat (M.length (M.setField σ e n%"Index" (M.field σ record n%"Index")) events)) h₁.1 (h₁.2.has he)
    (by rw [in_nat]; trivial)
  have h₃ := push_goes (G := G) (v := .record e) h₂.1 ((h₁.2.trans h₂.2).has hs) (by rw [in_record]; exact (h₁.2.trans h₂.2).has he)
  have later := (h₁.2.trans h₂.2).trans h₃.2
  have finish {υ : M.Store} {seen seen' : List Nat} (hυ : G.Goes σ υ) : G.Goes σ (M.setField (M.setField υ e n%"Seen" (Machine.Memory.seenVal seen)) record n%"Seen" (Machine.Memory.seenVal seen')) := by
    have k₁ := setField_goes (G := G) (f := n%"Seen") (v := Machine.Memory.seenVal seen) hυ.1 (hυ.2.has he) seenVal_in
    have k₂ := setField_goes (G := G) (f := n%"Seen") (v := Machine.Memory.seenVal seen') k₁.1 ((hυ.2.trans k₁.2).has hr) seenVal_in
    exact ⟨k₂.1, (hυ.2.trans k₁.2).trans k₂.2⟩
  have hr' := later.has hr
  have he' := later.has he
  unfold Machine.Memory.add at h
  simp only at h
  split at h
  · next block _ hb =>
    have hB := field_in (f := n%"Block") h₃.1 he' (by decide)
    rw [hb, in_record] at hB
    split at h
    · next ws hw =>
      have hW := field_in (f := n%"Writes") h₃.1 hB (by decide)
      rw [hw, in_listRef] at hW
      split at h
      · cases h
      · cases h
      · split at h
        · cases h; exact finish ⟨h₃.1, later⟩
        · split at h
          · rename Machine.Memory.writeBytes _ _ _ _ _ _ _ = some _ => hb
            rename M.field _ e n%"Payload" = .list _ => hp
            cases h
            have h₄ := writeBytes_goes h₃.1 he' hW hb
            have hP := field_in (f := n%"Payload") h₃.1 he' (by decide)
            rw [hp, in_listRef] at hP
            have h₅ := fun i => storeElems_goes (i := i) h₄.1 (h₄.2.has hB) (elems_in h₄.1 (h₄.2.has hP))
            exact finish ⟨(h₅ _).1, (later.trans h₄.2).trans (h₅ _).2⟩
          · rename Machine.Memory.writeBytes _ _ _ _ _ _ _ = some _ => hb
            cases h
            have h₄ := writeBytes_goes h₃.1 he' hW hb
            exact finish ⟨h₄.1, later.trans h₄.2⟩
          · cases h
          · cases h
    · cases h
  · cases h; exact finish ⟨h₃.1, later⟩

theorem follow_goes {record : Ref} {before : List Nat} (hσ : G.Good σ) (hr : G.Has σ record) : G.Goes σ (Machine.Memory.follow record before σ) :=
  setField_goes hσ hr seenVal_in
grind_pattern follow_goes => G.Good σ, Machine.Memory.follow record before σ

/-! ## The actions -/

set_option hygiene false in
/-- A theorem for each of these. -/
local macro "each" ids:ident* : command => do
  let cmds ← ids.mapM fun id => do
    let f := Lean.mkIdentFrom id (`Ecma.Machine.Act ++ id.getId)
    let name := Lean.mkIdentFrom id (id.getId.appendAfter "_acts")
    `(command| @[grind ←] theorem $name {args : List (Value M)} {cx : List Ref} (hσ : G.Good σ) (hE : G.Around σ E) (ha : G.In σ args) (hc : G.All σ cx) : G.Acts σ ($f E args σ cx) := by
        unfold $f
        (repeat' split) <;> first | trivial | grind)
  return ⟨Lean.mkNullNode cmds⟩

each
  append appendAll prepend remove removeFirst removeLast insertAt sortByKey setOrdinaryMethods setMethodsOf setInternalMethod createDataProperty createAccessorProperty replaceWithAccessor
  replaceWithData setAttributes removeOwnProperty createMutable createImmutable setBoundValue recordInitialized removeBinding createIndirect pushContext
  restoreContext removeContext suspend initializeContext replaceEvaluation resumeTopContext discardResources zeroBytes storeBytes addSynchronization

section
variable {args : List (Value M)} {cx : List Ref} (hσ : G.Good σ) (hE : G.Around σ E) (ha : G.In σ args) (hc : G.All σ cx)
include hσ ha hc

@[grind ←] theorem replace_acts : G.Acts σ (Act.replace E args σ cx) := by
  unfold Act.replace
  split
  · next v r w more =>
    rw [in_cons, in_cons, in_cons, in_listRef] at ha
    have set (i : Nat) : G.Acts σ (.ok (M.setElem σ r i w) cx : Acted M) :=
      have h := setElem_goes (G := G) (i := i) hσ ha.2.1 ha.2.2.1
      ⟨h.1, h.2, h.2.all hc⟩
    cases more with
    | nil => unfold positionOf; grind
    | cons => grind
  · exact ⟨hσ, .refl σ⟩

@[grind ←] theorem setResumption_acts : G.Acts σ (Act.setResumption E args σ cx) := by
  unfold Act.setResumption
  split
  · rw [in_cons, in_record, in_cons, in_closure] at ha
    split
    · exact startOf_acts (bindArgs_gives hσ ha.2.1) ha.1 hc
    · exact ⟨hσ, .refl σ⟩
  · exact ⟨hσ, .refl σ⟩

include hE

@[grind ←] theorem addEvent_acts : G.Acts σ (Act.addEvent E args σ cx) := by
  unfold Act.addEvent
  split
  · next e events record h =>
    have hr := field_in (f := n%"EventsRecord") hσ hE.agent (by decide)
    rw [h, in_record] at hr
    rw [in_cons, in_record, in_cons, in_listRef] at ha
    split
    · next τ h => have h₁ := addEvent_goes hσ hr ha.2.1 ha.1 h; exact ⟨h₁.1, h₁.2, h₁.2.all hc⟩
    · exact ⟨hσ, .refl σ⟩
  · exact ⟨hσ, .refl σ⟩

theorem createIntrinsics_acts (hp : E.prog.intrinsics.all intrinsicIsPlain = true) : G.Acts σ (Act.createIntrinsics E args σ cx) := by
  unfold Act.createIntrinsics
  split
  · next realm =>
    rw [in_cons, in_record] at ha
    split
    · next is h =>
      have hi := field_in (f := n%"Intrinsics") hσ ha.1 (by decide)
      rw [h, in_record] at hi
      have h₁ := createIntrinsics_keeps (E := E) hp hσ hE ha.1 hi
      split
      · next h => rw [h] at h₁; exact ⟨h₁.1, h₁.2, h₁.2.all hc⟩
      · next h => rw [h] at h₁; exact h₁
    · exact ⟨hσ, .refl σ⟩
  · exact ⟨hσ, .refl σ⟩

/-- A collection begins at all activations below it, so these have to be looked at, too. -/
theorem takeGarbage_acts (hV : G.V = afterwards) (hf : G.Full σ E.callers) : G.Acts σ (Act.takeGarbage E args σ cx) := by
  unfold Act.takeGarbage
  split
  · next chosen held registries home _ =>
    rw [in_cons, in_listRef, in_cons, in_listRef, in_cons, in_listRef] at ha
    split
    · next fgs τ h =>
      have h := collect_goes hV hσ (all_append.mpr ⟨roots_all hf hc hE.agent, refs_all (elems_in hσ ha.2.1)⟩) h
      have h₂ := setElems_goes (G := G) (vs := M.elems τ registries ++ fgs.map .obj) h.1.1 (h.1.2.has ha.2.2.1) (by
        rw [in_append, in_map]
        exact ⟨elems_in h.1.1 (h.1.2.has ha.2.2.1), fun r hr => by rw [in_obj]; exact h.1.2.has (h.2 r hr)⟩)
      exact ⟨h₂.1, h.1.2.trans h₂.2, (h.1.2.trans h₂.2).all hc⟩
    · exact ⟨hσ, .refl σ⟩
  · exact ⟨hσ, .refl σ⟩

omit hE in
/-- A component of an execution context has a name that is written in the step. -/
theorem setComponent_acts (hn : ∀ r v, args ≠ [.record r, .enum n%"Intrinsics", v]) : G.Acts σ (Act.setComponent E args σ cx) := by
  unfold Act.setComponent
  split
  · next c f v =>
    rw [in_cons, in_record, in_cons, in_cons] at ha
    have h := setField_fits (G := G) (f := f) (v := v) hσ ha.1 ha.2.2.1 fun hf => absurd (by rw [hf]) (hn c v)
    exact ⟨h.1, h.2, h.2.all hc⟩
  · exact ⟨hσ, .refl σ⟩

/-- What a step may not ask of an action. -/
def ActsNamed (a : Notation.Action) (args : List (Value M)) : Prop :=
  a ≠ .setFieldNamed ∧ a ≠ .removeField ∧ a ≠ .takeGarbage ∧ (a = .setComponent → ∀ r v, args ≠ [.record r, .enum n%"Intrinsics", v])

/-- spec 013 FR5: what an action puts into the store comes from its operands. -/
theorem act_acts (a : Notation.Action) (hn : ActsNamed a args) (hp : E.prog.intrinsics.all intrinsicIsPlain = true) : G.Acts σ (Act.run a E args σ cx) := by
  cases a <;> first
    | exact absurd rfl hn.1
    | exact absurd rfl hn.2.1
    | exact absurd rfl hn.2.2.1
    | (unfold Act.run; exact setComponent_acts hσ ha hc (hn.2.2.2 rfl))
    | (unfold Act.run; exact createIntrinsics_acts hσ hE ha hc hp)
    | (unfold Act.run; grind)

omit hσ hE ha hc in
/-- A name that stands in a step is the operand that the action gets. -/
theorem actsNamed_of {σ τ : M.Store} {L : Locals M} {a : Notation.Action} {es : List Exp} (hp : actsWell a es = true) (h : evalArgs E L es σ = .ok args τ) : ActsNamed a args := by
  unfold actsWell at hp
  split at hp
  · cases hp
  · cases hp
  · cases hp
  · split at hp
    · obtain ⟨v, ws, υ, rfl, h'⟩ := evalArgs_first h
      obtain ⟨g, hg, hne⟩ := evalArgs_name hp h'
      refine ⟨nofun, nofun, nofun, fun _ r w e => ?_⟩
      cases e; cases hg; rw [Nat.beq_refl] at hne; cases hne
    · cases hp
  · next h₁ h₂ h₃ h₄ => exact ⟨h₁, h₂, h₃, fun e => absurd e h₄⟩

end

end Ecma.Machine.Addresses.Reach
