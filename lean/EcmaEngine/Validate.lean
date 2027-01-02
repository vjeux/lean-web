import EcmaEngine.Descriptors

/-!
# A property that is not configurable stays what it is (§10.1.6.3)

ValidateAndApplyPropertyDescriptor is the one operation that gives properties to objects, and that changes them. Step 5 compares what it is asked for with what is there (`Compared`), and what gets
past it changes nothing of a property that is not configurable but the value of one that can be written, and whether it can be written (`Compared.still`).
-/

namespace EcmaEngine.Invariants

open Ecma Ecma.Machine EcmaEngine.ShortcutCorrect EcmaEngine.Additions KernelTest

variable {M : Model} {H : HostOps M} {P : Machine.Program} {a : AlgId} {L₀ L L' : Locals M} {σ₀ b b' σ σ₁ σ₂ σ' : M.Store} {pc pc' n m : Nat} {E : Env M}

/-! ## What the conditions of its steps say -/

/-- A predicate of a local. -/
theorem pred_var_ok {t : Notation.Pred} {x : Nat} {r : Bool} (h : test E L (.pred t [.var x]) σ = .ok r σ') : predicate E σ t [local? L x] = .ok r := by
  unfold test at h
  cases he : evalAll E L [.var x] σ with
  | fail _ _ => rw [he] at h; cases h
  | ok vs σ₁ =>
    rw [he] at h
    obtain ⟨v, σ₂, ws, h₁, h₂, rfl⟩ := evalAll_cons_ok he
    obtain ⟨rfl, rfl⟩ := eval_var_ok h₁
    obtain ⟨rfl, rfl⟩ := evalAll_nil_ok h₂
    have h : Res.ofExcept σ₁ (predicate E σ₁ t [local? L x]) = .ok r σ' := h
    cases hp : predicate E σ₁ t [local? L x] with
    | ok r' => rw [hp] at h; cases h; rfl
    | error _ => rw [hp] at h; cases h

/-- "`a` and `b` are the same value", as SameValue and the others say it. -/
theorem same_ok {how : Sameness} {e f : Exp} (he : makesNothing e = true) (hf : makesNothing f = true) {v : Value M} (h : eval E L (.same how e f) σ = .ok v σ') :
    ∃ u w, eval E L e σ = .ok u σ ∧ eval E L f σ = .ok w σ ∧ v = .bool (compared how u w) := by
  unfold eval at h
  cases h₁ : eval E L e σ with
  | fail _ _ => rw [h₁] at h; cases h
  | ok u σ₁ =>
    obtain rfl := eval_same he h₁
    rw [h₁] at h
    have h : compareTwoValues how (prependTo u (andThen (.ok []) (eval E L f σ₁))) = .ok v σ' := h
    cases h₂ : eval E L f σ₁ with
    | fail _ _ => rw [h₂] at h; cases h
    | ok w σ₂ =>
      obtain rfl := eval_same hf h₂
      rw [h₂] at h
      have h : Res.ok (Val.bool (compared how u w)) σ₂ = .ok v σ' := h
      cases h; exact ⟨u, w, rfl, rfl, rfl⟩

theorem isSame_same_bool (t : Bool) : isSame (.bool t : Value M) (.bool t) = true := by cases t <;> rfl

section
variable {x y : Nat} {d c : Ref} {f : Name}

/-- "_Desc_ has a [[f]] field and _Desc_.[[f]] is" a truth value, when it isn't so. -/
theorem without_flag {t : Bool} (hx : local? L x = .record d) (h : test E L (.and [.hasField (.var x) f, .is (.field (.var x) f) (.lit (.bool t))]) σ = .ok false σ') : M.field σ d f ≠ .bool t := by
  intro he
  rcases and_ok rfl h with ⟨h, _⟩ | ⟨_, h | ⟨_, h⟩⟩
  · cases h
  · exact absurd ((hasField_ok hx h).2 (by rw [he]; exact nofun)) nofun
  · obtain ⟨v, w, h₁, h₂, h₃⟩ := is_ok rfl rfl h
    obtain ⟨rfl, _⟩ := field_ok hx h₁
    cases h₂
    rw [he, isSame_same_bool] at h₃; cases h₃

/-- "_Desc_ has a [[f]] field and _Desc_.[[f]] is not _current_.[[f]]", when it isn't so. -/
theorem without_other (hx : local? L x = .record d) (hy : local? L y = .record c) (h : test E L (.and [.hasField (.var x) f, .not (.is (.field (.var x) f) (.field (.var y) f))]) σ = .ok false σ') :
    M.field σ d f = .absent ∨ isSame (M.field σ d f) (M.field σ c f) = true := by
  rcases and_ok rfl h with ⟨h, _⟩ | ⟨_, h | ⟨_, h⟩⟩
  · cases h
  · exact .inl (Classical.byContradiction fun hn => absurd ((hasField_ok hx h).2 hn) nofun)
  · obtain ⟨v, w, h₁, h₂, h₃⟩ := is_ok rfl rfl (not_ok h)
    obtain ⟨rfl, _⟩ := field_ok hx h₁
    obtain ⟨rfl, _⟩ := field_ok hy h₂
    exact .inr h₃.symm

/-- "_Desc_ has a [[f]] field and SameValue(_Desc_.[[f]], _current_.[[f]]) is *false*", when it isn't so. -/
theorem without_change (hx : local? L x = .record d) (hy : local? L y = .record c)
    (h : test E L (.and [.hasField (.var x) f, .is (.same .value (.field (.var x) f) (.field (.var y) f)) (.lit (.bool false))]) σ = .ok false σ') :
    M.field σ d f = .absent ∨ Same (M.field σ d f) (M.field σ c f) := by
  rcases and_ok rfl h with ⟨h, _⟩ | ⟨_, h | ⟨_, h⟩⟩
  · cases h
  · exact .inl (Classical.byContradiction fun hn => absurd ((hasField_ok hx h).2 hn) nofun)
  · obtain ⟨v, w, h₁, h₂, h₃⟩ := is_ok rfl rfl h
    cases h₂
    obtain ⟨u, w, h₄, h₅, rfl⟩ := same_ok rfl rfl h₁
    obtain ⟨rfl, _⟩ := field_ok hx h₄
    obtain ⟨rfl, _⟩ := field_ok hy h₅
    right
    unfold Same
    cases hc : compared .value (M.field σ d f) (M.field σ c f) with
    | true => rfl
    | false => rw [hc] at h₃; cases h₃
end

/-! ## What step 5 finds out -/

/-- What is so of the descriptor `d` and the description `c` of a property that is not configurable, when step 5 has not returned *false*. -/
structure Compared (σ : M.Store) (d c : Ref) : Prop where
  configurable : M.field σ d n%"Configurable" ≠ .bool true
  enumerable : M.field σ d n%"Enumerable" = .absent ∨ isSame (M.field σ d n%"Enumerable") (M.field σ c n%"Enumerable") = true
  kind : isAccessor σ d ∨ isData σ d → (isAccessor σ d ↔ isAccessor σ c)
  get : isAccessor σ c → M.field σ d n%"Get" = .absent ∨ Same (M.field σ d n%"Get") (M.field σ c n%"Get")
  set : isAccessor σ c → M.field σ d n%"Set" = .absent ∨ Same (M.field σ d n%"Set") (M.field σ c n%"Set")
  writable : ¬isAccessor σ c → M.field σ c n%"Writable" = .bool false → M.field σ d n%"Writable" ≠ .bool true
  value : ¬isAccessor σ c → M.field σ c n%"Writable" = .bool false → M.field σ d n%"Value" = .absent ∨ Same (M.field σ d n%"Value") (M.field σ c n%"Value")

section
variable {d c : Ref} {v g s' : LanguageValue M.toSorts} {w e f : Bool} {p p' : Property M.toSorts}

theorem Describes.at (h : Describes σ c p) (f : Name) (hf : f ∈ [n%"Value", n%"Writable", n%"Get", n%"Set", n%"Enumerable", n%"Configurable"] := by decide) :
    M.field σ c f = (Prim.attributeOf p f).getD .absent := h.field f hf

theorem value_there (v : LanguageValue M.toSorts) : v.val ≠ .absent := fun h => by have := v.isLanguageValue; rw [h] at this; cases this

/-- A description of a data property is one, and so is that of an accessor property. -/
theorem Describes.data (h : Describes σ c (.data v w e f)) : ¬isAccessor σ c ∧ isData σ c :=
  ⟨fun hn => hn.elim (fun hn => hn (h.at _)) fun hn => hn (h.at _), .inl fun hn => value_there v ((h.at n%"Value").symm.trans hn)⟩

theorem Describes.accessor (h : Describes σ c (.accessor g s' e f)) : isAccessor σ c ∧ ¬isData σ c :=
  ⟨.inl fun hn => value_there g ((h.at n%"Get").symm.trans hn), fun hn => hn.elim (fun hn => hn (h.at _)) fun hn => hn (h.at _)⟩

theorem Describes.configurable (h : Describes σ c p) : M.field σ c n%"Configurable" = .bool (!isFixed p) := by
  refine (h.at _).trans ?_
  cases p <;> (unfold isFixed; rw [Bool.not_not]; rfl)

/-- What a field of a descriptor can become an attribute as. -/
theorem fieldOr_same {u u' : LanguageValue M.toSorts} {f : Name} (h : Act.fieldOr σ d f u = some u') (hs : M.field σ d f = .absent ∨ Same (M.field σ d f) u.val) : Same u.val u'.val := by
  unfold Act.fieldOr at h
  split at h
  · cases h; exact .refl _
  · next hn =>
    rcases hs with hs | hs
    · exact absurd hs hn
    · rw [Val.language?_eq_some.1 h]; exact hs.symm

/-- What an attribute becomes that is a truth value. -/
def flagOr (x : Value M) (e : Bool) : Bool := match x with | .bool b => b | _ => e

theorem flag_same {x : Value M} {e : Bool} (h : x = .absent ∨ isSame x (.bool e) = true) : flagOr x e = e := by
  rcases h with h | h
  · subst h; rfl
  · have := isSame_bool h; subst this; rfl

theorem flag_false {x : Value M} {e : Bool} (h : x ≠ .bool true) (he : e = false) : flagOr x e = false := by
  subst he
  cases x with
  | bool b => cases b <;> first | rfl | exact absurd rfl h
  | _ => rfl

theorem written_data (h : Act.written σ d (.data v w e f) = some p') : ∃ v', Act.fieldOr σ d n%"Value" v = some v' ∧
    p' = .data v' (flagOr (M.field σ d n%"Writable") w) (flagOr (M.field σ d n%"Enumerable") e) (flagOr (M.field σ d n%"Configurable") f) := by
  have h : (match M.field σ d n%"Get", M.field σ d n%"Set", Act.fieldOr σ d n%"Value" v with
    | .absent, .absent, some v => some (Property.data v (flagOr (M.field σ d n%"Writable") w) (flagOr (M.field σ d n%"Enumerable") e) (flagOr (M.field σ d n%"Configurable") f))
    | _, _, _ => none) = some p' := h
  split at h
  · next hv => exact ⟨_, hv, (Option.some.inj h).symm⟩
  · cases h

theorem written_accessor (h : Act.written σ d (.accessor g s' e f) = some p') : ∃ g' s'', Act.fieldOr σ d n%"Get" g = some g' ∧ Act.fieldOr σ d n%"Set" s' = some s'' ∧
    p' = .accessor g' s'' (flagOr (M.field σ d n%"Enumerable") e) (flagOr (M.field σ d n%"Configurable") f) ∧ ¬isData σ d := by
  have h : (match M.field σ d n%"Value", M.field σ d n%"Writable", Act.fieldOr σ d n%"Get" g, Act.fieldOr σ d n%"Set" s' with
    | .absent, .absent, some g, some s => some (Property.accessor g s (flagOr (M.field σ d n%"Enumerable") e) (flagOr (M.field σ d n%"Configurable") f))
    | _, _, _, _ => none) = some p' := h
  split at h
  · next h₁ h₂ hg hs => exact ⟨_, _, hg, hs, (Option.some.inj h).symm, fun hd => hd.elim (fun hd => hd h₁) fun hd => hd h₂⟩
  · cases h

/-- What is written over a property that is not configurable, when the steps have got that far. -/
theorem Compared.still (h : Compared σ d c) (hp : Describes σ c p) (hf : isFixed p = true) (hw : Act.written σ d p = some p') : IsStill p p' := by
  cases p with
  | data v w e f =>
    have hf : f = false := by unfold isFixed at hf; simpa using hf
    obtain ⟨hna, _⟩ := hp.data
    obtain ⟨v', hv, rfl⟩ := written_data hw
    refine ⟨flag_same (by have := h.enumerable; rw [hp.at n%"Enumerable"] at this; exact this), flag_false h.configurable hf, ?_⟩
    rintro rfl
    have hwr : M.field σ c n%"Writable" = .bool false := hp.at _
    refine ⟨flag_false (h.writable hna hwr) rfl, fieldOr_same hv ?_⟩
    have := h.value hna hwr
    rwa [hp.at n%"Value"] at this
  | accessor g s' e f =>
    have hf : f = false := by unfold isFixed at hf; simpa using hf
    obtain ⟨hca, _⟩ := hp.accessor
    obtain ⟨g', s'', hg, hs, rfl, _⟩ := written_accessor hw
    refine ⟨fieldOr_same hg ?_, fieldOr_same hs ?_, flag_same (by have := h.enumerable; rw [hp.at n%"Enumerable"] at this; exact this), flag_false h.configurable hf⟩
    · have := h.get hca; rwa [hp.at n%"Get"] at this
    · have := h.set hca; rwa [hp.at n%"Set"] at this

/-- The same when the steps know the property but for a value that can be written. -/
theorem Compared.still_near {q : Property M.toSorts} (h : Compared σ d c) (hp : Describes σ c p') (hn : Near p p') (hf : isFixed p = true) (hw : Act.written σ d p = some q) : IsStill p q := by
  rcases hn with rfl | ⟨v, v', e, f, rfl, rfl⟩
  · exact h.still hp hf hw
  · obtain ⟨u, _, rfl⟩ := written_data hw
    have hf : f = false := by unfold isFixed at hf; simpa using hf
    exact ⟨flag_same (by have := h.enumerable; rw [hp.at n%"Enumerable"] at this; exact this), flag_false h.configurable hf, nofun⟩

/-- It asks for nothing else than what is there. -/
theorem Compared.obeys (h : Compared σ d c) (hp : Describes σ c p) (hn : isAccessor σ c → ¬isData σ d) : Obeys σ d p := by
  refine ⟨h.configurable, h.enumerable.imp id fun he => ?_, ?_⟩
  · have hc : ∃ e, M.field σ c n%"Enumerable" = .bool e ∧ Prim.attributeOf p n%"Enumerable" = some (.bool e) := by cases p <;> exact ⟨_, hp.at _, rfl⟩
    obtain ⟨e, h₁, h₂⟩ := hc
    rw [h₁] at he
    rw [isSame_bool he, h₂]
  · cases p with
    | data v w e f =>
      obtain ⟨hna, _⟩ := hp.data
      refine ⟨fun hd => hna ((h.kind (.inl hd)).1 hd), ?_⟩
      rintro rfl
      have hwr : M.field σ c n%"Writable" = .bool false := hp.at _
      refine ⟨h.writable hna hwr, ?_⟩
      have := h.value hna hwr
      rwa [hp.at n%"Value"] at this
    | accessor g s' e f =>
      obtain ⟨hca, _⟩ := hp.accessor
      refine ⟨hn hca, ?_, ?_⟩
      · have := h.get hca; rwa [hp.at n%"Get"] at this
      · have := h.set hca; rwa [hp.at n%"Set"] at this

/-- A descriptor without any field asks for nothing. -/
theorem Compared.of_none (h : ∀ f, M.field σ d f = .absent) : Compared σ d c where
  configurable := by rw [h]; exact nofun
  enumerable := .inl (h _)
  kind hd := by rcases hd with (hd | hd) | (hd | hd) <;> exact absurd (h _) hd
  get _ := .inl (h _)
  set _ := .inl (h _)
  writable _ _ := by rw [h]; exact nofun
  value _ _ := .inl (h _)

end

/-! ## Its steps -/

/-- "_Desc_ does not have any fields" (step 4), of a Record: none. -/
theorem hasNoFields_ok {v : Value M} (h : predicate E σ .hasNoFields [v] = .ok true) : ∃ d, v = .record d ∧ ∀ f, M.field σ d f = .absent := by
  cases v with
  | record d =>
    refine ⟨d, rfl, fun f => ?_⟩
    have h : (Prim.allFieldsOf σ d).map (·.isEmpty) = .ok true := h
    unfold Prim.allFieldsOf at h
    split at h
    · cases h
    · rw [M.laws.fields_eq]
      cases hf : M.fields σ d with
      | nil => rfl
      | cons _ _ => rw [hf] at h; cases h
  | _ => cases h

theorem hasNoFields_record {v : Value M} {r : Bool} (h : predicate E σ .hasNoFields [v] = .ok r) : ∃ d, v = .record d := by
  cases v with
  | record d => exact ⟨d, rfl⟩
  | _ => cases h

theorem isFullyPopulated_record {v : Value M} {r : Bool} (h : predicate E σ .isFullyPopulated [v] = .ok r) : ∃ d, v = .record d := by
  cases v with
  | record d => exact ⟨d, rfl⟩
  | _ => cases h

/-- What the steps write: a property of the object that they name. -/
theorem creates_ok {x : Notation.Action} (hx : x = .createAccessorProperty ∨ x = .createDataProperty) {k : Key M.toSorts} {u d : Value M} {cx cx' : List Ref}
    (h : Act.run x E [k.val, u, d] σ cx = .ok σ' cx') : ∃ o p, u = .obj o ∧ σ' = M.setProp σ o k p := by
  rcases hx with rfl | rfl
  · replace h : Act.createAccessorProperty E [k.val, u, d] σ cx = .ok σ' cx' := h
    unfold Act.createAccessorProperty at h
    split at h
    · next heq =>
      injection heq with h₁ heq
      injection heq with h₂ _
      subst h₁ h₂
      rw [key_key] at h
      split at h
      · next hk _ _ => cases hk; cases h; exact ⟨_, _, rfl, rfl⟩
      · cases h
      · cases h
    · cases h
  · replace h : Act.createDataProperty E [k.val, u, d] σ cx = .ok σ' cx' := h
    unfold Act.createDataProperty at h
    split at h
    · next heq =>
      injection heq with h₁ heq
      injection heq with h₂ _
      subst h₁ h₂
      rw [key_key] at h
      split at h
      · next hk _ => cases hk; cases h; exact ⟨_, _, rfl, rfl⟩
      · cases h
      · cases h
    · cases h

theorem sets_ok {k : Key M.toSorts} {u : Value M} {d : Ref} {cx cx' : List Ref} (h : Act.run .setAttributes E [k.val, u, .record d] σ cx = .ok σ' cx') :
    ∃ o p p', u = .obj o ∧ M.prop σ o k = some p ∧ Act.written σ d p = some p' ∧ σ' = M.setProp σ o k p' := by
  replace h : Act.setAttributes E [k.val, u, .record d] σ cx = .ok σ' cx' := h
  unfold Act.setAttributes at h
  split at h
  · next heq =>
    injection heq with h₁ heq
    injection heq with h₂ heq
    injection heq with h₃ _
    injection h₃ with h₃
    subst h₁ h₂ h₃
    rw [key_key] at h
    simp only at h
    split at h
    · next hp =>
      split at h
      · next hw => cases h; exact ⟨_, _, _, rfl, hp, hw, rfl⟩
      · cases h
    · cases h
  · cases h

theorem hasNeither_ok {d : Ref} {f g : Name} (h : Act.hasNeither σ d f g = true) : M.field σ d f = .absent ∧ M.field σ d g = .absent := by
  unfold Act.hasNeither at h
  split at h
  · next h₁ h₂ => exact ⟨h₁, h₂⟩
  · cases h

theorem replaces_ok {x : Notation.Action} (hx : x = .replaceWithAccessor ∨ x = .replaceWithData) {k : Key M.toSorts} {u e f : Value M} {d : Ref} {cx cx' : List Ref}
    (h : Act.run x E [k.val, u, e, f, .record d] σ cx = .ok σ' cx') : ∃ o p, u = .obj o ∧ σ' = M.setProp σ o k p ∧ (x = .replaceWithData → ¬isAccessor σ d) := by
  rcases hx with rfl | rfl
  · replace h : Act.replaceWithAccessor E [k.val, u, e, f, .record d] σ cx = .ok σ' cx' := h
    unfold Act.replaceWithAccessor at h
    split at h
    · next heq =>
      injection heq with h₁ heq
      injection heq with h₂ _
      subst h₁ h₂
      rw [key_key] at h
      split at h
      · next hk _ _ _ => cases hk; cases h; exact ⟨_, _, rfl, rfl, nofun⟩
      · cases h
      · cases h
    · cases h
  · replace h : Act.replaceWithData E [k.val, u, e, f, .record d] σ cx = .ok σ' cx' := h
    unfold Act.replaceWithData at h
    split at h
    · next heq =>
      injection heq with h₁ heq
      injection heq with h₂ heq
      injection heq with _ heq
      injection heq with _ heq
      injection heq with h₃ _
      injection h₃ with h₃
      subst h₁ h₂ h₃
      rw [key_key] at h
      split at h
      · next hk _ hn =>
        cases hk; cases h
        obtain ⟨h₁, h₂⟩ := hasNeither_ok hn
        exact ⟨_, _, rfl, rfl, fun _ hd => hd.elim (fun hd => hd h₁) fun hd => hd h₂⟩
      · cases h
      · cases h
    · cases h

/-! ### From step 6 on -/

/-- The locals that no step writes: the object, the key, the descriptor and the description of the property that is there. -/
structure Args (L : Locals M) (o k d c : Value M) : Prop where
  size : L.size = 13
  object : local? L 0 = o
  key : local? L 1 = k
  desc : local? L 3 = d
  current : local? L 4 = c

theorem Args.set {o k d c v : Value M} (h : Args L o k d c) (i : Nat) (hi : 5 ≤ i := by decide) : Args (setLocal L i v) o k d c :=
  ⟨(size_setLocal _ _ _).trans h.size, (local_set (by omega)).trans h.object, (local_set (by omega)).trans h.key, (local_set (by omega)).trans h.desc, (local_set (by omega)).trans h.current⟩

/-- A local that has just been written. -/
theorem Args.got {o k d c v : Value M} (h : Args L o k d c) (i : Nat) (hi : i < 13 := by decide) : local? (setLocal L i v) i = v := local?_same _ (by rw [h.size]; exact hi)

section
variable (s : Setting M P H)
include s

/-- What a local that is a truth value is compared with. -/
theorem Setting.branch_flag {S : Specs M} {full : Prop} {p : Notation.StepPath} {x skip : Nat} {r r' : Bool} (hf : Machine.fetch P a pc = some ⟨p, .branch (.is (.var x) (.lit (.bool r'))) skip⟩)
    (hx : local? L x = .bool r) (yes : r = r' → FineFor P H S a full L₀ σ₀ n b (pc + 1) L σ) (no : r ≠ r' → FineFor P H S a full L₀ σ₀ n b (pc + 1 + skip) L σ) :
    FineFor P H S a full L₀ σ₀ n b pc L σ :=
  .ask s.answers hf rfl (fun _ _ h => yes (eq_of_beq (test_bool_ok hx h).symm)) fun _ _ h => no fun e => by have := test_bool_ok hx h; subst e; rw [beq_self_eq_true] at this; cases this

/-- Steps 6 and 7 (§10.1.6.3), when a property is there: what is written changes nothing of one that is not configurable that the comparison forbids. -/
theorem Setting.applies {L₀ : Locals M} {v0 : Value M} {k : Key M.toSorts} {d c : Ref}
    (hpost : ∀ (r : Bool) σ', (r = true → AsksNoMore P σ₀ v0 d c) → (specs P).post n%"ValidateAndApplyPropertyDescriptor" L₀ σ₀ (.bool r) σ')
    (there : ∀ o, v0 = .obj o → IsObject σ₀ o → IsPlain P σ₀ o → ∃ p p', own P σ₀ o k = some p ∧ Near p p' ∧ Describes σ₀ c p') (apart : ∀ o, v0 = .obj o → IsObject σ₀ o → IsPlain P σ₀ o → IsTyped σ₀ o → ¬IsNumeric P k)
    (compared : ∀ p, Describes σ₀ c p → isFixed p = true → Compared σ₀ d c) (hL : Args L v0 k.val (.record d) (.record c)) :
    FineFor P H (specs P) n%"ValidateAndApplyPropertyDescriptor" True L₀ σ₀ n b 44 L σ₀ := by
  have at_ := s.has.fetch (a := n%"ValidateAndApplyPropertyDescriptor") (by decide)
  -- "Return *true*."
  have done {n : Nat} {b σ' : M.Store} {L : Locals M} (h : AsksNoMore P σ₀ v0 d c) :
      FineFor P H (specs P) n%"ValidateAndApplyPropertyDescriptor" True L₀ σ₀ n b 86 L σ' := .gives (at_ 86) rfl fun _ _ _ he _ _ => by cases he; exact hpost _ _ fun _ => h
  -- a property that takes the place of one of the other kind, which was configurable
  have replaces {x : Notation.Action} (hx : x = .replaceWithAccessor ∨ x = .replaceWithData) {σ' : M.Store} {cx cx' : List Ref} {e f : Value M} {E : Env M}
      (hr : Act.run x E [k.val, v0, e, f, .record d] σ₀ cx = .ok σ' cx') (hk : (x = .replaceWithData → ¬isAccessor σ₀ d) → ∀ p, Describes σ₀ c p → isFixed p = true → Compared σ₀ d c → False) :
      Stays P σ₀ σ' ∧ AsksNoMore P σ₀ v0 d c := by
    obtain ⟨o, p', rfl, rfl, hn⟩ := replaces_ok hx hr
    have no (p : Property M.toSorts) (hd : Describes σ₀ c p) (hf : isFixed p = true) : False := hk hn p hd hf (compared p hd hf)
    refine ⟨setProp_stays (fun ho hp hq => ?_) fun ho hp q hq hf => ?_, fun p hd hf _ => (no p hd hf).elim⟩
    · obtain ⟨p, p', hq', hnear, hd⟩ := there o rfl ho hp
      -- it is no index of a String, for that is fixed, and no element, for the key is none
      have hfree : indexOf σ₀ o k = none := by
        cases hi : indexOf σ₀ o k with
        | none => rfl
        | some q =>
          have : own P σ₀ o k = some q := by unfold own; rw [hq, hi]; rfl
          rw [this] at hq'; cases hq'
          exact (no p' hd (hnear.fixed.symm.trans (indexOf_fixed hi))).elim
      refine ⟨fun hc => ?_, fun h => h.elim (fun h => h hfree) fun h => apart o rfl ho hp h.1 h.2⟩
      unfold own at hq'
      rw [hq, hfree] at hq'
      obtain ⟨ht, hi⟩ := elementOf_ok (show elementOf P σ₀ o k = some p from hq')
      exact (apart o rfl ho hp ht hi.numeric).elim
    · obtain ⟨p, p', hq', hnear, hd⟩ := there o rfl ho hp
      rw [own_prop hq] at hq'; cases hq'
      exact (no p' hd (hnear.fixed.symm.trans hf)).elim
  -- step 6.c
  have writes {n : Nat} {b : M.Store} {L : Locals M} (hL : Args L v0 k.val (.record d) (.record c)) : FineFor P H (specs P) n%"ValidateAndApplyPropertyDescriptor" True L₀ σ₀ n b 85 L σ₀ := by
    refine .acts s.answers (at_ 85) nofun nofun (vs := [k.val, v0, .record d]) (fun E => (args_are [1, 0, 3]).trans (by simp only [List.map, hL.key, hL.object, hL.desc])) fun E cx σ' cx' hr hl => ?_
    obtain ⟨o, p, p', rfl, hq, hw, rfl⟩ := sets_ok hr
    have same (ho : IsObject σ₀ o) (hp : IsPlain P σ₀ o) : ∃ p', Near p p' ∧ Describes σ₀ c p' := by
      obtain ⟨p₀, p', hq₀, hnear, hd⟩ := there o rfl ho hp
      rw [own_prop hq] at hq₀; cases hq₀; exact ⟨p', hnear, hd⟩
    refine ⟨fun _ => Stays.trans hl (setProp_stays (fun _ _ hn => by rw [hq] at hn; cases hn) fun ho hp q hq' hf => ?_), done fun p₁ hd hf ha => ?_⟩
    · rw [hq] at hq'; cases hq'
      obtain ⟨p₁, hnear, hd⟩ := same ho hp
      exact (compared p₁ hd (hnear.fixed.symm.trans hf)).still_near hd hnear hf hw
    · refine (compared p₁ hd hf).obeys hd fun hc => ?_
      rcases ha hc with h | ⟨o', e, ho, hp⟩
      · exact h
      cases e
      obtain ⟨p₂, hnear, hd'⟩ := same ho hp
      cases p with
      | data v w e f => rcases hnear with rfl | ⟨_, _, _, _, _, rfl⟩ <;> exact absurd hc hd'.data.1
      | accessor g s' e f => obtain ⟨_, _, _, _, _, hn⟩ := written_accessor hw; exact hn
  -- "If _O_ is not *undefined*": nothing is written without an object
  refine .ask s.answers (at_ 44) rfl (fun _ _ _ => ?_) fun E _ ht => ?_
  case refine_2 =>
    obtain ⟨v, w, h₁, h₂, h₃⟩ := is_ok rfl rfl (not_ok ht)
    obtain ⟨rfl, _⟩ := eval_var_ok h₁
    cases h₂
    have hu := isSame_undefined' h₃.symm
    rw [hL.object] at hu
    exact done fun p hd hf ha => (compared p hd hf).obeys hd fun hc => (ha hc).elim id fun ⟨o, e, _⟩ => by rw [hu] at e; cases e
  -- a question about a descriptor
  have asks {g : AlgId} {q : Proc} {Q : M.Store → Ref → Prop} {n pc i x : Nat} {b : M.Store} {L : Locals M} {p : Notation.StepPath} {r : Ref}
      (hf : Machine.fetch P n%"ValidateAndApplyPropertyDescriptor" pc = some ⟨p, .call i (.alg g) [.var x]⟩) (hg : g ∈ writing ++ keeping) (hq : Es2026.def? g = some (.proc q)) (hn : asksNothing g = true)
      (hp : q.params.all (· == .required) = true) (hl : q.params.length = 1) (ht : q.onLimit ≠ .throws) (hs : says P (M := M) g = Invariants.asks Q) (hx : local? L x = .record r)
      (next : ∀ t b', (t = true ↔ Q σ₀ r) → FineFor P H (specs P) n%"ValidateAndApplyPropertyDescriptor" True L₀ σ₀ n b' (pc + 1) (setLocal L i (.bool t)) σ₀) :
      FineFor P H (specs P) n%"ValidateAndApplyPropertyDescriptor" True L₀ σ₀ n b pc L σ₀ :=
    s.asks hf hg hq hn hp hl ht hs (fun E => (args_are [x]).trans (by simp only [List.map, hx])) next
  -- "_Desc_.[[f]] if it has the field, else _current_.[[f]]": whatever it is
  have picks {n pc i : Nat} {b : M.Store} {L : Locals M} {f : Name} {p₀ p₁ p₂ p₃ : Notation.StepPath} (hi : 5 ≤ i)
      (h₀ : Machine.fetch P n%"ValidateAndApplyPropertyDescriptor" pc = some ⟨p₀, .branch (.hasField (.var 3) f) 2⟩)
      (h₁ : Machine.fetch P n%"ValidateAndApplyPropertyDescriptor" (pc + 1) = some ⟨p₁, .eval i (.field (.var 3) f)⟩)
      (h₂ : Machine.fetch P n%"ValidateAndApplyPropertyDescriptor" (pc + 2) = some ⟨p₂, .jump 1⟩)
      (h₃ : Machine.fetch P n%"ValidateAndApplyPropertyDescriptor" (pc + 3) = some ⟨p₃, .eval i (.field (.var 4) f)⟩) (hL : Args L v0 k.val (.record d) (.record c))
      (next : ∀ L', Args L' v0 k.val (.record d) (.record c) → FineFor P H (specs P) n%"ValidateAndApplyPropertyDescriptor" True L₀ σ₀ n b (pc + 4) L' σ₀) :
      FineFor P H (specs P) n%"ValidateAndApplyPropertyDescriptor" True L₀ σ₀ n b pc L σ₀ :=
    .ask s.answers h₀ rfl (fun _ _ _ => .read s.answers h₁ rfl fun _ _ _ _ => .jump h₂ (next _ (hL.set i hi))) fun _ _ _ => .read s.answers h₃ rfl fun _ _ _ _ => next _ (hL.set i hi)
  -- step 6.b, and then 6.c
  have second {n : Nat} {b : M.Store} {L : Locals M} (hL : Args L v0 k.val (.record d) (.record c)) : FineFor P H (specs P) n%"ValidateAndApplyPropertyDescriptor" True L₀ σ₀ n b 65 L σ₀ := by
    refine asks (at_ 65) (by decide) rfl rfl rfl rfl (by decide) (Q := isAccessor) rfl hL.current fun t b hc => ?_
    have h10 := hL.got (v := .bool t) 10
    have hL := hL.set (v := .bool t) 10
    -- whether the two are of different kinds
    have third {n : Nat} {b : M.Store} {L : Locals M} {t' : Bool} (hL : Args L v0 k.val (.record d) (.record c)) (h12 : local? L 12 = .bool t')
        (ht : t' = true → isAccessor σ₀ c ∧ isData σ₀ d) : FineFor P H (specs P) n%"ValidateAndApplyPropertyDescriptor" True L₀ σ₀ n b 74 L σ₀ := by
      refine s.branch_flag (at_ 74) h12 (fun e => ?_) fun _ => writes hL
      obtain ⟨hca, hdd⟩ := ht e
      refine picks (by decide) (at_ 75) (at_ 76) (at_ 77) (at_ 78) hL fun L hL => picks (by decide) (at_ 79) (at_ 80) (at_ 81) (at_ 82) hL fun L hL => ?_
      refine .acts s.answers (at_ 83) nofun nofun (vs := [k.val, v0, local? L 5, local? L 6, .record d]) (fun E => (args_are [1, 0, 5, 6, 3]).trans (by simp only [List.map, hL.key, hL.object, hL.desc]))
        fun E cx σ' cx' hr hl => ?_
      obtain ⟨hst, hal⟩ := replaces (.inr rfl) hr fun hn p _ _ hcmp => hn rfl ((hcmp.kind (.inr hdd)).2 hca)
      exact ⟨fun _ => Stays.trans hl hst, .jump (at_ 84) (done hal)⟩
    refine s.branch_flag (at_ 66) h10 (fun e => ?_) fun _ => ?_
    · refine asks (at_ 67) (by decide) rfl rfl rfl rfl (by decide) (Q := isData) rfl hL.desc fun t' b hd => ?_
      have h11 := hL.got (v := .bool t') 11
      have hL := hL.set (v := .bool t') 11
      refine s.branch_flag (at_ 68) h11 (fun e' => ?_) fun _ => ?_
      · exact .read s.answers (at_ 69) rfl fun _ _ _ he => by cases he; exact .jump (at_ 70) (.jump (at_ 72) (third (hL.set 12) (hL.got 12) fun _ => ⟨hc.1 e, hd.1 e'⟩))
      · exact .read s.answers (at_ 71) rfl fun _ _ _ he => by cases he; exact .jump (at_ 72) (third (hL.set 12) (hL.got 12) nofun)
    · exact .read s.answers (at_ 73) rfl fun _ _ _ he => by cases he; exact third (hL.set 12) (hL.got 12) nofun
  -- step 6.a
  refine asks (at_ 45) (by decide) rfl rfl rfl rfl (by decide) (Q := isData) rfl hL.current fun t b hc => ?_
  have h7 := hL.got (v := .bool t) 7
  have hL := hL.set (v := .bool t) 7
  have first {n : Nat} {b : M.Store} {L : Locals M} {t' : Bool} (hL : Args L v0 k.val (.record d) (.record c)) (h9 : local? L 9 = .bool t')
      (ht : t' = true → isData σ₀ c ∧ isAccessor σ₀ d) : FineFor P H (specs P) n%"ValidateAndApplyPropertyDescriptor" True L₀ σ₀ n b 54 L σ₀ := by
    refine s.branch_flag (at_ 54) h9 (fun e => ?_) fun _ => second hL
    obtain ⟨hcd, hda⟩ := ht e
    refine picks (by decide) (at_ 55) (at_ 56) (at_ 57) (at_ 58) hL fun L hL => picks (by decide) (at_ 59) (at_ 60) (at_ 61) (at_ 62) hL fun L hL => ?_
    refine .acts s.answers (at_ 63) nofun nofun (vs := [k.val, v0, local? L 5, local? L 6, .record d]) (fun E => (args_are [1, 0, 5, 6, 3]).trans (by simp only [List.map, hL.key, hL.object, hL.desc]))
      fun E cx σ' cx' hr hl => ?_
    obtain ⟨hst, hal⟩ := replaces (.inl rfl) hr fun _ p hp _ hcmp => by
      have hca := (hcmp.kind (.inl hda)).1 hda
      cases p with
      | data v w e f => exact hp.data.1 hca
      | accessor g s' e f => exact hp.accessor.2 hcd
    exact ⟨fun _ => Stays.trans hl hst, .jump (at_ 64) (done hal)⟩
  refine s.branch_flag (at_ 46) h7 (fun e => ?_) fun _ => ?_
  · refine asks (at_ 47) (by decide) rfl rfl rfl rfl (by decide) (Q := isAccessor) rfl hL.desc fun t' b hd => ?_
    have h8 := hL.got (v := .bool t') 8
    have hL := hL.set (v := .bool t') 8
    refine s.branch_flag (at_ 48) h8 (fun e' => ?_) fun _ => ?_
    · exact .read s.answers (at_ 49) rfl fun _ _ _ he => by cases he; exact .jump (at_ 50) (.jump (at_ 52) (first (hL.set 9) (hL.got 9) fun _ => ⟨hc.1 e, hd.1 e'⟩))
    · exact .read s.answers (at_ 51) rfl fun _ _ _ he => by cases he; exact .jump (at_ 52) (first (hL.set 9) (hL.got 9) nofun)
  · exact .read s.answers (at_ 53) rfl fun _ _ _ he => by cases he; exact first (hL.set 9) (hL.got 9) nofun

/-! ### Steps 3 to 5, and the whole -/

omit s in
/-- A field of a Record is a truth value. -/
theorem field_is_ok {x : Nat} {d : Ref} {f : Name} {r t : Bool} (hx : local? L x = .record d) (h : test E L (.is (.field (.var x) f) (.lit (.bool t))) σ = .ok r σ') :
    (r = true → M.field σ d f = .bool t) ∧ (r = false → M.field σ d f ≠ .bool t) := by
  obtain ⟨v, w, h₁, h₂, h₃⟩ := is_ok rfl rfl h
  obtain ⟨rfl, _⟩ := field_ok hx h₁
  cases h₂
  refine ⟨fun hr => isSame_bool (by rw [← h₃]; exact hr), fun hr e => ?_⟩
  rw [e, isSame_same_bool, hr] at h₃; cases h₃

/-- Steps 3 to 5 (§10.1.6.3), when a property is there, and everything after them. -/
theorem Setting.compares {L₀ : Locals M} {v0 v3 v4 : Value M} {k : Key M.toSorts}
    (hpost : ∀ (r : Bool) σ', (r = true → ∀ d c, v3 = .record d → v4 = .record c → AsksNoMore P σ₀ v0 d c) → (specs P).post n%"ValidateAndApplyPropertyDescriptor" L₀ σ₀ (.bool r) σ')
    (there : ∀ o, v0 = .obj o → IsObject σ₀ o → IsPlain P σ₀ o → ∃ p p' c, own P σ₀ o k = some p ∧ Near p p' ∧ v4 = .record c ∧ Describes σ₀ c p')
    (apart : ∀ o, v0 = .obj o → IsObject σ₀ o → IsPlain P σ₀ o → IsTyped σ₀ o → ¬IsNumeric P k) (hL : Args L v0 k.val v3 v4) :
    FineFor P H (specs P) n%"ValidateAndApplyPropertyDescriptor" True L₀ σ₀ n b 12 L σ₀ := by
  have at_ := s.has.fetch (a := n%"ValidateAndApplyPropertyDescriptor") (by decide)
  refine .sure s.answers (at_ 12) rfl fun _ _ ht => ?_
  obtain ⟨c, hc⟩ := isFullyPopulated_record (pred_var_ok ht)
  rw [hL.current] at hc; subst hc
  have there (o : Ref) (e : v0 = .obj o) (ho : IsObject σ₀ o) (hp : IsPlain P σ₀ o) : ∃ p p', own P σ₀ o k = some p ∧ Near p p' ∧ Describes σ₀ c p' := by
    obtain ⟨p, p', c', h₁, h₂, h₃, h₄⟩ := there o e ho hp
    cases h₃; exact ⟨p, p', h₁, h₂, h₄⟩
  -- "Return *false*."
  have refuses {n pc : Nat} {b : M.Store} {L : Locals M} {p : Notation.StepPath} (hf : Machine.fetch P n%"ValidateAndApplyPropertyDescriptor" pc = some ⟨p, .ret (.lit (.bool false))⟩) :
      FineFor P H (specs P) n%"ValidateAndApplyPropertyDescriptor" True L₀ σ₀ n b pc L σ₀ := .gives hf rfl fun _ _ _ he _ _ => by cases he; exact hpost _ _ nofun
  refine .ask s.answers (at_ 13) rfl (fun _ _ ht => ?_) fun _ _ ht => ?_
  · -- "If _Desc_ does not have any fields, return *true*."
    obtain ⟨d, hd, hn⟩ := hasNoFields_ok (pred_var_ok ht)
    rw [hL.desc] at hd; subst hd
    refine .gives (at_ 14) rfl fun _ _ _ he _ _ => ?_
    cases he
    refine hpost _ _ fun _ d' c' e₁ e₂ p hdes hf _ => ?_
    cases e₁; cases e₂
    exact (Compared.of_none hn).obeys hdes fun _ hd => hd.elim (fun hd => hd (hn _)) fun hd => hd (hn _)
  obtain ⟨d, hd⟩ := hasNoFields_record (pred_var_ok ht)
  rw [hL.desc] at hd; subst hd
  have last {n : Nat} {b : M.Store} {L : Locals M} (hL : Args L v0 k.val (.record d) (.record c)) (h : ∀ p, Describes σ₀ c p → isFixed p = true → Compared σ₀ d c) :
      FineFor P H (specs P) n%"ValidateAndApplyPropertyDescriptor" True L₀ σ₀ n b 44 L σ₀ :=
    s.applies (fun r σ' h => hpost r σ' fun hr d' c' e₁ e₂ => by cases e₁; cases e₂; exact h hr) there apart h hL
  -- what step 5 returns
  refine .ask s.answers (at_ 15) rfl (fun _ _ ht => ?_) fun _ _ ht => last hL fun p hp hf => ?_
  case refine_2 => exact absurd ((hp.configurable).trans (by rw [hf]; rfl)) ((field_is_ok hL.current ht).2 rfl)
  refine .ask s.answers (at_ 16) rfl (fun _ _ _ => refuses (at_ 17)) fun _ _ h₁ => ?_
  have configurable := without_flag hL.desc h₁
  refine .ask s.answers (at_ 18) rfl (fun _ _ _ => refuses (at_ 19)) fun _ _ h₂ => ?_
  have enumerable := without_other hL.desc hL.current h₂
  -- a question about a descriptor
  have asks {g : AlgId} {q : Proc} {Q : M.Store → Ref → Prop} {n pc i x : Nat} {b : M.Store} {L : Locals M} {p : Notation.StepPath} {r : Ref}
      (hf : Machine.fetch P n%"ValidateAndApplyPropertyDescriptor" pc = some ⟨p, .call i (.alg g) [.var x]⟩) (hg : g ∈ writing ++ keeping) (hq : Es2026.def? g = some (.proc q)) (hn : asksNothing g = true)
      (hp : q.params.all (· == .required) = true) (hl : q.params.length = 1) (ht : q.onLimit ≠ .throws) (hs : says P (M := M) g = Invariants.asks Q) (hx : local? L x = .record r)
      (next : ∀ t b', (t = true ↔ Q σ₀ r) → FineFor P H (specs P) n%"ValidateAndApplyPropertyDescriptor" True L₀ σ₀ n b' (pc + 1) (setLocal L i (.bool t)) σ₀) :
      FineFor P H (specs P) n%"ValidateAndApplyPropertyDescriptor" True L₀ σ₀ n b pc L σ₀ :=
    s.asks hf hg hq hn hp hl ht hs (fun E => (args_are [x]).trans (by simp only [List.map, hx])) next
  -- steps 5.d and 5.e
  have values {n : Nat} {b : M.Store} {L : Locals M} (hL : Args L v0 k.val (.record d) (.record c)) (kind : isAccessor σ₀ d ∨ isData σ₀ d → (isAccessor σ₀ d ↔ isAccessor σ₀ c)) :
      FineFor P H (specs P) n%"ValidateAndApplyPropertyDescriptor" True L₀ σ₀ n b 32 L σ₀ := by
    refine asks (at_ 32) (by decide) rfl rfl rfl rfl (by decide) (Q := isAccessor) rfl hL.current fun t b hc => ?_
    have h7 := hL.got (v := .bool t) 7
    have hL := hL.set (v := .bool t) 7
    refine s.branch_flag (at_ 33) h7 (fun e => ?_) fun e => ?_
    · have hca := hc.1 e
      refine .ask s.answers (at_ 34) rfl (fun _ _ _ => refuses (at_ 35)) fun _ _ h₃ => ?_
      refine .ask s.answers (at_ 36) rfl (fun _ _ _ => refuses (at_ 37)) fun _ _ h₄ => .jump (at_ 38) (last hL fun p _ _ => ?_)
      exact ⟨configurable, enumerable, kind, fun _ => without_change hL.desc hL.current h₃, fun _ => without_change hL.desc hL.current h₄, fun hn => absurd hca hn, fun hn => absurd hca hn⟩
    · have hcd : ¬isAccessor σ₀ c := fun h => e (hc.2 h)
      refine .ask s.answers (at_ 39) rfl (fun _ _ h₃ => ?_) fun _ _ h₃ => last hL fun p _ _ => ?_
      case refine_2 =>
        have hw := (field_is_ok hL.current h₃).2 rfl
        exact ⟨configurable, enumerable, kind, fun h => absurd h hcd, fun h => absurd h hcd, fun _ h => absurd h hw, fun _ h => absurd h hw⟩
      refine .ask s.answers (at_ 40) rfl (fun _ _ _ => refuses (at_ 41)) fun _ _ h₄ => ?_
      have writable := without_flag hL.desc h₄
      refine .ask s.answers (at_ 42) rfl (fun _ _ h₅ => ?_) fun _ _ h₅ => last hL fun p _ _ => ?_
      case refine_2 =>
        exact ⟨configurable, enumerable, kind, fun h => absurd h hcd, fun h => absurd h hcd, fun _ _ => writable,
          fun _ _ => .inl (Classical.byContradiction fun hn => absurd ((hasField_ok hL.desc h₅).2 hn) nofun)⟩
      -- "return SameValue(_Desc_.[[Value]], _current_.[[Value]])"
      refine .gives (at_ 43) rfl fun _ r _ he _ _ => ?_
      obtain ⟨u, w, h₆, h₇, rfl⟩ := same_ok rfl rfl he
      obtain ⟨rfl, _⟩ := field_ok hL.desc h₆
      obtain ⟨rfl, _⟩ := field_ok hL.current h₇
      refine hpost _ _ fun hr d' c' e₁ e₂ p hdes hf _ => ?_
      cases e₁; cases e₂
      refine Compared.obeys (c := c) ?_ hdes fun h => absurd h hcd
      exact ⟨configurable, enumerable, kind, fun h => absurd h hcd, fun h => absurd h hcd, fun _ _ => writable, fun _ _ => .inr hr⟩
  -- step 5.c: whether the two are of different kinds
  have kinds {n : Nat} {b : M.Store} {L : Locals M} {t : Bool} (hL : Args L v0 k.val (.record d) (.record c)) (h10 : local? L 10 = .bool t)
      (kind : t = false → isAccessor σ₀ d ∨ isData σ₀ d → (isAccessor σ₀ d ↔ isAccessor σ₀ c)) : FineFor P H (specs P) n%"ValidateAndApplyPropertyDescriptor" True L₀ σ₀ n b 30 L σ₀ :=
    s.branch_flag (at_ 30) h10 (fun _ => refuses (at_ 31)) fun e => values hL (kind (by cases t <;> first | rfl | exact absurd rfl e))
  refine asks (at_ 20) (by decide) rfl rfl rfl rfl (by decide) (Q := fun σ d => ¬isAccessor σ d ∧ ¬isData σ d) rfl hL.desc fun t b hg => ?_
  have h7 := hL.got (v := .bool t) 7
  have hL := hL.set (v := .bool t) 7
  refine s.branch_flag (at_ 21) h7 (fun e => ?_) fun e => ?_
  · refine asks (at_ 22) (by decide) rfl rfl rfl rfl (by decide) (Q := isAccessor) rfl hL.desc fun t₁ b hd => ?_
    have h8 := hL.got (v := .bool t₁) 8
    have hL := hL.set (v := .bool t₁) 8
    refine asks (at_ 23) (by decide) rfl rfl rfl rfl (by decide) (Q := isAccessor) rfl hL.current fun t₂ b hc => ?_
    have h8 := (local_set (L := setLocal (setLocal L 7 (.bool t)) 8 (.bool t₁)) (v := .bool t₂) (show 9 ≠ 8 by decide)).trans h8
    have h9 := hL.got (v := .bool t₂) 9
    have hL := hL.set (v := .bool t₂) 9
    refine .ask s.answers (at_ 24) rfl (fun _ _ _ => ?_) fun _ _ h₃ => ?_
    · exact .read s.answers (at_ 25) rfl fun _ _ _ he => by cases he; exact .jump (at_ 26) (.jump (at_ 28) (kinds (hL.set 10) (hL.got 10) nofun))
    · refine .read s.answers (at_ 27) rfl fun _ _ _ he => ?_
      cases he
      refine .jump (at_ 28) (kinds (hL.set 10) (hL.got 10) fun _ _ => ?_)
      obtain ⟨v, w, h₄, h₅, h₆⟩ := is_ok rfl rfl (not_ok h₃)
      obtain ⟨rfl, _⟩ := eval_var_ok h₄
      obtain ⟨rfl, _⟩ := eval_var_ok h₅
      rw [h8, h9] at h₆
      have : t₁ = t₂ := by have := isSame_bool h₆.symm; injection this
      rw [← hd, ← hc, this]
  · refine .read s.answers (at_ 29) rfl fun _ _ _ he => ?_
    cases he
    refine kinds (hL.set 10) (hL.got 10) fun _ hk => ?_
    obtain ⟨h₁, h₂⟩ := hg.1 (by cases t <;> first | exact absurd rfl e | rfl)
    exact hk.elim (fun h => absurd h h₁) fun h => absurd h h₂

omit s in
/-- "_P_ is a property key" (step 1). -/
theorem key_ok {x : Nat} {r : Bool} (h : test E L (.isA (.var x) (.kind .propertyKey)) σ = .ok r σ') : r = true → ∃ k : Key M.toSorts, local? L x = k.val := by
  rintro rfl
  unfold test isAOf at h
  cases he : Machine.eval E L (.var x) σ with
  | fail _ _ => rw [he] at h; cases h
  | ok v σ₁ =>
    obtain ⟨hv, rfl⟩ := eval_var_ok he
    rw [he] at h
    have h : Res.ok (isA E σ₁ (.kind .propertyKey) v) σ₁ = .ok true σ' := h
    injection h with h _
    rw [hv]
    cases v with
    | str s => exact ⟨.str s, rfl⟩
    | sym r => exact ⟨.sym r, rfl⟩
    | _ => cases h

/-- ValidateAndApplyPropertyDescriptor (§10.1.6.3) as a whole. -/
theorem Setting.validate {ws : List (Value M)} (hlen : ws.length = 5) (hasks : AsksRight P σ₀ ws) :
    FineFor P H (specs P) n%"ValidateAndApplyPropertyDescriptor" True (initialLocals ws 13) σ₀ n σ₀ 0 (initialLocals ws 13) σ₀ := by
  obtain ⟨v0, v1, v2, v3, v4, rfl⟩ : ∃ v0 v1 v2 v3 v4, ws = [v0, v1, v2, v3, v4] := by
    rcases ws with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩ <;> first | exact ⟨_, _, _, _, _, rfl⟩ | cases hlen
  clear hlen
  have at_ := s.has.fetch (a := n%"ValidateAndApplyPropertyDescriptor") (by decide)
  refine .sure s.answers (at_ 0) rfl fun _ _ ht => ?_
  obtain ⟨k, hk⟩ := key_ok ht rfl
  obtain rfl : v1 = k.val := hk
  have hL : Args (initialLocals [v0, k.val, v2, v3, v4] 13) v0 k.val v3 v4 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hpost (r : Bool) (σ' : M.Store) (h : r = true → (v4 = .undefined → v2 ≠ .bool false) ∧ ∀ d c, v3 = .record d → v4 = .record c → AsksNoMore P σ₀ v0 d c) :
      (specs P).post n%"ValidateAndApplyPropertyDescriptor" (initialLocals [v0, k.val, v2, v3, v4] 13) σ₀ (.bool r) σ' :=
    s.post (a := n%"ValidateAndApplyPropertyDescriptor") (by decide) rfl rfl ⟨⟨r, rfl⟩, fun o k' e d c hws hr => by
      injection hws with e₀ hws
      injection hws with e₁ hws
      injection hws with e₂ hws
      injection hws with e₃ hws
      injection hws with e₄ _
      subst e₀ e₂ e₄
      obtain ⟨h₁, h₂⟩ := h (by injection hr)
      exact ⟨h₁, fun c' e => h₂ d c' e₃ e⟩⟩
  refine .ask s.answers (at_ 1) rfl (fun _ _ h₁ => ?_) fun _ _ h₁ => ?_
  case refine_2 =>
    have hn : v4 ≠ .undefined := by
      rintro rfl
      obtain ⟨v, w, h₂, h₃, h₄⟩ := is_ok rfl rfl h₁
      cases h₂; cases h₃; cases h₄
    refine s.compares (fun r σ' h => hpost r σ' fun hr => ⟨fun e => absurd e hn, h hr⟩) (fun o e ho hp => ?_) (fun o e ho hp => by subst e; exact (hasks o k v2 v3 v4 rfl ho hp).2.2) hL
    subst e
    exact (hasks o k v2 v3 v4 rfl ho hp).2.1.resolve_left fun h => hn h.2
  -- the property is new
  obtain ⟨v, w, h₂, h₃, h₄⟩ := is_ok rfl rfl h₁
  obtain ⟨rfl, _⟩ := eval_var_ok h₂
  cases h₃
  obtain rfl : v4 = .undefined := isSame_undefined' h₄.symm
  refine .ask s.answers (at_ 2) rfl (fun _ _ _ => .gives (at_ 3) rfl fun _ _ _ he _ _ => by cases he; exact hpost _ _ nofun) fun _ _ h₅ => ?_
  have extensible : v2 ≠ .bool false := by
    obtain ⟨v, w, h₆, h₇, h₈⟩ := is_ok rfl rfl h₅
    obtain ⟨rfl, _⟩ := eval_var_ok h₆
    cases h₇
    intro e
    have : isSame v2 (.bool false) = true := by rw [e]; rfl
    exact absurd (h₈.trans this) nofun
  have open_ (o : Ref) (e : v0 = .obj o) (ho : IsObject σ₀ o) (hp : IsPlain P σ₀ o) : own P σ₀ o k = none ∧ ¬IsClosed σ₀ o ∧ (IsTyped σ₀ o → ¬IsNumeric P k) := by
    subst e
    obtain ⟨he, ht, hn⟩ := hasks o k v2 v3 .undefined rfl ho hp
    refine ⟨?_, fun hc => extensible (he.trans hc), hn⟩
    rcases ht with ⟨h, _⟩ | ⟨_, _, _, _, _, h, _⟩
    · exact h
    · cases h
  have allow : (Val.undefined = (.undefined : Value M) → v2 ≠ .bool false) ∧ ∀ d c, v3 = .record d → (.undefined : Value M) = .record c → AsksNoMore P σ₀ v0 d c := ⟨fun _ => extensible, nofun⟩
  refine .ask s.answers (at_ 4) rfl (fun _ _ _ => .gives (at_ 5) rfl fun _ _ _ he _ _ => by cases he; exact hpost _ _ fun _ => allow) fun _ _ _ => ?_
  -- what is written
  have creates {n pc : Nat} {b : M.Store} {L : Locals M} {x : Notation.Action} {p : Notation.StepPath} (hx : x = .createAccessorProperty ∨ x = .createDataProperty)
      (hf : Machine.fetch P n%"ValidateAndApplyPropertyDescriptor" pc = some ⟨p, .act x [.var 1, .var 0, .var 3]⟩) (hL : Args L v0 k.val v3 .undefined)
      (next : ∀ σ', FineFor P H (specs P) n%"ValidateAndApplyPropertyDescriptor" True (initialLocals [v0, k.val, v2, v3, .undefined] 13) σ₀ n b (pc + 1) L σ') :
      FineFor P H (specs P) n%"ValidateAndApplyPropertyDescriptor" True (initialLocals [v0, k.val, v2, v3, .undefined] 13) σ₀ n b pc L σ₀ := by
    refine .acts s.answers hf (by rcases hx with rfl | rfl <;> exact nofun) (by rcases hx with rfl | rfl <;> exact nofun) (vs := [k.val, v0, v3])
      (fun E => (args_are [1, 0, 3]).trans (by simp only [List.map, hL.key, hL.object, hL.desc])) fun E cx σ' cx' hr hl => ⟨fun _ => Stays.trans hl ?_, next σ'⟩
    obtain ⟨o, p, rfl, rfl⟩ := creates_ok hx hr
    exact setProp_stays (fun ho hp _ => ⟨(open_ o rfl ho hp).2.1, fun h => h.elim (fun h => h (own_none.1 (open_ o rfl ho hp).1).2.1) fun h => (open_ o rfl ho hp).2.2 h.1 h.2⟩) fun ho hp q hq _ => by rw [(own_none.1 (open_ o rfl ho hp).1).1] at hq; cases hq
  have done {n : Nat} {b σ' : M.Store} {L : Locals M} : FineFor P H (specs P) n%"ValidateAndApplyPropertyDescriptor" True (initialLocals [v0, k.val, v2, v3, .undefined] 13) σ₀ n b 11 L σ' :=
    .gives (at_ 11) rfl fun _ _ _ he _ _ => by cases he; exact hpost _ _ fun _ => allow
  refine s.named (at_ 6) (by decide) rfl rfl rfl rfl (vs := [v3]) (fun E => rfl) fun r σ' b' _ _ h => ?_
  rcases h with ⟨_, h⟩ | ⟨rfl, _⟩
  · cases h
  have hL := hL.set (v := r) 7
  refine .ask s.answers (at_ 7) rfl (fun _ _ _ => ?_) fun _ _ _ => ?_
  · exact creates (.inl rfl) (at_ 8) hL fun σ' => .jump (at_ 9) done
  · exact creates (.inr rfl) (at_ 10) hL fun σ' => done

theorem validate_fine {L₀ : Locals M} (hpre : (specs P).pre n%"ValidateAndApplyPropertyDescriptor" L₀ σ₀) : FineFor P H (specs P) n%"ValidateAndApplyPropertyDescriptor" True L₀ σ₀ n σ₀ 0 L₀ σ₀ := by
  obtain ⟨ws, hl, rfl⟩ := begins_steps (s.has.def? (a := n%"ValidateAndApplyPropertyDescriptor") (by decide) rfl) hpre.1
  exact s.validate hl (hpre.2.1 rfl ws rfl hl)

theorem validate_passes : PassesOn P H (specs (M := M) P) n%"ValidateAndApplyPropertyDescriptor" :=
  .of_fine s.answers s.plain (fun h => absurd (show n%"ValidateAndApplyPropertyDescriptor" = n%"MakeBasicObject" from h) (by decide)) fun _ _ hpre _ => validate_fine s hpre

theorem validate_returns : ReturnsWell P H (specs (M := M) P) n%"ValidateAndApplyPropertyDescriptor" := .of_fine s.answers s.plain (validate_passes s) fun _ _ hpre _ => (validate_fine s hpre).weaken

end

end EcmaEngine.Invariants
