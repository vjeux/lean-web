import EcmaEngine.SaySame
import EcmaEngine.Model
import EcmaEngine.Profile

/-!
# Relations that would be too weak

`SaySame` lets two answers have other addresses for what is new. Here a program could tell two answers apart that a weaker relation takes for the same (spec 005 FR13): two objects in place of one
object twice, an object that was there in place of a new one, and a new one with something else in it.
-/

namespace EcmaEngine.SaySameTest

open Ecma Ecma.Machine EcmaEngine.ShortcutCorrect

abbrev M : Model := model .test262

/-- A store with one empty List, and with one more of the same kind, and with a third one. -/
def one : Ref × M.Store := M.alloc M.empty n%"List" []
def two : Ref × M.Store := M.alloc one.2 n%"List" []
def three : Ref × M.Store := M.alloc two.2 n%"List" []

/-- spec 011 FR4, spec 005 FR13 (§5.2.8): `[a, a]` doesn't say the same as `[a, b]` for two new objects, whatever is in them: a program asks whether the two are one. A relation that lets an address be related to two of them,
place by place, would take them for the same. -/
theorem not_two_for_one (σ : M.Store) (vs : List (Value M)) (τ τ' : M.Store) {a b c : Ref} (new : ∀ r, r = a ∨ r = b ∨ r = c → ¬ ShortcutCorrect.Known σ vs r) (ne : b ≠ c) :
    ¬ SaySame σ vs (.completion n%"normal" (.obj a) (.obj a)) τ (.completion n%"normal" (.obj b) (.obj c)) τ' := fun h => by
  cases h with
  | exactly => exact ne rfl
  | but agree value =>
    have refs := value.refs
    rw [refs_completion, refs_completion] at refs
    cases refs with
    | cons hb rest => cases rest with
      | cons hc _ =>
        rcases hb with hb | ⟨_, k, _⟩
        · rcases hc with hc | ⟨_, k, _⟩
          · exact ne (agree.one hb hc)
          · exact new a (.inl rfl) k
        · exact new a (.inl rfl) k

/-- spec 011 FR4, spec 005 FR13: a new object doesn't say the same as one that was there: something that was there can lead to that one, and a write to it is seen. -/
theorem not_an_old_one_for_a_new_one (σ : M.Store) (vs : List (Value M)) (τ τ' : M.Store) {old new : Ref} (there : There σ old) (fresh : ¬ ShortcutCorrect.Known σ vs new) :
    ¬ SaySame σ vs (.obj new) τ (.obj old) τ' ∧ ¬ SaySame σ vs (.obj old) τ (.obj new) τ' := by
  have ne : new ≠ old := fun e => fresh (e ▸ .there there)
  constructor
  · intro h
    cases h with
    | exactly => exact ne rfl
    | but agree value => cases value.refs with
      | cons h _ =>
        rcases h with h | ⟨_, k, _⟩
        · exact ne (agree.only h (agree.own there))
        · exact fresh k
  · intro h
    cases h with
    | exactly => exact ne rfl
    | but agree value => cases value.refs with
      | cons h _ =>
        rcases h with h | ⟨e, _⟩
        · exact ne (agree.one h (agree.own there))
        · exact ne e.symm

/-- spec 011 FR4, spec 005 FR13: a new List without elements doesn't say the same as a new one with an element. -/
theorem not_with_something_else (σ : M.Store) (vs : List (Value M)) (τ τ' : M.Store) {a b : Ref} (new : ¬ ShortcutCorrect.Known σ vs a) (empty : M.contents τ a = listOf []) (full : M.contents τ' b = listOf [.undefined]) :
    ¬ SaySame σ vs (.list a) τ (.list b) τ' := fun h => by
  have ne : ∀ {R : Ref → Ref → Prop}, ¬ (listOf (M := M) []).Same R (listOf [.undefined]) := fun h => by cases h.elems
  cases h with
  | exactly => rw [empty] at full; exact absurd (congrArg Contents.elems full) nofun
  | but agree value =>
    cases value.refs with
    | cons h _ =>
      rcases h with h | ⟨_, k, _⟩
      · have := agree.same h; rw [empty, full] at this; exact ne this
      · exact new k

/-- spec 011 FR4: and two new Lists without elements do say the same at different addresses, whatever else was made: here the second and the third one that this store has. -/
theorem another_address_says_the_same : two.1 ≠ three.1 ∧ SaySame one.2 [] (.list two.1) two.2 (.list three.1) three.2 := by
  have fresh : M.contents one.2 three.1 = .none M.toSorts := by
    by_cases e : M.contents one.2 three.1 = .none M.toSorts
    · exact e
    · have := M.laws.alloc_new two.2 n%"List" []
      have kept : M.contents two.2 three.1 = M.contents one.2 three.1 := by
        refine (M.laws.alloc_contents one.2 n%"List" [] three.1).trans (ite_eq_right fun h => ?_)
        exact absurd h (by decide +kernel)
      exact absurd (kept.symm.trans this) e
  refine ⟨by decide +kernel, .list (es := []) (M.laws.alloc_new ..) fresh ((M.laws.alloc_contents ..).trans (ite_eq_left rfl)) ((M.laws.alloc_contents ..).trans (ite_eq_left rfl)) nofun
    (fun s h => (M.laws.alloc_contents ..).trans (ite_eq_right h)) fun s hs => ?_⟩
  have keep (σ : M.Store) (r : Ref) (h : M.contents σ r ≠ .none M.toSorts) : M.contents (M.alloc σ n%"List" []).2 r = M.contents σ r :=
    (M.laws.alloc_contents ..).trans (ite_eq_right fun e => h (by rw [e]; exact M.laws.alloc_new ..))
  have first := keep one.2 s hs
  exact (keep two.2 s (by rw [show M.contents two.2 s = _ from first]; exact hs)).trans first

end EcmaEngine.SaySameTest
