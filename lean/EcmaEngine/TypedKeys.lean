import EcmaEngine.StringKeys
import EcmaEngine.TypedArrays

/-!
# The keys of TypedArrays (§10.4.5.8)

The [[OwnPropertyKeys]] of a TypedArray makes a text of the index of each element, and puts the keys behind them that are in the store. It leaves integer indices out there, of which there are none
(`IsPlain.apart`).
-/

namespace EcmaEngine.Invariants

open Ecma Ecma.Machine EcmaEngine.ShortcutCorrect EcmaEngine.Additions KernelTest

variable {M : Model} {H : HostOps M} {P : Machine.Program} {L₀ L : Locals M} {σ₀ b σ σ' : M.Store} {n : Nat}

/-- What has been seen of a TypedArray is so after anything new has come. -/
theorem IsWitness.kept {r o : Ref} (h : IsWitness σ r o) (hs : IsSeated P σ o) (hk : Keeps σ σ') : IsWitness σ' r o := by
  obtain ⟨u, hu, hou, _⟩ := hs.buffer
  have hr : There σ r := there_of_field (f := n%"Object") (by rw [h.object]; exact nofun)
  have ho : There σ o := there_of_field (f := n%"ViewedArrayBuffer") (by rw [hu]; exact nofun)
  refine ⟨(Properties.kept_field hk hr _).trans h.object, fun v hv hd => ?_, fun v hv hd => ?_⟩
  all_goals
    rw [Properties.kept_field hk ho, hu] at hv; cases hv
    rw [Properties.kept_field hk hou.there] at hd
    rw [Properties.kept_field hk hr]
  · exact h.detached u hu hd
  · rw [Properties.kept_field hk hou.there]; exact h.bytes u hu hd

/-- The keys of a TypedArray are the texts of the indices of its elements and the keys in the store, each once. -/
theorem typed_keys {o : Ref} (hs : IsSeated P σ₀ o) (apart : ∀ k, IsNumeric P k → M.prop σ₀ o k = none) (once : (M.propKeys σ₀ o).Nodup) {vs : List (Value M)} (hp : vs.Perm ((M.propKeys σ₀ o).map Key.val)) :
    ∃ ks : List (Key M.toSorts), (List.range (elementsIn P σ₀ o)).map (fun i => .str (textOf M i)) ++ vs = ks.map Key.val ∧ ks.Nodup ∧ ∀ k, k ∈ ks ↔ own P σ₀ o k ≠ none := by
  have hr := hs.numbers
  have hi := hs.indices
  have hlen : elementsIn P σ₀ o ≤ 4294967295 := Nat.le_trans hs.room_le (by decide)
  have below (k : Key M.toSorts) : (∃ i, i < elementsIn P σ₀ o ∧ k = .str (textOf M i)) ↔ IsIndexBelow (elementsIn P σ₀ o) k := by
    constructor
    · rintro ⟨i, h, rfl⟩; exact ⟨_, i, rfl, (array_integer.1 (textOf_is hr hi (Nat.lt_of_lt_of_le h hlen)).2).1, h⟩
    · rintro ⟨t, i, rfl, ht, h⟩; exact ⟨i, h, by rw [textOf_unique hr hi (Nat.lt_of_lt_of_le h hlen) (array_integer.2 ⟨ht, Nat.lt_of_lt_of_le h hlen⟩)]⟩
  obtain ⟨ks, hks, h₁, h₂⟩ := indexed_keys hr hi hlen (fun i h => apart _ ((below _).1 ⟨i, h, rfl⟩).numeric) once hp
  refine ⟨ks, hks, h₁, fun k => ?_⟩
  have he : IsIndexBelow (elementsIn P σ₀ o) k ↔ elementOf P σ₀ o k ≠ none := by
    unfold elementOf
    by_cases h : IsIndexBelow (elementsIn P σ₀ o) k
    · rw [ite_eq_left ⟨hs.typed, h⟩]; exact ⟨fun _ => nofun, fun _ => h⟩
    · rw [ite_eq_right fun h' => h h'.2]; exact ⟨fun h' => absurd h' h, fun h' => absurd rfl h'⟩
  rw [h₂, below, he, ne_eq, ne_eq, ne_eq, own_none, indexOf_typed hs.typed, Classical.not_and_iff_not_or_not, Classical.not_and_iff_not_or_not]
  constructor
  · rintro (h | h)
    · exact .inr (.inr h)
    · exact .inl h
  · rintro (h | h | h)
    · exact .inr h
    · exact absurd rfl h
    · exact .inl h

section
variable (s : Setting M P H)
include s

/-- "For each own property key _P_ of _O_ such that _P_ is a String and _P_ is not an integer index, … Append _P_ to _keys_", where none is one: from the line that takes the next key. -/
theorem Setting.filters {g : AlgId} {o l : Ref} {p₀ p₁ p₂ p₃ : Notation.StepPath} {pc x r c : Nat} {ks : List (Value M)} {Q : Locals M → Prop} (h₀ : Machine.fetch P g pc = some ⟨p₀, .next x r 4⟩)
    (h₁ : Machine.fetch P g (pc + 1) = some ⟨p₁, .branch (.not (.not (.pred .isIntegerIndex [.var x]))) 1⟩) (h₂ : Machine.fetch P g (pc + 3) = some ⟨p₂, .act .append [.var x, .var c]⟩)
    (h₃ : Machine.fetch P g (pc + 4) = some ⟨p₃, .loop 4⟩) (hn : o ≠ l) (hxr : x ≠ r)
    (hQ : ∀ L v w, Q L → Q (setLocal (setLocal L r w) x v) ∧ x < L.size ∧ r < L.size ∧ local? L c = .list l)
    (next : ∀ (n : Nat) (b : M.Store) (L : Locals M) σ', Q L → M.kind σ' l ≠ none → M.contents σ' o = M.contents σ₀ o → M.elems σ' l = ks → FineFor P H (specs P) g False L₀ σ₀ n b (pc + 5) L σ') :
    ∀ (n : Nat) (rest done : List (Value M)) (b : M.Store) (L : Locals M) σ, done ++ rest = ks → (∀ v ∈ rest, ∃ t : M.Str, v = .str t ∧ Prim.integerIndex? t = none) → Q L → local? L r = .rest rest →
      M.kind σ l ≠ none → M.contents σ o = M.contents σ₀ o → M.elems σ l = done → FineFor P H (specs P) g False L₀ σ₀ n b pc L σ := by
  intro n
  induction n with
  | zero => intros; exact trivial
  | succ n ih =>
    intro rest done b L σ hks hall hL h3 hk ho hl
    refine .next h₀ (fun v rest' hv => ?_) fun hv => ?_
    · rw [h3] at hv
      cases rest with
      | nil => cases hv
      | cons w rest =>
        cases hv
        obtain ⟨t, rfl, ht⟩ := hall _ (.head _)
        obtain ⟨hL', hx, hr, _⟩ := hQ L (.str t) (.rest rest) hL
        have hxt : local? (setLocal (setLocal L r (.rest rest)) x (.str t)) x = .str t := local?_same _ (by rw [size_setLocal]; exact hx)
        refine .no s.answers h₁ (fun E _ => ?_) ?_
        · show negate (negate (aboutAll (fun vs σ => predicate E σ .isIntegerIndex vs) (andThen (evalAll E _ []) (Machine.eval E _ (.var x) σ)))) = _
          rw [Dates.eval_var hxt nofun]
          show negate (negate (Res.ok (Prim.integerIndex? t).isSome σ)) = _
          rw [ht]; rfl
        refine .acts s.answers h₂ nofun nofun (vs := [.str t, .list l]) (fun E => (args_are [x, c]).trans ?_) fun E cx σ' cx' hr' hl' => ?_
        · simp only [List.map]
          rw [hxt, (hQ _ .absent .absent hL').2.2.2]
        · cases hr'
          refine ⟨False.elim, .loop h₃ ?_⟩
          have hp := pushed hk hl (.str t)
          exact ih rest (done ++ [.str t]) b _ _ (by rw [List.append_assoc]; exact hks) (fun v hv => hall v (.tail _ hv)) hL' (by rw [local?_apart _ hxr, local?_same _ hr]) hp.1 ((push_other hn).trans ho) hp.2
    · rw [h3] at hv
      cases rest with
      | nil => exact next _ b L σ hL hk ho (by rw [hl, ← hks, List.append_nil])
      | cons _ _ => cases hv

omit s in
/-- A String among the keys that are no array indices is in the store. -/
theorem stringKeys_mem : ∀ {ks : List (Key M.toSorts)} {v : Value M}, v ∈ Prim.stringKeys ks → ∃ t : M.Str, v = .str t ∧ Key.str t ∈ ks
  | [], _, h => nomatch h
  | .sym _ :: ks, v, h => by obtain ⟨t, e, hm⟩ := stringKeys_mem (show v ∈ Prim.stringKeys ks from h); exact ⟨t, e, .tail _ hm⟩
  | .str u :: ks, v, h => by
    unfold Prim.stringKeys at h
    split at h
    · obtain ⟨t, e, hm⟩ := stringKeys_mem h; exact ⟨t, e, .tail _ hm⟩
    · rcases List.mem_cons.1 h with rfl | h
      · exact ⟨u, rfl, .head _⟩
      · obtain ⟨t, e, hm⟩ := stringKeys_mem h; exact ⟨t, e, .tail _ hm⟩

omit s in
/-- None of the keys is an array index, so the steps see all of them. -/
theorem indexKeys_none : ∀ {ks : List (Key M.toSorts)} {acc : List (Nat × Value M)}, (∀ t : M.Str, Key.str t ∈ ks → Prim.arrayIndex? t = none) → Prim.indexKeys ks acc = acc
  | [], _, _ => rfl
  | .sym _ :: ks, acc, h => by unfold Prim.indexKeys; exact indexKeys_none fun t ht => h t (.tail _ ht)
  | .str u :: ks, acc, h => by unfold Prim.indexKeys; rw [h u (.head _)]; exact indexKeys_none fun t ht => h t (.tail _ ht)

/-- What the loops don't write: the object and the List of keys. -/
structure Gathering (L : Locals M) (o l : Ref) : Prop where
  size : L.size = 9
  object : local? L 0 = .obj o
  keys : local? L 2 = .list l

omit s in
theorem Gathering.set {L : Locals M} {o l : Ref} (h : Gathering L o l) (i : Nat) (v : Value M) (hi : 4 ≤ i := by decide) : Gathering (setLocal L i v) o l :=
  ⟨(size_setLocal _ _ _).trans h.size, (local_set (by omega)).trans h.object, (local_set (by omega)).trans h.keys⟩

/-- The [[OwnPropertyKeys]] of TypedArrays (§10.4.5.8). -/
theorem typedOwnPropertyKeys_returns (hl : PassesOn P H (specs P) n%"TypedArray.[[OwnPropertyKeys]]") : ReturnsWell P H (specs P) n%"TypedArray.[[OwnPropertyKeys]]" := by
  refine s.returns (by decide) rfl hl fun ws σ₀ hlen n => ?_
  have at_ := s.has.fetch (a := n%"TypedArray.[[OwnPropertyKeys]]") (by decide)
  obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 hlen
  by_cases hv : ∃ o, v = .obj o ∧ IsSeated P σ₀ o ∧ (∀ k, IsNumeric P k → M.prop σ₀ o k = none) ∧ (M.propKeys σ₀ o).Nodup
  case neg => exact .anything fun r σ' => s.post (a := n%"TypedArray.[[OwnPropertyKeys]]") (by decide) rfl rfl fun _ _ _ o e h₁ h₂ h₃ => absurd ⟨o, (List.cons.inj e).1, h₁, h₂, h₃⟩ hv
  obtain ⟨o, rfl, hs, apart, once⟩ := hv
  obtain ⟨u, start, bytes, name, hu, hou, hp, hst, hby, _, hname, hsz, _⟩ := hs.parts
  have hr := hs.numbers
  have hi := hs.indices
  have there : There σ₀ o := there_of_field (f := n%"ViewedArrayBuffer") (by rw [hu]; exact nofun)
  -- no key in the store is an integer index
  have whole {t : M.Str} (ht : Key.str t ∈ M.propKeys σ₀ o) : Prim.integerIndex? t = none := by
    cases h : Prim.integerIndex? t with
    | none => rfl
    | some i =>
      have := apart (.str t) ⟨t, rfl, .inr ⟨i, h⟩⟩
      have hp := M.laws.prop_isSome σ₀ o (.str t)
      rw [this, List.any_eq_true.2 ⟨_, ht, key_refl _⟩] at hp; cases hp
  have noIndex {t : M.Str} (ht : Key.str t ∈ M.propKeys σ₀ o) : Prim.arrayIndex? t = none := by
    cases h : Prim.arrayIndex? t with
    | none => rfl
    | some i => have := (array_integer.1 h).1; rw [whole ht] at this; cases this
  refine s.named (at_ 0) (by decide) rfl rfl rfl rfl (vs := [.obj o, .enum n%"seq-cst"]) (fun E => rfl) fun r σ₁ b₁ _ _ h => ?_
  obtain ⟨hk₁, w, rfl, hw⟩ : Keeps σ₀ σ₁ ∧ _ := h.elim (fun h => nomatch h.2) fun h => h o _ rfl hs
  obtain ⟨hs₁, hroom₁⟩ := hs.kept there hk₁
  refine .eval s.answers (at_ 1) fun E v σ₂ _ hv => ?_
  obtain ⟨l, rfl, hnew, hk, hl⟩ : ∃ r, v = .list r ∧ M.contents σ₁ r = .none M.toSorts ∧ M.kind σ₂ r ≠ none ∧ M.elems σ₂ r = [] := newList_ok (show Prim.newList [] σ₁ = .ok v σ₂ from hv)
  have hg : Grows σ₁ σ₂ := grows_ok newList_adds (show Prim.newList [] σ₁ = .ok _ σ₂ from hv)
  have there₁ : There σ₁ o := fun h => there ((hk₁ o there).symm.trans h)
  have hn : o ≠ l := by rintro rfl; exact there₁ hnew
  have hk₂ : Keeps σ₀ σ₂ := hk₁.trans hg.keeps
  obtain ⟨hs₂, hroom₂⟩ := hs.kept there hk₂
  have hw₂ := hw.kept hs₁ hg.keeps
  have ho₂ : M.contents σ₂ o = M.contents σ₀ o := hk₂ o there
  refine s.named (at_ 2) (by decide) rfl rfl rfl rfl (vs := [.record w]) (fun E => rfl) fun r σ₃ b₃ _ _ h => ?_
  obtain ⟨rfl, rfl⟩ : σ₃ = σ₂ ∧ _ := h.elim (fun h => nomatch h.2) fun h => h w o rfl hs₂ hw₂
  -- what comes behind the indices
  have behind {n : Nat} {b : M.Store} {L : Locals M} {σ : M.Store} (hL : Gathering L o l) (hk : M.kind σ l ≠ none) (ho : M.contents σ o = M.contents σ₀ o)
      (he : M.elems σ l = (List.range (elementsIn P σ₀ o)).map (fun i => .str (textOf M i))) : FineFor P H (specs P) n%"TypedArray.[[OwnPropertyKeys]]" False (initialLocals [.obj o] 9) σ₀ n b 11 L σ := by
    have hw (L : Locals M) (w : Value M) (h : Gathering L o l) : Gathering (setLocal L 6 w) o l ∧ local? L 0 = .obj o := ⟨h.set 6 w, h.object⟩
    have hQ (L : Locals M) (v w : Value M) (h : Gathering L o l) : Gathering (setLocal (setLocal L 6 w) 5 v) o l ∧ 5 < L.size ∧ 6 < L.size ∧ local? L 2 = .list l :=
      ⟨(h.set 6 w).set 5 v, by rw [h.size]; decide, by rw [h.size]; decide, h.keys⟩
    refine .eval s.answers (at_ 11) fun E v σ' _ hv => ?_
    obtain ⟨rfl, hg⟩ := keys_ok (f := Prim.stringKeys) (fun _ _ => rfl) hL.object hv
    have hc : M.contents σ' o = M.contents σ₀ o := (hg.keeps o (fun e => there (ho.symm.trans e))).trans ho
    have hl : M.contents σ' l = M.contents σ l := hg.keeps l (there_of_kind hk)
    rw [show M.propKeys σ o = M.propKeys σ₀ o from congrArg Contents.propKeys ho]
    refine s.filters (c := 2) (at_ 12) (at_ 13) (at_ 15) (at_ 16) hn (by decide) hQ (next := fun n b L σ₄ hL hk ho he => ?_) n (Prim.stringKeys (M.propKeys σ₀ o)) _ b _ σ' rfl
      (fun v hv => by obtain ⟨t, e, hm⟩ := stringKeys_mem hv; exact ⟨t, e, whole hm⟩) (hL.set 6 _) (local?_same _ (by rw [hL.size]; decide))
      (by rw [show M.kind σ' l = M.kind σ l from congrArg Contents.kind hl]; exact hk) hc ((congrArg Contents.elems hl).trans he)
    refine s.parts (y := .ownSymbolKeys) (f := Prim.symbolKeys) (fun _ _ => rfl) (at_ 17) (at_ 18) (at_ 19) (at_ 20) hn there (by decide) hQ hw hL hk ho he fun n b L σ₅ hL hk ho he => ?_
    refine .gives (at_ 21) rfl fun E r _ hr' _ _ => ?_
    have hr' : toCompletion (readLocal (local? L 2) σ₅) = .ok r σ₅ := hr'
    rw [hL.keys] at hr'
    cases hr'
    refine s.post (a := n%"TypedArray.[[OwnPropertyKeys]]") (by decide) rfl rfl fun x y e o' e' _ _ _ => ?_
    cases e; cases e'
    have hperm := keys_perm (M.propKeys σ₀ o) []
    rw [indexKeys_none fun t ht => noIndex ht] at hperm
    obtain ⟨ks, hks, h₁, h₂⟩ := typed_keys hs apart once hperm
    refine ⟨l, ks, rfl, ?_, h₁, h₂⟩
    rw [he, List.append_assoc]
    exact hks
  cases hroom : roomIn P σ₀ o with
  | none =>
    refine .no s.answers (at_ 3) (fun E _ => by rw [hroom₂, hroom]; rfl) (behind ⟨rfl, rfl, rfl⟩ hk ho₂ ?_)
    rw [hl, show elementsIn P σ₀ o = 0 by unfold elementsIn; rw [hroom]; rfl]; rfl
  | some room =>
    refine .yes s.answers (at_ 3) (fun E _ => by rw [hroom₂, hroom]; rfl) ?_
    refine s.named (at_ 4) (by decide) rfl rfl rfl rfl (vs := [.record w]) (fun E => rfl) fun r σ₄ b₄ _ _ h => ?_
    obtain ⟨rfl, rfl⟩ : σ₄ = σ₃ ∧ _ := h.elim (fun h => nomatch h.2) fun h => h w o room rfl hs₂ hw₂ (hroom₂.trans hroom)
    have hel : elementsIn P σ₀ o = room := by unfold elementsIn; rw [hroom]; rfl
    refine .evals s.answers (at_ 5) (v := .interval 0 room false) (σ₁ := σ₄) (fun E _ => ?_) ?_
    · have h := Dates.eval_prim (E := E) (L := setLocal (setLocal (setLocal (setLocal (initialLocals [.obj o] 9) 1 (.record w)) 2 (.list l)) 6 (.bool (roomIn P σ₄ o).isNone)) 3 (Prim.nat room)) (σ := σ₄) (p := .integersFromTo)
        (Dates.evalArgs_two (e := .lit (.math 0 1)) (f := .prim .sub [.var 3, .lit (.math 1 1)]) (v := Dates.int 0) rfl (Dates.eval_sub (a := room) (b := 1) rfl rfl))
      refine (congrArg elementsOf h).trans ?_
      show Res.ok (Val.interval 0 ((room : Int) - 1 - 0 + 1).toNat false) σ₄ = _
      congr 2; omega
    refine s.indices (Q := (Gathering · o l)) (c := 2) hr hi (at_ 6) (at_ 7) (at_ 8) (at_ 9) (at_ 10) hn there (Nat.le_trans (hel ▸ hs.room_le) (by decide)) (by decide) (by decide)
      (fun L h => ⟨fun i v hi => h.set i v (by rcases hi with rfl | rfl | rfl <;> decide), by rw [h.size]; decide, by rw [h.size]; decide, by rw [h.size]; decide, h.keys⟩)
      (next := fun n b L σ₅ hL hk ho he => behind hL hk ho (by rw [he, hel])) n 0 room _ _ σ₄ (Nat.zero_add _) ⟨rfl, rfl, rfl⟩ rfl hk ho₂ hl

end

end EcmaEngine.Invariants
