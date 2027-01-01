import Ecma.Lower.Table

/-!
# Tables whose values are replaced

What is found in a table of entries has what all entries have (`find_entries`), for it is found at the same place when each value is another one.
-/

namespace Ecma.Machine.Addresses

open Ecma Ecma.Notation

section
variable {α β : Type} (g : α → β)

/-- Entries with each value replaced. -/
def eachValue (es : List (Name × α)) : List (Name × β) := es.map fun p => (p.1, g p.2)

theorem find?_mapWith (x : Name) : ∀ m : NameMap α, (m.mapWith fun _ => g).find? x = (m.find? x).map g
  | .leaf => rfl
  | .node k v l r => by
    simp only [NameMap.mapWith, NameMap.find?]
    cases Nat.beq x k with
    | true => rfl
    | false => cases Nat.ble x k with
      | true => exact find?_mapWith x l
      | false => exact find?_mapWith x r

theorem merge_map : ∀ (n : Nat) (xs ys : List (Name × α)), NameMap.merge n (eachValue g xs) (eachValue g ys) = eachValue g (NameMap.merge n xs ys)
  | 0, _, _ => rfl
  | _ + 1, [], _ => rfl
  | _ + 1, _ :: _, [] => rfl
  | n + 1, (j, v) :: xs, (k, w) :: ys => by
    have h₁ := merge_map n xs ((k, w) :: ys)
    have h₂ := merge_map n ((j, v) :: xs) ys
    simp only [eachValue, List.map_cons, NameMap.merge] at h₁ h₂ ⊢
    cases Nat.blt j k with
    | true => simp only [h₁, List.map_cons]
    | false => cases Nat.beq j k with
      | true => simp only [h₂]
      | false => simp only [h₂, List.map_cons]

theorem mergePairs_map (n : Nat) : ∀ ls : List (List (Name × α)), NameMap.mergePairs n (ls.map (eachValue g)) = (NameMap.mergePairs n ls).map (eachValue g)
  | [] => rfl
  | [_] => rfl
  | xs :: ys :: ls => by simp only [List.map_cons, NameMap.mergePairs, merge_map, mergePairs_map n ls]

theorem mergeAll_map (n : Nat) : ∀ (rounds : Nat) (ls : List (List (Name × α))), NameMap.mergeAll n rounds (ls.map (eachValue g)) = eachValue g (NameMap.mergeAll n rounds ls)
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | _ + 1, [_] => rfl
  | rounds + 1, xs :: ys :: ls => by
    have := mergeAll_map n rounds (NameMap.mergePairs n (xs :: ys :: ls))
    rw [← mergePairs_map] at this
    exact this

theorem runsAfter_map : ∀ (es : List (Name × α)) (last : Name) (run : List (Name × α)),
    NameMap.runsAfter (eachValue g es) last (eachValue g run) = (NameMap.runsAfter es last run).map (eachValue g)
  | [], _, run => by simp only [eachValue, List.map_nil, NameMap.runsAfter, List.map_cons, List.map_reverse]
  | (k, v) :: es, last, run => by
    have h₁ := runsAfter_map es k ((k, v) :: run)
    have h₂ := runsAfter_map es k [(k, v)]
    simp only [eachValue, List.map_cons, List.map_nil, NameMap.runsAfter] at h₁ h₂ ⊢
    cases Nat.blt last k with
    | true => exact h₁
    | false => simp only [h₂, List.map_cons, ← List.map_reverse]; rfl

theorem sorted_map (es : List (Name × α)) : NameMap.sorted (eachValue g es) = eachValue g (NameMap.sorted es) := by
  cases es with
  | nil => rfl
  | cons p es =>
    obtain ⟨k, v⟩ := p
    have hr := runsAfter_map g es k [(k, v)]
    simp only [eachValue, List.map_cons, List.map_nil] at hr
    simp only [eachValue, List.map_cons, NameMap.sorted, hr, List.length_cons, List.length_map, ← List.map_reverse]
    cases (NameMap.runsAfter es k [(k, v)]).reverse with
    | nil => rfl
    | cons last runs =>
      simp only [List.map_cons, ← List.map_reverse, mergeAll_map]
      exact merge_map g _ _ _

theorem build_map : ∀ (fuel n : Nat) (es : List (Name × α)),
    NameMap.build fuel n (eachValue g es) = ((NameMap.build fuel n es).1.mapWith fun _ => g, eachValue g (NameMap.build fuel n es).2)
  | 0, _, _ => rfl
  | _ + 1, 0, _ => rfl
  | fuel + 1, n + 1, es => by
    simp only [NameMap.build, build_map fuel (n / 2) es]
    cases NameMap.build fuel (n / 2) es with
    | mk l rest => cases rest with
      | nil => rfl
      | cons p rest =>
        obtain ⟨k, v⟩ := p
        simp only [eachValue, List.map_cons]
        rw [show (rest.map fun p => (p.1, g p.2)) = eachValue g rest from rfl, build_map fuel (n - n / 2) rest]
        rfl

/-- What is looked up in a table of entries whose values are replaced is the value replaced. -/
theorem find?_ofEntries (es : List (Name × α)) (x : Name) : (NameMap.ofEntries (eachValue g es)).find? x = ((NameMap.ofEntries es).find? x).map g := by
  unfold NameMap.ofEntries NameMap.ofSorted
  rw [sorted_map, build_map, show (eachValue g (NameMap.sorted es)).length = (NameMap.sorted es).length from List.length_map _]
  exact find?_mapWith g x _

end

/-- What is found in a table of entries has what all of them have. -/
theorem find_entries {α : Type} {Q : α → Prop} {es : List (Name × α)} (h : ∀ p ∈ es, Q p.2) {x : Name} {v : α} (hf : (NameMap.ofEntries es).find? x = some v) : Q v := by
  let es' : List (Name × { v // Q v }) := es.attach.map fun p => (p.1.1, ⟨p.1.2, h p.1 p.2⟩)
  have he : eachValue Subtype.val es' = es := by
    simp only [eachValue, es', List.map_map]
    exact (List.map_congr_left fun p _ => rfl).trans (List.attach_map_subtype_val es)
  rw [← he, find?_ofEntries] at hf
  obtain ⟨w, _, rfl⟩ := Option.map_eq_some_iff.1 hf
  exact w.2

end Ecma.Machine.Addresses
