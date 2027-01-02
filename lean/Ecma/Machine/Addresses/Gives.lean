import Ecma.Machine.Addresses.Reach

/-!
# The primitives go no further than what they have

What the primitives that give a value are made of (spec 013 FR5). `gives` goes through the cases of a definition, and `grind` shows each from what holds of its parts.
-/

namespace Ecma.Machine.Addresses.Reach

open Ecma Ecma.Machine

variable {M : Model} {G : Reach M} {σ τ : M.Store} {E : Env M}

@[grind =] theorem pure_eq (v : Value M) : (Machine.Prim.pure v σ) = .ok v σ := rfl
@[grind =] theorem badArgs_eq {α : Type} : (Machine.Prim.badArgs σ : Res M α) = .fail (.stuck n%"argument types") σ := rfl

/-- Each case of what is there on its own. -/
macro "gives" : tactic => `(tactic| (repeat' split) <;> first | trivial | grind)

/-! ## Values without objects -/

@[grind =] theorem in_nat {n : Nat} : G.In σ (Machine.Prim.nat n : Value M) = True := in_math
@[grind =] theorem in_int {n : Int} : G.In σ (Machine.Prim.int n : Value M) = True := in_math
@[grind =] theorem in_empty : G.In σ (Machine.Prim.empty : Value M) = True := in_enum
@[grind =] theorem in_number {n : Int} : G.In σ (Machine.Prim.number n : Value M) = True := in_num
@[grind =] theorem in_reversed {a : Int} {n : Nat} {d : Bool} : G.In σ (Val.reversed a n d : Value M) = True := by unfold Val.reversed; gives
@[grind .] theorem scaledTen_in {q : Rat} {e : Int} : G.In σ (Machine.Prim.scaledTen q e : Value M) := by unfold Machine.Prim.scaledTen; gives
@[grind .] theorem methodOf_in {kind m : Name} : G.In σ (Machine.Prim.methodOf E kind m) := by unfold Machine.Prim.methodOf; gives

section
variable (hσ : G.Good σ)
include hσ

@[grind ←] theorem defined_gives {x : Option Math} : G.Gives σ (Machine.Prim.defined x σ) := by unfold Machine.Prim.defined; gives
@[grind ←] theorem newString_gives {us : List Nat} : G.Gives σ (Machine.Prim.newString us σ) := by unfold Machine.Prim.newString; gives
@[grind ←] theorem bigOf_gives {n : Int} : G.Gives σ (Machine.Prim.bigOf n σ) := by unfold Machine.Prim.bigOf; gives
@[grind ←] theorem addDecimal_gives {p q : Rat} {e : Int} : G.Gives σ (Machine.Prim.addDecimal p q e σ) := by unfold Machine.Prim.addDecimal; gives
@[grind ←] theorem bigPow_gives {a : Int} {n : Nat} : G.Gives σ (Machine.Prim.bigPow a n σ) := by unfold Machine.Prim.bigPow; gives
@[grind ←] theorem largePower_gives {a : Math} {e : Int} : G.Gives σ (Machine.Prim.largePower a e σ) := by unfold Machine.Prim.largePower; gives
@[grind ←] theorem roundDecimal_gives {up : Nat} {q : Rat} {e : Int} : G.Gives σ (Machine.Prim.roundDecimal up q e σ) := by unfold Machine.Prim.roundDecimal; gives
@[grind ←] theorem shift_gives {f : Int → Nat → Int} {args : List (Value M)} : G.Gives σ (Machine.Prim.shift f args σ) := by unfold Machine.Prim.shift; gives
@[grind ←] theorem realArith_gives {f : RealTerm → RealTerm → RealTerm} {args : List (Value M)} : G.Gives σ (Machine.Prim.realArith f args σ) := by
  unfold Machine.Prim.realArith; gives
@[grind ←] theorem ofTwoSets_gives {f : CharSet → CharSet → CharSet} {args : List (Value M)} : G.Gives σ (Machine.Prim.ofTwoSets f args σ) := by
  unfold Machine.Prim.ofTwoSets; gives
@[grind ←] theorem bits_gives {f : Nat → Nat → Nat} {args : List (Value M)} : G.Gives σ (Machine.Prim.bits f args σ) := by unfold Machine.Prim.bits; gives
@[grind ←] theorem nearestToReal_gives {x : RealTerm} : G.Gives σ (Machine.Prim.nearestToReal x σ) := by unfold Machine.Prim.nearestToReal; gives
@[grind ←] theorem joined_gives {ss : List M.Str} : G.Gives σ (Machine.Prim.joined ss σ) := by unfold Machine.Prim.joined; gives
@[grind ←] theorem indexIn_gives {r : Ref} {unit : Nat} : G.Gives σ (Machine.Prim.indexIn r unit σ) := by unfold Machine.Prim.indexIn; gives
@[grind ←] theorem hexOf_gives {a : Nat} {args : List (Value M)} : G.Gives σ (Machine.Prim.hexOf a args σ) := by unfold Machine.Prim.hexOf; gives
@[grind ←] theorem cycleWithin_gives {s : M.Str} {n total : Nat} : G.Gives σ (Machine.Prim.cycleWithin s n total σ) := by unfold Machine.Prim.cycleWithin; gives
@[grind ←] theorem characters_gives {A : Chars} : G.Gives σ (Machine.Prim.characters A σ) := by unfold Machine.Prim.characters; gives
theorem withRoom_gives {op : BigIntOperator} {x y : Int} {result : M.Store → Res M (Value M)} (h : G.Gives σ (result σ)) :
    G.Gives σ (Machine.Prim.withRoom E op x y result σ) := by unfold Machine.Prim.withRoom; gives

/-! ## Lists, Records and objects -/

@[grind ←] theorem newList_gives {vs : List (Value M)} (h : G.In σ vs) : G.Gives σ (Machine.Prim.newList vs σ) := by unfold Machine.Prim.newList; gives
@[grind ←] theorem extended_gives {r : Ref} {vs : List (Value M)} (hr : G.Has σ r) (h : G.In σ vs) : G.Gives σ (Machine.Prim.extended r vs σ) := by
  unfold Machine.Prim.extended; gives
@[grind ←] theorem mapCodePoints_gives {f : List Nat → List Nat} {args : List (Value M)} : G.Gives σ (Machine.Prim.mapCodePoints f args σ) := by
  unfold Machine.Prim.mapCodePoints; gives
@[grind ←] theorem newBlock_gives {kind : Name} {args : List (Value M)} : G.Gives σ (Machine.Prim.newBlock kind args σ) := by unfold Machine.Prim.newBlock; gives
@[grind ←] theorem fieldOf_gives {r : Ref} {f : Name} (hr : G.Has σ r) (hf : G.V.hides f = false) : G.Gives σ (Machine.Prim.fieldOf σ r f) := by unfold Machine.Prim.fieldOf; gives
@[grind ←] theorem closestOf_gives {nts : List Name} {t : Ref} {n : ParseNode} (ht : G.Has σ t) : G.Gives σ (Machine.Prim.closestOf nts t n σ) := by
  unfold Machine.Prim.closestOf; gives
@[grind ←] theorem dataDescriptor_gives {v : Value M} {w e c : Bool} (hv : G.In σ v) : G.Gives σ (Machine.Prim.dataDescriptor v w e c σ) := by
  unfold Machine.Prim.dataDescriptor; gives
@[grind ←] theorem askedField_gives {record f : Name} : G.Gives σ (Machine.Prim.askedField record f σ) := by
  unfold Machine.Prim.askedField
  split
  · next h => exact G.answers hσ (by simp [Holds.refs, Val.refs, Val.addRefs]) h
  · exact ⟨hσ, .refl σ⟩
  · exact ⟨hσ, .refl σ⟩

theorem createObject_goes {fields : List (Name × Value M)} (hf : G.In σ fields) (hi : G.Fits σ fields) :
    G.Goes σ (Machine.Prim.createObject fields σ).2 ∧ G.Has (Machine.Prim.createObject fields σ).2 (Machine.Prim.createObject fields σ).1 := by
  have h₁ := alloc_goes (G := G) (k := n%"List") (fs := []) hσ (by rw [in_nil]; trivial)
  have h₂ := alloc_goes (G := G) (k := n%"Object") (fs := fields ++ [(n%"PrivateElements", .list (M.alloc σ n%"List" []).1)]) h₁.1.1 (by
    rw [in_append, in_cons, in_nil, in_field, in_listRef]
    exact ⟨h₁.1.2.in hf, h₁.2, trivial⟩) (by rw [fits_append]; exact ⟨h₁.1.2.fits hf hi, by fits⟩)
  exact ⟨⟨h₂.1.1, h₁.1.2.trans h₂.1.2⟩, h₂.2⟩
grind_pattern createObject_goes => G.Good σ, Machine.Prim.createObject fields σ

omit hσ in
@[grind ←] theorem keyOf_in (hE : G.Around σ E) {k : Notation.PropKey} : G.In σ (Machine.Prim.keyOf E σ k) := by unfold Machine.Prim.keyOf; gives

omit hσ in
@[grind ←] theorem scriptContext_in : ∀ {cs : List Ref}, G.All σ cs → G.In σ (Machine.Prim.scriptContext σ cs)
  | [], _ => by unfold Machine.Prim.scriptContext; grind
  | c :: cs, h => by
    have ih := scriptContext_in (cs := cs) fun c hc => h c (.tail _ hc)
    have := h c (.head _)
    unfold Machine.Prim.scriptContext; gives

@[grind →] theorem intrinsic_in (hE : G.Around σ E) {x : Name} {v : Value M} (h : Machine.Prim.intrinsic E x σ = some v) : G.In σ v := by
  have hr : G.In σ (Machine.Prim.realmOf E σ) := by unfold Machine.Prim.realmOf; gives
  unfold Machine.Prim.intrinsic at h
  revert h
  gives

@[grind →] theorem literal_in (hE : G.Around σ E) {l : Notation.Lit} {v : Value M} (h : Machine.Prim.literal E σ l = .ok v) : G.In σ v := by
  unfold Machine.Prim.literal at h
  revert h
  gives

@[grind ←] theorem lookUp_gives (hE : G.Around σ E) {is : Value M → Bool} : ∀ {rows : List (Notation.Lit × Notation.Lit)}, G.Gives σ (Machine.Prim.lookUp E is σ rows)
  | [] => ⟨hσ, .refl σ⟩
  | (k, v) :: rows => by
    have ih := lookUp_gives hE (is := is) (rows := rows)
    unfold Machine.Prim.lookUp; gives

/-! ## Loops -/

omit hσ in
@[grind →] theorem emptyCell_in : ∀ {cs : List (Value M)} {v : Value M}, G.In σ cs → Machine.Prim.emptyCell σ cs = some v → G.In σ v
  | [], _, _, h => by cases h
  | c :: cs, v, hc, h => by
    have ih := emptyCell_in (cs := cs) (v := v)
    unfold Machine.Prim.emptyCell at h
    revert h; gives

@[grind →] theorem allElems_in : ∀ {args vs : List (Value M)}, G.In σ args → Machine.Prim.allElems σ args = some vs → G.In σ vs
  | [], _, _, h => by cases h; rw [in_nil]; trivial
  | a :: args, vs, ha, h => by
    have ih := fun ws => allElems_in (args := args) (vs := ws)
    unfold Machine.Prim.allElems at h
    revert h; gives

omit hσ in
@[grind →] theorem insertBy_in {f : Name} {k : Int} {v : Value M} : ∀ {ws vs : List (Value M)}, G.In σ v → G.In σ ws → Machine.Prim.insertBy σ f k v ws = some vs → G.In σ vs
  | [], _, hv, _, h => by cases h; rw [in_cons]; exact ⟨hv, by rw [in_nil]; trivial⟩
  | w :: ws, vs, hv, hw, h => by
    have ih := fun us => insertBy_in (f := f) (k := k) (v := v) (ws := ws) (vs := us)
    unfold Machine.Prim.insertBy at h
    revert h; gives

omit hσ in
@[grind →] theorem sortRecords_in {f : Name} : ∀ {ws sorted vs : List (Value M)}, G.In σ ws → G.In σ sorted → Machine.Prim.sortRecords σ f ws sorted = some vs → G.In σ vs
  | [], _, _, _, hs, h => by cases h; exact hs
  | w :: ws, sorted, vs, hw, hs, h => by
    have ih := fun s => sortRecords_in (f := f) (ws := ws) (sorted := s) (vs := vs)
    unfold Machine.Prim.sortRecords at h
    revert h; gives

end

theorem insertByKey_in {k : List Nat} {v : Value M} (hv : G.In σ v) : ∀ {ws : List (List Nat × Value M)}, (∀ p ∈ ws, G.In σ p.2) → ∀ p ∈ Machine.Prim.insertByKey k v ws, G.In σ p.2
  | [], _, p, hp => by rw [Machine.Prim.insertByKey, List.mem_singleton] at hp; rw [hp]; exact hv
  | (j, w) :: ws, hw, p, hp => by
    unfold Machine.Prim.insertByKey at hp
    split at hp
    · rcases List.mem_cons.1 hp with rfl | hp
      · exact hw _ (.head _)
      · exact insertByKey_in hv (fun p hp => hw p (.tail _ hp)) p hp
    · rcases List.mem_cons.1 hp with rfl | hp
      · exact hv
      · exact hw p hp

theorem sortStrings_in : ∀ {ws : List (Value M)} {sorted : List (List Nat × Value M)} {vs : List (Value M)}, G.In σ ws → (∀ p ∈ sorted, G.In σ p.2) →
    Machine.Prim.sortStrings ws sorted = some vs → G.In σ vs
  | [], sorted, vs, _, hs, h => by cases h; rw [in_map]; exact hs
  | w :: ws, sorted, vs, hw, hs, h => by
    rw [in_cons] at hw
    unfold Machine.Prim.sortStrings at h
    split at h
    · exact sortStrings_in hw.2 (insertByKey_in hw.1 hs) h
    · cases h

@[grind →] theorem sortStrings_in' {ws vs : List (Value M)} (hw : G.In σ ws) (h : Machine.Prim.sortStrings ws [] = some vs) : G.In σ vs := sortStrings_in hw (by simp) h

@[grind →] theorem elementsAt_in (hσ : G.Good σ) {r : Ref} (hr : G.Has σ r) : ∀ {n i : Nat} {vs : List (Value M)}, Machine.Prim.elementsAt σ r n i = some vs → G.In σ vs
  | 0, _, _, h => by cases h; rw [in_nil]; trivial
  | n + 1, i, vs, h => by
    have ih := fun us => elementsAt_in hσ hr (n := n) (i := i + 1) (vs := us)
    unfold Machine.Prim.elementsAt at h
    revert h; gives

@[grind →] theorem propertyOf_in (hσ : G.Good σ) {o : Ref} {k : Value M} {p : Ecma.Property M.toSorts} (ho : G.Has σ o) (h : Machine.Prim.propertyOf σ o k = some p) : G.In σ p := by
  unfold Machine.Prim.propertyOf at h
  revert h; gives

@[grind →] theorem attributeOf_in {p : Ecma.Property M.toSorts} {a : Name} {v : Value M} (hp : G.In σ p) (h : Machine.Prim.attributeOf p a = some v) : G.In σ v := by
  unfold Machine.Prim.attributeOf at h
  cases p <;> (revert h; simp only; gives)

theorem newLists_gives : ∀ {ss : List (List Nat)} {σ : M.Store}, G.Good σ → G.Goes σ (Machine.Prim.newLists ss σ).2 ∧ G.In (Machine.Prim.newLists ss σ).2 (Machine.Prim.newLists (M := M) ss σ).1
  | [], σ, hσ => ⟨⟨hσ, .refl σ⟩, by rw [Machine.Prim.newLists, in_nil]; trivial⟩
  | s :: ss, σ, hσ => by
    have h₁ := alloc_goes (G := G) (k := n%"List") (fs := []) hσ (by rw [in_nil]; trivial)
    have h₂ := setElems_goes (G := G) (vs := s.map Machine.Prim.nat) h₁.1.1 h₁.2 (by rw [in_map]; intro _ _; rw [in_nat]; trivial)
    have ih := newLists_gives (ss := ss) h₂.1
    have hl := (h₁.1.2.trans h₂.2).trans ih.1.2
    exact ⟨⟨ih.1.1, hl⟩, by rw [Machine.Prim.newLists, in_cons, in_listRef]; exact ⟨(h₂.2.trans ih.1.2).has h₁.2, ih.2⟩⟩
grind_pattern newLists_gives => G.Good σ, Machine.Prim.newLists ss σ

@[grind ←] theorem listOfLists_gives (hσ : G.Good σ) {ss : List (List Nat)} : G.Gives σ (Machine.Prim.listOfLists ss σ) := by
  have h := newLists_gives (G := G) (ss := ss) hσ
  exact (newList_gives h.1.1 h.2).before h.1.2

@[grind ←] theorem presentKids_in {t : Ref} (ht : G.Has σ t) : ∀ {ks : List ParseNode}, G.In σ (Machine.Prim.presentKids (M := M) t ks)
  | [] => by rw [Machine.Prim.presentKids, in_nil]; trivial
  | k :: ks => by
    have ih := presentKids_in ht (ks := ks)
    unfold Machine.Prim.presentKids; gives


theorem pairs_gives : ∀ {fs : List (Name × Value M)} {σ : M.Store}, G.Good σ → G.In σ fs → G.Goes σ (Machine.Prim.pairs fs σ).2 ∧ G.In (Machine.Prim.pairs fs σ).2 (Machine.Prim.pairs fs σ).1
  | [], σ, hσ, _ => ⟨⟨hσ, .refl σ⟩, by rw [Machine.Prim.pairs, in_nil]; trivial⟩
  | (f, v) :: fs, σ, hσ, hf => by
    rw [in_cons, in_field] at hf
    have h₁ := alloc_goes (G := G) (k := n%"List") (fs := []) hσ (by rw [in_nil]; trivial)
    have h₂ := setElems_goes (G := G) (vs := [.enum f, v]) h₁.1.1 h₁.2 (by rw [in_cons, in_cons, in_nil, in_enum]; exact ⟨trivial, h₁.1.2.in hf.1, trivial⟩)
    have ih := pairs_gives (fs := fs) h₂.1 ((h₁.1.2.trans h₂.2).in hf.2)
    exact ⟨⟨ih.1.1, (h₁.1.2.trans h₂.2).trans ih.1.2⟩, by rw [Machine.Prim.pairs, in_cons, in_listRef]; exact ⟨(h₂.2.trans ih.1.2).has h₁.2, ih.2⟩⟩
grind_pattern pairs_gives => G.Good σ, Machine.Prim.pairs fs σ

theorem getD_in {vs : List (Value M)} {i : Nat} (h : G.In σ vs) : G.In σ (vs.getD i .absent) := by
  rw [List.getD_eq_getElem?_getD]
  cases hv : vs[i]? with
  | none => rw [Option.getD_none, in_absent]; trivial
  | some v => exact in_list.1 h v (List.mem_of_getElem? hv)

/-- The Parse Node that is evaluated can be got to. All locals of an algorithm that has one count. -/
theorem nodeOfFrames_in {P : Ecma.Machine.Program} (hP : ∀ {a q}, P.def? a = some (.proc q) → q.node ≠ none → ∀ pc i r, G.V.drops a pc i r = false) :
    ∀ {fs : List (Frame M.toSorts)} {v : Value M}, G.Kept σ fs → Machine.Prim.nodeOfFrames P fs = some v → G.In σ v
  | [], _, _, h => by cases h
  | .resumed .. :: fs, v, hf, h => nodeOfFrames_in hP (kept_resumed.1 hf).2 h
  | .alg id pc L _ :: fs, v, hf, h => by
    rw [kept_alg] at hf
    unfold Machine.Prim.nodeOfFrames at h
    split at h
    · next p hp =>
      split at h
      · next slot hs =>
        cases h
        have hid := hP hp (by rw [hs]; exact Option.some_ne_none _)
        exact fun r hr => hf.1 slot r (by unfold local?; rw [nth_eq]; exact hr) (hid pc slot r)
      · exact nodeOfFrames_in hP hf.2 h
    · exact nodeOfFrames_in hP hf.2 h

@[grind ←] theorem keptContexts_in {cs : List Ref} (h : G.All σ cs) : G.In σ ((Machine.Prim.keptContexts σ cs).map (.record · : Ref → Value M)) := by
  rw [in_map]
  intro c hc
  rw [in_record]
  exact h c (List.mem_filter.1 hc).1

@[grind →] theorem fieldNameOf_in {v n : Value M} {r : Ref} {f : Name} (hv : G.In σ v) (h : Machine.Prim.fieldNameOf v n = some (r, f)) : G.Has σ r := by
  unfold Machine.Prim.fieldNameOf at h
  revert h; gives

@[grind .] theorem numbersInTable_in : ∀ {ps : List Notation.PropertyDef} {i : Nat}, G.In σ (Machine.Prim.numbersInTable (M := M) i ps)
  | [], _ => by rw [Machine.Prim.numbersInTable, in_nil]; trivial
  | p :: ps, i => by
    have ih := numbersInTable_in (ps := ps) (i := i + 1)
    unfold Machine.Prim.numbersInTable; gives

/-- The slots that an object is made with have no value yet. -/
theorem slots_fits : ∀ {vs : List (Value M)} {fs : List (Name × Value M)}, Machine.Prim.slots vs = some fs → G.Fits σ fs
  | [], _, h => by cases h; rw [fits_nil]; trivial
  | v :: vs, fs, h => by
    have ih := fun gs => slots_fits (vs := vs) (fs := gs)
    unfold Machine.Prim.slots at h
    revert h; gives

grind_pattern slots_fits => Machine.Prim.slots vs, some fs, G.Fits σ fs

theorem slots_in : ∀ {vs : List (Value M)} {fs : List (Name × Value M)}, Machine.Prim.slots vs = some fs → G.In σ fs
  | [], _, h => by cases h; rw [in_nil]; trivial
  | v :: vs, fs, h => by
    have ih := fun gs => slots_in (vs := vs) (fs := gs)
    unfold Machine.Prim.slots at h
    revert h; gives

grind_pattern slots_in => Machine.Prim.slots vs, some fs, G.In σ fs

theorem insertIndex_in {n : Nat} {v : Value M} (hv : G.In σ v) : ∀ {ws : List (Nat × Value M)}, (∀ p ∈ ws, G.In σ p.2) → ∀ p ∈ Machine.Prim.insertIndex n v ws, G.In σ p.2
  | [], _, p, hp => by rw [Machine.Prim.insertIndex, List.mem_singleton] at hp; rw [hp]; exact hv
  | (j, w) :: ws, hw, p, hp => by
    unfold Machine.Prim.insertIndex at hp
    split at hp
    · rcases List.mem_cons.1 hp with rfl | hp
      · exact hv
      · exact hw p hp
    · rcases List.mem_cons.1 hp with rfl | hp
      · exact hw _ (.head _)
      · exact insertIndex_in hv (fun p hp => hw p (.tail _ hp)) p hp

theorem indexKeys_in : ∀ {ks : List (Key M.toSorts)} {ws : List (Nat × Value M)}, (∀ p ∈ ws, G.In σ p.2) → ∀ p ∈ Machine.Prim.indexKeys ks ws, G.In σ p.2
  | [], _, hw => hw
  | .sym _ :: ks, _, hw => indexKeys_in (ks := ks) hw
  | .str s :: ks, _, hw => by
    unfold Machine.Prim.indexKeys
    split
    · exact indexKeys_in (insertIndex_in (by rw [in_str]; trivial) hw)
    · exact indexKeys_in hw

theorem reverseKeys_in : ∀ {ks : List (Nat × Value M)} {vs : List (Value M)}, (∀ p ∈ ks, G.In σ p.2) → G.In σ vs → G.In σ (Machine.Prim.reverseKeys ks vs)
  | [], _, _, hv => hv
  | (_, k) :: ks, vs, hk, hv => reverseKeys_in (ks := ks) (fun p hp => hk p (.tail _ hp)) (by rw [in_cons]; exact ⟨hk _ (.head _), hv⟩)

@[grind .] theorem indexKeys_in' {ks : List (Key M.toSorts)} : G.In σ (Machine.Prim.reverseKeys (Machine.Prim.indexKeys ks []) []) :=
  reverseKeys_in (indexKeys_in (by simp)) (by rw [in_nil]; trivial)

@[grind .] theorem stringKeys_in : ∀ {ks : List (Key M.toSorts)}, G.In σ (Machine.Prim.stringKeys ks)
  | [] => by rw [Machine.Prim.stringKeys, in_nil]; trivial
  | .sym _ :: ks => stringKeys_in (ks := ks)
  | .str s :: ks => by
    have ih := stringKeys_in (ks := ks)
    unfold Machine.Prim.stringKeys; gives

@[grind ←] theorem symbolKeys_in : ∀ {ks : List (Key M.toSorts)}, G.In σ ks → G.In σ (Machine.Prim.symbolKeys ks)
  | [], _ => by rw [Machine.Prim.symbolKeys, in_nil]; trivial
  | .sym r :: ks, h => by
    rw [in_cons, in_key] at h
    rw [Machine.Prim.symbolKeys, in_cons]; exact ⟨h.1, symbolKeys_in h.2⟩
  | .str s :: ks, h => by rw [in_cons] at h; exact symbolKeys_in (ks := ks) h.2

@[grind →] theorem globalValue_in (hσ : G.Good σ) {realm : Ref} {p : Notation.PropValue} {v : Value M} (hr : G.Has σ realm) (h : Machine.Prim.globalValue realm σ p = some v) : G.In σ v := by
  unfold Machine.Prim.globalValue at h
  revert h; gives

/-! ## Calculating -/

section
variable (hσ : G.Good σ)
include hσ

@[grind ←] theorem room_sum {x y n : Int} : G.Gives σ (Machine.Prim.withRoom E .sum x y (fun σ => Machine.Prim.bigOf n σ) σ) := withRoom_gives hσ (bigOf_gives hσ)
@[grind ←] theorem room_product {x y n : Int} : G.Gives σ (Machine.Prim.withRoom E .product x y (fun σ => Machine.Prim.bigOf n σ) σ) := withRoom_gives hσ (bigOf_gives hσ)
@[grind ←] theorem room_power {x y a : Int} {n : Nat} : G.Gives σ (Machine.Prim.withRoom E .power x y (fun σ => Machine.Prim.bigPow a n σ) σ) := withRoom_gives hσ (bigPow_gives hσ)

end

end Ecma.Machine.Addresses.Reach
