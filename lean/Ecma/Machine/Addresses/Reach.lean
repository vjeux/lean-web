import Ecma.Machine.Addresses.Touches

/-!
# What somebody can get to

An algorithm can only get to what it has, to what is in there, and to what it makes. `Reach` says of a model which objects these are after each operation of the store, and the lemmas here
say of each operation of the machine that it goes no further. They hold for any such notion, so there is one proof for all of them (`Reach.from` is the one that matters).
-/

namespace Ecma.Machine.Addresses

open Ecma Ecma.Machine

/-- All that is in the fields at an address can be got to, also in those that are not followed elsewhere. -/
def WholeIn {M : Model} (Gets : M.Store → Ref → Prop) (σ : M.Store) (r : Ref) : Prop := Has σ r ∧ ∀ t ∈ Holds.refs (M.fields σ r), Gets σ t

/-- Which objects somebody can get to in a store, and in which stores that makes sense. -/
structure Reach (M : Model) where
  laws : CellLaws M
  /-- What counts. -/
  V : View
  /-- What may stand in a field that is not followed, besides what can be got to. -/
  Left : Name × Value M → Prop
  Good : M.Store → Prop
  Has : M.Store → Ref → Prop
  /-- Nothing leads out. -/
  cell : ∀ {σ r x}, Good σ → Has σ r → cellAt σ r = some x → ∀ t ∈ x.leads V, Has σ t
  /-- What is in a field that is not followed. -/
  aside : ∀ {σ r p}, Good σ → Has σ r → p ∈ M.fields σ r → V.hides p.1 = true → (∀ t ∈ Holds.refs p, Has σ t) ∨ Left p
  /-- The Record in [[Intrinsics]] is read by names that a program makes while it runs, so all of its fields are followed. -/
  intrinsics : ∀ {σ r is}, Good σ → Has σ r → (n%"Intrinsics", .record is) ∈ M.fields σ r → WholeIn Has σ is
  /-- No context that waits has an activation in it that is busy. -/
  waits : ∀ {σ r}, Good σ → Has σ r → V.NoneBusy (M.suspended σ r)
  /-- What is made can be got to. -/
  alloc : ∀ {σ k fs}, Good σ → (∀ t ∈ Holds.refs (followed V.hides (present fs)), Has σ t) → (∀ p ∈ present fs, V.hides p.1 = true → (∀ t ∈ Holds.refs p, Has σ t) ∨ Left p) →
    (∀ is, (n%"Intrinsics", .record is) ∈ present fs → WholeIn Has σ is) →
    Good (M.alloc σ k fs).2 ∧ Has (M.alloc σ k fs).2 (M.alloc σ k fs).1 ∧ ∀ t, Has σ t → Has (M.alloc σ k fs).2 t ∧ (WholeIn Has σ t → WholeIn Has (M.alloc σ k fs).2 t)
  /-- Such an object can have any of them in it, and nothing goes away. -/
  change : ∀ {σ τ r} {f : Cell M → Cell M}, Good σ → Has σ r → (∀ c, (∀ t ∈ c.leads V, Has σ t) → ∀ t ∈ (f c).leads V, Has σ t) →
    (∀ c, ∀ p ∈ (f c).fields, p ∈ c.fields ∨ ∀ t ∈ Holds.refs p, Has σ t) →
    (∀ c, (∀ t ∈ Holds.refs c.fields, Has σ t) → ∀ t ∈ Holds.refs (f c).fields, Has σ t) →
    (∀ c is, (n%"Intrinsics", .record is) ∈ (f c).fields → (n%"Intrinsics", .record is) ∈ c.fields ∨ WholeIn Has σ is) →
    (∀ c, (f c).suspended = c.suspended ∨ V.NoneBusy (f c).suspended) → Changes σ τ r f → Good τ ∧ ∀ t, Has σ t → Has τ t ∧ (WholeIn Has σ t → WholeIn Has τ t)
  /-- The implementation gets no further either. -/
  answers : ∀ {σ τ what args v}, Good σ → (∀ t ∈ Holds.refs args, Has σ t) → M.implementation what args σ = some (.ok (v, τ)) →
    Good τ ∧ (∀ t, Has σ t → Has τ t ∧ (WholeIn Has σ t → WholeIn Has τ t)) ∧ ∀ t ∈ v.refs, Has τ t

namespace Reach

section
variable {M : Model} (G : Reach M)

/-- All that counts in some activations can be got to. -/
def Kept (σ : M.Store) (fs : List (Frame M.toSorts)) : Prop := ∀ r ∈ G.V.stillIn fs, G.Has σ r

/-- All objects in something can be got to. -/
def In {X : Type} [Holds X] (σ : M.Store) (x : X) : Prop := ∀ r ∈ Holds.refs x, G.Has σ r

/-- All fields at this address are followed. -/
def Whole (σ : M.Store) (r : Ref) : Prop := WholeIn G.Has σ r

/-- What can be got to in the first store can be in the second one. -/
def Later (σ τ : M.Store) : Prop := ∀ r, G.Has σ r → G.Has τ r ∧ (G.Whole σ r → G.Whole τ r)

/-- What an evaluation gives goes no further. A program can go on after one that reaches a limit, so the store has to be good there, too. -/
def Gives {X : Type} [Holds X] (σ : M.Store) : Res M X → Prop
  | .ok x τ => G.Good τ ∧ G.Later σ τ ∧ G.In τ x
  | .fail _ τ => G.Good τ ∧ G.Later σ τ

/-- All that is in some activations can be, also in locals that are not read any more. -/
def Full (σ : M.Store) (fs : List (Frame M.toSorts)) : Prop := ∀ r ∈ allRefs fs, G.Has σ r

/-- All of these can be got to. -/
def All (σ : M.Store) (rs : List Ref) : Prop := ∀ r ∈ rs, G.Has σ r

/-- The same of what it reads besides the locals. -/
structure Around (σ : M.Store) (E : Env M) : Prop where
  /-- The Parse Node that is evaluated: that is all that a step sees of the activations below it, unless it looks for garbage. -/
  node : ∀ v, Machine.Prim.nodeOfFrames E.prog E.callers = some v → G.In σ v
  context : G.All σ E.context
  agent : G.Has σ E.agent
  /-- The well-known symbols are fields of it, by their names. -/
  whole : G.Whole σ E.agent

end

variable {M : Model} {G : Reach M} {σ τ υ : M.Store}

/-! ## Values -/

section
variable {X Y : Type} [Holds X] [Holds Y]

@[grind =] theorem gives_ok {x : X} : G.Gives σ (.ok x τ) = (G.Good τ ∧ G.Later σ τ ∧ G.In τ x) := rfl
@[grind =] theorem gives_fail {why : Fault} : G.Gives σ (.fail why τ : Res M X) = (G.Good τ ∧ G.Later σ τ) := rfl

/-- What comes later gives no more. -/
theorem Gives.before {r : Res M X} (h : G.Gives τ r) (hl : G.Later σ τ) : G.Gives σ r := by
  cases r with
  | ok x υ => exact ⟨h.1, fun r hr => ⟨(h.2.1 r (hl r hr).1).1, fun hw => (h.2.1 r (hl r hr).1).2 ((hl r hr).2 hw)⟩, h.2.2⟩
  | fail => exact ⟨h.1, fun r hr => ⟨(h.2 r (hl r hr).1).1, fun hw => (h.2 r (hl r hr).1).2 ((hl r hr).2 hw)⟩⟩

@[grind .] theorem Later.refl (σ : M.Store) : G.Later σ σ := fun _ h => ⟨h, id⟩
@[grind →] theorem Later.trans (h : G.Later σ τ) (h' : G.Later τ υ) : G.Later σ υ := fun r hr => ⟨(h' r (h r hr).1).1, fun hw => (h' r (h r hr).1).2 ((h r hr).2 hw)⟩
@[grind →] theorem Later.has {r : Ref} (h : G.Later σ τ) (hr : G.Has σ r) : G.Has τ r := (h r hr).1
@[grind →] theorem Later.whole {r : Ref} (h : G.Later σ τ) (hr : G.Has σ r) (hw : G.Whole σ r) : G.Whole τ r := (h r hr).2 hw
@[grind →] theorem Later.in {x : X} (h : G.Later σ τ) (hx : G.In σ x) : G.In τ x := fun r hr => (h r (hx r hr)).1
@[grind →] theorem Later.all {rs : List Ref} (h : G.Later σ τ) (hx : G.All σ rs) : G.All τ rs := fun r hr => (h r (hx r hr)).1
@[grind →] theorem Later.around {E : Env M} (h : G.Later σ τ) (hx : G.Around σ E) : G.Around τ E :=
  ⟨fun v hv => h.in (hx.node v hv), h.all hx.context, (h _ hx.agent).1, (h _ hx.agent).2 hx.whole⟩
@[grind →] theorem Around.parts {E : Env M} (h : G.Around σ E) : G.All σ E.context ∧ G.Has σ E.agent ∧ G.Whole σ E.agent := ⟨h.context, h.agent, h.whole⟩
@[grind →] theorem Around.sees {E : Env M} {v : Value M} (h : G.Around σ E) (hv : Machine.Prim.nodeOfFrames E.prog E.callers = some v) : G.In σ v := h.node v hv
@[grind =] theorem all_nil : G.All σ [] = True := by simp [All]
@[grind =] theorem all_cons {r : Ref} {rs : List Ref} : G.All σ (r :: rs) = (G.Has σ r ∧ G.All σ rs) := by simp [All]
@[grind =] theorem all_append {rs ss : List Ref} : G.All σ (rs ++ ss) = (G.All σ rs ∧ G.All σ ss) := by simp only [All, List.mem_append, or_imp, forall_and]
@[grind =] theorem all_reverse {rs : List Ref} : G.All σ rs.reverse = G.All σ rs := by simp only [All, List.mem_reverse]
@[grind ←] theorem all_filter {rs : List Ref} {p : Ref → Bool} (h : G.All σ rs) : G.All σ (rs.filter p) := fun r hr => h r (List.mem_filter.1 hr).1
@[grind →] theorem all_mem {rs : List Ref} {r : Ref} (h : G.All σ rs) (hr : r ∈ rs) : G.Has σ r := h r hr

@[grind =] theorem in_nil : G.In σ ([] : List X) = True := by simp [In, Holds.refs]
@[grind =] theorem in_cons {x : X} {xs : List X} : G.In σ (x :: xs) = (G.In σ x ∧ G.In σ xs) := by
  simp only [In, Holds.refs, List.flatMap_cons, List.mem_append, or_imp, forall_and]
theorem in_list {xs : List X} : G.In σ xs ↔ ∀ x ∈ xs, G.In σ x := by
  simp only [In, Holds.refs, List.mem_flatMap]
  exact ⟨fun h x hx r hr => h r ⟨x, hx, hr⟩, fun h r ⟨x, hx, hr⟩ => h x hx r hr⟩
@[grind →] theorem in_mem {xs : List X} {x : X} (h : G.In σ xs) (hx : x ∈ xs) : G.In σ x := in_list.1 h x hx
@[grind =] theorem in_append {xs ys : List X} : G.In σ (xs ++ ys) = (G.In σ xs ∧ G.In σ ys) := by
  simp only [In, Holds.refs, List.flatMap_append, List.mem_append, or_imp, forall_and]
@[grind =] theorem in_reverse {xs : List X} : G.In σ xs.reverse = G.In σ xs := by simp only [in_list, List.mem_reverse]
@[grind =] theorem in_map {A : Type} {f : A → X} {as : List A} : G.In σ (as.map f) = ∀ a ∈ as, G.In σ (f a) := by simp only [in_list, List.forall_mem_map]
theorem in_sub {xs ys : List X} (h : G.In σ ys) (hs : ∀ x ∈ xs, x ∈ ys) : G.In σ xs := in_list.2 fun x hx => in_list.1 h x (hs x hx)
@[grind ←] theorem in_take {xs : List X} {n : Nat} (h : G.In σ xs) : G.In σ (xs.take n) := in_sub h fun _ => List.mem_of_mem_take
@[grind ←] theorem in_drop {xs : List X} {n : Nat} (h : G.In σ xs) : G.In σ (xs.drop n) := in_sub h fun _ => List.mem_of_mem_drop
@[grind ←] theorem in_dropLast {xs : List X} (h : G.In σ xs) : G.In σ xs.dropLast := in_sub h fun _ h => (List.dropLast_sublist xs).mem h
@[grind ←] theorem in_tail {xs : List X} (h : G.In σ xs) : G.In σ xs.tail := in_sub h fun _ => List.mem_of_mem_tail
@[grind ←] theorem in_replicate {x : X} {n : Nat} (h : G.In σ x) : G.In σ (List.replicate n x) := in_list.2 fun y hy => by rw [List.eq_of_mem_replicate hy]; exact h
@[grind ←] theorem in_set {xs : List X} {i : Nat} {x : X} (h : G.In σ xs) (hx : G.In σ x) : G.In σ (xs.set i x) := in_list.2 fun y hy => by
  rcases List.mem_or_eq_of_mem_set hy with hy | rfl
  · exact in_list.1 h y hy
  · exact hx
@[grind ←] theorem in_filter {xs : List X} {p : X → Bool} (h : G.In σ xs) : G.In σ (xs.filter p) := in_sub h fun _ h => (List.mem_filter.1 h).1
@[grind =] theorem in_pair {x : X} {y : Y} : G.In σ (x, y) = (G.In σ x ∧ G.In σ y) := by
  show (∀ r ∈ Holds.refs x ++ Holds.refs y, _) = _
  simp only [List.mem_append, or_imp, forall_and]; rfl

end

section
local macro "val" : tactic => `(tactic| simp [In, Holds.refs, Val.refs, Val.addRefs])

@[grind =] theorem in_field {f : Name} {v : Value M} : G.In σ (f, v) = G.In σ v := rfl
@[grind =] theorem in_undefined : G.In σ (.undefined : Value M) = True := by val
@[grind =] theorem in_null : G.In σ (.null : Value M) = True := by val
@[grind =] theorem in_bool {b : Bool} : G.In σ (.bool b : Value M) = True := by val
@[grind =] theorem in_str {s : M.Str} : G.In σ (.str s : Value M) = True := by val
@[grind =] theorem in_num {n : M.Number} : G.In σ (.num n : Value M) = True := by val
@[grind =] theorem in_big {n : M.BigInt} : G.In σ (.big n : Value M) = True := by val
@[grind =] theorem in_math {x : Math} : G.In σ (.math x : Value M) = True := by val
@[grind =] theorem in_enum {e : Name} : G.In σ (.enum e : Value M) = True := by val
@[grind =] theorem in_alg {a : AlgId} : G.In σ (.alg a : Value M) = True := by val
@[grind =] theorem in_text {s : M.Str} : G.In σ (.text s : Value M) = True := by val
@[grind =] theorem in_real {x : RealTerm} : G.In σ (.real x : Value M) = True := by val
@[grind =] theorem in_charSet {A : CharSet} : G.In σ (.charSet A : Value M) = True := by val
@[grind =] theorem in_interval {a : Int} {n : Nat} {d : Bool} : G.In σ (.interval a n d : Value M) = True := by val
@[grind =] theorem in_absent : G.In σ (.absent : Value M) = True := by val
@[grind =] theorem in_sym {r : Ref} : G.In σ (.sym r : Value M) = G.Has σ r := by val
@[grind =] theorem in_obj {r : Ref} : G.In σ (.obj r : Value M) = G.Has σ r := by val
@[grind =] theorem in_listRef {r : Ref} : G.In σ (.list r : Value M) = G.Has σ r := by val
@[grind =] theorem in_record {r : Ref} : G.In σ (.record r : Value M) = G.Has σ r := by val
@[grind =] theorem in_node {r : Ref} {n : ParseNode} : G.In σ (.node r n : Value M) = G.Has σ r := by val
@[grind =] theorem in_completion {t : Name} {v w : Value M} : G.In σ (.completion t v w : Value M) = (G.In σ v ∧ G.In σ w) := by
  simp only [In, Holds.refs, refs_completion, List.mem_append, or_imp, forall_and]
theorem in_vals {vs : List (Value M)} : (∀ r ∈ Val.refsOfList vs, G.Has σ r) = G.In σ vs := by simp only [In, mem_refs_vals]
@[grind =] theorem in_closure {a : AlgId} {vs : List (Value M)} : G.In σ (.closure a vs : Value M) = G.In σ vs := in_vals
@[grind =] theorem in_rest {vs : List (Value M)} : G.In σ (.rest vs : Value M) = G.In σ vs := in_vals
@[grind =] theorem in_prop {o : Ref} {k : Value M} : G.In σ (.prop o k : Value M) = (G.Has σ o ∧ G.In σ k) := by
  simp only [In, Holds.refs, refs_prop, List.mem_cons, forall_eq_or_imp]
@[grind =] theorem in_lang {v : LanguageValue M.toSorts} : G.In σ v = G.In σ v.val := rfl
@[grind =] theorem in_key {k : Key M.toSorts} : G.In σ k = G.In σ k.val := rfl
@[grind =] theorem in_data {v : LanguageValue M.toSorts} {w e c : Bool} : G.In σ (.data v w e c : Ecma.Property M.toSorts) = G.In σ v := rfl
@[grind =] theorem in_accessor {g s : LanguageValue M.toSorts} {e c : Bool} : G.In σ (.accessor g s e c : Ecma.Property M.toSorts) = (G.In σ g ∧ G.In σ s) := by
  show (∀ r ∈ g.val.refs ++ s.val.refs, _) = _
  simp only [List.mem_append, or_imp, forall_and]; rfl
@[grind =] theorem in_direct {v : LanguageValue M.toSorts} {m s d : Bool} : G.In σ (.direct v m s d : Binding M.toSorts) = G.In σ v := rfl
@[grind =] theorem in_uninitialized {m s d : Bool} : G.In σ (.uninitialized m s d : Binding M.toSorts) = True := by simp [In, Holds.refs, Binding.refs]
@[grind =] theorem in_indirect {m : Value M} {n : M.Str} : G.In σ (.indirect m n : Binding M.toSorts) = G.In σ m := rfl

end

/-! ## Activations -/

/-- The locals of an activation that count can be got to. -/
def TopIn (G : Reach M) (σ : M.Store) (a : AlgId) (pc : Nat) (L : Locals M) : Prop := ∀ i, ∀ r ∈ (local? L i).refs, G.V.drops a pc i r = false → G.Has σ r

theorem kept_nil : G.Kept σ [] := nofun
theorem kept_cons {f : Frame M.toSorts} {fs : List (Frame M.toSorts)} : G.Kept σ (f :: fs) ↔ (∀ r ∈ G.V.still f, G.Has σ r) ∧ G.Kept σ fs := by
  simp only [Kept, View.stillIn, List.flatMap_cons, List.mem_append, or_imp, forall_and]
theorem kept_append {fs gs : List (Frame M.toSorts)} : G.Kept σ (fs ++ gs) ↔ G.Kept σ fs ∧ G.Kept σ gs := by
  simp only [Kept, View.stillIn, List.flatMap_append, List.mem_append, or_imp, forall_and]
theorem kept_resumed {c : Ref} {d : Nat} {fs : List (Frame M.toSorts)} : G.Kept σ (.resumed c d :: fs) ↔ G.Has σ c ∧ G.Kept σ fs := by
  rw [kept_cons]; simp [View.still]
theorem kept_alg {a : AlgId} {pc : Nat} {L : Locals M} {d : Nat} {fs : List (Frame M.toSorts)} : G.Kept σ (.alg a pc L d :: fs) ↔ G.TopIn σ a pc L ∧ G.Kept σ fs := by
  rw [kept_cons]
  refine and_congr ?_ .rfl
  exact ⟨fun h i r hr hd => h r (View.mem_still.2 ⟨i, hr, hd⟩), fun h r hr => have ⟨i, hr, hd⟩ := View.mem_still.1 hr; h i r hr hd⟩
theorem Later.kept {fs : List (Frame M.toSorts)} (h : G.Later σ τ) (hf : G.Kept σ fs) : G.Kept τ fs := fun r hr => h.has (hf r hr)
theorem Later.top {a : AlgId} {pc : Nat} {L : Locals M} (h : G.Later σ τ) (hf : G.TopIn σ a pc L) : G.TopIn τ a pc L := fun i r hr hd => h.has (hf i r hr hd)

@[grind =] theorem full_nil : G.Full σ [] = True := by simp [Full, allRefs]
theorem full_cons {f : Frame M.toSorts} {fs : List (Frame M.toSorts)} : G.Full σ (f :: fs) ↔ (∀ r ∈ f.refs, G.Has σ r) ∧ G.Full σ fs := by
  simp only [Full, allRefs, List.flatMap_cons, List.mem_append, or_imp, forall_and]
theorem Full.kept {fs : List (Frame M.toSorts)} (h : G.Full σ fs) : G.Kept σ fs := fun r hr => h r (View.stillIn_sub hr)

/-! ## What is read -/

section
variable {r : Ref}

theorem seen_in {f : Name} (hσ : G.Good σ) (hr : G.Has σ r) (hf : G.V.hides f = false) : G.In σ (M.field σ r f) := fun _ ht => by
  obtain ⟨x, hx, ht⟩ := mem_cell_field hf ht
  exact G.cell hσ hr hx _ ht

theorem field_in {f : Name} (hσ : G.Good σ) (hr : G.Has σ r) (hf : isOpen f = true) : G.In σ (M.field σ r f) := seen_in hσ hr (G.V.follows hf)

theorem elems_in (hσ : G.Good σ) (hr : G.Has σ r) : G.In σ (M.elems σ r) := fun _ ht => by
  obtain ⟨x, hx, ht⟩ := mem_cell_elems (V := G.V) ht
  exact G.cell hσ hr hx _ ht

@[grind →] theorem elem_in {i : Nat} {v : Value M} (hσ : G.Good σ) (hr : G.Has σ r) (h : M.elem σ r i = some v) : G.In σ v := by
  rw [M.laws.elem_eq] at h
  exact in_list.1 (elems_in hσ hr) v (List.mem_of_getElem? h)

/-- There is a cell where something can be read. -/
theorem cell_of {α : Type} {xs : List α} {x : α} (h : x ∈ xs) (hn : M.kind σ r = none → xs = []) : ∃ k, M.kind σ r = some k := by
  refine Option.ne_none_iff_exists'.1 fun hk => ?_
  rw [hn hk] at h; cases h

theorem fields_in (hσ : G.Good σ) (hr : G.Has σ r) : G.In σ (followed G.V.hides (M.fields σ r)) := fun t ht => by
  obtain ⟨p, hp, _⟩ := List.mem_flatMap.1 ht
  obtain ⟨k, hk⟩ := cell_of (List.mem_filter.1 hp).1 fun hk => congrArg Contents.fields (M.laws.contents_none σ r hk)
  exact G.cell hσ hr (by rw [cellAt, hk]; rfl) t (List.mem_append_left _ ht)

theorem props_in (hσ : G.Good σ) (hr : G.Has σ r) : G.In σ (M.props σ r) := fun t ht => by
  obtain ⟨p, hp, _⟩ := List.mem_flatMap.1 ht
  obtain ⟨k, hk⟩ := cell_of hp fun hk => by
    have := G.laws.keys σ r
    rw [show M.propKeys σ r = [] from congrArg Contents.propKeys (M.laws.contents_none σ r hk)] at this
    exact List.map_eq_nil_iff.1 this.symm
  exact G.cell hσ hr (by rw [cellAt, hk]; rfl) t (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ ht)))

theorem propKeys_in (hσ : G.Good σ) (hr : G.Has σ r) : G.In σ (M.propKeys σ r) := by
  rw [G.laws.keys, in_map]
  intro p hp
  have := in_list.1 (props_in hσ hr) p hp
  rw [in_pair] at this; exact this.1

@[grind →] theorem prop_in {k : Key M.toSorts} {p : Ecma.Property M.toSorts} (hσ : G.Good σ) (hr : G.Has σ r) (h : M.prop σ r k = some p) : G.In σ p := by
  obtain ⟨k', hp⟩ := M.laws.props_spec σ r k p h
  have := in_list.1 (props_in hσ hr) _ hp
  rw [in_pair] at this; exact this.2

theorem bindings_in (hσ : G.Good σ) (hr : G.Has σ r) {n : M.Str} {b : Binding M.toSorts} (h : (n, b) ∈ M.bindings σ r) : G.In σ b := fun t ht => by
  obtain ⟨k, hk⟩ := cell_of h fun hk => G.laws.bindings_none σ r hk
  exact G.cell hσ hr (by rw [cellAt, hk]; rfl) t
    (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨_, h, ht⟩)))))

@[grind →] theorem binding_in {n : M.Str} {b : Binding M.toSorts} (hσ : G.Good σ) (hr : G.Has σ r) (h : M.binding σ r n = some b) : G.In σ b := by
  obtain ⟨n', hb⟩ := M.laws.bindings_spec σ r n b h
  exact bindings_in hσ hr hb

theorem suspended_in (hσ : G.Good σ) (hr : G.Has σ r) : G.Kept σ (M.suspended σ r) := fun t ht => by
  obtain ⟨f, hf, _⟩ := List.mem_flatMap.1 ht
  obtain ⟨k, hk⟩ := cell_of hf fun hk => congrArg Contents.suspended (M.laws.contents_none σ r hk)
  exact G.cell hσ hr (by rw [cellAt, hk]; rfl) t (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ ht))))

end

/-! ## Where all fields are followed -/

section
variable {r : Ref}

/-- A field that is there is among all of them. -/
theorem mem_fields_of_field {f : Name} {v : Value M} (h : M.field σ r f = v) (hv : v ≠ .absent) : (f, v) ∈ M.fields σ r := by
  rw [M.laws.fields_eq] at h
  generalize M.fields σ r = fs at h
  induction fs with
  | nil => exact absurd h.symm hv
  | cons p fs ih =>
    obtain ⟨g, w⟩ := p
    rw [find?] at h
    split at h
    · next hg => rw [Nat.eq_of_beq_eq_true hg]; cases h; exact .head _
    · exact .tail _ (ih h)

theorem whole_in {f : Name} (hw : G.Whole σ r) : G.In σ (M.field σ r f) := fun t ht => by
  by_cases h : M.field σ r f = .absent
  · rw [h] at ht; cases ht
  · exact hw.2 t (List.mem_flatMap.2 ⟨_, mem_fields_of_field rfl h, ht⟩)
grind_pattern whole_in => G.Whole σ r, M.field σ r f

@[grind →] theorem intrinsics_whole {is : Ref} (hσ : G.Good σ) (hr : G.Has σ r) (h : M.field σ r n%"Intrinsics" = .record is) : G.Whole σ is :=
  G.intrinsics hσ hr (mem_fields_of_field h nofun)

end

/-! ## What is written -/

/-- Shows that no Record gets into [[Intrinsics]] where another field is named, or another value is put. -/
macro "fits" : tactic => `(tactic| first
  | (intro h; exact absurd h (by decide))
  | (intro _ _ h; cases h; done)
  | (simp [fits_cons, fits_nil, fits_append]; done)
  | grind)

section
variable {r : Ref}

theorem cell_in {c : Cell M} : (∀ t ∈ c.leads G.V, G.Has σ t) ↔ G.In σ (followed G.V.hides c.fields) ∧ G.In σ c.elems ∧ G.In σ c.props ∧ G.In σ c.bindings ∧ G.Kept σ c.suspended := by
  show (∀ t ∈ Holds.refs (followed G.V.hides c.fields) ++ (Holds.refs c.elems ++ (Holds.refs c.props ++ (Holds.refs c.bindings ++ G.V.stillIn c.suspended))), _) ↔ _
  simp only [List.mem_append, or_imp, forall_and]; rfl

/-- All fields that are followed have only what can be got to. -/
theorem followed_in {fs : List (Name × Value M)} : G.In σ (followed G.V.hides fs) ↔ ∀ p ∈ fs, G.V.hides p.1 = false → G.In σ p := by
  rw [in_list]
  refine forall_congr' fun p => ?_
  rw [followed, List.mem_filter, Bool.not_eq_true']
  exact and_imp

theorem mem_present {fs : List (Name × Value M)} {p : Name × Value M} (hp : p ∈ present fs) : p ∈ fs := by
  induction fs with
  | nil => exact hp
  | cons q fs ih =>
    obtain ⟨f, v⟩ := q
    rw [present] at hp
    split at hp
    · exact .tail _ (ih hp)
    · rcases List.mem_cons.1 hp with rfl | hp
      · exact .head _
      · exact .tail _ (ih hp)

theorem present_in {fs : List (Name × Value M)} (h : G.In σ (followed G.V.hides fs)) : G.In σ (followed G.V.hides (present fs)) :=
  followed_in.2 fun p hp => followed_in.1 h p (mem_present hp)

theorem mem_without {f : Name} {p : Name × Value M} : ∀ {fs : List (Name × Value M)}, p ∈ Ecma.without f fs → p ∈ fs
  | [], h => h
  | (g, w) :: fs, h => by
    rw [Ecma.without] at h
    split at h
    · exact .tail _ (mem_without h)
    · rcases List.mem_cons.1 h with rfl | h
      · exact .head _
      · exact .tail _ (mem_without h)

theorem mem_withField {f : Name} {v : Value M} {p : Name × Value M} : ∀ {fs : List (Name × Value M)}, p ∈ Ecma.withField f v fs → p ∈ fs ∨ p = (f, v)
  | [], h => .inr (List.mem_singleton.1 h)
  | (g, w) :: fs, h => by
    rw [Ecma.withField] at h
    split at h
    · next hg =>
      rcases List.mem_cons.1 h with rfl | h
      · exact .inr (by rw [Nat.eq_of_beq_eq_true hg])
      · exact .inl (.tail _ h)
    · rcases List.mem_cons.1 h with rfl | h
      · exact .inl (.head _)
      · exact (mem_withField h).imp (.tail _) id

theorem mem_setIn {f : Name} {v : Value M} {p : Name × Value M} {fs : List (Name × Value M)} (h : p ∈ setIn f v fs) : p ∈ fs ∨ p = (f, v) := by
  unfold setIn at h
  split at h
  · exact .inl (mem_without h)
  · exact mem_withField h

theorem setIn_in {f : Name} {v : Value M} {fs : List (Name × Value M)} (h : G.In σ (followed G.V.hides fs)) (hv : G.In σ v) : G.In σ (followed G.V.hides (setIn f v fs)) :=
  followed_in.2 fun p hp hn => (mem_setIn hp).elim (followed_in.1 h p · hn) fun e => by rw [e]; exact hv

/-- What stands in these fields may be put there: into [[Intrinsics]] only a Record whose fields are all followed. -/
def Fits (G : Reach M) (σ : M.Store) (fs : List (Name × Value M)) : Prop := ∀ p ∈ fs, p.1 = n%"Intrinsics" → ∀ is, p.2 = .record is → G.Whole σ is

@[grind =] theorem fits_nil : G.Fits σ [] = True := by simp [Fits]
@[grind =] theorem fits_cons {f : Name} {v : Value M} {fs : List (Name × Value M)} : G.Fits σ ((f, v) :: fs) = ((f = n%"Intrinsics" → ∀ is, v = .record is → G.Whole σ is) ∧ G.Fits σ fs) := by
  simp only [Fits, List.mem_cons, forall_eq_or_imp]
@[grind =] theorem fits_append {fs gs : List (Name × Value M)} : G.Fits σ (fs ++ gs) = (G.Fits σ fs ∧ G.Fits σ gs) := by
  simp only [Fits, List.mem_append, or_imp, forall_and]
@[grind →] theorem Later.fits {fs : List (Name × Value M)} (h : G.Later σ τ) (hi : G.In σ fs) (hf : G.Fits σ fs) : G.Fits τ fs := fun p hp he is hv =>
  h.whole (by have := in_list.1 hi p hp; obtain ⟨f, v⟩ := p; rw [in_field] at this; simp only at hv; rw [hv, in_record] at this; exact this) (hf p hp he is hv)

/-- A change of the store that is no way out. -/
def Goes (G : Reach M) (σ τ : M.Store) : Prop := G.Good τ ∧ G.Later σ τ

@[grind =] theorem goes_eq : G.Goes σ τ = (G.Good τ ∧ G.Later σ τ) := rfl

/-- A change that is not one of the fields. -/
theorem beside_goes {f : Cell M → Cell M} (hσ : G.Good σ) (hr : G.Has σ r) (h : Changes σ τ r f) (he : ∀ c, (f c).fields = c.fields) (hs : ∀ c, (f c).suspended = c.suspended ∨ G.V.NoneBusy (f c).suspended)
    (hf : ∀ c, (∀ t ∈ c.leads G.V, G.Has σ t) → ∀ t ∈ (f c).leads G.V, G.Has σ t) : G.Goes σ τ :=
  G.change hσ hr hf (fun c p hp => .inl (by rw [he] at hp; exact hp)) (fun c hc => by rw [he]; exact hc) (fun c is hi => .inl (by rw [he] at hi; exact hi)) hs h

theorem setField_fits {f : Name} {v : Value M} (hσ : G.Good σ) (hr : G.Has σ r) (hv : G.In σ v) (hi : f = n%"Intrinsics" → ∀ is, v = .record is → G.Whole σ is) :
    G.Goes σ (M.setField σ r f v) := by
  have step := fun h₁ h₂ h₃ => G.change (f := fun c => { c with fields := setIn f v c.fields }) hσ hr h₁ (fun c p hp => (mem_setIn hp).imp id fun e => by rw [e]; exact hv) h₂ h₃ (fun _ => .inl rfl)
    (G.laws.setField σ r f v)
  refine step (fun _ hc => by rw [cell_in] at hc ⊢; exact ⟨setIn_in hc.1 hv, hc.2⟩) (fun c hc => ?_)
    fun _ is h => (mem_setIn h).imp id fun e => hi (congrArg Prod.fst e).symm is (congrArg Prod.snd e).symm
  show G.In σ (setIn f v c.fields)
  exact in_list.2 fun p hp => (mem_setIn hp).elim (in_list.1 (show G.In σ c.fields from hc) p) fun e => by rw [e]; exact hv
theorem setField_goes {f : Name} {v : Value M} (hσ : G.Good σ) (hr : G.Has σ r) (hv : G.In σ v) (hi : f = n%"Intrinsics" → ∀ is, v = .record is → G.Whole σ is := by fits) :
    G.Goes σ (M.setField σ r f v) := setField_fits hσ hr hv hi
theorem setElems_goes {vs : List (Value M)} (hσ : G.Good σ) (hr : G.Has σ r) (hv : G.In σ vs) : G.Goes σ (M.setElems σ r vs) := by
  have step := beside_goes hσ hr (G.laws.setElems σ r vs) (fun _ => rfl) (fun _ => .inl rfl)
  exact step fun _ hc => by rw [cell_in] at hc ⊢; exact ⟨hc.1, hv, hc.2.2⟩
theorem extend_goes {o : Ref} {vs : List (Value M)} (hσ : G.Good σ) (hr : G.Has σ r) (ho : G.Has σ o) (hv : G.In σ vs) : G.Goes σ (M.extend σ r o vs) := by
  have step := beside_goes hσ hr (G.laws.extend σ r o vs) (fun _ => rfl) (fun _ => .inl rfl)
  exact step fun _ hc => by rw [cell_in] at hc ⊢; exact ⟨hc.1, by rw [in_append]; exact ⟨elems_in hσ ho, hv⟩, hc.2.2⟩
theorem setElem_goes {i : Nat} {v : Value M} (hσ : G.Good σ) (hr : G.Has σ r) (hv : G.In σ v) : G.Goes σ (M.setElem σ r i v) := by
  have step := beside_goes hσ hr (G.laws.setElem σ r i v) (fun _ => rfl) (fun _ => .inl rfl)
  exact step fun _ hc => by rw [cell_in] at hc ⊢; exact ⟨hc.1, in_set hc.2.1 hv, hc.2.2⟩
theorem push_goes {v : Value M} (hσ : G.Good σ) (hr : G.Has σ r) (hv : G.In σ v) : G.Goes σ (M.push σ r v) := by
  have step := beside_goes hσ hr (G.laws.push σ r v) (fun _ => rfl) (fun _ => .inl rfl)
  exact step fun _ hc => by rw [cell_in] at hc ⊢; exact ⟨hc.1, by rw [in_append, in_cons, in_nil]; exact ⟨hc.2.1, hv, trivial⟩, hc.2.2⟩
theorem removeFirst_goes (hσ : G.Good σ) (hr : G.Has σ r) : G.Goes σ (M.removeFirst σ r) := by
  have step := beside_goes hσ hr (G.laws.removeFirst σ r) (fun _ => rfl) (fun _ => .inl rfl)
  exact step fun _ hc => by rw [cell_in] at hc ⊢; exact ⟨hc.1, in_tail hc.2.1, hc.2.2⟩
theorem setProp_goes {k : Key M.toSorts} {p : Ecma.Property M.toSorts} (hσ : G.Good σ) (hr : G.Has σ r) (hk : G.In σ k) (hp : G.In σ p) : G.Goes σ (M.setProp σ r k p) := by
  obtain ⟨f, hf, h⟩ := G.laws.setProp σ r k p
  have step := beside_goes hσ hr h (fun _ => rfl) (fun _ => .inl rfl)
  refine step fun c hc => ?_
  rw [cell_in] at hc ⊢
  refine ⟨hc.1, hc.2.1, in_list.2 fun q hq => ?_, hc.2.2.2⟩
  show G.In σ (q.1, q.2)
  rw [in_pair]
  rcases hf c q hq with hq | ⟨h₂, h₁⟩
  · have := in_list.1 hc.2.2.1 q hq
    exact (in_pair (G := G) (x := q.1) (y := q.2)).mp this
  · rw [h₂]
    refine ⟨?_, hp⟩
    rcases h₁ with h₁ | ⟨p', h₁⟩
    · rw [h₁]; exact hk
    · exact ((in_pair (G := G) (x := q.1) (y := p')).mp (in_list.1 hc.2.2.1 _ h₁)).1
theorem removeProp_goes {k : Key M.toSorts} (hσ : G.Good σ) (hr : G.Has σ r) : G.Goes σ (M.removeProp σ r k) := by
  obtain ⟨f, hf, h⟩ := G.laws.removeProp σ r k
  have step := beside_goes hσ hr h (fun _ => rfl) (fun _ => .inl rfl)
  refine step fun c hc => ?_
  rw [cell_in] at hc ⊢
  exact ⟨hc.1, hc.2.1, in_sub hc.2.2.1 (hf c), hc.2.2.2⟩
theorem setBinding_goes {n : M.Str} {b : Binding M.toSorts} (hσ : G.Good σ) (hr : G.Has σ r) (hb : G.In σ b) : G.Goes σ (M.setBinding σ r n b) := by
  obtain ⟨f, hf, h⟩ := G.laws.setBinding σ r n b
  have step := beside_goes hσ hr h (fun _ => rfl) (fun _ => .inl rfl)
  refine step fun c hc => ?_
  rw [cell_in] at hc ⊢
  refine ⟨hc.1, hc.2.1, hc.2.2.1, in_list.2 fun q hq => ?_, hc.2.2.2.2⟩
  rcases hf c q hq with hq | h₂
  · exact in_list.1 hc.2.2.2.1 q hq
  · show G.In σ q.2
    rw [h₂]; exact hb
theorem removeBinding_goes {n : M.Str} (hσ : G.Good σ) (hr : G.Has σ r) : G.Goes σ (M.removeBinding σ r n) := by
  obtain ⟨f, hf, h⟩ := G.laws.removeBinding σ r n
  have step := beside_goes hσ hr h (fun _ => rfl) (fun _ => .inl rfl)
  refine step fun c hc => ?_
  rw [cell_in] at hc ⊢
  exact ⟨hc.1, hc.2.1, hc.2.2.1, in_sub hc.2.2.2.1 (hf c), hc.2.2.2.2⟩
theorem setSuspended_goes {fs : List (Frame M.toSorts)} (hσ : G.Good σ) (hr : G.Has σ r) (hf : G.Kept σ fs) (hn : G.V.NoneBusy fs) : G.Goes σ (M.setSuspended σ r fs) := by
  have step := beside_goes hσ hr (G.laws.setSuspended σ r fs) (fun _ => rfl) (fun _ => .inr hn)
  exact step fun _ hc => by rw [cell_in] at hc ⊢; exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hf⟩
theorem setFields_fits {fs : List (Name × Value M)} (hσ : G.Good σ) (hr : G.Has σ r) (hf : G.In σ fs) (hi : G.Fits σ fs) : G.Goes σ (M.setFields σ r fs) := by
  rw [M.laws.setFields_eq]
  induction fs generalizing σ with
  | nil => exact ⟨hσ, .refl σ⟩
  | cons p fs ih =>
    rw [in_cons] at hf
    have h₁ := setField_goes (f := p.1) hσ hr (show G.In σ p.2 from hf.1) (hi p (.head _))
    have h₂ := ih h₁.1 (h₁.2.has hr) (h₁.2.in hf.2) (h₁.2.fits hf.2 fun q hq => hi q (.tail _ hq))
    exact ⟨h₂.1, h₁.2.trans h₂.2⟩
theorem setProps_goes {ps : List (Key M.toSorts × Ecma.Property M.toSorts)} (hσ : G.Good σ) (hr : G.Has σ r) (hp : G.In σ ps) : G.Goes σ (M.setProps σ r ps) := by
  rw [M.laws.setProps_eq]
  induction ps generalizing σ with
  | nil => exact ⟨hσ, .refl σ⟩
  | cons p ps ih =>
    rw [in_cons] at hp
    have hp' := (in_pair (G := G) (x := p.1) (y := p.2)).mp hp.1
    have h₁ := setProp_goes hσ hr hp'.1 hp'.2
    have h₂ := ih h₁.1 (h₁.2.has hr) (h₁.2.in hp.2)
    exact ⟨h₂.1, h₁.2.trans h₂.2⟩
/-- A new cell can have the fields of another one. -/
theorem alloc_goes' {k : Name} {fs : List (Name × Value M)} (hσ : G.Good σ) (hf : G.In σ (followed G.V.hides fs)) (ha : ∀ p ∈ fs, G.V.hides p.1 = true → G.In σ p ∨ G.Left p) (hi : G.Fits σ fs) :
    G.Goes σ (M.alloc σ k fs).2 ∧ G.Has (M.alloc σ k fs).2 (M.alloc σ k fs).1 :=
  have h := G.alloc (k := k) hσ (present_in hf) (fun p hp => ha p (mem_present hp)) fun is hp => hi _ (mem_present hp) rfl is rfl
  ⟨⟨h.1, h.2.2⟩, h.2.1⟩
theorem alloc_fits {k : Name} {fs : List (Name × Value M)} (hσ : G.Good σ) (hf : G.In σ fs) (hi : G.Fits σ fs) :
    G.Goes σ (M.alloc σ k fs).2 ∧ G.Has (M.alloc σ k fs).2 (M.alloc σ k fs).1 := alloc_goes' hσ (followed_in.2 fun p hp _ => in_list.1 hf p hp) (fun p hp _ => .inl (in_list.1 hf p hp)) hi
theorem alloc_goes {k : Name} {fs : List (Name × Value M)} (hσ : G.Good σ) (hf : G.In σ fs) (hi : G.Fits σ fs := by fits) :
    G.Goes σ (M.alloc σ k fs).2 ∧ G.Has (M.alloc σ k fs).2 (M.alloc σ k fs).1 := alloc_fits hσ hf hi
theorem copied_goes {k : Name} (hσ : G.Good σ) (hr : G.Has σ r) :
    G.Goes σ (M.alloc σ k (M.fields σ r)).2 ∧ G.Has (M.alloc σ k (M.fields σ r)).2 (M.alloc σ k (M.fields σ r)).1 :=
  alloc_goes' hσ (fields_in hσ hr) (fun _ => G.aside hσ hr) fun p hp he is hv => G.intrinsics hσ hr (by obtain ⟨f, v⟩ := p; simp only at he hv; rw [← he, ← hv]; exact hp)

end

grind_pattern seen_in => G.Good σ, M.field σ r f
grind_pattern elems_in => G.Good σ, M.elems σ r
grind_pattern fields_in => G.Good σ, M.fields σ r
grind_pattern props_in => G.Good σ, M.props σ r
grind_pattern propKeys_in => G.Good σ, M.propKeys σ r
grind_pattern suspended_in => G.Good σ, M.suspended σ r

/-! ## How it is shown

`gives` goes through the cases of a definition, and `grind` shows each from what is above. -/

grind_pattern setField_fits => G.Good σ, M.setField σ r f v
grind_pattern setElems_goes => G.Good σ, M.setElems σ r vs
grind_pattern extend_goes => G.Good σ, M.extend σ r o vs
grind_pattern setElem_goes => G.Good σ, M.setElem σ r i v
grind_pattern push_goes => G.Good σ, M.push σ r v
grind_pattern removeFirst_goes => G.Good σ, M.removeFirst σ r
grind_pattern setProp_goes => G.Good σ, M.setProp σ r k p
grind_pattern removeProp_goes => G.Good σ, M.removeProp σ r k
grind_pattern setBinding_goes => G.Good σ, M.setBinding σ r n b
grind_pattern removeBinding_goes => G.Good σ, M.removeBinding σ r n
grind_pattern setSuspended_goes => G.Good σ, M.setSuspended σ r fs
grind_pattern setFields_fits => G.Good σ, M.setFields σ r fs
grind_pattern setProps_goes => G.Good σ, M.setProps σ r ps
grind_pattern alloc_fits => G.Good σ, M.alloc σ k fs
grind_pattern copied_goes => G.Good σ, M.alloc σ k (M.fields σ r)

end Reach

end Ecma.Machine.Addresses
