import Wasm.Validation.Constants

/-!
# The types of a module

`addTypes` checks a group of types in three steps: that it names only what there is, with one supertype at most and that before the type; then it closes the group; then it compares each type with its supertype. The rules
have one relation for that. Both accept the same groups, and the context behind it stands for the one of the rules again (spec 016 FR16).
-/

namespace Wasm.Validation

open Types

/-! ## The first step -/

/-- A type definition as a module has it: its supertypes are indices, and no heap type is `BOT`, nor a field. -/
def SubWritten : SubType → Prop
  | .SUB _ tus ct => (∀ tu ∈ tus, ∃ x, tu = .IDX x) ∧ ct.Every WrittenHeap ∧ NoBottom ct

/-- What the first step finds of a definition: what it names is there, and its one supertype stands before it. -/
def Named (x n i : Nat) : SubType → Prop
  | .SUB _ tus ct => ct.Every (IsWritten (x + n)) ∧ tus.length ≤ 1 ∧ ∀ tu ∈ tus, ∃ z : Idx, tu = .IDX z ∧ z.toNat < x + i

theorem heapsOf_every {P : HeapType → Prop} {ct : CompType} : (∀ ht ∈ heapsOf ct, P ht) ↔ ct.Every P := by
  have val (t : ValType) : (∀ ht, heapsOf.ofValue t = some ht → P ht) ↔ t.Every P := by cases t <;> simp [heapsOf.ofValue, ValType.Every]
  have sto (t : StorageType) : (∀ ht, heapsOf.ofStorage t = some ht → P ht) ↔ t.Every P := by cases t <;> simp [heapsOf.ofStorage, StorageType.Every]
  cases ct with
  | STRUCT fts =>
    simp only [heapsOf, List.mem_filterMap, CompType.Every]
    constructor
    · rintro h ⟨m, zt⟩ mem; exact (sto zt).mp fun ht e => h ht ⟨_, mem, e⟩
    · rintro h ht ⟨⟨m, zt⟩, mem, e⟩; exact (sto zt).mpr (h _ mem) ht e
  | ARRAY ft => obtain ⟨m, zt⟩ := ft; simp only [heapsOf, Option.mem_toList]; exact sto zt
  | FUNC ts us =>
    simp only [heapsOf, List.mem_filterMap, List.mem_append, CompType.Every]
    constructor
    · intro h; exact ⟨fun t m => (val t).mp fun ht e => h ht ⟨t, .inl m, e⟩, fun t m => (val t).mp fun ht e => h ht ⟨t, .inr m, e⟩⟩
    · rintro ⟨h, k⟩ ht ⟨t, m | m, e⟩
      · exact (val t).mpr (h t m) ht e
      · exact (val t).mpr (k t m) ht e

theorem forM_each {α : Type} {f : α → V Unit} {xs : List α} : xs.forM f = .ok () ↔ ∀ x ∈ xs, f x = .ok () := forM_ok

theorem names_ok {x n i : Nat} {st : SubType} (w : SubWritten st) (l : i < n) : names x (x + n) i st = .ok () ↔ Named x n i st := by
  obtain ⟨f, tus, ct⟩ := st
  obtain ⟨wt, wc, _⟩ := w
  have run : names x (x + n) i (.SUB f tus ct) = (((heapsOf ct).forM fun | .IDX x' => if x'.toNat < x + n then pure () else throw (.unknown "type" x'.toNat) | _ => pure ()) >>= fun _ =>
      (if tus.length > 1 then throw .supertypes else tus.forM fun
        | .IDX x' => if x + n ≤ x'.toNat then throw (.unknown "type" x'.toNat) else if x'.toNat < x + i then pure () else throw (.forward x'.toNat)
        | _ => pure () : V Unit)) := by
    unfold names; simp only []; congr 1
  rw [run, do_ok]
  unfold Named
  have names : ((heapsOf ct).forM fun | .IDX y => if y.toNat < x + n then pure () else throw (.unknown "type" y.toNat) | _ => pure () : V Unit) = .ok () ↔ ct.Every (IsWritten (x + n)) := by
    rw [forM_ok, ← heapsOf_every]
    have wc := heapsOf_every.mpr wc
    refine forall_congr' fun ht => forall_congr' fun m => ?_
    rcases (wc ht m).1 with a | ⟨y, rfl⟩
    · exact ⟨fun _ => .inl a, fun _ => by cases ht <;> first | rfl | cases a⟩
    · show (if y.toNat < x + n then pure () else throw _ : V Unit) = _ ↔ _
      rw [if_ok]
      exact ⟨fun h => .inr ⟨y, rfl, h.1⟩, fun h => ⟨by rcases h with h | ⟨z, e, l⟩ <;> first | cases h | (cases e; exact l), rfl⟩⟩
  have supers : (tus.forM fun | .IDX y => if x + n ≤ y.toNat then throw (.unknown "type" y.toNat) else if y.toNat < x + i then pure () else throw (.forward y.toNat) | _ => pure () : V Unit) = .ok () ↔
      ∀ tu ∈ tus, ∃ z : Idx, tu = .IDX z ∧ z.toNat < x + i := by
    rw [forM_ok]
    refine forall_congr' fun tu => forall_congr' fun m => ?_
    obtain ⟨y, rfl⟩ := wt tu m
    show (if x + n ≤ y.toNat then throw _ else if y.toNat < x + i then pure () else throw _ : V Unit) = _ ↔ _
    by_cases h : x + n ≤ y.toNat
    · rw [ite_eq_left h, throw_ok]; exact ⟨False.elim, fun ⟨z, e, l'⟩ => by cases e; omega⟩
    · rw [ite_eq_right h, if_ok]; exact ⟨fun h => ⟨y, rfl, h.1⟩, fun ⟨z, e, l'⟩ => ⟨by cases e; exact l', rfl⟩⟩
  constructor
  · rintro ⟨_, h, h'⟩
    split at h'
    · exact (throw_ok.mp h').elim
    · rename_i one; exact ⟨names.mp h, Nat.not_lt.mp one, supers.mp h'⟩
  · rintro ⟨h, one, h'⟩
    exact ⟨(), names.mpr h, by rw [ite_eq_right (Nat.not_lt.mpr one)]; exact supers.mpr h'⟩

theorem zipIdx_all {α : Type} {xs : List α} {f : α × Nat → V Unit} : xs.zipIdx.forM f = .ok () ↔ ∀ (i : Nat) (x : α), xs[i]? = some x → f (x, i) = .ok () := by
  rw [forM_ok]
  constructor
  · intro h i x e; exact h (x, i) (List.mem_zipIdx_iff_getElem?.mpr e)
  · rintro h ⟨x, i⟩ m; exact h i x (List.mem_zipIdx_iff_getElem?.mp m)

/-! ## The group, as far as the first step knows it -/

variable {C : Wasm.Context} {cs : List DefType} {sts : List SubType}

/-- The context with the closed group's types behind those before. -/
abbrev withGroup (C : Wasm.Context) (sts : List SubType) : Wasm.Context := { C with TYPES := C.TYPES ++ defined C.TYPES.length sts }

theorem written_ok {ht : HeapType} (w : IsWritten (C.TYPES.length + sts.length) ht) : Spec.Heaptype_ok (withGroup C sts) ht := by
  rcases w with a | ⟨y, rfl, l⟩
  · exact abstract_ok a
  · have l' : y.toNat < (withGroup C sts).TYPES.length := by simp [defined]; omega
    exact .typeuse (typeuse := .IDX y) (.typeidx (dt := (withGroup C sts).TYPES[y.toNat]) (List.getElem?_eq_getElem l'))

theorem indices_of : {tus : List TypeUse} → (∀ tu ∈ tus, ∃ z : Idx, tu = .IDX z) → ∃ xs : List Idx, tus = xs.map .IDX
  | [], _ => ⟨[], rfl⟩
  | tu :: tus, h => by
    obtain ⟨z, rfl⟩ := h tu (by simp)
    obtain ⟨xs, rfl⟩ := indices_of (tus := tus) fun tu m => h tu (List.mem_cons_of_mem _ m)
    exact ⟨z :: xs, rfl⟩

/-- What the rules say of a group that the first step let through, before anything is known of types and supertypes. -/
theorem group_of_named (b : Typed C cs) (small : C.TYPES.length + sts.length < 2 ^ 32) (named : ∀ (i : Nat) (st : SubType), sts[i]? = some st → Named C.TYPES.length sts.length i st) :
    Group (fun _ _ => True) C { C with RECS := rolled C.TYPES.length sts } (withGroup C sts) sts cs where
  valid := b.valid
  closed := b.closed
  own := b.own
  alone := b.alone
  types := rfl
  recs := rfl
  all := rfl
  alone' := b.alone
  small := Nat.le_of_lt small
  ok := fun j st e => by
    obtain ⟨f, tus, ct⟩ := st
    obtain ⟨w, one, supers⟩ := named j _ e
    obtain ⟨xs, rfl⟩ := indices_of fun tu m => have ⟨z, e, _⟩ := supers tu m; ⟨z, e⟩
    refine ⟨f, xs, ct, rfl, ⟨by simpa using one, comptype_of_every (w.imp fun ht w => written_ok w), fun z m => ⟨?_, trivial⟩⟩, w⟩
    obtain ⟨z', e', l⟩ := supers (.IDX z) (List.mem_map_of_mem m)
    cases e'; exact l

/-- A function that may fail, over a list, by what it gives at each place. -/
theorem mapM_get {α β : Type} {f : α → Option β} : {as : List α} → {bs : List β} → as.length = bs.length → (∀ j : Nat, j < as.length → as[j]?.bind f = bs[j]?) → as.mapM f = some bs
  | [], [], _, _ => rfl
  | [], _ :: _, l, _ | _ :: _, [], l, _ => by simp at l
  | a :: as, b :: bs, l, h => by
    have h₀ : f a = some b := h 0 (by simp)
    have h₁ := mapM_get (as := as) (bs := bs) (f := f) (by simpa using l) fun j lj => by simpa using h (j + 1) (by simpa using lj)
    simp [List.mapM_cons, h₀, h₁]

theorem get_of_mapM {α β : Type} {f : α → Option β} : {as : List α} → {bs : List β} → as.mapM f = some bs → as.length = bs.length ∧ ∀ j : Nat, as[j]?.bind f = bs[j]?
  | [], bs, h => by cases h; exact ⟨rfl, fun j => by simp⟩
  | a :: as, bs, h => by
    rw [List.mapM_cons] at h
    obtain ⟨b, h₀, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨bs', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    obtain ⟨l, each⟩ := get_of_mapM h₁
    exact ⟨by simp [l], fun j => by cases j with | zero => simpa using h₀ | succ j => simpa using each j⟩

/-! ## Each type beside its supertype -/

/-- Composite types that match are of one kind. -/
theorem shape_of_matches {a b : CompType} (h : matchesComp a b = true) : shapeOf a = shapeOf b := by cases a <;> cases b <;> first | rfl | cases h

theorem every_fit {C : Wasm.Context} {ct : CompType} (h : ct.Every (Fit C)) : FitComp C ct := by
  have val (t : ValType) (h : t.Every (Fit C)) : FitVal C t := by cases t <;> first | exact h | trivial
  have sto (t : StorageType) (h : t.Every (Fit C)) : FitStorage C t := by cases t <;> first | exact h | trivial
  cases ct with
  | STRUCT fts => exact fun ⟨_, zt⟩ m => sto zt (h _ m)
  | ARRAY ft => obtain ⟨_, zt⟩ := ft; exact sto zt h
  | FUNC ts us => exact ⟨fun t m => val t (h.1 t m), fun t m => val t (h.2 t m)⟩

section
variable {R : Idx → CompType → Prop} {C D E : Wasm.Context} {cs : List DefType} {sts : List SubType}

/-- The closure of a type's definition: of the types behind a group, each has it. -/
theorem unroll_closed {es : List DefType} {d : DefType} {f : Option Final} {us : List TypeUse} {ct : CompType} (un : Spec.unrolldt d = some (.SUB f us ct)) :
    Spec.unrolldt (d.subst (closing es)) = some (.SUB f (us.map (·.subst (closing es))) (ct.subst (closing es))) ∧ expand (d.subst (closing es)) = some (ct.subst (closing es)) := by
  have h := unrolldt_subst d (closing_apart es) fun _ => rfl
  rw [un] at h
  have h : Spec.unrolldt (d.subst (closing es)) = some (.SUB f (us.map (·.subst (closing es))) (ct.subst (closing es))) := by rw [h]; simp only [Option.map_some, SubType.subst, usesSubst_eq]
  exact ⟨h, by rw [expand, h]; rfl⟩

/-- What the closed types of a group expand to: the types as they are written, closed. -/
theorem Group.expands (g : Types.Group R C D E sts cs) {j : Nat} {f : Option Final} {tus : List TypeUse} {ct : CompType} (e : sts[j]? = some (.SUB f tus ct)) :
    (closures' C.TYPES.length sts cs)[C.TYPES.length + j]?.bind expand = some (ct.subst (closing (closures' C.TYPES.length sts cs))) := by
  have l : j < sts.length := (List.getElem?_eq_some_iff.mp e).1
  obtain ⟨f', xs, ct', e', _, w, un⟩ := g.unrolled l
  cases e.symm.trans e'
  have at_ : (closures' C.TYPES.length sts cs)[C.TYPES.length + j]? = some (DefType.subst ⟨.REC (rolled C.TYPES.length sts), j⟩ (closing (closures' C.TYPES.length sts cs))) := by
    have := congrArg (·[C.TYPES.length + j]?) g.closures.each
    rw [this, List.getElem?_map, g.at_new l]; rfl
  rw [at_, Option.bind_some, (unroll_closed un).2]
  rw [CompType.subst_subst _ (unrolling_apart _ _)]
  refine congrArg some (CompType.Every.subst_subst (w.imp fun ht w => ?_))
  rw [← HeapType.subst_subst _ (unrolling_apart _ _)]
  exact g.close_rolled w

/-- A type's definition without what is around the composite type. -/
def compOf : SubType → CompType
  | .SUB _ _ ct => ct

/-- The closures of a group expand to its types, closed: the shapes that validation keeps. -/
theorem Group.shapes (g : Types.Group R C D E sts cs) : ((defined C.TYPES.length sts).map (·.subst (closing cs))).mapM expand = some (sts.map fun st => (compOf st).subst (closing (closures' C.TYPES.length sts cs))) := by
  have len : cs.length = C.TYPES.length := g.cs_length
  refine mapM_get (by simp [defined]) fun j l => ?_
  have l : j < sts.length := by simpa [defined] using l
  have e : sts[j]? = some sts[j] := List.getElem?_eq_getElem l
  generalize sts[j] = st at e
  obtain ⟨f, tus, ct⟩ := st
  have h := Group.expands g e
  rw [closures', List.getElem?_append_right (by omega), len, Nat.add_sub_cancel_left] at h
  rw [List.getElem?_map (l := sts), e]
  exact h

/-- The run that compares a type with its supertype, by closures. -/
theorem below_run (g : Types.Group R C D E sts cs) {shapes : Array CompType} (at_ : ∀ x : Nat, shapes[x]? = (closures' C.TYPES.length sts cs)[x]?.bind expand) {j : Nat} {f : Option Final} {xs : List Idx} {ct : CompType}
    (e : sts[j]? = some (.SUB f (xs.map .IDX) ct)) : below (closures' C.TYPES.length sts cs).toArray shapes (C.TYPES.length + j) (.SUB f (xs.map .IDX) ct) = .ok () ↔
      ∀ z ∈ xs, ∃ d us ct', E.TYPES[z.toNat]? = some d ∧ Spec.unrolldt d = some (.SUB none us ct') ∧
        matchesComp (ct.subst (closing (closures' C.TYPES.length sts cs))) (ct'.subst (closing (closures' C.TYPES.length sts cs))) = true := by
  have run : below (closures' C.TYPES.length sts cs).toArray shapes (C.TYPES.length + j) (.SUB f (xs.map .IDX) ct) = ((xs.map TypeUse.IDX).forM fun
    | .IDX x => match (closures' C.TYPES.length sts cs).toArray[x.toNat]?.bind Spec.unrolldt, shapes[C.TYPES.length + j]?, shapes[x.toNat]? with
      | some (.SUB none _ _), some a, some b => if matchesComp a b then pure () else throw (.subtype (C.TYPES.length + j))
      | _, _, _ => throw (.subtype (C.TYPES.length + j))
    | _ => pure () : V Unit) := rfl
  rw [run, forM_ok]
  simp only [List.forall_mem_map]
  refine forall_congr' fun z => forall_congr' fun m => ?_
  rw [at_, at_, Group.expands g e]
  have here : (closures' C.TYPES.length sts cs)[z.toNat]? = E.TYPES[z.toNat]?.map (·.subst (closing (closures' C.TYPES.length sts cs))) := by
    have := congrArg (·[z.toNat]?) g.closures.each
    exact this.trans (List.getElem?_map)
  simp only [List.getElem?_toArray, here]
  cases td : E.TYPES[z.toNat]? with
  | none => simp only [Option.map_none, Option.bind_none]; exact ⟨fun h => (throw_ok.mp h).elim, fun ⟨_, _, _, h, _⟩ => by cases h⟩
  | some d =>
    have un₀ : ∃ f us ct', Spec.unrolldt d = some (.SUB f us ct') := by
      by_cases l : z.toNat < C.TYPES.length
      · obtain ⟨un, _⟩ := id ((chainedContext g.valid).types z.toNat d (g.at_old l ▸ td))
        exact ⟨_, _, _, un⟩
      · obtain ⟨k, _, l', rfl⟩ := g.new_index td l
        obtain ⟨f, xs, ct', _, _, _, un⟩ := g.unrolled l'
        exact ⟨_, _, _, un⟩
    obtain ⟨f', us, ct', un⟩ := un₀
    have h := unroll_closed (es := closures' C.TYPES.length sts cs) un
    simp only [Option.map_some, Option.bind_some, h.1, h.2]
    cases f' with
    | none =>
      simp only [if_ok]
      exact ⟨fun h => ⟨d, us, ct', rfl, un, h.1⟩, fun ⟨d', us', ct'', e', un', h⟩ => by cases e'; cases un.symm.trans un'; exact ⟨h, trivial⟩⟩
    | some _ => exact ⟨fun h => (throw_ok.mp h).elim, fun ⟨d', us', ct'', e', un', _⟩ => by cases e'; cases un.symm.trans un'⟩

end

/-! ## The group as a whole -/

/-- No substitution brings the type `BOT`. -/
theorem noBottom_subst {ct : CompType} {σ : Subst} (n : NoBottom ct) : NoBottom (ct.subst σ) := by
  have one (ft : FieldType) (n : ft.NoBot) : (ft.subst σ).NoBot := by
    obtain ⟨m, zt⟩ := ft
    intro h
    have h : zt.subst σ = .BOT := h
    exact n (by cases zt <;> first | rfl | (simp only [StorageType.subst] at h; cases h))
  cases ct with
  | FUNC => trivial
  | ARRAY ft => exact one ft n
  | STRUCT fts =>
    intro ft m
    rw [fieldsSubst_eq] at m
    obtain ⟨ft₀, m₀, rfl⟩ := List.mem_map.mp m
    exact one ft₀ (n ft₀ m₀)

/-- The types of a module while they are checked, in the context of the rules and in that of the algorithm. -/
structure Shaped (C : Wasm.Context) (cs : List DefType) (K : Context) : Prop where
  typed : Typed C cs
  types : K.types = cs.toArray
  shapes : ∀ x : Nat, K.shapes[x]? = cs[x]?.bind expand
  size : K.shapes.size = C.TYPES.length
  /-- No field is `BOT`. -/
  bottom : ∀ (x : Nat) (d : DefType) (f : Option Final) (us : List TypeUse) (ct : CompType), C.TYPES[x]? = some d → Spec.unrolldt d = some (.SUB f us ct) → NoBottom ct

theorem written_fit {E : Wasm.Context} (all : ∀ (y : Nat) (d : DefType), E.TYPES[y]? = some d → Fit E d.toHeapType) {n : Nat} (len : n = E.TYPES.length) {ct : CompType} (w : ct.Every (IsWritten n)) : ct.Every (Fit E) :=
  w.imp fun ht w => by
    rcases w with a | ⟨y, rfl, l⟩
    · exact fit_written all (.inl a) (abstract_ok a)
    · have e : E.TYPES[y.toNat]? = some E.TYPES[y.toNat] := List.getElem?_eq_getElem (by omega)
      exact fit_index e (all _ _ e)

section
variable {C D E : Wasm.Context} {cs : List DefType} {sts : List SubType}

/-- What the last step compares, closed types, is what the rule asks for, once each type is known to be like its supertype. -/
theorem under_iff (g : Types.Group (IsLike E) C D E sts cs) {ct : CompType} (w : ct.Every (IsWritten (C.TYPES.length + sts.length))) {z : Idx} : (∃ d us ct', E.TYPES[z.toNat]? = some d ∧ Spec.unrolldt d = some (.SUB none us ct') ∧
    matchesComp (ct.subst (closing (closures' C.TYPES.length sts cs))) (ct'.subst (closing (closures' C.TYPES.length sts cs))) = true) ↔ IsUnder E z ct := by
  have len : C.TYPES.length + sts.length = E.TYPES.length := by rw [g.all]; simp [defined]
  have fit := every_fit (written_fit g.fit len w)
  refine exists_congr fun d => exists_congr fun us => exists_congr fun ct' => and_congr_right fun td => and_congr_right fun un => ?_
  refine comp_iff g.comparable g.closures fit (every_fit (unrolled_names g.own_all td un (fun ht a => fit_written g.fit (.inl a) (abstract_ok a)) (fun y d e => fit_index e (g.fit _ _ e)) fun y d e => g.fit y d e))

theorem named_of_group {R : Idx → CompType → Prop} (g : Types.Group R C D E sts cs) {j : Nat} {st : SubType} (e : sts[j]? = some st) : Named C.TYPES.length sts.length j st := by
  obtain ⟨f, xs, ct, rfl, c, w⟩ := g.ok j st e
  exact ⟨w, by simpa using c.one, fun tu m => by obtain ⟨z, mz, rfl⟩ := List.mem_map.mp m; exact ⟨z, rfl, (c.supers z mz).1⟩⟩

theorem Shaped.len {K : Context} (s : Shaped C cs K) : cs.length = C.TYPES.length := by rw [s.typed.closed.each]; simp

/-- The shapes with those of a group are what the closures expand to. -/
theorem shapes_behind {K : Context} (s : Shaped C cs K) {R : Idx → CompType → Prop} (g : Types.Group R C D E sts cs) (x : Nat) :
    (K.shapes ++ (sts.map fun st => (compOf st).subst (closing (closures' C.TYPES.length sts cs))).toArray)[x]? = (closures' C.TYPES.length sts cs)[x]?.bind expand := by
  have len := s.len
  have size := s.size
  by_cases l : x < C.TYPES.length
  · rw [Array.getElem?_append_left (by omega), closures', List.getElem?_append_left (by omega)]; exact s.shapes x
  · rw [Array.getElem?_append_right (by omega), closures', List.getElem?_append_right (by omega), size, len, List.getElem?_toArray]
    exact ((get_of_mapM (Group.shapes g)).2 _).symm

end

/-- What `addTypes` does: it accepts exactly a group that the rules accept, and adds its closures and what these expand to. -/
theorem addTypes_run {C E : Wasm.Context} {cs : List DefType} {K K' : Context} {sts : List SubType} (s : Shaped C cs K) (w : ∀ st ∈ sts, SubWritten st) (t : E.TYPES = C.TYPES ++ defined C.TYPES.length sts) (r : E.RECS = []) :
    addTypes K (.REC sts) = .ok K' ↔ C.TYPES.length + sts.length < 2 ^ 32 ∧ Types.Group (IsUnder E) C { C with RECS := rolled C.TYPES.length sts } E sts cs ∧
      K' = { K with types := (closures' C.TYPES.length sts cs).toArray, shapes := K.shapes ++ (sts.map fun st => (compOf st).subst (closing (closures' C.TYPES.length sts cs))).toArray } := by
  have len := s.len
  have first : K.types.size = C.TYPES.length := by rw [s.types]; simpa using len
  have run : addTypes K (.REC sts) = (if 2 ^ 32 ≤ K.types.size + sts.length then throw (.unknown "type" (K.types.size + sts.length)) else
      (sts.zipIdx.forM fun (st, i) => names K.types.size (K.types.size + sts.length) i st) >>= fun _ => match addType K.types (.REC sts) with
        | none => throw (.unknown "type" (K.types.size + sts.length))
        | some types => match (types.extract K.types.size types.size).mapM expand with
          | none => throw (.unknown "type" (K.types.size + sts.length))
          | some shapes => (sts.zipIdx.forM fun (st, i) => below types (K.shapes ++ shapes) (K.types.size + i) st) >>= fun _ => pure { K with types := types, shapes := K.shapes ++ shapes } : V Context) := by
    unfold addTypes; simp only []; split <;> rfl
  rw [run, first]
  by_cases small : C.TYPES.length + sts.length < 2 ^ 32
  case neg => rw [ite_eq_left (by omega), throw_ok]; exact ⟨False.elim, fun h => small h.1⟩
  rw [ite_eq_right (by omega), do_ok]
  -- the closures and what they expand to, for a group that names only what there is
  have spec : addType K.types (.REC sts) = some (closures' C.TYPES.length sts cs).toArray := by rw [s.types, addType_spec (by omega), len]
  have cut : (closures' C.TYPES.length sts cs).toArray.extract C.TYPES.length (closures' C.TYPES.length sts cs).toArray.size = ((defined C.TYPES.length sts).map (·.subst (closing cs))).toArray := by
    simp [closures', ← len, List.take_of_length_le]
  rw [spec]
  have step {f : Array CompType → V Context} (g : ∃ R, Types.Group R C { C with RECS := rolled C.TYPES.length sts } E sts cs) :
      (match some (closures' C.TYPES.length sts cs).toArray with
        | none => throw (.unknown "type" (C.TYPES.length + sts.length))
        | some types => match (types.extract C.TYPES.length types.size).mapM expand with
          | none => throw (.unknown "type" (C.TYPES.length + sts.length))
          | some shapes => f shapes : V Context) = f (sts.map fun st => (compOf st).subst (closing (closures' C.TYPES.length sts cs))).toArray := by
    obtain ⟨R, g⟩ := g
    simp only [cut, List.mapM_toArray, Group.shapes g, Option.map_eq_map, Option.map_some]
  constructor
  · rintro ⟨_, h, h'⟩
    have named : ∀ (i : Nat) (st : SubType), sts[i]? = some st → Named C.TYPES.length sts.length i st := fun i st e => (names_ok (w st (List.mem_of_getElem? e)) (List.getElem?_eq_some_iff.mp e).1).mp (zipIdx_all.mp h i st e)
    have g₀ := group_of_named s.typed small named
    have same : SameTypes E (withGroup C sts) := ⟨t, by rw [r]; exact s.typed.alone.symm⟩
    have g₁ : Types.Group (fun _ _ => True) C { C with RECS := rolled C.TYPES.length sts } E sts cs := { g₀ with all := t, alone' := r, ok := fun j st e => have ⟨f, xs, ct, e', c, w⟩ := g₀.ok j st e; ⟨f, xs, ct, e', ⟨c.one, comptype_ok_congr c.ok _ same, c.supers⟩, w⟩ }
    have h' := (step ⟨_, g₁⟩).symm.trans h'
    obtain ⟨_, h', e⟩ := do_ok.mp h'
    -- each type beside its supertype: first they are of one kind, so that matching answers what the rules say, and then the one is below the other
    have compared (j : Nat) (f : Option Final) (xs : List Idx) (ct : CompType) (e : sts[j]? = some (.SUB f (xs.map .IDX) ct)) := (below_run g₁ (shapes_behind s g₁) e).mp (zipIdx_all.mp h' j _ e)
    have g₂ : Types.Group (IsLike E) C { C with RECS := rolled C.TYPES.length sts } E sts cs := g₁.strengthen fun j f xs ct e z m => by
      obtain ⟨d, us, ct', td, un, h⟩ := compared j f xs ct e z m
      exact ⟨d, us, ct', td, un, by have := shape_of_matches h; rwa [shapeOf_subst, shapeOf_subst] at this⟩
    have g₃ : Types.Group (IsUnder E) C { C with RECS := rolled C.TYPES.length sts } E sts cs := g₂.strengthen fun j f xs ct e z m => by
      obtain ⟨f', xs', ct', e', _, w⟩ := g₂.ok j _ e
      obtain ⟨_, _, rfl⟩ : f = f' ∧ xs.map TypeUse.IDX = xs'.map TypeUse.IDX ∧ ct = ct' := by simpa using e'
      exact (under_iff g₂ w).mp (compared j f xs ct e z m)
    exact ⟨small, g₃, (pure_ok.mp e)⟩
  · rintro ⟨_, g, rfl⟩
    refine ⟨(), zipIdx_all.mpr fun i st e => (names_ok (w st (List.mem_of_getElem? e)) (List.getElem?_eq_some_iff.mp e).1).mpr (named_of_group g e), (step ⟨_, g⟩).trans (do_ok.mpr ⟨(), zipIdx_all.mpr fun j st e => ?_, rfl⟩)⟩
    obtain ⟨f, xs, ct, rfl, c, w⟩ := g.ok j st e
    exact (below_run g (shapes_behind s g) e).mpr fun z m => (under_iff g.like w).mpr (c.supers z m).2

/-- spec 016 FR16: `Type_ok`, a group of types as a module has it: the validator accepts exactly those that the rules accept, and then the two contexts belong together again. -/
theorem addTypes_ok {C : Wasm.Context} {cs : List DefType} {K : Context} {sts : List SubType} (s : Shaped C cs K) (w : ∀ st ∈ sts, SubWritten st) :
    (∀ K', addTypes K (.REC sts) = .ok K' → ∃ dts, Spec.Type_ok C (.TYPE (.REC sts)) dts) ∧
      ∀ dts, Spec.Type_ok C (.TYPE (.REC sts)) dts → ∃ cs' types shapes, addTypes K (.REC sts) = .ok { K with types := types, shapes := shapes } ∧ Shaped { C with TYPES := C.TYPES ++ dts } cs' { K with types := types, shapes := shapes } := by
  constructor
  · intro K' h
    obtain ⟨small, g, _⟩ := (addTypes_run s w (E := withGroup C sts) rfl s.typed.alone).mp h
    have at_ : (BitVec.ofNat 32 C.TYPES.length).toNat = C.TYPES.length := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    refine ⟨defined C.TYPES.length sts, .mk (x := BitVec.ofNat 32 C.TYPES.length) at_ ?_ (group_of_types (by omega) fun j st e y l => ?_)⟩
    · rw [rolldt_eq, at_, ite_eq_left (.inr (Nat.le_of_lt small))]; rfl
    · obtain ⟨f, xs, ct, rfl, c, _⟩ := g.ok j st e
      rw [at_] at l
      exact Checked.accepted (l ▸ c)
  · intro dts ok
    have syn : ∀ f tus ct, SubType.SUB f tus ct ∈ sts → ct.Every SyntaxOnly := fun f tus ct m => (w _ m).2.1.imp fun _ h => h.1
    obtain ⟨rfl, small, group⟩ := group_of_ok s.typed ok syn
    have g := group (withGroup C sts) rfl s.typed.alone
    have len := s.len
    refine ⟨closures' C.TYPES.length sts cs, _, _, (addTypes_run s w (E := withGroup C sts) rfl s.typed.alone).mpr ⟨small, g, rfl⟩, ⟨⟨g.valid_all, g.own_all, g.closures, s.typed.alone⟩, rfl, shapes_behind s g, ?_, fun x d f us ct td un => ?_⟩⟩
    · simp [s.size, defined]
    · by_cases l : x < C.TYPES.length
      · exact s.bottom x d f us ct (g.at_old l ▸ td) un
      · obtain ⟨k, _, l', rfl⟩ := g.new_index td l
        obtain ⟨f', xs, ct', e, _, _, un'⟩ := g.unrolled l'
        cases un.symm.trans un'
        exact noBottom_subst (noBottom_subst (w _ (List.mem_of_getElem? e)).2.2)

/-! ## All types of a module -/

/-- What `validate` does with the types. -/
def addAllTypes (K : Context) (types : List TypeDef) : V Context := types.foldlM (fun C t => addTypes C t.rectype) K

def TypesWritten (types : List TypeDef) : Prop := ∀ sts, TypeDef.TYPE (.REC sts) ∈ types → ∀ st ∈ sts, SubWritten st

/-- `Types_ok`: the types of a module, group by group. -/
theorem addAllTypes_ok : (types : List TypeDef) → {C : Wasm.Context} → {cs : List DefType} → {K : Context} → Shaped C cs K → TypesWritten types →
    (∀ K', addAllTypes K types = .ok K' → ∃ dts, Spec.Types_ok C types dts) ∧
      ∀ dts, Spec.Types_ok C types dts → ∃ cs' ts shapes, addAllTypes K types = .ok { K with types := ts, shapes := shapes } ∧ Shaped { C with TYPES := C.TYPES ++ dts } cs' { K with types := ts, shapes := shapes }
  | [], C, cs, K, s, _ => by
    refine ⟨fun _ _ => ⟨[], .empty⟩, fun dts ok => ?_⟩
    cases ok
    have : { C with TYPES := C.TYPES ++ [] } = C := by simp
    exact ⟨cs, K.types, K.shapes, rfl, by rw [this]; exact s⟩
  | .TYPE (.REC sts) :: types, C, cs, K, s, w => by
    obtain ⟨sound, complete⟩ := addTypes_ok s (w sts (by simp))
    have run : addAllTypes K (.TYPE (.REC sts) :: types) = (addTypes K (.REC sts) >>= fun K => addAllTypes K types) := rfl
    have w' : TypesWritten types := fun sts m => w sts (by simp [m])
    constructor
    · intro K' h
      rw [run, do_ok] at h
      obtain ⟨K₁, h₁, h₂⟩ := h
      obtain ⟨dts₁, ok₁⟩ := sound K₁ h₁
      obtain ⟨cs₁, ts, shapes, e, s₁⟩ := complete dts₁ ok₁
      cases h₁.symm.trans e
      obtain ⟨dts₂, ok₂⟩ := (addAllTypes_ok types s₁ w').1 K' h₂
      exact ⟨_, .cons ok₁ ok₂⟩
    · intro dts ok
      obtain ⟨dts₁, dts₂, rfl, one, rest⟩ : ∃ dts₁ dts₂, dts = dts₁ ++ dts₂ ∧ Spec.Type_ok C (.TYPE (.REC sts)) dts₁ ∧ Spec.Types_ok { C with TYPES := C.TYPES ++ dts₁ } types dts₂ := by
        generalize e : TypeDef.TYPE (.REC sts) :: types = all at ok
        cases ok with
        | empty => cases e
        | cons one rest => cases e; exact ⟨_, _, rfl, one, rest⟩
      obtain ⟨cs₁, ts, shapes, e, s₁⟩ := complete dts₁ one
      obtain ⟨cs₂, ts', shapes', e', s₂⟩ := (addAllTypes_ok types s₁ w').2 dts₂ rest
      exact ⟨cs₂, ts', shapes', by rw [run, e]; exact e', by simpa [List.append_assoc] using s₂⟩

end Wasm.Validation
