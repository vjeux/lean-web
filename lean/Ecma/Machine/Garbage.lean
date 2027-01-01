import Ecma.Laws
import Ecma.Refs

/-!
# Garbage

"At any time, if a set of objects and/or symbols _S_ is not live, an ECMAScript implementation may perform the following steps
atomically" (§9.9.3): the WeakRefs that refer to one of them, the cells of FinalizationRegistries, and the entries of WeakMaps and
WeakSets lose it. "Liveness as defined here is undecidable. In practice, engines use conservative approximations such as
reachability" (§9.9.2). So does this: a set may be taken when nothing in it can be reached from what a run still uses, other than
through the places that do not keep their values alive: "keys in a WeakMap, members of a WeakSet, as well as the [[WeakRefTarget]]
and [[UnregisterToken]] fields of a FinalizationRegistry Cell record".

`Alive` says what is reached, and `reached` finds it (`reached_iff`). `together` says what can be taken of the rest when some of it
is chosen (`together_spec`), and `collect` takes that (`collect_spec`).
-/

namespace Ecma.Machine.Garbage

variable {M : Model} {σ : M.Store} {home : Name}

/-! ## What is alive -/

/-- The fields that do not keep their values alive (§9.9.2). A WeakMap and a WeakSet have a List of their entries. -/
def isWeak (f : Name) : Bool :=
  Nat.beq f n%"WeakRefTarget" || Nat.beq f n%"UnregisterToken" || Nat.beq f n%"WeakMapData" || Nat.beq f n%"WeakSetData"

/-- What is at the address `r` refers to what is at `s`, and not weakly. -/
inductive Refers (σ : M.Store) (r s : Ref) : Prop where
  | field {f v} (h : (f, v) ∈ M.fields σ r) (hf : isWeak f = false) (hs : s ∈ v.refs)
  | elem {v} (h : v ∈ M.elems σ r) (hs : s ∈ v.refs)
  | prop {k p} (h : (k, p) ∈ M.props σ r) (hs : s ∈ k.val.refs ∨ s ∈ p.refs)
  | binding {n b} (h : (n, b) ∈ M.bindings σ r) (hs : s ∈ b.refs)
  | frame {f} (h : f ∈ M.suspended σ r) (hs : s ∈ f.refs)

/-- Whether what is at an address is a Record of another agent than `home`, one with an [[AgentSignifier]] that is not its own.
Agents share WaiterList Records (§9.7, §25.4.2), and such a List has the Waiter Records of all of them, with their promises.
What another agent uses is not known here, so its objects are not looked at, and none of them is taken. -/
def isForeign (home : Name) (σ : M.Store) (r : Ref) : Bool :=
  match M.field σ r n%"AgentSignifier" with
  | .enum a => !Nat.beq a home
  | _ => false

/-- What is at the address `r` keeps what is at `s` alive for the agent `home`, while it is alive itself. -/
def Keeps (home : Name) (σ : M.Store) (r s : Ref) : Prop := isForeign home σ r = false ∧ Refers σ r s

/-- The Records that are the entries of a WeakMap. -/
def entriesOf (σ : M.Store) (map : Ref) : List Ref :=
  match M.field σ map n%"WeakMapData" with
  | .list es => Val.refsOfList (M.elems σ es)
  | _ => []

/-- What is alive for the agent `home`, which uses `roots`: they, and what something alive keeps alive: "if a key in a WeakMap is not live, then its
corresponding value is not necessarily live either" (§9.9.2). A WeakMap that is alive keeps the value of an entry alive while the key
is alive too. -/
inductive Alive (home : Name) (σ : M.Store) (roots : List Ref) : Ref → Prop where
  | root {r} (h : r ∈ roots) : Alive home σ roots r
  | keeps {r s} (h : Alive home σ roots r) (hs : Keeps home σ r s) : Alive home σ roots s
  | value {map p k s} (h : Alive home σ roots map) (hp : p ∈ entriesOf σ map) (hk : k ∈ (M.field σ p n%"Key").refs)
      (ha : Alive home σ roots k) (hs : s ∈ (M.field σ p n%"Value").refs) : Alive home σ roots s

/-- The value of a List, if it is one. -/
def elemsOf (σ : M.Store) : Value M → List (Value M)
  | .list l => M.elems σ l
  | _ => []

/-- Whether a value can be held weakly (CanBeHeldWeakly, §9.13): an object or a symbol. -/
def isTarget : Value M → Bool
  | .obj _ | .sym _ => true
  | _ => false

/-- The objects and symbols that what is at an address holds weakly, not only as an [[UnregisterToken]]: nothing is ever read from
there. -/
def held (σ : M.Store) (r : Ref) : List (Value M) :=
  (M.field σ r n%"WeakRefTarget" :: elemsOf σ (M.field σ r n%"WeakSetData") ++
    (entriesOf σ r).map fun p => M.field σ p n%"Key").filter isTarget

/-- What is alive, and what a program can still get to through something that is held weakly and that `stays` is true of. A collection that leaves these where they are may take nothing of it, for
WeakRefDeref gives them, and what is held weakly from there as well: "it is not conformant for an implementation to empty a WeakRef pointing to a value _v_ without emptying out other WeakRefs
that, if not emptied, could result in an execution that observes the value of _v_" (§9.9.3). -/
inductive Staying (home : Name) (σ : M.Store) (roots : List Ref) (stays : Value M → Prop) : Ref → Prop where
  | root {r} (h : r ∈ roots) : Staying home σ roots stays r
  | keeps {r s} (h : Staying home σ roots stays r) (hs : Keeps home σ r s) : Staying home σ roots stays s
  | value {map p k s} (h : Staying home σ roots stays map) (hp : p ∈ entriesOf σ map) (hk : k ∈ (M.field σ p n%"Key").refs)
      (ha : Staying home σ roots stays k) (hs : s ∈ (M.field σ p n%"Value").refs) : Staying home σ roots stays s
  | weak {r v s} (h : Staying home σ roots stays r) (hv : v ∈ held σ r) (hy : stays v) (hs : s ∈ v.refs) : Staying home σ roots stays s

theorem Staying.mono {roots : List Ref} {stays stays' : Value M → Prop} (hy : ∀ r, ∀ v ∈ held σ r, stays v → stays' v) {r : Ref} (h : Staying home σ roots stays r) :
    Staying home σ roots stays' r := by
  induction h with
  | root h => exact .root h
  | keeps _ hs ih => exact .keeps ih hs
  | value _ hp hk _ hs ih ih' => exact .value ih hp hk ih' hs
  | weak _ hv h hs ih => exact .weak ih hv (hy _ _ hv h) hs

theorem Alive.staying {roots : List Ref} {stays : Value M → Prop} {r : Ref} (h : Alive home σ roots r) : Staying home σ roots stays r := by
  induction h with
  | root h => exact .root h
  | keeps _ hs ih => exact .keeps ih hs
  | value _ hp hk _ hs ih ih' => exact .value ih hp hk ih' hs

/-- Where nothing stays that is held weakly, that is what is alive. -/
theorem staying_none {roots : List Ref} {stays : Value M → Prop} (hn : ∀ v, ¬stays v) {r : Ref} : Staying home σ roots stays r ↔ Alive home σ roots r := by
  refine ⟨fun h => ?_, Alive.staying⟩
  induction h with
  | root h => exact .root h
  | keeps _ hs ih => exact .keeps ih hs
  | value _ hp hk _ hs ih ih' => exact .value ih hp hk ih' hs
  | weak _ _ hy => exact absurd hy (hn _)

theorem Alive.trans {roots roots' : List Ref} (hr : ∀ r ∈ roots, Alive home σ roots' r) {r : Ref} (h : Alive home σ roots r) :
    Alive home σ roots' r := by
  induction h with
  | root h => exact hr _ h
  | keeps _ hs ih => exact .keeps ih hs
  | value _ hp hk _ hs ih ih' => exact .value ih hp hk ih' hs

theorem Alive.mono {roots roots' : List Ref} (hr : ∀ r ∈ roots, r ∈ roots') {r : Ref} (h : Alive home σ roots r) : Alive home σ roots' r :=
  h.trans fun r h => .root (hr r h)

/-- spec 013 FR5: a step reads a property or a binding by its key or name, and `Refers` speaks of all that are there. -/
theorem refers_of_prop {r s : Ref} {k : Key M.toSorts} {p : Property M.toSorts} (h : M.prop σ r k = some p) (hs : s ∈ p.refs) :
    Refers σ r s := by
  obtain ⟨k', h⟩ := M.laws.props_spec σ r k p h
  exact .prop h (.inr hs)

theorem refers_of_binding {r s : Ref} {n : M.Str} {b : Binding M.toSorts} (h : M.binding σ r n = some b) (hs : s ∈ b.refs) :
    Refers σ r s := by
  obtain ⟨n', h⟩ := M.laws.bindings_spec σ r n b h
  exact .binding h hs

theorem refers_of_field {r s : Ref} {f : Name} (hf : isWeak f = false) (hs : s ∈ (M.field σ r f).refs) : Refers σ r s := by
  rw [M.laws.fields_eq] at hs
  have : ∀ fs : List (Name × Value M), s ∈ ((find? f fs).getD .absent).refs → ∃ v, (f, v) ∈ fs ∧ s ∈ v.refs := by
    intro fs
    induction fs with
    | nil => intro h; cases h
    | cons p fs ih =>
      obtain ⟨g, w⟩ := p
      simp only [find?]
      split
      · next h => rw [Nat.beq_eq] at h; subst h; exact fun hs => ⟨w, .head _, hs⟩
      · exact fun hs => let ⟨v, hv, hs⟩ := ih hs; ⟨v, .tail _ hv, hs⟩
  obtain ⟨v, hv, hs⟩ := this _ hs
  exact .field hv hf hs

/-! ## Its addresses -/

def addFields : List (Name × Value M) → (acc : List Ref) → List Ref
  | [], acc => acc
  | (f, v) :: fs, acc => addFields fs (match isWeak f with | true => acc | false => v.addRefs acc)

/-- The addresses in the first `n` elements at an address. A Data Block can have millions, so there is no List of them here. -/
def addElems (σ : M.Store) (r : Ref) : (n : Nat) → (acc : List Ref) → List Ref
  | 0, acc => acc
  | n + 1, acc => addElems σ r n (match M.elem σ r n with | some v => v.addRefs acc | none => acc)

def addProps : List (Key M.toSorts × Property M.toSorts) → (acc : List Ref) → List Ref
  | [], acc => acc
  | (k, p) :: ps, acc => addProps ps (k.val.addRefs (p.addRefs acc))

def addBindings : List (M.Str × Binding M.toSorts) → (acc : List Ref) → List Ref
  | [], acc => acc
  | (_, b) :: bs, acc => addBindings bs (b.refs ++ acc)

def addFrames : List (Frame M.toSorts) → (acc : List Ref) → List Ref
  | [], acc => acc
  | f :: fs, acc => addFrames fs (f.refs ++ acc)

/-- What is kept alive by what is at an address, in front of `acc`. -/
def kept (home : Name) (σ : M.Store) (r : Ref) (acc : List Ref) : List Ref :=
  match isForeign home σ r with
  | true => acc
  | false => addFields (M.fields σ r) <| addElems σ r (M.length σ r) <| addProps (M.props σ r) <| addBindings (M.bindings σ r) <|
      addFrames (M.suspended σ r) acc

theorem mem_addFields {s : Ref} : ∀ {fs : List (Name × Value M)} {acc : List Ref},
    s ∈ addFields fs acc ↔ (∃ f v, (f, v) ∈ fs ∧ isWeak f = false ∧ s ∈ v.refs) ∨ s ∈ acc
  | [], acc => by simp [addFields]
  | (g, w) :: fs, acc => by
    rw [addFields, mem_addFields]
    cases hg : isWeak g with
    | true =>
      refine or_congr_left ⟨fun ⟨f, v, h, hf, hs⟩ => ⟨f, v, .tail _ h, hf, hs⟩, fun ⟨f, v, h, hf, hs⟩ => ?_⟩
      cases h with
      | head => rw [hg] at hf; cases hf
      | tail _ h => exact ⟨f, v, h, hf, hs⟩
    | false =>
      simp only [Val.mem_addRefs]
      constructor
      · rintro (⟨f, v, h, hf, hs⟩ | hs | hs)
        · exact .inl ⟨f, v, .tail _ h, hf, hs⟩
        · exact .inl ⟨g, w, .head _, hg, hs⟩
        · exact .inr hs
      · rintro (⟨f, v, h, hf, hs⟩ | hs)
        · cases h with
          | head => exact .inr (.inl hs)
          | tail _ h => exact .inl ⟨f, v, h, hf, hs⟩
        · exact .inr (.inr hs)

theorem mem_addElems {r s : Ref} : ∀ {n : Nat} {acc : List Ref},
    s ∈ addElems σ r n acc ↔ (∃ i v, i < n ∧ (M.elems σ r)[i]? = some v ∧ s ∈ v.refs) ∨ s ∈ acc
  | 0, acc => by simp [addElems]
  | n + 1, acc => by
    rw [addElems, mem_addElems, M.laws.elem_eq]
    constructor
    · rintro (⟨i, v, hi, h⟩ | hs)
      · exact .inl ⟨i, v, Nat.lt_succ_of_lt hi, h⟩
      · split at hs
        · next v hv => rcases Val.mem_addRefs.1 hs with hs | hs
                       · exact .inl ⟨n, v, Nat.lt_succ_self n, hv, hs⟩
                       · exact .inr hs
        · exact .inr hs
    · rintro (⟨i, v, hi, h, hs⟩ | hs)
      · rcases Nat.lt_or_ge i n with hi' | hi'
        · exact .inl ⟨i, v, hi', h, hs⟩
        · obtain rfl : i = n := by omega
          rw [h]
          exact .inr (Val.mem_addRefs.2 (.inl hs))
      · refine .inr ?_
        split
        · exact Val.mem_addRefs.2 (.inr hs)
        · exact hs

theorem mem_addProps {s : Ref} : ∀ {ps : List (Key M.toSorts × Property M.toSorts)} {acc : List Ref},
    s ∈ addProps ps acc ↔ (∃ k p, (k, p) ∈ ps ∧ (s ∈ k.val.refs ∨ s ∈ p.refs)) ∨ s ∈ acc
  | [], acc => by simp [addProps]
  | (j, q) :: ps, acc => by
    rw [addProps, mem_addProps, Val.mem_addRefs, Property.mem_addRefs]
    constructor
    · rintro (⟨k, p, h, hs⟩ | hs | hs | hs)
      · exact .inl ⟨k, p, .tail _ h, hs⟩
      · exact .inl ⟨j, q, .head _, .inl hs⟩
      · exact .inl ⟨j, q, .head _, .inr hs⟩
      · exact .inr hs
    · rintro (⟨k, p, h, hs⟩ | hs)
      · cases h with
        | head => exact .inr (hs.elim .inl fun hs => .inr (.inl hs))
        | tail _ h => exact .inl ⟨k, p, h, hs⟩
      · exact .inr (.inr (.inr hs))

theorem mem_addBindings {s : Ref} : ∀ {bs : List (M.Str × Binding M.toSorts)} {acc : List Ref},
    s ∈ addBindings bs acc ↔ (∃ n b, (n, b) ∈ bs ∧ s ∈ b.refs) ∨ s ∈ acc
  | [], acc => by simp [addBindings]
  | (m, c) :: bs, acc => by
    rw [addBindings, mem_addBindings, List.mem_append]
    constructor
    · rintro (⟨n, b, h, hs⟩ | hs | hs)
      · exact .inl ⟨n, b, .tail _ h, hs⟩
      · exact .inl ⟨m, c, .head _, hs⟩
      · exact .inr hs
    · rintro (⟨n, b, h, hs⟩ | hs)
      · cases h with
        | head => exact .inr (.inl hs)
        | tail _ h => exact .inl ⟨n, b, h, hs⟩
      · exact .inr (.inr hs)

theorem mem_addFrames {s : Ref} : ∀ {fs : List (Frame M.toSorts)} {acc : List Ref},
    s ∈ addFrames fs acc ↔ (∃ f ∈ fs, s ∈ f.refs) ∨ s ∈ acc
  | [], acc => by simp [addFrames]
  | g :: fs, acc => by
    rw [addFrames, mem_addFrames, List.mem_append]
    simp only [List.mem_cons, exists_eq_or_imp]
    constructor
    · rintro (h | h | h)
      · exact .inl (.inr h)
      · exact .inl (.inl h)
      · exact .inr h
    · rintro ((h | h) | h)
      · exact .inr (.inl h)
      · exact .inl h
      · exact .inr (.inr h)

theorem mem_kept {r s : Ref} {acc : List Ref} : s ∈ kept home σ r acc ↔ Keeps home σ r s ∨ s ∈ acc := by
  unfold kept Keeps
  cases hh : isForeign home σ r with
  | true => simp
  | false =>
  simp only [true_and]
  rw [mem_addFields, mem_addElems, mem_addProps, mem_addBindings, mem_addFrames]
  constructor
  · rintro (⟨f, v, h, hf, hs⟩ | ⟨i, v, _, h, hs⟩ | ⟨k, p, h, hs⟩ | ⟨n, b, h, hs⟩ | ⟨f, h, hs⟩ | hs)
    · exact .inl (.field h hf hs)
    · exact .inl (.elem (List.mem_of_getElem? h) hs)
    · exact .inl (.prop h hs)
    · exact .inl (.binding h hs)
    · exact .inl (.frame h hs)
    · exact .inr hs
  · rintro (h | hs)
    · cases h with
      | field h hf hs => exact .inl ⟨_, _, h, hf, hs⟩
      | elem h hs =>
        obtain ⟨i, hi⟩ := List.getElem?_of_mem h
        refine .inr (.inl ⟨i, _, ?_, hi, hs⟩)
        rw [M.laws.length_eq]
        exact (List.getElem?_eq_some_iff.1 hi).1
      | prop h hs => exact .inr (.inr (.inl ⟨_, _, h, hs⟩))
      | binding h hs => exact .inr (.inr (.inr (.inl ⟨_, _, h, hs⟩)))
      | frame h hs => exact .inr (.inr (.inr (.inr (.inl ⟨_, h, hs⟩))))
    · exact .inr (.inr (.inr (.inr (.inr hs))))

/-! ## Sets of addresses -/

/-- A set of addresses: a List of its own in a copy of the store, with *true* at the indices that are in the set. At the index of one that is not,
there can be values that wait for it. -/
structure Marks (M : Model) where
  store : M.Store
  list : Ref

namespace Marks

/-- The empty set. -/
def new (σ : M.Store) : Marks M :=
  match M.alloc σ n%"List" [] with
  | (list, store) => { store, list }

/-- What the List has at an index; *false* where it ends before that. -/
def «at» (m : Marks M) (r : Ref) : Value M :=
  match M.elem m.store m.list r with
  | some v => v
  | none => .bool false

def has (m : Marks M) (r : Ref) : Bool :=
  match m.at r with
  | .bool b => b
  | _ => false

/-- The values that wait for an address. -/
def waiting (m : Marks M) (r : Ref) : List (Value M) :=
  match m.at r with
  | .rest vs => vs
  | _ => []

/-- Makes the List longer by `n`. -/
def extend (list : Ref) : (n : Nat) → M.Store → M.Store
  | 0, σ => σ
  | n + 1, σ => extend list n (M.push σ list (.bool false))

/-- Puts a value at an index. -/
def put (m : Marks M) (r : Ref) (v : Value M) : Marks M :=
  match m with
  | { store, list } => { store := M.setElem (extend list (r + 1 - M.length store list) store) list r v, list }

def add (m : Marks M) (r : Ref) : Marks M := m.put r (.bool true)

/-- Lets a value wait for an address that is not in the set. -/
def wait (m : Marks M) (r : Ref) (v : Value M) : Marks M := m.put r (.rest (v :: m.waiting r))

def addAll : List Ref → Marks M → Marks M
  | [], m => m
  | r :: rs, m => addAll rs (m.add r)

/-- Whether one of the addresses in a value is in the set. -/
def hasAny (m : Marks M) (v : Value M) : Bool := v.refs.any m.has

/-- The List is there. -/
def Ok (m : Marks M) : Prop := M.kind m.store m.list ≠ none

theorem new_spec (σ : M.Store) : (new σ).Ok ∧ ∀ r, (new σ).at r = .bool false := by
  have h := M.laws.alloc_contents σ n%"List" [] (M.alloc σ n%"List" []).1
  simp only [↓reduceIte] at h
  constructor
  · show M.kind (M.alloc σ n%"List" []).2 (M.alloc σ n%"List" []).1 ≠ none
    rw [show M.kind _ _ = some n%"List" from congrArg Contents.kind h]
    simp
  · intro r
    unfold «at»
    rw [show M.elem (new σ).store (new σ).list r = none by
      rw [M.laws.elem_eq, show M.elems (new σ).store (new σ).list = [] from congrArg Contents.elems h]; rfl]

theorem extend_spec {list : Ref} : ∀ {n : Nat} {σ : M.Store}, M.kind σ list ≠ none →
    M.kind (extend list n σ) list ≠ none ∧ M.elems (extend list n σ) list = M.elems σ list ++ List.replicate n (.bool false)
  | 0, σ, hk => ⟨hk, by simp [extend]⟩
  | n + 1, σ, hk => by
    have h := M.laws.push_eq σ list (.bool false) hk list
    simp only [↓reduceIte] at h
    have hk' : M.kind (M.push σ list (.bool false)) list ≠ none := by
      rw [show M.kind (M.push σ list (.bool false)) list = M.kind σ list from congrArg Contents.kind h]; exact hk
    have he : M.elems (M.push σ list (.bool false)) list = M.elems σ list ++ [.bool false] := congrArg Contents.elems h
    have ih := extend_spec (n := n) hk'
    refine ⟨ih.1, ?_⟩
    rw [extend, ih.2, he, List.replicate_succ, List.append_assoc]
    rfl

theorem getElem?_set_extended (vs : List (Value M)) (r s : Nat) (v : Value M) :
    (((vs ++ List.replicate (r + 1 - vs.length) (Val.bool false)).set r v)[s]?).getD (.bool false) =
      if s = r then v else (vs[s]?).getD (.bool false) := by
  rw [List.getElem?_set]
  by_cases hs : r = s
  · subst hs
    have : r < (vs ++ List.replicate (r + 1 - vs.length) (Val.bool false)).length := by
      rw [List.length_append, List.length_replicate]; omega
    simp only [this, ↓reduceIte, Option.getD_some]
  · simp only [hs, ↓reduceIte, Ne.symm hs]
    rcases Nat.lt_or_ge s vs.length with hl | hl
    · rw [List.getElem?_append_left hl]
    · rw [List.getElem?_append_right hl, List.getElem?_replicate, List.getElem?_eq_none hl]
      split <;> rfl

theorem at_eq (m : Marks M) (r : Ref) : m.at r = ((M.elems m.store m.list)[r]?).getD (.bool false) := by
  unfold «at»
  rw [M.laws.elem_eq]
  cases (M.elems m.store m.list)[r]? <;> rfl

theorem put_spec {m : Marks M} (hm : m.Ok) (r : Ref) (v : Value M) :
    (m.put r v).Ok ∧ ∀ s, (m.put r v).at s = if s = r then v else m.at s := by
  obtain ⟨σ, l⟩ := m
  have hm : M.kind σ l ≠ none := hm
  obtain ⟨hk, he⟩ := extend_spec (n := r + 1 - M.length σ l) hm
  have h := M.laws.setElem_eq (extend l (r + 1 - M.length σ l) σ) l r v hk l
  simp only [↓reduceIte] at h
  have hk' := congrArg Contents.kind h
  have he' := congrArg Contents.elems h
  refine ⟨fun hn => hk (hk'.symm.trans hn), fun s => ?_⟩
  rw [at_eq, at_eq, ← getElem?_set_extended]
  refine congrArg (fun vs : List (Value M) => (vs[s]?).getD (.bool false)) (he'.trans ?_)
  show (M.elems (extend l (r + 1 - M.length σ l) σ) l).set r v = _
  rw [he, M.laws.length_eq]

theorem add_spec {m : Marks M} (hm : m.Ok) (r : Ref) : (m.add r).Ok ∧ (∀ s, (m.add r).has s = true ↔ s = r ∨ m.has s = true) ∧
    ∀ s, (m.add r).waiting s = if s = r then [] else m.waiting s := by
  obtain ⟨hk, h⟩ := put_spec hm r (.bool true)
  refine ⟨hk, fun s => ?_, fun s => ?_⟩
  · unfold has add
    rw [h s]
    by_cases hs : s = r <;> simp [hs]
  · unfold waiting add
    rw [h s]
    by_cases hs : s = r <;> simp [hs]

theorem wait_spec {m : Marks M} (hm : m.Ok) {r : Ref} (hr : m.has r = false) (v : Value M) : (m.wait r v).Ok ∧
    (∀ s, (m.wait r v).has s = m.has s) ∧ ∀ s, (m.wait r v).waiting s = if s = r then v :: m.waiting r else m.waiting s := by
  obtain ⟨hk, h⟩ := put_spec hm r (.rest (v :: m.waiting r))
  refine ⟨hk, fun s => ?_, fun s => ?_⟩
  · by_cases hs : s = r
    · subst hs
      rw [hr]
      unfold has wait
      rw [h s, ite_eq_left rfl]
    · unfold has wait
      rw [h s, ite_eq_right hs]
  · show (match (m.put r (.rest (v :: m.waiting r))).at s with | .rest vs => vs | _ => []) = _
    rw [h s]
    by_cases hs : s = r
    · rw [ite_eq_left hs, ite_eq_left hs]
    · rw [ite_eq_right hs, ite_eq_right hs]; rfl

theorem addAll_spec : ∀ (rs : List Ref) {m : Marks M}, m.Ok →
    (addAll rs m).Ok ∧ ∀ s, (addAll rs m).has s = true ↔ s ∈ rs ∨ m.has s = true
  | [], m, hm => ⟨hm, by simp [addAll]⟩
  | r :: rs, m, hm => by
    obtain ⟨hk, h, _⟩ := add_spec hm r
    obtain ⟨hk', h'⟩ := addAll_spec rs hk
    refine ⟨hk', fun s => ?_⟩
    rw [addAll, h' s, h s, List.mem_cons]
    constructor
    · rintro (h | h | h)
      · exact .inl (.inr h)
      · exact .inl (.inl h)
      · exact .inr h
    · rintro ((h | h) | h)
      · exact .inr (.inl h)
      · exact .inl h
      · exact .inr (.inr h)

theorem hasAny_iff {m : Marks M} {v : Value M} : m.hasAny v = true ↔ ∃ r ∈ v.refs, m.has r = true := List.any_eq_true

end Marks

/-! ## The search -/

/-- Whether a field makes the value that has it hold something weakly. -/
def isHolding (f : Name) : Bool :=
  Nat.beq f n%"WeakRefTarget" || Nat.beq f n%"WeakMapData" || Nat.beq f n%"WeakSetData" || Nat.beq f n%"Cells"

/-- WeakRefs, WeakMaps, WeakSets, FinalizationRegistries and the cells of these. -/
def isHolder (σ : M.Store) (r : Ref) : Bool := (M.fields σ r).any fun p => isHolding p.1

/-- What a search has found. -/
structure Found (M : Model) where
  marks : Marks M
  /-- Those that hold something weakly, the last one first. -/
  holders : List Ref := []
  /-- What is held weakly and stays. It is followed when nothing else is left, so everything that is alive is found first. -/
  later : List Ref := []

/-- The addresses of the key and the value of each entry of a WeakMap. -/
def pairsOf (σ : M.Store) (map : Ref) : List (Ref × Value M) :=
  (entriesOf σ map).flatMap fun p => (M.field σ p n%"Key").refs.map fun k => (k, M.field σ p n%"Value")

/-- For each entry of a WeakMap: when its key was found, its value is to be followed, in front of `todo`. Otherwise it waits for the key. -/
def addPairs : List (Ref × Value M) → Marks M → (todo : List Ref) → Marks M × List Ref
  | [], m, todo => (m, todo)
  | (k, v) :: ps, m, todo => match m.has k with
    | true => addPairs ps m (v.addRefs todo)
    | false => addPairs ps (m.wait k v) todo

/-- Finds everything that can be reached from `todo`, also through what is held weakly where `stays` says so. Something new comes with all that it keeps alive, and with the values that waited for it.
Each reference is followed once, so a chain of WeakMap keys takes no longer than as many objects in one another. `fuel` bounds how many
references there are; without enough of it there is no answer. -/
def search (home : Name) (σ : M.Store) (stays : Value M → Bool) : (fuel : Nat) → (todo : List Ref) → Found M → Option (Found M)
  | _, [], { marks, holders, later := [] } => some { marks, holders }
  | 0, _, _ => none
  | n + 1, [], { marks, holders, later } => search home σ stays n later { marks, holders }
  | n + 1, r :: todo, { marks, holders, later } => match marks.has r with
    | true => search home σ stays n todo { marks, holders, later }
    | false =>
      -- What waits is read first: nothing else uses `marks` then, and adding to it copies nothing.
      let todo := kept home σ r (Val.addRefsOfList (marks.waiting r) todo)
      let marks := marks.add r
      match isHolder σ r with
      | true => match addPairs (pairsOf σ r) marks todo with
        | (marks, todo) => search home σ stays n todo { marks, holders := r :: holders, later := Val.addRefsOfList ((held σ r).filter stays) later }
      | false => search home σ stays n todo { marks, holders, later }

/-- Finds everything that `Staying` speaks of. A search follows at most a million million references. -/
def staying (home : Name) (σ : M.Store) (roots : List Ref) (stays : Value M → Bool) : Option (Found M) :=
  search home σ stays 1000000000000 roots { marks := .new σ }

/-- Finds everything that is alive. -/
def reached (home : Name) (σ : M.Store) (roots : List Ref) : Option (Found M) := staying home σ roots fun _ => false

/-- What `addPairs` does: everything that is to be followed is still there, no address is found, and each value is to be followed or waits. -/
structure Added (ps : List (Ref × Value M)) (m : Marks M) (todo : List Ref) (m' : Marks M) (todo' : List Ref) : Prop where
  ok : m'.Ok
  has : ∀ s, m'.has s = m.has s
  follows : ∀ s ∈ todo, s ∈ todo'
  waiting : ∀ k, ∀ v ∈ m.waiting k, v ∈ m'.waiting k
  found : ∀ p ∈ ps, m.has p.1 = true → ∀ s ∈ p.2.refs, s ∈ todo'
  waits : ∀ p ∈ ps, m.has p.1 = false → p.2 ∈ m'.waiting p.1
  only : ∀ s ∈ todo', s ∈ todo ∨ ∃ p ∈ ps, m.has p.1 = true ∧ s ∈ p.2.refs
  only' : ∀ k, ∀ v ∈ m'.waiting k, v ∈ m.waiting k ∨ (k, v) ∈ ps

theorem addPairs_spec : ∀ (ps : List (Ref × Value M)) {m : Marks M} {todo : List Ref}, m.Ok →
    Added ps m todo (addPairs ps m todo).1 (addPairs ps m todo).2
  | [], m, todo, hm => ⟨hm, fun _ => rfl, fun _ h => h, fun _ _ h => h, nofun, nofun, fun _ h => .inl h, fun _ _ h => .inl h⟩
  | (k, v) :: ps, m, todo, hm => by
    unfold addPairs
    cases hk : m.has k with
    | true =>
      have ih := addPairs_spec ps (todo := v.addRefs todo) hm
      refine ⟨ih.ok, ih.has, fun s hs => ih.follows s (Val.mem_addRefs.2 (.inr hs)), ih.waiting, fun p hp hf s hs => ?_, fun p hp hf => ?_,
        fun s hs => ?_, fun j w hw => (ih.only' j w hw).imp id (.tail _)⟩
      · rcases List.mem_cons.1 hp with rfl | hp
        · exact ih.follows s (Val.mem_addRefs.2 (.inl hs))
        · exact ih.found p hp hf s hs
      · rcases List.mem_cons.1 hp with rfl | hp
        · rw [hk] at hf; cases hf
        · exact ih.waits p hp hf
      · rcases ih.only s hs with hs | ⟨p, hp, h⟩
        · rcases Val.mem_addRefs.1 hs with hs | hs
          · exact .inr ⟨(k, v), .head _, hk, hs⟩
          · exact .inl hs
        · exact .inr ⟨p, .tail _ hp, h⟩
    | false =>
      obtain ⟨hm', hh, hw⟩ := Marks.wait_spec hm hk v
      have ih := addPairs_spec ps (todo := todo) hm'
      have hhas : ∀ s, (addPairs ps (m.wait k v) todo).1.has s = m.has s := fun s => (ih.has s).trans (hh s)
      refine ⟨ih.ok, hhas, ih.follows, fun j w hj => ih.waiting j w ?_, fun p hp hf s hs => ?_, fun p hp hf => ?_, fun s hs => ?_, fun j w hj => ?_⟩
      · rw [hw j]
        split
        · next h => subst h; exact .tail _ hj
        · exact hj
      · rcases List.mem_cons.1 hp with rfl | hp
        · rw [hk] at hf; cases hf
        · exact ih.found p hp (by rw [hh]; exact hf) s hs
      · rcases List.mem_cons.1 hp with rfl | hp
        · exact ih.waiting k v (by rw [hw k, ite_eq_left rfl]; exact .head _)
        · exact ih.waits p hp (by rw [hh]; exact hf)
      · rcases ih.only s hs with hs | ⟨p, hp, hf, h⟩
        · exact .inl hs
        · exact .inr ⟨p, .tail _ hp, by rw [← hh]; exact hf, h⟩
      · rcases ih.only' j w hj with h | h
        · rw [hw j] at h
          split at h
          · next hj' =>
            subst hj'
            rcases List.mem_cons.1 h with rfl | h
            · exact .inr (.head _)
            · exact .inl h
          · exact .inl h
        · exact .inr (.tail _ h)

theorem mem_pairsOf {map k : Ref} {v : Value M} : (k, v) ∈ pairsOf σ map ↔
    ∃ p ∈ entriesOf σ map, k ∈ (M.field σ p n%"Key").refs ∧ v = M.field σ p n%"Value" := by
  unfold pairsOf
  simp only [List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  exact ⟨fun ⟨p, hp, j, hj, hk, hv⟩ => ⟨p, hp, hk ▸ hj, hv.symm⟩, fun ⟨p, hp, hk, hv⟩ => ⟨p, hp, k, hk, rfl, hv.symm⟩⟩

theorem isHolder_of_field {r : Ref} {f : Name} (hf : isHolding f = true) (h : M.field σ r f ≠ .absent) : isHolder σ r = true := by
  rw [M.laws.fields_eq] at h
  have : ∀ fs : List (Name × Value M), (find? f fs).getD .absent ≠ .absent → ∃ v, (f, v) ∈ fs := by
    intro fs
    induction fs with
    | nil => intro h; exact absurd rfl h
    | cons p fs ih =>
      obtain ⟨g, w⟩ := p
      simp only [find?]
      split
      · next h => rw [Nat.beq_eq] at h; subst h; exact fun _ => ⟨w, .head _⟩
      · exact fun h => (ih h).imp fun _ => .tail _
  obtain ⟨v, hv⟩ := this _ h
  exact List.any_eq_true.2 ⟨_, hv, hf⟩

theorem refs_of_isTarget {v : Value M} (h : isTarget v = true) : ∃ o, v.refs = [o] := by
  cases v with
  | obj o => exact ⟨o, rfl⟩
  | sym o => exact ⟨o, rfl⟩
  | _ => cases h

theorem isTarget_of_held {r : Ref} {v : Value M} (h : v ∈ held σ r) : isTarget v = true := (List.mem_filter.1 h).2

theorem isHolder_of_held {r : Ref} {v : Value M} (h : v ∈ held σ r) : isHolder σ r = true := by
  obtain ⟨h, ht⟩ := List.mem_filter.1 h
  rcases List.mem_append.1 h with h | h
  · rcases List.mem_cons.1 h with rfl | h
    · refine isHolder_of_field (f := n%"WeakRefTarget") (by decide) fun he => ?_
      rw [he] at ht; cases ht
    · refine isHolder_of_field (f := n%"WeakSetData") (by decide) fun he => ?_
      rw [he] at h; cases h
  · obtain ⟨p, hp, _⟩ := List.mem_map.1 h
    refine isHolder_of_field (f := n%"WeakMapData") (by decide) fun he => ?_
    unfold entriesOf at hp
    rw [he] at hp; cases hp

/-- What holds while a search that began at `roots` goes on from `todo`: an address is found or to be followed when something found keeps it
alive, a value of a WeakMap that was found is too when its key was found, and otherwise it waits for the key. What is held weakly and stays is found or to be followed, too, if only later. And
everything there is alive, or can be reached through what stays. -/
structure Searching (home : Name) (σ : M.Store) (stays : Value M → Bool) (roots todo : List Ref) (F : Found M) : Prop where
  ok : F.marks.Ok
  begun : ∀ s ∈ roots, F.marks.has s = true ∨ s ∈ todo
  keeps : ∀ r, F.marks.has r = true → ∀ s, Keeps home σ r s → F.marks.has s = true ∨ s ∈ todo
  holders : ∀ r, F.marks.has r = true → isHolder σ r = true → r ∈ F.holders
  found : ∀ map ∈ F.holders, ∀ p ∈ pairsOf σ map, F.marks.has p.1 = true → ∀ s ∈ p.2.refs, F.marks.has s = true ∨ s ∈ todo
  waits : ∀ map ∈ F.holders, ∀ p ∈ pairsOf σ map, F.marks.has p.1 = false → p.2 ∈ F.marks.waiting p.1
  weak : ∀ r ∈ F.holders, ∀ v ∈ held σ r, stays v = true → ∀ s ∈ v.refs, F.marks.has s = true ∨ s ∈ todo ∨ s ∈ F.later
  alive : ∀ r, F.marks.has r = true → Staying home σ roots (stays · = true) r
  aliveHolders : ∀ r ∈ F.holders, Staying home σ roots (stays · = true) r
  aliveTodo : ∀ r ∈ todo, Staying home σ roots (stays · = true) r
  aliveLater : ∀ r ∈ F.later, Staying home σ roots (stays · = true) r
  aliveWaiting : ∀ k, ∀ v ∈ F.marks.waiting k, Staying home σ roots (stays · = true) k → ∀ s ∈ v.refs, Staying home σ roots (stays · = true) s

theorem pairsOf_holder {map : Ref} {p : Ref × Value M} (h : p ∈ pairsOf σ map) : isHolder σ map = true := by
  obtain ⟨k, v⟩ := p
  obtain ⟨e, he, _⟩ := mem_pairsOf.1 h
  refine isHolder_of_field (f := n%"WeakMapData") (by decide) fun hn => ?_
  unfold entriesOf at he
  rw [hn] at he
  cases he

theorem search_spec {stays : Value M → Bool} {roots : List Ref} : ∀ (n : Nat) (todo : List Ref) (F F' : Found M), Searching home σ stays roots todo F →
    search home σ stays n todo F = some F' → Searching home σ stays roots [] F' ∧ F'.later = []
  | n, [], ⟨m, hs, []⟩, F', hF, h => by
    obtain rfl : ⟨m, hs, []⟩ = F' := by cases n <;> simpa [search] using h
    exact ⟨hF, rfl⟩
  | 0, [], ⟨_, _, _ :: _⟩, _, _, h => by simp [search] at h
  | 0, _ :: _, _, _, _, h => by simp [search] at h
  | n + 1, [], ⟨m, hs, s :: later⟩, F', hF, h => by
    have go : ∀ {t : Ref}, m.has t = true ∨ t ∈ [] → m.has t = true ∨ t ∈ s :: later := fun h => h.imp id nofun
    refine search_spec n (s :: later) ⟨m, hs, []⟩ F' ?_ (by simpa [search] using h)
    exact { hF with
      begun := fun t h => go (hF.begun t h)
      keeps := fun r hr t ht => go (hF.keeps r hr t ht)
      found := fun map hm p hp hk t ht => go (hF.found map hm p hp hk t ht)
      weak := fun r hr v hv hy t ht => (hF.weak r hr v hv hy t ht).imp id fun h => .inl (h.elim nofun id)
      aliveTodo := hF.aliveLater
      aliveLater := nofun }
  | n + 1, r :: todo, ⟨m, hs, later⟩, F', hF, h => by
    unfold search at h
    cases hr : m.has r with
    | true =>
      rw [hr] at h
      simp only at h
      refine search_spec n todo _ F' ?_ h
      have go : ∀ {s}, m.has s = true ∨ s ∈ r :: todo → m.has s = true ∨ s ∈ todo := fun h => h.elim .inl fun h =>
        (List.mem_cons.1 h).elim (fun h => .inl (h ▸ hr)) .inr
      exact { hF with
        begun := fun s h => go (hF.begun s h)
        keeps := fun s hs t ht => go (hF.keeps s hs t ht)
        found := fun map hm p hp hk s hs => go (hF.found map hm p hp hk s hs)
        weak := fun q hq v hv hy s hs => (hF.weak q hq v hv hy s hs).elim .inl fun h => h.elim (fun h => (go (.inr h)).imp id .inl) fun h => .inr (.inr h)
        aliveTodo := fun s hs => hF.aliveTodo s (.tail _ hs) }
    | false =>
      rw [hr] at h
      simp only at h
      obtain ⟨hok, hadd, hwait⟩ := Marks.add_spec hF.ok r
      have hAr : Staying home σ roots (stays · = true) r := hF.aliveTodo r (.head _)
      -- what is to be followed after `r` is found, but for the entries of `r`
      have mem_next : ∀ {s}, s ∈ kept home σ r (Val.addRefsOfList (m.waiting r) todo) ↔
          Keeps home σ r s ∨ (∃ v ∈ m.waiting r, s ∈ v.refs) ∨ s ∈ todo := by
        intro s; rw [mem_kept, Val.mem_addRefsOfList]
      generalize kept home σ r (Val.addRefsOfList (m.waiting r) todo) = next at h mem_next
      have go : ∀ {s}, m.has s = true ∨ s ∈ r :: todo → (m.add r).has s = true ∨ s ∈ next := fun h => h.elim
        (fun h => .inl ((hadd _).2 (.inr h))) fun h => (List.mem_cons.1 h).elim (fun h => .inl ((hadd _).2 (.inl h)))
          fun h => .inr (mem_next.2 (.inr (.inr h)))
      have notHere : ∀ {s}, (m.add r).has s = false → s ≠ r ∧ m.has s = false := by
        intro s h
        constructor
        · intro e
          rw [(hadd s).2 (.inl e)] at h
          cases h
        · rw [← Bool.not_eq_true]
          intro e
          rw [(hadd s).2 (.inr e)] at h
          cases h
      have aliveNext : ∀ s ∈ next, Staying home σ roots (stays · = true) s := fun s hs => by
        rcases mem_next.1 hs with hs | ⟨v, hv, hs⟩ | hs
        · exact .keeps hAr hs
        · exact hF.aliveWaiting r v hv hAr s hs
        · exact hF.aliveTodo s (.tail _ hs)
      -- all that is asked, but that `r` is noted when it holds something weakly
      have hF₁ : isHolder σ r = false → Searching home σ stays roots next ⟨m.add r, hs, later⟩ := by
        intro hn
        refine ⟨hok, fun s hs => go (hF.begun s hs), fun s hs t ht => ?_, fun s hs hh => ?_, fun map hm p hp hk s hs => ?_,
          fun map hm p hp hk => ?_, fun q hq v hv hy s hs => ?_, fun s hs => ?_, hF.aliveHolders, aliveNext, hF.aliveLater, fun k v hv => ?_⟩
        · rcases (hadd s).1 hs with rfl | hs
          · exact .inr (mem_next.2 (.inl ht))
          · exact go (hF.keeps s hs t ht)
        · rcases (hadd s).1 hs with rfl | hs
          · rw [hn] at hh; cases hh
          · exact hF.holders s hs hh
        · rcases (hadd p.1).1 hk with hk | hk
          · refine .inr (mem_next.2 (.inr (.inl ⟨p.2, ?_, hs⟩)))
            rw [← hk]
            exact hF.waits map hm p hp (by rw [hk]; exact hr)
          · exact go (hF.found map hm p hp hk s hs)
        · obtain ⟨hne, hk⟩ := notHere hk
          show p.2 ∈ (m.add r).waiting p.1
          rw [hwait, ite_eq_right hne]
          exact hF.waits map hm p hp hk
        · rcases hF.weak q hq v hv hy s hs with h | h | h
          · exact (go (.inl h)).imp id .inl
          · exact (go (.inr h)).imp id .inl
          · exact .inr (.inr h)
        · rcases (hadd s).1 hs with rfl | hs
          · exact hAr
          · exact hF.alive s hs
        · rw [show (Found.mk (m.add r) hs later).marks.waiting k = _ from hwait k] at hv
          split at hv
          · cases hv
          · exact hF.aliveWaiting k v hv
      cases hh : isHolder σ r with
      | false =>
        rw [hh] at h
        simp only at h
        exact search_spec n _ _ F' (hF₁ hh) h
      | true =>
        rw [hh] at h
        simp only at h
        have hA := addPairs_spec (pairsOf σ r) (todo := next) hok
        generalize addPairs (pairsOf σ r) (m.add r) next = res at h hA
        obtain ⟨m', next'⟩ := res
        simp only at h hA
        have go' : ∀ {s}, (m.add r).has s = true ∨ s ∈ next → m'.has s = true ∨ s ∈ next' := fun h =>
          h.elim (fun h => .inl (by rw [hA.has]; exact h)) fun h => .inr (hA.follows _ h)
        refine search_spec n _ _ F' ⟨hA.ok, fun s hs => go' (go (hF.begun s hs)), fun s hs t ht => ?_, fun s hs hh => ?_,
          fun map hm p hp hk s hs => ?_, fun map hm p hp hk => ?_, fun q hq v hv hy s hs => ?_, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, fun k v hv => ?_⟩ h
        · rw [show m'.has s = _ from hA.has s] at hs
          rcases (hadd s).1 hs with rfl | hs
          · exact go' (.inr (mem_next.2 (.inl ht)))
          · exact go' (go (hF.keeps s hs t ht))
        · rw [show m'.has s = _ from hA.has s] at hs
          rcases (hadd s).1 hs with rfl | hs
          · exact .head _
          · exact .tail _ (hF.holders s hs hh)
        · rw [show m'.has p.1 = _ from hA.has p.1] at hk
          rcases List.mem_cons.1 hm with rfl | hm
          · exact .inr (hA.found p hp hk s hs)
          · rcases (hadd p.1).1 hk with hk | hk
            · refine go' (.inr (mem_next.2 (.inr (.inl ⟨p.2, ?_, hs⟩))))
              rw [← hk]
              exact hF.waits map hm p hp (by rw [hk]; exact hr)
            · exact go' (go (hF.found map hm p hp hk s hs))
        · rw [show m'.has p.1 = _ from hA.has p.1] at hk
          rcases List.mem_cons.1 hm with rfl | hm
          · exact hA.waits p hp hk
          · obtain ⟨hne, hk'⟩ := notHere hk
            refine hA.waiting p.1 p.2 ?_
            rw [hwait, ite_eq_right hne]
            exact hF.waits map hm p hp hk'
        · rcases List.mem_cons.1 hq with rfl | hq
          · exact .inr (.inr (Val.mem_addRefsOfList.2 (.inl ⟨v, List.mem_filter.2 ⟨hv, hy⟩, hs⟩)))
          · rcases hF.weak q hq v hv hy s hs with h | h | h
            · exact (go' (go (.inl h))).imp id .inl
            · exact (go' (go (.inr h))).imp id .inl
            · exact .inr (.inr (Val.mem_addRefsOfList.2 (.inr h)))
        · rw [show m'.has s = _ from hA.has s] at hs
          rcases (hadd s).1 hs with rfl | hs
          · exact hAr
          · exact hF.alive s hs
        · rcases List.mem_cons.1 hs with rfl | hs
          · exact hAr
          · exact hF.aliveHolders s hs
        · rcases hA.only s hs with hs | ⟨⟨k, v⟩, hp, hk, hs⟩
          · exact aliveNext s hs
          · obtain ⟨p, he, hk', rfl⟩ := mem_pairsOf.1 hp
            refine .value hAr he hk' ?_ hs
            rcases (hadd k).1 hk with rfl | hk
            · exact hAr
            · exact hF.alive k hk
        · rcases Val.mem_addRefsOfList.1 hs with ⟨v, hv, hs⟩ | hs
          · obtain ⟨hv, hy⟩ := List.mem_filter.1 hv
            exact .weak hAr hv hy hs
          · exact hF.aliveLater s hs
        · intro ha s hs
          rcases hA.only' k v hv with hv | hp
          · rw [hwait] at hv
            split at hv
            · cases hv
            · exact hF.aliveWaiting k v hv ha s hs
          · obtain ⟨p, he, hk', rfl⟩ := mem_pairsOf.1 hp
            exact .value hAr he hk' ha hs

theorem staying_from {stays : Value M → Bool} {roots : List Ref} {F : Found M} (h : staying home σ roots stays = some F) :
    Searching home σ stays roots [] F ∧ F.later = [] := by
  obtain ⟨hok, hnew⟩ := Marks.new_spec (M := M) σ
  have hno : ∀ r, (Marks.new σ).has r = true → False := fun r hr => by unfold Marks.has at hr; rw [hnew r] at hr; cases hr
  have hw : ∀ r, (Marks.new σ).waiting r = [] := fun r => by unfold Marks.waiting; rw [hnew r]
  refine search_spec _ _ _ _ ?_ h
  exact {
    ok := hok
    begun := fun _ h => .inr h
    keeps := fun r hr => (hno r hr).elim
    holders := fun r hr => (hno r hr).elim
    found := by simp
    waits := by simp
    weak := by simp
    alive := fun r hr => (hno r hr).elim
    aliveHolders := by simp
    aliveTodo := fun _ => .root
    aliveLater := by simp
    aliveWaiting := fun k v hv => by rw [show (Marks.new σ).waiting k = [] from hw k] at hv; cases hv }

/-- spec 013 FR5, §9.9.3: the search finds exactly what can be reached when what `stays` says yes to isn't taken. -/
theorem staying_iff {stays : Value M → Bool} {roots : List Ref} {F : Found M} (h : staying home σ roots stays = some F) (r : Ref) :
    F.marks.has r = true ↔ Staying home σ roots (stays · = true) r := by
  obtain ⟨hF, hl⟩ := staying_from h
  have done : ∀ {s}, F.marks.has s = true ∨ s ∈ [] → F.marks.has s = true := fun h => h.elim id nofun
  refine ⟨hF.alive r, fun ha => ?_⟩
  induction ha with
  | root hr => exact done (hF.begun _ hr)
  | keeps _ hs ih => exact done (hF.keeps _ ih _ hs)
  | value _ hp hk _ hs ih ih' =>
    have hp := mem_pairsOf.2 ⟨_, hp, hk, rfl⟩
    exact done (hF.found _ (hF.holders _ ih (pairsOf_holder hp)) _ hp ih' _ hs)
  | weak _ hv hy hs ih =>
    have := hF.weak _ (hF.holders _ ih (isHolder_of_held hv)) _ hv hy _ hs
    rw [hl] at this
    exact done (this.imp id fun h => h.elim nofun nofun)

/-- spec 013 FR5, §9.9.2: the search finds exactly what is alive. -/
theorem reached_iff {roots : List Ref} {F : Found M} (h : reached home σ roots = some F) (r : Ref) :
    F.marks.has r = true ↔ Alive home σ roots r := (staying_iff h r).trans (staying_none fun _ => Bool.false_ne_true)

/-- What holds something weakly and was reached is among the holders, and nothing else. -/
theorem mem_holders {stays : Value M → Bool} {roots : List Ref} {F : Found M} (h : staying home σ roots stays = some F) {r : Ref} (hh : isHolder σ r = true) :
    r ∈ F.holders ↔ Staying home σ roots (stays · = true) r :=
  ⟨(staying_from h).1.aliveHolders r, fun hr => (staying_from h).1.holders r ((staying_iff h r).2 hr) hh⟩

/-! ## What is held weakly -/

/-- Those of some values that have none of their addresses in a set, each once. -/
def others : List (Value M) → Marks M → List (Value M)
  | [], _ => []
  | v :: vs, m => match m.hasAny v with
    | true => others vs m
    | false => v :: others vs (m.addAll v.refs)

/-- `others` in a loop. -/
def othersLoop : (done vs : List (Value M)) → Marks M → List (Value M)
  | done, [], _ => done.reverse
  | done, v :: vs, m => match m.hasAny v with
    | true => othersLoop done vs m
    | false => othersLoop (v :: done) vs (m.addAll v.refs)

theorem othersLoop_eq : ∀ (vs done : List (Value M)) (m : Marks M), othersLoop done vs m = done.reverse ++ others vs m
  | [], done, _ => by simp [othersLoop, others]
  | v :: vs, done, m => by
    rw [othersLoop, others]
    split <;> rw [othersLoop_eq vs] <;> simp

def othersByLoop (vs : List (Value M)) (m : Marks M) : List (Value M) := othersLoop [] vs m

@[csimp] theorem others_eq : @others = @othersByLoop := by
  funext M vs m; rw [othersByLoop, othersLoop_eq]; rfl

/-- What a collection can take: the objects and symbols that are not alive and that something holds weakly which is alive, or which can be reached through what is held weakly. Those that something
alive holds come first. -/
def garbage (home : Name) (σ : M.Store) (roots : List Ref) : Option (List (Value M)) :=
  match reached home σ roots, staying home σ roots fun _ => true with
  | some alive, some F => some (others (F.holders.reverse.flatMap (held σ)) alive.marks)
  | _, _ => none

/-! ## Taking them -/

def empty : Value M := .enum n%"empty"

/-- Sets a field to ~empty~, if there is something at the address. -/
def emptyField (r : Ref) (f : Name) (σ : M.Store) : M.Store :=
  match M.kind σ r with
  | some _ => M.setField σ r f empty
  | none => σ

/-- "Set _ref_.[[WeakRefTarget]] to ~empty~", and the same for a cell. -/
def emptyTarget (isTaken : Value M → Bool) (r : Ref) (σ : M.Store) : M.Store :=
  match isTaken (M.field σ r n%"WeakRefTarget") with
  | true => emptyField r n%"WeakRefTarget" σ
  | false => σ

/-- The members of a WeakSet, with ~empty~ in the place of those that are taken. -/
def emptyMembers (isTaken : Value M → Bool) : List (Value M) → List (Value M)
  | [] => []
  | v :: vs => (match isTaken v with | true => empty | false => v) :: emptyMembers isTaken vs

/-- `emptyMembers` in a loop. -/
def emptyMembersLoop (isTaken : Value M → Bool) (vs : List (Value M)) : List (Value M) :=
  (vs.foldl (fun done v => (match isTaken v with | true => empty | false => v) :: done) []).reverse

@[csimp] theorem emptyMembers_eq : @emptyMembers = @emptyMembersLoop := by
  funext M isTaken vs
  suffices h : ∀ done, vs.foldl (fun done v => (match isTaken v with | true => empty | false => v) :: done) done =
      (emptyMembers isTaken vs).reverse ++ done by simp [emptyMembersLoop, h]
  induction vs with
  | nil => intro done; rfl
  | cons v vs ih => intro done; rw [List.foldl_cons, ih, emptyMembers]; simp

/-- "Replace the element of _set_.[[WeakSetData]] whose value is _value_ with an element whose value is ~empty~." -/
def emptySet (isTaken : Value M → Bool) (r : Ref) (σ : M.Store) : M.Store :=
  match M.field σ r n%"WeakSetData" with
  | .list l => match (M.elems σ l).any isTaken, M.kind σ l with
    | true, some _ => M.setElems σ l (emptyMembers isTaken (M.elems σ l))
    | _, _ => σ
  | _ => σ

/-- "Set _r_.[[Key]] to ~empty~. Set _r_.[[Value]] to ~empty~." -/
def emptyEntries (isTaken : Value M → Bool) : List Ref → M.Store → M.Store
  | [], σ => σ
  | p :: ps, σ => emptyEntries isTaken ps <| match isTaken (M.field σ p n%"Key") with
    | true => emptyField p n%"Value" (emptyField p n%"Key" σ)
    | false => σ

/-- The steps of §9.9.3 at some addresses. -/
def take (isTaken : Value M → Bool) : List Ref → M.Store → M.Store
  | [], σ => σ
  | r :: rs, σ => take isTaken rs <| emptyEntries isTaken (entriesOf σ r) <| emptySet isTaken r <| emptyTarget isTaken r σ

/-- Whether something is a FinalizationRegistry with a cell about something that is taken. -/
def hasTaken (σ : M.Store) (isTaken : Value M → Bool) (r : Ref) : Bool :=
  (Val.refsOfList (elemsOf σ (M.field σ r n%"Cells"))).any fun c => isTaken (M.field σ c n%"WeakRefTarget")

/-- What is taken. -/
structure Taking (M : Model) where
  /-- Everything that holds something weakly, of what is alive and what can be reached through what stays. -/
  holders : List Ref
  isTaken : Value M → Bool

/-- Which of `chosen` can be taken together: "it is not conformant for an implementation to empty a WeakRef pointing to a value _v_
without emptying out other WeakRefs that, if not emptied, could result in an execution that observes the value of _v_". So what is
held weakly and not chosen stays, with all that can be reached from there, also through what is held weakly there and not chosen. *none* when the search has no answer. -/
def together (home : Name) (σ : M.Store) (roots : List Ref) (chosen : List (Value M)) : Option (Taking M) :=
  let asked := Marks.addAll (Val.refsOfList chosen) (.new σ)
  (staying home σ roots fun v => !asked.hasAny v).map fun F =>
    { holders := F.holders.reverse, isTaken := fun v => asked.hasAny v && !F.marks.hasAny v }

/-- Takes what can be taken of `chosen`: the FinalizationRegistries with a cell about something of it, and the store after it. -/
def collect (home : Name) (σ : M.Store) (roots : List Ref) (chosen : List (Value M)) : Option (List Ref × M.Store) :=
  (together home σ roots chosen).map fun t => (t.holders.filter (hasTaken σ t.isTaken), take t.isTaken t.holders σ)

/-- The addresses that a run uses: the agent, the execution contexts, and the activations under the current one. That one is the
algorithm that collects, and it has the garbage in its own locals. -/
def roots (callers : List (Frame M.toSorts)) (context : List Ref) (agent : Ref) : List Ref :=
  agent :: context ++ addFrames callers []

/-! ## What can be taken together -/

theorem others_subset {w : Value M} : ∀ {vs : List (Value M)} {m : Marks M}, w ∈ others vs m → w ∈ vs
  | v :: vs, m, h => by
    unfold others at h
    split at h
    · exact .tail _ (others_subset h)
    · rcases List.mem_cons.1 h with rfl | h
      · exact .head _
      · exact .tail _ (others_subset h)

theorem mem_others {o : Ref} : ∀ {vs : List (Value M)} {m : Marks M} {v : Value M}, m.Ok → v ∈ vs → o ∈ v.refs →
    (∃ k ∈ v.refs, m.has k = true) ∨ ∃ w ∈ others vs m, ∃ k ∈ v.refs, k ∈ w.refs
  | w :: vs, m, v, hm, hv, ho => by
    unfold others
    split
    · next hw =>
      rcases List.mem_cons.1 hv with rfl | hv
      · exact .inl (Marks.hasAny_iff.1 hw)
      · exact mem_others hm hv ho
    · next hw =>
      by_cases hsame : ∃ k ∈ v.refs, k ∈ w.refs
      · exact .inr ⟨w, .head _, hsame⟩
      · obtain ⟨hm', h⟩ := Marks.addAll_spec w.refs hm
        rcases List.mem_cons.1 hv with rfl | hv
        · exact absurd ⟨o, ho, ho⟩ hsame
        · rcases mem_others hm' hv ho with ⟨k, hk, hk'⟩ | ⟨u, hu, hk⟩
          · rcases (h k).1 hk' with hk' | hk'
            · exact absurd ⟨k, hk, hk'⟩ hsame
            · exact .inl ⟨k, hk, hk'⟩
          · exact .inr ⟨u, .tail _ hu, hk⟩

theorem others_apart : ∀ {vs : List (Value M)} {m : Marks M} {w : Value M}, m.Ok → w ∈ others vs m → ∀ o ∈ w.refs, m.has o = false
  | v :: vs, m, w, hm, hw, o, ho => by
    unfold others at hw
    split at hw
    · exact others_apart hm hw o ho
    · next hv =>
      rcases List.mem_cons.1 hw with rfl | hw
      · cases h : m.has o with
        | false => rfl
        | true => rw [Marks.hasAny_iff.2 ⟨o, ho, h⟩] at hv; cases hv
      · obtain ⟨hm', h⟩ := Marks.addAll_spec v.refs hm
        have := others_apart hm' hw o ho
        cases h' : m.has o with
        | false => rfl
        | true => rw [(h o).2 (.inr h')] at this; cases this

/-- spec 013 FR5, §9.9.3: what a collection is offered: everything that is not alive and that is held weakly where a program could get to, and nothing else. -/
theorem garbage_spec {roots : List Ref} {vs : List (Value M)} (h : garbage home σ roots = some vs) :
    (∀ v ∈ vs, (∃ r, Staying home σ roots (fun _ => True) r ∧ v ∈ held σ r) ∧ ∀ o ∈ v.refs, ¬Alive home σ roots o) ∧
    ∀ r v, Staying home σ roots (fun _ => True) r → v ∈ held σ r → (∃ o ∈ v.refs, Alive home σ roots o) ∨ ∃ w ∈ vs, w.refs = v.refs := by
  unfold garbage at h
  split at h
  · next F₁ F hF₁ hF =>
    cases h
    have hok := (staying_from hF₁).1.ok
    refine ⟨fun v hv => ?_, fun r v hr hv => ?_⟩
    · obtain ⟨r, hr, hv'⟩ := List.mem_flatMap.1 (others_subset hv)
      refine ⟨⟨r, ((staying_from hF).1.aliveHolders r (List.mem_reverse.1 hr)).mono fun _ _ _ _ => trivial, hv'⟩, fun o ho ha => ?_⟩
      have := others_apart hok hv o ho
      rw [(reached_iff hF₁ o).2 ha] at this; cases this
    · have hr' := (mem_holders hF (isHolder_of_held hv)).2 (hr.mono fun _ _ _ _ => rfl)
      obtain ⟨k, hk⟩ := refs_of_isTarget (isTarget_of_held hv)
      rcases mem_others hok (List.mem_flatMap.2 ⟨r, List.mem_reverse.2 hr', hv⟩) (o := k) (by rw [hk]; exact .head _) with ⟨j, hj, hj'⟩ | ⟨w, hw, j, hj, hj'⟩
      · exact .inl ⟨j, hj, (reached_iff hF₁ j).1 hj'⟩
      · obtain ⟨i, hi⟩ := refs_of_isTarget (by obtain ⟨_, _, hw⟩ := List.mem_flatMap.1 (others_subset hw); exact isTarget_of_held hw)
        rw [hk, List.mem_singleton] at hj
        rw [hi, List.mem_singleton] at hj'
        exact .inr ⟨w, hw, by rw [hi, hk, ← hj', hj]⟩
  · cases h

/-- Nothing of these was chosen. -/
def NotChosen (chosen : List (Value M)) (v : Value M) : Prop := ∀ o ∈ v.refs, o ∉ Val.refsOfList chosen

theorem asked_iff {chosen : List (Value M)} {v : Value M} : (Marks.addAll (Val.refsOfList chosen) (.new σ)).hasAny v = true ↔ ∃ o ∈ v.refs, o ∈ Val.refsOfList chosen := by
  obtain ⟨hnew, hnone⟩ := Marks.new_spec (M := M) σ
  obtain ⟨_, hasked⟩ := Marks.addAll_spec (Val.refsOfList chosen) hnew
  rw [Marks.hasAny_iff]
  refine exists_congr fun o => and_congr_right fun _ => (hasked o).trans ⟨fun h => h.elim id fun h => ?_, .inl⟩
  unfold Marks.has at h; rw [hnone o] at h; cases h

theorem notAsked_iff {chosen : List (Value M)} {v : Value M} : (!(Marks.addAll (Val.refsOfList chosen) (.new σ)).hasAny v) = true ↔ NotChosen chosen v := by
  rw [Bool.not_eq_true', ← Bool.not_eq_true, asked_iff]
  exact ⟨fun h o ho hc => h ⟨o, ho, hc⟩, fun h ⟨o, ho, hc⟩ => h o ho hc⟩

theorem together_staying {roots : List Ref} {chosen : List (Value M)} {t : Taking M} (h : together home σ roots chosen = some t) :
    (∀ v, t.isTaken v = true ↔ (∃ o ∈ v.refs, o ∈ Val.refsOfList chosen) ∧ ∀ o ∈ v.refs, ¬Staying home σ roots (NotChosen chosen) o) ∧
    ∀ r, Staying home σ roots (NotChosen chosen) r → isHolder σ r = true → r ∈ t.holders := by
  unfold together at h
  cases hF : staying home σ roots fun v => !(Marks.addAll (Val.refsOfList chosen) (.new σ)).hasAny v with
  | none => simp only [hF] at h; cases h
  | some F =>
    simp only [hF] at h
    cases h
    have same : ∀ r, F.marks.has r = true ↔ Staying home σ roots (NotChosen chosen) r := fun r => (staying_iff hF r).trans
      ⟨fun h => h.mono fun _ _ _ hy => notAsked_iff.1 hy, fun h => h.mono fun _ _ _ hy => notAsked_iff.2 hy⟩
    refine ⟨fun v => ?_, fun r hr hh => List.mem_reverse.2 ((staying_from hF).1.holders r ((same r).2 hr) hh)⟩
    rw [Bool.and_eq_true, Bool.not_eq_true', asked_iff]
    refine and_congr_right fun _ => ⟨fun h o ho ha => ?_, fun h => ?_⟩
    · rw [Marks.hasAny_iff.2 ⟨o, ho, (same o).2 ha⟩] at h; cases h
    · rw [← Bool.not_eq_true, Marks.hasAny_iff]
      exact fun ⟨o, ho, ho'⟩ => h o ho ((same o).1 ho')

/-- spec 013 FR5, §9.9.3: only what was chosen is taken, and nothing that is alive or that can be reached through something that is held weakly and not taken. Whatever is held weakly there is
taken, or can be reached so itself. -/
theorem together_spec {roots : List Ref} {chosen : List (Value M)} {t : Taking M} (h : together home σ roots chosen = some t) :
    (∀ v, t.isTaken v = true → (∃ o ∈ v.refs, o ∈ Val.refsOfList chosen) ∧ ∀ o ∈ v.refs, ¬Staying home σ roots (NotChosen chosen) o) ∧
    (∀ r v, Staying home σ roots (NotChosen chosen) r → v ∈ held σ r → t.isTaken v = true ∨ ∀ o ∈ v.refs, Staying home σ roots (NotChosen chosen) o) ∧
    ∀ r, Staying home σ roots (NotChosen chosen) r → isHolder σ r = true → r ∈ t.holders := by
  obtain ⟨ht, hh⟩ := together_staying h
  refine ⟨fun v => (ht v).1, fun r v hr hv => ?_, hh⟩
  by_cases hc : NotChosen chosen v
  · exact .inr fun o ho => .weak hr hv hc ho
  · obtain ⟨k, hk⟩ := refs_of_isTarget (isTarget_of_held hv)
    by_cases hs : Staying home σ roots (NotChosen chosen) k
    · exact .inr fun o ho => by rw [hk, List.mem_singleton] at ho; exact ho ▸ hs
    · refine .inl ((ht v).2 ⟨Classical.byContradiction fun hn => hc fun o ho hm => hn ⟨o, ho, hm⟩, fun o ho => ?_⟩)
      rw [hk, List.mem_singleton] at ho; exact ho ▸ hs

/-! ## What changes -/

theorem field_setField {r s : Ref} {f g : Name} {v : Value M} (hk : M.kind σ r ≠ none) :
    M.field (M.setField σ r f v) s g = if s = r ∧ g = f then v else M.field σ s g := by
  by_cases hs : s = r
  · subst hs
    rw [M.laws.field_setField σ s f g v hk]
    simp
  · have h : M.fields (M.setField σ r f v) s = M.fields σ s := by
      refine (congrArg Contents.fields (M.laws.setField_eq σ r f v hk s)).trans ?_
      rw [ite_eq_right hs]; rfl
    rw [M.laws.fields_eq, M.laws.fields_eq, h]
    simp [hs]

/-- What §9.9.3 changes: the store `σ'` is `σ` but for ~empty~ where something was that is taken, and in the [[Value]] of an entry
whose [[Key]] is. -/
structure Emptied (isTaken : Value M → Bool) (σ σ' : M.Store) : Prop where
  field : ∀ r f, M.field σ' r f = M.field σ r f ∨
    M.field σ' r f = empty ∧ (isTaken (M.field σ r f) = true ∨ f = n%"Value" ∧ isTaken (M.field σ r n%"Key") = true)
  elems : ∀ r, M.elems σ' r = M.elems σ r ∨ M.elems σ' r = emptyMembers isTaken (M.elems σ r)
  same : ∀ r, M.contents σ' r = { M.contents σ r with fields := M.fields σ' r, elems := M.elems σ' r }

theorem Emptied.refl {isTaken : Value M → Bool} : Emptied isTaken σ σ := ⟨fun _ _ => .inl rfl, fun _ => .inl rfl, fun _ => rfl⟩

theorem emptyMembers_again {isTaken : Value M → Bool} (he : isTaken empty = false) :
    ∀ vs : List (Value M), emptyMembers isTaken (emptyMembers isTaken vs) = emptyMembers isTaken vs
  | [] => rfl
  | v :: vs => by
    simp only [emptyMembers, emptyMembers_again he vs, List.cons.injEq, and_true]
    cases h : isTaken v with
    | true => simp only [he]
    | false => simp only [h]

theorem Emptied.trans {isTaken : Value M → Bool} (he : isTaken empty = false) {σ₁ σ₂ σ₃ : M.Store} (h : Emptied isTaken σ₁ σ₂)
    (h' : Emptied isTaken σ₂ σ₃) : Emptied isTaken σ₁ σ₃ where
  field r f := by
    rcases h'.field r f with h₂ | ⟨h₂, ht⟩
    · rw [h₂]; exact h.field r f
    · refine .inr ⟨h₂, ?_⟩
      rcases ht with ht | ⟨hf, ht⟩
      · rcases h.field r f with h₁ | ⟨h₁, _⟩
        · rw [← h₁]; exact .inl ht
        · rw [h₁, he] at ht; cases ht
      · rcases h.field r n%"Key" with h₁ | ⟨h₁, _⟩
        · rw [← h₁]; exact .inr ⟨hf, ht⟩
        · rw [h₁, he] at ht; cases ht
  elems r := by
    rcases h.elems r with h₁ | h₁ <;> rcases h'.elems r with h₂ | h₂
    · exact .inl (h₂.trans h₁)
    · exact .inr (h₂.trans (by rw [h₁]))
    · exact .inr (h₂.trans h₁)
    · exact .inr (h₂.trans (by rw [h₁, emptyMembers_again he]))
  same r := by rw [h'.same r, h.same r]

theorem contents_emptyField {r s : Ref} {f : Name} : M.contents (emptyField r f σ) s =
    { M.contents σ s with fields := M.fields (emptyField r f σ) s } := by
  unfold emptyField
  split
  · next k hk =>
    have h := M.laws.setField_eq σ r f empty (by rw [hk]; simp) s
    have hf : M.fields (M.setField σ r f empty) s = _ := congrArg Contents.fields h
    rw [h]
    split
    · next hs => subst hs; rw [hf, ite_eq_left rfl]
    · next hs => rw [hf, ite_eq_right hs]
  · rfl

theorem elems_emptyField {r s : Ref} {f : Name} : M.elems (emptyField r f σ) s = M.elems σ s :=
  congrArg Contents.elems contents_emptyField

theorem field_emptyField {r s : Ref} {f g : Name} : M.field (emptyField r f σ) s g = M.field σ s g ∨
    s = r ∧ g = f ∧ M.field (emptyField r f σ) s g = empty := by
  unfold emptyField
  split
  · next k hk =>
    rw [field_setField (by rw [hk]; simp)]
    split
    · next h => exact .inr ⟨h.1, h.2, rfl⟩
    · exact .inl rfl
  · exact .inl rfl

theorem same_of_fields {σ' : M.Store} (h : ∀ r, M.contents σ' r = { M.contents σ r with fields := M.fields σ' r }) (r : Ref) :
    M.contents σ' r = { M.contents σ r with fields := M.fields σ' r, elems := M.elems σ' r } := by
  have he : M.elems σ' r = M.elems σ r := congrArg Contents.elems (h r)
  rw [he]; exact h r

theorem emptied_emptyTarget {isTaken : Value M → Bool} (r : Ref) (σ : M.Store) : Emptied isTaken σ (emptyTarget isTaken r σ) := by
  unfold emptyTarget
  split
  · next ht =>
    refine ⟨fun s f => ?_, fun s => .inl elems_emptyField, same_of_fields fun _ => contents_emptyField⟩
    rcases field_emptyField (σ := σ) (r := r) (s := s) (f := n%"WeakRefTarget") (g := f) with h | ⟨rfl, rfl, h⟩
    · exact .inl h
    · exact .inr ⟨h, .inl ht⟩
  · exact .refl

theorem emptied_emptySet {isTaken : Value M → Bool} (r : Ref) (σ : M.Store) : Emptied isTaken σ (emptySet isTaken r σ) := by
  unfold emptySet
  split
  · next l _ =>
    split
    · next k _ hk =>
      have h := M.laws.setElems_eq σ l (emptyMembers isTaken (M.elems σ l)) (by rw [hk]; simp)
      have hf : ∀ s, M.fields (M.setElems σ l (emptyMembers isTaken (M.elems σ l))) s = M.fields σ s := fun s => by
        refine (congrArg Contents.fields (h s)).trans ?_
        split
        · next hs => rw [hs]; rfl
        · rfl
      refine ⟨fun s f => .inl (by rw [M.laws.fields_eq, M.laws.fields_eq, hf]), fun s => ?_, fun s => ?_⟩
      · by_cases hs : s = l
        · subst hs
          refine .inr ((congrArg Contents.elems (h s)).trans ?_)
          rw [ite_eq_left rfl]
        · refine .inl ((congrArg Contents.elems (h s)).trans ?_)
          rw [ite_eq_right hs]
          rfl
      · have he := congrArg Contents.elems (h s)
        refine (h s).trans ?_
        rw [hf s, show M.elems (M.setElems σ l _) s = _ from he]
        split
        · next hs => subst hs; rfl
        · rfl
    · exact .refl
  · exact .refl

theorem emptied_entry {isTaken : Value M → Bool} {p : Ref} (ht : isTaken (M.field σ p n%"Key") = true) :
    Emptied isTaken σ (emptyField p n%"Value" (emptyField p n%"Key" σ)) := by
  refine ⟨fun s f => ?_, fun s => .inl (elems_emptyField.trans elems_emptyField), same_of_fields fun r => ?_⟩
  · rcases field_emptyField (σ := emptyField p n%"Key" σ) (r := p) (s := s) (f := n%"Value") (g := f) with h | ⟨rfl, rfl, h⟩
    · rw [h]
      rcases field_emptyField (σ := σ) (r := p) (s := s) (f := n%"Key") (g := f) with h | ⟨rfl, rfl, h⟩
      · exact .inl h
      · exact .inr ⟨h, .inl ht⟩
    · exact .inr ⟨h, .inr ⟨rfl, ht⟩⟩
  · rw [contents_emptyField, contents_emptyField]

theorem emptied_emptyEntries {isTaken : Value M → Bool} (he : isTaken empty = false) : ∀ (ps : List Ref) (σ : M.Store),
    Emptied isTaken σ (emptyEntries isTaken ps σ)
  | [], _ => .refl
  | p :: ps, σ => by
    unfold emptyEntries
    refine Emptied.trans he ?_ (emptied_emptyEntries he ps _)
    split
    · next h => exact emptied_entry h
    · exact .refl

theorem emptied_take {isTaken : Value M → Bool} (he : isTaken empty = false) : ∀ (rs : List Ref) (σ : M.Store),
    Emptied isTaken σ (take isTaken rs σ)
  | [], _ => .refl
  | r :: rs, σ => (((emptied_emptyTarget r σ).trans he (emptied_emptySet r _)).trans he (emptied_emptyEntries he _ _)).trans he
      (emptied_take he rs _)

/-- spec 013 FR5, §9.9.3: collecting takes what `together` says, and changes nothing else. -/
theorem collect_spec {roots : List Ref} {chosen : List (Value M)} {registries : List Ref} {σ' : M.Store}
    (h : collect home σ roots chosen = some (registries, σ')) :
    ∃ t, together home σ roots chosen = some t ∧ Emptied t.isTaken σ σ' ∧ registries = t.holders.filter (hasTaken σ t.isTaken) := by
  unfold collect at h
  cases ht : together home σ roots chosen with
  | none => rw [ht] at h; cases h
  | some t =>
    rw [ht] at h
    cases h
    refine ⟨t, rfl, emptied_take ?_ _ _, rfl⟩
    cases hn : t.isTaken empty with
    | false => rfl
    | true => obtain ⟨⟨o, ho, _⟩, _⟩ := (together_spec ht).1 _ hn; cases ho

/-- A field that refers to something alive keeps its value. -/
theorem field_of_alive {roots : List Ref} {chosen : List (Value M)} {registries : List Ref} {σ' : M.Store}
    (h : collect home σ roots chosen = some (registries, σ')) {r o : Ref} {f : Name} (hf : f ≠ n%"Value")
    (ho : o ∈ (M.field σ r f).refs) (ha : Alive home σ roots o) : M.field σ' r f = M.field σ r f := by
  obtain ⟨t, ht, hs, _⟩ := collect_spec h
  rcases hs.field r f with h | ⟨_, h | ⟨h, _⟩⟩
  · exact h
  · exact absurd ha.staying (((together_spec ht).1 _ h).2 o ho)
  · exact absurd h hf

/-! ## That it takes them -/

/-- `σ'` holds no more than `σ`: a field is what it was, or it is one of the three that §9.9.3 sets to ~empty~, and so is each element of a List. -/
structure HoldsLess (σ σ' : M.Store) : Prop where
  field : ∀ r f, M.field σ' r f = M.field σ r f ∨ M.field σ' r f = empty ∧ (f = n%"WeakRefTarget" ∨ f = n%"Key" ∨ f = n%"Value")
  elems : ∀ r, ∀ v ∈ M.elems σ' r, v ∈ M.elems σ r ∨ v = empty

theorem HoldsLess.refl : HoldsLess σ σ := ⟨fun _ _ => .inl rfl, fun _ _ h => .inl h⟩

theorem HoldsLess.trans {σ₁ σ₂ σ₃ : M.Store} (h : HoldsLess σ₁ σ₂) (h' : HoldsLess σ₂ σ₃) : HoldsLess σ₁ σ₃ where
  field r f := by
    rcases h'.field r f with h₂ | h₂
    · rw [h₂]; exact h.field r f
    · exact .inr h₂
  elems r v hv := (h'.elems r v hv).elim (h.elems r v) .inr

theorem HoldsLess.elemsOf {σ' : M.Store} (h : HoldsLess σ σ') {v w : Value M} (hv : v ∈ elemsOf σ' w) : v ∈ elemsOf σ w ∨ v = empty := by
  cases w with
  | list l => exact h.elems l v hv
  | _ => cases hv

theorem HoldsLess.entriesOf {σ' : M.Store} (h : HoldsLess σ σ') {r p : Ref} (hp : p ∈ entriesOf σ' r) : p ∈ entriesOf σ r := by
  unfold Garbage.entriesOf at hp ⊢
  rcases h.field r n%"WeakMapData" with hf | ⟨_, hf | hf | hf⟩
  · rw [hf] at hp
    split at hp
    · obtain ⟨v, hv, ho⟩ := Val.mem_refsOfList.1 hp
      rcases h.elems _ v hv with hv | rfl
      · exact Val.mem_refsOfList.2 ⟨v, hv, ho⟩
      · cases ho
    · cases hp
  all_goals exact absurd hf (by decide)

/-- What holds less holds nothing weakly that the other does not. -/
theorem HoldsLess.held {σ' : M.Store} (h : HoldsLess σ σ') {r : Ref} {v : Value M} (hv : v ∈ held σ' r) : v ∈ held σ r := by
  have hne : isTarget (empty : Value M) = false := rfl
  obtain ⟨hv, ht⟩ := List.mem_filter.1 hv
  refine List.mem_filter.2 ⟨?_, ht⟩
  rcases List.mem_append.1 hv with hv | hv
  · refine List.mem_append_left _ ?_
    rcases List.mem_cons.1 hv with rfl | hv
    · rcases h.field r n%"WeakRefTarget" with hf | ⟨hf, _⟩
      · rw [hf]; exact .head _
      · rw [hf, hne] at ht; cases ht
    · rcases h.field r n%"WeakSetData" with hf | ⟨_, hf | hf | hf⟩
      · rw [hf] at hv
        rcases h.elemsOf hv with hv | rfl
        · exact .tail _ hv
        · rw [hne] at ht; cases ht
      all_goals exact absurd hf (by decide)
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hv
    refine List.mem_append_right _ (List.mem_map.2 ⟨p, h.entriesOf hp, ?_⟩)
    rcases h.field p n%"Key" with hf | ⟨hf, _⟩
    · exact hf.symm
    · rw [hf, hne] at ht; cases ht

theorem elems_of_fields {σ' : M.Store} (h : ∀ r, M.elems σ' r = M.elems σ r) : ∀ r, ∀ v ∈ M.elems σ' r, v ∈ M.elems σ r ∨ v = empty :=
  fun r _ hv => .inl (h r ▸ hv)

theorem holdsLess_emptyField {p : Ref} {f : Name} (hf : f = n%"WeakRefTarget" ∨ f = n%"Key" ∨ f = n%"Value") : HoldsLess σ (emptyField p f σ) where
  field r g := (field_emptyField (σ := σ) (r := p) (s := r) (f := f) (g := g)).imp id fun ⟨_, hg, h⟩ => ⟨h, hg ▸ hf⟩
  elems := elems_of_fields fun _ => elems_emptyField

theorem mem_emptyMembers {isTaken : Value M → Bool} {v : Value M} : ∀ {vs : List (Value M)}, v ∈ emptyMembers isTaken vs → v ∈ vs ∧ isTaken v = false ∨ v = empty
  | w :: vs, h => by
    rw [emptyMembers] at h
    rcases List.mem_cons.1 h with h | h
    · cases hw : isTaken w with
      | true => rw [hw] at h; exact .inr h
      | false => rw [hw] at h; cases h; exact .inl ⟨.head _, hw⟩
    · exact (mem_emptyMembers h).imp (fun h => ⟨.tail _ h.1, h.2⟩) id

theorem holdsLess_emptyTarget {isTaken : Value M → Bool} (r : Ref) (σ : M.Store) : HoldsLess σ (emptyTarget isTaken r σ) := by
  unfold emptyTarget
  split
  · exact holdsLess_emptyField (.inl rfl)
  · exact .refl

/-- The elements of the List of a WeakSet after `emptySet`, and all other values as they were. -/
theorem emptySet_eq {isTaken : Value M → Bool} (r : Ref) (σ : M.Store) : (∀ s, M.fields (emptySet isTaken r σ) s = M.fields σ s) ∧
    ∀ s, M.elems (emptySet isTaken r σ) s = M.elems σ s ∨ M.elems (emptySet isTaken r σ) s = emptyMembers isTaken (M.elems σ s) := by
  obtain ⟨_, he, hs⟩ := emptied_emptySet (isTaken := isTaken) r σ
  refine ⟨fun s => ?_, he⟩
  unfold emptySet
  split
  · next l _ =>
    split
    · next k _ hk =>
      refine (congrArg Contents.fields (M.laws.setElems_eq σ l (emptyMembers isTaken (M.elems σ l)) (by rw [hk]; simp) s)).trans ?_
      split
      · next hs => rw [hs]; rfl
      · rfl
    · rfl
  · rfl

theorem holdsLess_emptySet {isTaken : Value M → Bool} (r : Ref) (σ : M.Store) : HoldsLess σ (emptySet isTaken r σ) where
  field s f := .inl (by rw [M.laws.fields_eq, M.laws.fields_eq, (emptySet_eq r σ).1 s])
  elems s v hv := by
    rcases (emptySet_eq (isTaken := isTaken) r σ).2 s with h | h
    · exact .inl (h ▸ hv)
    · rw [h] at hv; exact (mem_emptyMembers hv).imp (·.1) id

theorem holdsLess_entry {isTaken : Value M → Bool} (p : Ref) (σ : M.Store) : HoldsLess σ (match isTaken (M.field σ p n%"Key") with
    | true => emptyField p n%"Value" (emptyField p n%"Key" σ)
    | false => σ) := by
  split
  · exact (holdsLess_emptyField (.inr (.inl rfl))).trans (holdsLess_emptyField (.inr (.inr rfl)))
  · exact .refl

theorem holdsLess_emptyEntries {isTaken : Value M → Bool} : ∀ (ps : List Ref) (σ : M.Store), HoldsLess σ (emptyEntries isTaken ps σ)
  | [], _ => .refl
  | p :: ps, σ => (holdsLess_entry p σ).trans (holdsLess_emptyEntries ps _)

theorem holdsLess_take {isTaken : Value M → Bool} : ∀ (rs : List Ref) (σ : M.Store), HoldsLess σ (take isTaken rs σ)
  | [], _ => .refl
  | r :: rs, σ => (((holdsLess_emptyTarget r σ).trans (holdsLess_emptySet r _)).trans (holdsLess_emptyEntries _ _)).trans (holdsLess_take rs _)

/-- After `emptyField` the field has nothing that is taken: it is ~empty~, or there was nothing at the address. -/
theorem emptyField_same {p : Ref} {f : Name} : M.field (emptyField p f σ) p f = empty ∨ M.field (emptyField p f σ) p f = .absent := by
  unfold emptyField
  split
  · next k hk => rw [field_setField (by rw [hk]; simp), ite_eq_left ⟨rfl, rfl⟩]; exact .inl rfl
  · next hk =>
    refine .inr ?_
    rw [M.laws.fields_eq, show M.fields σ p = [] from congrArg Contents.fields (M.laws.contents_none σ p hk)]
    rfl

theorem key_of_emptyEntries {isTaken : Value M → Bool} (he : isTaken empty = false) (ha : isTaken .absent = false) : ∀ (ps : List Ref) (σ : M.Store),
    ∀ p ∈ ps, isTaken (M.field (emptyEntries isTaken ps σ) p n%"Key") = false
  | q :: ps, σ, p, hp => by
    rw [emptyEntries]
    -- What is not taken once is not taken later: it stays, or is ~empty~.
    have later : ∀ {σ₁ : M.Store}, isTaken (M.field σ₁ p n%"Key") = false → isTaken (M.field (emptyEntries isTaken ps σ₁) p n%"Key") = false := by
      intro σ₁ h
      rcases (holdsLess_emptyEntries (isTaken := isTaken) ps σ₁).field p n%"Key" with h' | ⟨h', _⟩
      · rw [h']; exact h
      · rw [h']; exact he
    rcases List.mem_cons.1 hp with rfl | hp
    · refine later ?_
      split
      · have hk : isTaken (M.field (emptyField p n%"Key" σ) p n%"Key") = false := by
          rcases emptyField_same (σ := σ) (p := p) (f := n%"Key") with h | h <;> rw [h] <;> assumption
        rcases (holdsLess_emptyField (σ := emptyField p n%"Key" σ) (p := p) (.inr (.inr rfl))).field p n%"Key" with h | ⟨h, _⟩
        · rw [h]; exact hk
        · rw [h]; exact he
      · next h => exact h
    · exact key_of_emptyEntries he ha ps _ p hp

/-- The steps of §9.9.3 at an address leave nothing there that is taken. -/
theorem take_one {isTaken : Value M → Bool} (he : isTaken empty = false) (ha : isTaken .absent = false) (r : Ref) (σ : M.Store) :
    ∀ v ∈ held (emptyEntries isTaken (entriesOf σ r) (emptySet isTaken r (emptyTarget isTaken r σ))) r, isTaken v = false := by
  intro v hv
  have h₁ : isTaken (M.field (emptyTarget isTaken r σ) r n%"WeakRefTarget") = false := by
    unfold emptyTarget
    split
    · rcases emptyField_same (σ := σ) (p := r) (f := n%"WeakRefTarget") with h | h <;> rw [h] <;> assumption
    · next h => exact h
  have h₂ : ∀ w ∈ elemsOf (emptySet isTaken r (emptyTarget isTaken r σ)) (M.field (emptyTarget isTaken r σ) r n%"WeakSetData"), isTaken w = false := by
    intro w hw
    cases hf : M.field (emptyTarget isTaken r σ) r n%"WeakSetData" with
    | list l =>
      rw [hf] at hw
      unfold emptySet at hw
      rw [hf] at hw
      simp only [elemsOf] at hw
      split at hw
      · next k _ hk =>
        have := congrArg Contents.elems (M.laws.setElems_eq (emptyTarget isTaken r σ) l (emptyMembers isTaken (M.elems (emptyTarget isTaken r σ) l)) (by rw [hk]; simp) l)
        rw [ite_eq_left rfl] at this
        rw [show M.elems _ l = _ from this] at hw
        rcases mem_emptyMembers hw with ⟨_, h⟩ | rfl
        · exact h
        · exact he
      · next h =>
        cases hk : M.kind (emptyTarget isTaken r σ) l with
        | none => rw [show M.elems (emptyTarget isTaken r σ) l = [] from congrArg Contents.elems (M.laws.contents_none _ l hk)] at hw; cases hw
        | some k =>
          cases hany : (M.elems (emptyTarget isTaken r σ) l).any isTaken with
          | true => exact absurd hk (h k hany)
          | false =>
            cases ht : isTaken w with
            | false => rfl
            | true => rw [List.any_eq_true.2 ⟨w, hw, ht⟩] at hany; cases hany
    | _ => rw [hf] at hw; cases hw
  have less₁ := holdsLess_emptyTarget (isTaken := isTaken) r σ
  have less₂ := holdsLess_emptySet (isTaken := isTaken) r (emptyTarget isTaken r σ)
  have less₃ := holdsLess_emptyEntries (isTaken := isTaken) (entriesOf σ r) (emptySet isTaken r (emptyTarget isTaken r σ))
  obtain ⟨hv, ht⟩ := List.mem_filter.1 hv
  rcases List.mem_append.1 hv with hv | hv
  · rcases List.mem_cons.1 hv with rfl | hv
    · rcases (less₂.trans less₃).field r n%"WeakRefTarget" with h | ⟨h, _⟩
      · rw [h]; exact h₁
      · rw [h]; exact he
    · rcases (less₂.trans less₃).field r n%"WeakSetData" with h | ⟨_, h | h | h⟩
      · rw [h] at hv
        rcases less₃.elemsOf hv with hv | rfl
        · exact h₂ v hv
        · exact he
      all_goals exact absurd h (by decide)
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hv
    exact key_of_emptyEntries he ha _ _ p ((less₁.trans (less₂.trans less₃)).entriesOf hp)

theorem take_all {isTaken : Value M → Bool} (he : isTaken empty = false) (ha : isTaken .absent = false) : ∀ (rs : List Ref) (σ : M.Store),
    ∀ r ∈ rs, ∀ v ∈ held (take isTaken rs σ) r, isTaken v = false
  | s :: rs, σ, r, hr, v, hv => by
    rw [take] at hv
    rcases List.mem_cons.1 hr with rfl | hr
    ·
      exact take_one he ha r σ v ((holdsLess_take (isTaken := isTaken) rs _).held hv)
    · exact take_all he ha rs _ r hr v hv

/-- spec 013 FR5, §9.9.3: a collection takes what was chosen: after it nothing that a program can get to holds such a value weakly. But for one that is alive itself, and one that can be reached through something
which is held weakly and was not chosen: for "it is not conformant for an implementation to empty a WeakRef pointing to a value _v_ without emptying out other WeakRefs that, if not emptied, could result in an
execution that observes the value of _v_". What else changes, `collect_spec` says: nothing. -/
theorem collect_takes {roots : List Ref} {chosen : List (Value M)} {registries : List Ref} {σ' : M.Store}
    (h : collect home σ roots chosen = some (registries, σ')) {v : Value M} (hv : v ∈ chosen) (hn : ∀ o ∈ v.refs, ¬Staying home σ roots (NotChosen chosen) o)
    {r : Ref} (hr : Staying home σ roots (NotChosen chosen) r) : v ∉ held σ' r := fun hh => by
  unfold collect at h
  cases ht : together home σ roots chosen with
  | none => rw [ht] at h; cases h
  | some t =>
    rw [ht] at h
    cases h
    have none_taken : ∀ w : Value M, w.refs = [] → t.isTaken w = false := fun w hw => by
      cases hi : t.isTaken w with
      | false => rfl
      | true => obtain ⟨⟨o, ho, _⟩, _⟩ := (together_spec ht).1 _ hi; rw [hw] at ho; cases ho
    have hv' := (holdsLess_take (isTaken := t.isTaken) t.holders σ).held hh
    have hf := take_all (none_taken _ rfl) (none_taken _ rfl) t.holders σ r ((together_spec ht).2.2 r hr (isHolder_of_held hv')) v hh
    obtain ⟨k, hk⟩ := refs_of_isTarget (isTarget_of_held hv')
    have := ((together_staying ht).1 v).2 ⟨⟨k, by rw [hk]; exact .head _, Val.mem_refsOfList.2 ⟨v, hv, by rw [hk]; exact .head _⟩⟩, hn⟩
    rw [this] at hf; cases hf

/-- §9.9.2: everything in `S` is out of reach. "In practice, engines use conservative approximations such as reachability" for the second condition of liveness, "There exists a valid
future hypothetical WeakRef-oblivious execution with respect to _S_ that observes the identity of any value in _S_." `taken_is_out_of_reach` says that a collection takes such values only.
That no run gets to one of them after the collection is `Ecma.Machine.Addresses.never_again`. That no execution which is oblivious to them observes one before it (`Liveness.ObliviousReaches`) is not
proved, so the sentences about liveness are open. A proof needs
- what it is to observe the identity of a value: to compare it, and not to have it in a local, for the loops of `has`, `add` and `delete` of a WeakSet have each member in one;
- a walk as that of `never_again`, from the configuration before the collection, in which what is held weakly is still there;
- `alive_of_keptAlive` for every agent. It speaks of the one that collects, and the sentence of any agent's [[KeptAlive]] List. -/
def IsOutOfReach (home : Name) (σ : M.Store) (roots : List Ref) (S : Value M → Prop) : Prop := ∀ v, S v → ∀ o ∈ v.refs, ¬Alive home σ roots o

/-- §9.9.2, §9.9.3: what a collection takes is out of reach. -/
theorem taken_is_out_of_reach {roots : List Ref} {chosen : List (Value M)} {t : Taking M} (h : together home σ roots chosen = some t) :
    IsOutOfReach home σ roots fun v => t.isTaken v = true := fun v hv o ho ha => ((together_spec h).1 v hv).2 o ho ha.staying

/-- §9.9.2: "Any element in _S_ is included in any agent's [[KeptAlive]] List" makes a set live. -/
theorem alive_of_keptAlive {callers : List (Frame M.toSorts)} {context : List Ref} {agent l o : Ref} {more : List Ref} {v : Value M}
    (ha : isForeign home σ agent = false) (hl : M.field σ agent n%"KeptAlive" = .list l) (hl' : isForeign home σ l = false)
    (hv : v ∈ M.elems σ l) (ho : o ∈ v.refs) :
    Alive home σ (roots callers context agent ++ more) o := by
  have h₀ : Alive home σ (roots callers context agent ++ more) agent := .root (List.mem_append_left _ (.head _))
  have h₁ : Alive home σ (roots callers context agent ++ more) l := .keeps h₀ ⟨ha, refers_of_field (f := n%"KeptAlive") (by decide)
    (by rw [hl]; exact .head _)⟩
  exact .keeps h₁ ⟨hl', .elem hv ho⟩

end Ecma.Machine.Garbage
