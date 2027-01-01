import Ecma.Gen.Es2026.Clauses.Addtokeptobjects
import Ecma.Gen.Es2026.Clauses.ClearKeptObjects
import Ecma.Gen.Es2026.Clauses.EcmascriptSpecificationTypes
import Ecma.Gen.Es2026.Clauses.Canbeheldweakly
import Ecma.Gen.Es2026.Clauses.FinalizationRegistryObjects
import Ecma.Gen.Es2026.Clauses.OrdinaryObjectInternalMethodsAndInternalSlots
import Ecma.Gen.Es2026.Clauses.TestingAndComparisonOperations
import Ecma.Gen.Es2026.Clauses.WeakRefObjects
import Ecma.Machine.Garbage
import EcmaEngine.PrimTest

/-!
# Tests of garbage collection

The kernel collects garbage in a small store, and runs WeakRefDeref with every choice.
-/

namespace EcmaEngine.GarbageTest

open Ecma Ecma.Notation Ecma.Machine EcmaEngine.Test

abbrev M : Model := model .v8

/-! ## A store -/

/-- What is at the addresses from 0 on: an agent with a [[KeptAlive]] List, what it keeps alive (2), objects that nothing but weak
places refer to (4, 11 and 19), and these places. The object 11 refers to 4 and is what the WeakMap has for 4. The agent and another
one have a Waiter Record in one WaiterList (21), each with a promise that refers to a WeakRef. -/
def cells : List (List (Name × Value M) × List (Value M)) := [
  /- 0 -/ ([(n%"KeptAlive", .list 1)], []), /- 1 -/ ([], [.obj 2]), /- 2 -/ ([], []),
  /- 3 -/ ([(n%"WeakRefTarget", .obj 2)], []), /- 4 -/ ([], []), /- 5 -/ ([(n%"WeakRefTarget", .obj 4)], []),
  /- 6 -/ ([(n%"WeakMapData", .list 7)], []), /- 7 -/ ([], [.record 8, .record 9]),
  /- 8 -/ ([(n%"Key", .obj 2), (n%"Value", .obj 10)], []), /- 9 -/ ([(n%"Key", .obj 4), (n%"Value", .obj 11)], []),
  /- 10 -/ ([], []), /- 11 -/ ([(n%"Prototype", .obj 4)], []),
  /- 12 -/ ([(n%"WeakRefTarget", .obj 10)], []), /- 13 -/ ([(n%"WeakRefTarget", .obj 11)], []),
  /- 14 -/ ([(n%"WeakSetData", .list 15)], []), /- 15 -/ ([], [.obj 2, .obj 4]),
  /- 16 -/ ([(n%"Cells", .list 17)], []), /- 17 -/ ([], [.record 18]),
  /- 18 -/ ([(n%"WeakRefTarget", .obj 4), (n%"HeldValue", .undefined)], []),
  /- 19 -/ ([], []), /- 20 -/ ([(n%"WeakRefTarget", .obj 19)], []),
  /- 21 -/ ([(n%"Waiters", .list 22)], []), /- 22 -/ ([], [.record 23, .record 24]),
  /- 23 -/ ([(n%"AgentSignifier", .enum n%"first"), (n%"PromiseCapability", .obj 25)], []),
  /- 24 -/ ([(n%"AgentSignifier", .enum n%"second"), (n%"PromiseCapability", .obj 27)], []),
  /- 25 -/ ([(n%"WeakRefTarget", .obj 26)], []), /- 26 -/ ([], []),
  /- 27 -/ ([(n%"WeakRefTarget", .obj 28)], []), /- 28 -/ ([], [])]

def store : M.Store := cells.foldl (fun σ (fields, elems) =>
  match M.alloc σ n%"Record" fields with | (r, σ) => M.setElems σ r elems) M.empty

/-- What the run uses. -/
def used : List Ref := [0, 3, 5, 6, 12, 13, 14, 16, 20, 21]

def garbage : Option (List (Val sorts)) := Garbage.garbage n%"first" store used

/-- What there is after a collection. -/
structure After where
  /-- What the WeakRefs and the cell refer to: 3, 5, 12, 13, 18, 20, 25 and 27. -/
  targets : List (Val sorts)
  /-- The keys and the values of the WeakMap. -/
  entries : List (Val sorts)
  /-- The members of the WeakSet. -/
  members : List (Val sorts)
  /-- The FinalizationRegistries that lost something. -/
  registries : List Ref
deriving DecidableEq

def after (chosen : List Ref) : Option After :=
  (Garbage.collect n%"first" store used (chosen.map .obj)).map fun (registries, σ) => {
    targets := [3, 5, 12, 13, 18, 20, 25, 27].map fun r => M.field σ r n%"WeakRefTarget"
    entries := [8, 9].flatMap fun r => [M.field σ r n%"Key", M.field σ r n%"Value"]
    members := M.elems σ 15
    registries }

abbrev gone : Val sorts := .enum n%"empty"

/-- spec 013 FR5 (§9.9.2, §9.9.3): the garbage is what only weak places refer to; the value for a key in a WeakMap is alive when the
key is. An object is not taken while something that is not chosen can still give it: 4 is the prototype of 11, and 11 is what the
WeakMap has for 4. So the two go together or not at all, and nothing that is in the [[KeptAlive]] List goes.

FR6: what another agent waits for is its own: whether it still uses 28 is not known here, and so 28 is not taken. -/
theorem collects_what_is_not_alive :
    garbage = some [.obj 4, .obj 11, .obj 19, .obj 26] ∧
    [[], [4], [11], [2, 10], [28]].all (fun chosen => after chosen = some
      { targets := [.obj 2, .obj 4, .obj 10, .obj 11, .obj 4, .obj 19, .obj 26, .obj 28], entries := [.obj 2, .obj 10, .obj 4, .obj 11]
        members := [.obj 2, .obj 4], registries := [] }) = true ∧
    after [19, 4] = some
      { targets := [.obj 2, .obj 4, .obj 10, .obj 11, .obj 4, gone, .obj 26, .obj 28], entries := [.obj 2, .obj 10, .obj 4, .obj 11]
        members := [.obj 2, .obj 4], registries := [] } ∧
    after [4, 11, 26] = some
      { targets := [.obj 2, gone, .obj 10, gone, gone, .obj 19, gone, .obj 28], entries := [.obj 2, .obj 10, gone, gone]
        members := [.obj 2, gone], registries := [16] } := by
  decide +kernel

/-- What a collection has to do with what is chosen: after it nothing that a program can get to holds it weakly, but for what can be reached through something that is held weakly and not chosen. -/
def Takes (f : (home : Name) → M.Store → (roots : List Ref) → List (Value M) → Option (List Ref × M.Store)) : Prop :=
  ∀ home σ roots chosen registries σ', f home σ roots chosen = some (registries, σ') → ∀ v ∈ chosen,
    (∀ o ∈ v.refs, ¬Garbage.Staying home σ roots (Garbage.NotChosen chosen) o) →
    ∀ r, Garbage.Staying home σ roots (Garbage.NotChosen chosen) r → v ∉ Garbage.held σ' r

/-- spec 013 FR5 (§9.9.3): a collection takes what was chosen. -/
theorem collections_take : Takes Garbage.collect := fun _ _ _ _ _ _ h _ hv hn _ hr => Garbage.collect_takes h hv hn hr

/-! ## What a program can still get to

`rx` and `ry` are WeakRefs to `x` and `y`. `y` holds `z` weakly, and `z` has `x`:

```js
const x = {}, z = { x }, y = { w: new WeakRef(z) };
rx = new WeakRef(x); ry = new WeakRef(y);
```

When nothing else has the three, and `x` alone is chosen, `ry.deref().w.deref().x` is `x`. So it stays. -/

/-- A store with these Records, each with its fields and elements, at the addresses 0, 1, 2, …. -/
def storeOf (records : List (List (Name × Value M) × List (Value M))) : M.Store :=
  records.foldl (fun σ (fields, elems) => match M.alloc σ n%"Record" fields with | (r, σ) => M.setElems σ r elems) M.empty

/-- The agent (0), `rx` (2), `ry` (3), `y` (4), what it holds `z` with (5), `z` (6) and `x` (7). -/
def chained (holder : List (Name × Value M)) : M.Store := storeOf
  [([(n%"KeptAlive", .list 1)], []), ([], []), ([(n%"WeakRefTarget", .obj 7)], []), ([(n%"WeakRefTarget", .obj 4)], []), ([(n%"w", .record 5)], []), (holder, []),
    ([(n%"x", .obj 7)], []), ([], []), ([], [.record 9]), ([(n%"WeakRefTarget", .obj 6), (n%"HeldValue", .undefined)], []), ([], [.obj 6]),
    ([], [.record 12]), ([(n%"Key", .obj 6), (n%"Value", .undefined)], [])]

/-- A WeakRef to `z`, a FinalizationRegistry with a cell about it, a WeakSet and a WeakMap with it. -/
def holders : List (List (Name × Value M)) := [[(n%"WeakRefTarget", .obj 6)], [(n%"Cells", .list 8)], [(n%"WeakSetData", .list 10)], [(n%"WeakMapData", .list 11)]]

/-- What `rx` and `ry` have after a collection that is given some of the objects. -/
def left (σ : M.Store) (chosen : List Ref) : Option (List (Val sorts)) :=
  (Garbage.collect n%"first" σ [0, 2, 3] (chosen.map .obj)).map fun (_, σ) => [M.field σ 2 n%"WeakRefTarget", M.field σ 3 n%"WeakRefTarget"]

/-- What is offered then to who chooses. -/
def offered (σ : M.Store) : Option (List (Val sorts)) := Garbage.garbage n%"first" σ [0, 2, 3]

/-- spec 013 FR5 (§9.9.2, §9.9.3): `x` is not taken alone, whatever `y` holds `z` with, since an execution that is oblivious to `x` gets to it. It is taken with `y`, or with `z`, where nobody can
get to it any more. And all three are offered to who chooses, though only `y` leads to what holds `z`. -/
theorem takes_what_nobody_gets_to : ∀ h ∈ holders, offered (chained h) = some [.obj 7, .obj 4, .obj 6] ∧
    left (chained h) [7] = some [.obj 7, .obj 4] ∧ left (chained h) [7, 4] = some [gone, gone] ∧ left (chained h) [7, 6] = some [gone, .obj 4] := by
  decide +kernel

/-- The agent (0), a WeakRef (2) to `x` (3), which alone has a FinalizationRegistry (4) with a cell (6) about `y` (7). The callback gets `x`. -/
def callingBack : M.Store := storeOf
  [([(n%"KeptAlive", .list 1)], []), ([], []), ([(n%"WeakRefTarget", .obj 3)], []), ([(n%"registry", .obj 4)], []), ([(n%"Cells", .list 5)], []), ([], [.record 6]),
    ([(n%"WeakRefTarget", .obj 7), (n%"HeldValue", .obj 3)], []), ([], [])]

/-- spec 013 FR5 (§9.9.3, step 1.b.ii): a collection of `y` alone asks for the callback, which gets `x`, though only a WeakRef leads to the registry. One of `x` takes that and asks for nothing. All
three engines do both (`docs/spec-issues/a-registry-that-is-not-live.md`). -/
theorem calls_back_or_takes : ((Garbage.collect n%"first" callingBack [0, 2] [.obj 7]).map fun (registries, σ) => (registries, (M.field σ 2 n%"WeakRefTarget" : Val sorts))) = some ([4], .obj 3) ∧
    ((Garbage.collect n%"first" callingBack [0, 2] [.obj 3]).map fun (registries, σ) => (registries, (M.field σ 2 n%"WeakRefTarget" : Val sorts))) = some ([], gone) := by
  decide +kernel

/-- What a collection may take: nothing that can be reached through something which is held weakly and stays. -/
def TakesOnly (f : (home : Name) → M.Store → (roots : List Ref) → List (Value M) → Option (Garbage.Taking M)) : Prop :=
  ∀ home σ roots chosen t, f home σ roots chosen = some t → ∀ v, t.isTaken v = true → ∀ o ∈ v.refs, ¬Garbage.Staying home σ roots (Garbage.NotChosen chosen) o

/-- spec 013 FR5 (§9.9.3): collections take nothing else. -/
theorem collections_take_only : TakesOnly Garbage.together := fun _ _ _ _ _ h v hv => ((Garbage.together_spec h).1 v hv).2

/-- A collection that goes one step: from what something alive holds weakly and that is not chosen it follows nothing that is held weakly. -/
def oneStep (home : Name) (σ : M.Store) (roots : List Ref) (chosen : List (Value M)) : Option (Garbage.Taking M) :=
  (Garbage.reached home σ roots).bind fun F =>
    let asked := Garbage.Marks.addAll (Val.refsOfList chosen) (.new σ)
    (Garbage.reached home σ (Val.addRefsOfList ((Garbage.others (F.holders.reverse.flatMap (Garbage.held σ)) F.marks).filter fun v => !asked.hasAny v) roots)).map fun F =>
      { holders := F.holders.reverse, isTaken := fun v => asked.hasAny v && !F.marks.hasAny v }

/-- spec 005 FR13, spec 013 FR5: `TakesOnly` refuses a collection that goes one step: it takes `x`, and `ry.deref().w.deref().x` is still there. -/
theorem not_takes_only : ¬ TakesOnly oneStep := by
  intro h
  let σ := chained [(n%"WeakRefTarget", .obj 6)]
  have ho : (oneStep n%"first" σ [0, 2, 3] [.obj 7]).isSome = true ∧ ((oneStep n%"first" σ [0, 2, 3] [.obj 7]).map fun t => t.isTaken (.obj 7)) = some true := by decide +kernel
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 ho.1
  have taken : t.isTaken (.obj 7) = true := by have := ho.2; rw [ht] at this; exact Option.some.inj this
  have none_ {v : Ref} (hv : v ≠ 7) : Garbage.NotChosen (M := M) [.obj 7] (.obj v) := fun o ho hc => by
    rw [List.mem_singleton.1 ho] at hc; exact hv (List.mem_singleton.1 hc)

  have here : ∀ r ∈ ([4, 6] : List Ref), Garbage.isForeign n%"first" σ r = false := by decide +kernel
  have y : Garbage.Staying n%"first" σ [0, 2, 3] (Garbage.NotChosen [.obj 7]) 4 :=
    .weak (r := 3) (v := .obj 4) (.root (by decide)) (by decide +kernel) (none_ (by decide)) (.head _)
  have w : Garbage.Staying n%"first" σ [0, 2, 3] (Garbage.NotChosen [.obj 7]) 5 :=
    .keeps y ⟨here 4 (by decide), Garbage.refers_of_field (f := n%"w") (by decide) (by decide +kernel)⟩
  have z : Garbage.Staying n%"first" σ [0, 2, 3] (Garbage.NotChosen [.obj 7]) 6 := .weak (v := .obj 6) w (by decide +kernel) (none_ (by decide)) (.head _)
  exact h _ _ _ _ _ ht _ taken 7 (.head _) (.keeps z ⟨here 6 (by decide), Garbage.refers_of_field (f := n%"x") (by decide) (by decide +kernel)⟩)

/-- A WeakRef (0) whose target (1) nothing else refers to. -/
def aWeakRef : M.Store := match M.alloc M.empty n%"Object" [(n%"WeakRefTarget", .obj 1)] with | (_, σ) => (M.alloc σ n%"Object" []).2

/-- spec 005 FR13, spec 013 FR5: `Takes` refuses a collection that takes nothing. `together_spec` and `collect_spec` say only what may go, so they hold for that one as well. -/
theorem not_takes : ¬ Takes fun home σ roots _ => Garbage.collect home σ roots [] := by
  intro h
  have hc : (Garbage.collect 0 aWeakRef [0] []).isSome = true ∧ ((Garbage.collect 0 aWeakRef [0] []).map fun c => M.field c.2 0 n%"WeakRefTarget") = some (.obj 1) := by decide +kernel
  obtain ⟨⟨registries, σ'⟩, hc'⟩ := Option.isSome_iff_exists.1 hc.1
  rw [hc'] at hc
  have hd : (Garbage.reached 0 aWeakRef [0]).isSome = true ∧ ((Garbage.reached 0 aWeakRef [0]).map fun F => F.marks.has 1) = some false := by decide +kernel
  obtain ⟨F, hF⟩ := Option.isSome_iff_exists.1 hd.1
  rw [hF] at hd
  have held_one : ∀ r w, w ∈ Garbage.held aWeakRef r → w = .obj 1 := by
    intro r w hw
    match r with
    | 0 => have : Garbage.held aWeakRef 0 = [.obj 1] := by decide +kernel
           rw [this] at hw; exact List.mem_singleton.1 hw
    | 1 => have : Garbage.held aWeakRef 1 = [] := by decide +kernel
           rw [this] at hw; cases hw
    | r + 2 =>
      have hk : M.kind aWeakRef (r + 2) = none := by
        have hc : Store.cell? aWeakRef (r + 2) = none := Memory.get?_none _ (Nat.le_add_left 2 r)
        show Store.kind aWeakRef (r + 2) = none
        unfold Store.kind
        rw [hc]
      have hh := Garbage.isHolder_of_held hw
      unfold Garbage.isHolder at hh
      rw [show M.fields aWeakRef (r + 2) = [] from congrArg Contents.fields (M.laws.contents_none _ _ hk)] at hh
      cases hh
  refine h 0 aWeakRef [0] [.obj 1] registries σ' hc' (.obj 1) (.head _) (fun o ho ha => ?_) 0 (.root (.head _)) ?_
  · rw [show o = 1 from List.mem_singleton.1 ho] at ha
    have hf : F.marks.has 1 = false := Option.some.inj hd.2
    have ha := ha.mono (stays' := fun _ => False) fun r v hv hn => hn 1 (held_one r v hv ▸ .head _) (.head _)
    rw [(Garbage.reached_iff hF 1).2 ((Garbage.staying_none fun _ h => h).1 ha)] at hf; cases hf
  · have hf : M.field σ' 0 n%"WeakRefTarget" = .obj 1 := Option.some.inj hc.2
    exact List.mem_filter.2 ⟨List.mem_append_left _ (hf ▸ .head _), rfl⟩

/-! ## The search -/

/-- What a search has to find: exactly what is alive. -/
def Finds (f : (home : Name) → M.Store → (roots : List Ref) → Option (Garbage.Found M)) : Prop :=
  ∀ home σ roots F, f home σ roots = some F → ∀ r, F.marks.has r = true ↔ Garbage.Alive home σ roots r

/-- spec 013 FR5 (§9.9.2): the search finds what is alive, and nothing else. -/
theorem search_finds : Finds Garbage.reached := fun _ _ _ _ h r => Garbage.reached_iff h r

/-- A WeakMap and the chain of its keys: the value for each of the `n` keys is the next one. 0 is the map, the entries are at 2 and after that,
the one of the last key first, and the keys come after them. -/
def chain (n : Nat) : M.Store :=
  let entry (i : Nat) : List (Name × Val sorts) × List (Val sorts) :=
    ([(n%"Key", .obj (2 * n + 1 - i)), (n%"Value", .obj (2 * n + 2 - i))], [])
  let map : List (List (Name × Val sorts) × List (Val sorts)) :=
    [([(n%"WeakMapData", .list 1)], []), ([], (List.range n).map fun i => .record (i + 2))]
  (map ++ (List.range n).map entry ++ List.replicate (n + 1) ([], [])).foldl (fun σ (fields, elems) =>
    match M.alloc σ n%"Record" fields with | (r, σ) => M.setElems σ r elems) M.empty

/-- spec 013 FR5 (§9.9.2): each value of a chain is alive because the one before is, also when the entries come in the other order, and
nothing of the chain is when its first key isn't. The search follows one reference for the map and one for each object of the chain, 42 for
40 entries, so it doesn't go through the entries again for each key. -/
theorem chains_take_one_search :
    Garbage.garbage 0 (chain 40) [0, 42] = some [] ∧ Garbage.garbage 0 (chain 40) [42] = some [] ∧
    Garbage.garbage 0 (chain 40) [0] = some ((List.range 40).map fun i => .obj (42 + i)) ∧
    (Garbage.search 0 (chain 40) (fun _ => false) 42 [0, 42] { marks := .new (chain 40) }).isSome = true ∧
    (Garbage.search 0 (chain 40) (fun _ => false) 41 [0, 42] { marks := .new (chain 40) }).isNone = true := by
  decide +kernel

/-- A search for which a WeakMap holds the values of all its entries, as a Map does. -/
def holdsStrongly (home : Name) (σ : M.Store) (roots : List Ref) : Option (Garbage.Found M) :=
  Garbage.reached home σ (roots ++ roots.flatMap fun r => (Garbage.pairsOf σ r).flatMap fun p => p.2.refs)

/-- A search that asks about an entry only once, when it finds the WeakMap: a key that is found after that brings nothing. -/
def asksOnce (home : Name) (σ : M.Store) (roots : List Ref) : Option (Garbage.Found M) :=
  (Garbage.reached home σ roots).map fun F => { F with marks := (roots.foldl Garbage.Marks.add (.new σ)) }

/-- spec 005 FR13, spec 013 FR5: `Finds` refuses a WeakMap that holds its values strongly, and a search that asks about each entry once. -/
theorem not_finds : ¬ Finds holdsStrongly ∧ ¬ Finds asksOnce := by
  have entry : ∀ {i}, i ∈ [2, 3] → i ∈ Garbage.entriesOf (chain 2) 0 := by decide +kernel
  constructor
  · intro h
    -- 6 is the value for 5, and 5 is not alive
    have found : ∃ F, holdsStrongly 0 (chain 2) [0] = some F ∧ F.marks.has 6 = true := by
      refine ⟨_, (Option.some_get (x := holdsStrongly 0 (chain 2) [0]) (by decide +kernel)).symm, by decide +kernel⟩
    obtain ⟨F, hF, h6⟩ := found
    have alive := (h _ _ _ _ hF 6).1 h6
    have right : ∃ F, Garbage.reached 0 (chain 2) [0] = some F ∧ F.marks.has 6 = false :=
      ⟨_, (Option.some_get (x := Garbage.reached 0 (chain 2) [0]) (by decide +kernel)).symm, by decide +kernel⟩
    obtain ⟨G, hG, hn⟩ := right
    rw [(search_finds _ _ _ _ hG 6).2 alive] at hn
    cases hn
  · intro h
    have found : ∃ F, asksOnce 0 (chain 2) [0, 4] = some F ∧ F.marks.has 5 = false :=
      ⟨_, (Option.some_get (x := asksOnce 0 (chain 2) [0, 4]) (by decide +kernel)).symm, by decide +kernel⟩
    obtain ⟨F, hF, hn⟩ := found
    have alive : Garbage.Alive 0 (chain 2) [0, 4] 5 :=
      .value (map := 0) (p := 3) (k := 4) (.root (by decide)) (entry (by decide)) (by decide +kernel) (.root (by decide)) (by decide +kernel)
    rw [(h _ _ _ _ hF 5).2 alive] at hn
    cases hn

/-! ## WeakRefDeref -/

def program : Machine.Program :=
  lower { algs := .ofEntries (([Ecma.Gen.Es2026.«WeakRefDeref», Ecma.Gen.Es2026.«AddToKeptObjects»,
      Ecma.Gen.Es2026.«ClearKeptObjects»,
      { id := n%"HostEnqueueFinalizationRegistryCleanupJob", clause := n%"test", params := [{ name := n%"registry" }],
        body := .hostDefined },
      -- a Record that refers to a new symbol only weakly
      alg n%"NewWeakRef" [] [.return_ 1 (.record n%"WeakRef" [n%"WeakRefTarget"] [.prim .newSymbol [none_]])],
      -- 1 when the target is gone, and 2 when it is there
      alg n%"Ask" [n%"weakRef"] [
        .let_ 1 n%"target" (.call n%"WeakRefDeref" [var n%"weakRef"]),
        .if_ 2 (.is (var n%"target") none_) [.return_ 3 (num 1)] [], .return_ 4 (num 2)],
      alg n%"Main" [] [
        .let_ 1 n%"weakRef" (.call n%"NewWeakRef" []),
        .let_ 2 n%"a" (.call n%"Ask" [var n%"weakRef"]),
        .let_ 3 n%"b" (.call n%"Ask" [var n%"weakRef"]),
        .perform 4 (.call n%"ClearKeptObjects" []),
        .let_ 5 n%"c" (.call n%"Ask" [var n%"weakRef"]),
        .return_ 6 (.prim .add [.prim .add [.prim .mul [var n%"a", num 100], .prim .mul [var n%"b", num 10]], var n%"c"])],
      alg n%"Register" [] [
        .let_ 1 n%"weakRef" (.call n%"NewWeakRef" []),
        .let_ 2 n%"registry" (.record n%"FinalizationRegistry" [n%"Cells"] [.list [var n%"weakRef", var n%"weakRef"]]),
        .perform 3 (.call n%"#collectGarbage" [.lit (.bool true)]),
        .return_ 4 (num 0)]]).map fun (a : Alg) => (a.id, a)) } PrimTest.parser

/-- A host that has no references of its own, takes everything or nothing, and counts the jobs for registries. -/
def host : HostOps M where
  State := Nat
  Choice := Bool
  op := fun alg args _ σ jobs => match args with
    | [.bool _] => match M.alloc σ n%"List" [] with | (r, σ) => .value (.list r) σ jobs
    | [.list r] => .choose fun all => match all, M.alloc σ n%"List" [] with
      | true, _ => some (.list r, σ, jobs)
      | false, (nothing, σ) => some (.list nothing, σ, jobs)
    | [.obj _] => .value (.enum n%"unused") σ (jobs + 1)
    | _ => .stop (.unsupported alg)

/-- What an algorithm returns, and how many jobs there are for registries then. -/
def result (main : Name) (choices : List Bool) : Option (Val sorts × Nat) :=
  match start program host main [] (0 : Nat) with
  | .error _ => none
  | .ok c => match run 1000 program host c choices with
    | .done v c _ => some (v, c.host)
    | _ => none

/-- spec 013 FR5 (§9.9.1): whether a WeakRef still has its target is a choice each time that it is asked, but not between the first
time that it gave it and the end of the job: then it gives it again. Once the target is gone it is gone. -/
theorem deref_asks_for_a_choice :
    [[false, false, false], [false, false, true], [false, true, false], [false, true, true], [true, false, false], [true, true, true]].map
      (fun choices => (result n%"Main" choices).map (·.1)) =
    [222, 221, 222, 221, 111, 111].map fun n => some (.math (.int n)) := by
  decide +kernel

/-- spec 013 FR5 (§9.9.3): a FinalizationRegistry gets one job when cells of it lose their targets, and none when nothing is taken. -/
theorem one_job_for_a_registry :
    (result n%"Register" [true]).map (·.2) = some 1 ∧ (result n%"Register" [false]).map (·.2) = some 0 := by
  decide +kernel

/-! ## FinalizationRegistry.prototype.register -/

/-- Calls `register` on a new object with a slot, and gives how many cells there are then: the call throws when the slot is not
[[Cells]]. -/
def registerOn (id slot : Name) : Alg := alg id [] [
  .let_ 1 n%"registry" (.prim .newObject [.list [.lit (.field slot)]]),
  .set 2 (.field (var n%"registry") slot) (.list []),
  .let_ 3 n%"F" (.prim .newBuiltinFunction [.lit (.algorithm n%"%FinalizationRegistry.prototype.register%"), .list []]),
  .perform 4 (.prim .evaluateBuiltin [var n%"F", var n%"registry", .list [var n%"registry", none_], none_]),
  .return_ 5 (.prim .listLength [.field (var n%"registry") slot])]

def registering : Machine.Program :=
  lower { algs := .ofEntries (([Ecma.Gen.Es2026.«%FinalizationRegistry.prototype.register%», Ecma.Gen.Es2026.«RequireInternalSlot»,
      Ecma.Gen.Es2026.«CanBeHeldWeakly», Ecma.Gen.Es2026.«SameValue», Ecma.Gen.Es2026.«SameType»,
      Ecma.Gen.Es2026.«SameValueNonNumber», Ecma.Gen.Es2026.«ThrowCompletion»,
      registerOn n%"Register" n%"Cells", registerOn n%"NoRegistry" n%"MapData"]).map fun (a : Alg) => (a.id, a)) } PrimTest.parser

/-- A host that counts how often it is told that something is registered; `knows` says whether it has the operation at all. -/
def told (knows : Bool) : HostOps M where
  State := Nat
  Choice := Bool
  op := fun alg args _ σ calls => match knows, args with
    | true, [] => .value (.enum n%"unused") σ (calls + 1)
    | _, _ => .stop (.unsupported alg)

/-- How a run ends: what it returns, or why it stops; and how often the host was told. -/
def registered (knows : Bool) (main : Name) : Option ((Val sorts ⊕ Stop) × Nat) :=
  match start registering (told knows) main [] (0 : Nat) with
  | .error _ => none
  | .ok c => match run 1000 registering (told knows) c [] with
    | .done v c _ => some (.inl v, c.host)
    | .stop why c _ => some (.inr why, c.host)
    | _ => none

/-- spec 013 FR5: `register` tells the environment, once and before it checks anything: also when *this* is no FinalizationRegistry and
the call throws. (The run ends there, since this program has no errors.) An environment that does not know the operation stops the run:
it can not miss that a callback may run. -/
theorem register_tells_the_environment :
    registered true n%"Register" = some (.inl (.math (.int 1)), 1) ∧
    registered true n%"NoRegistry" = some (.inr (.unsupported n%"TypeError"), 1) ∧
    registered false n%"Register" = some (.inr (.unsupported n%"#registersForCleanup"), 0) := by
  decide +kernel

end EcmaEngine.GarbageTest
