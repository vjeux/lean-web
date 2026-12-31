import Ecma.Machine.Goes

/-!
# When two answers say the same

What is known without the steps (`Ecma.Machine.Shortcut.answer`) is a value and a store, and so is what the steps return. The two need not be equal: a step that makes a Record takes a new
address for it, and a function that does without the Record gives the address to something else. "Each value with identity is unique and therefore only equal to itself" (§5.2.8): no step can tell
which address a value has, only whether two of them are the same one. So they say the same when a relation `R` between addresses makes one of the other (`SaySame`):
- what was there when the algorithm was called is related to itself;
- an address is related to one address at most, in both directions;
- where related addresses are, there is the same, but that it has the related addresses in it (`Contents.Same`);
- and the two values are the same in that sense, too (`Val.Same`).

What isn't related, on either side, is nobody's: nothing that was there leads to it, nor does the value (`SaySame.nobody`).

## What is to be shown for a new shortcut

An answer that makes nothing has it short: `SaySame.unchanged` when nothing changes, `SaySame.alone` when the value has no address in it either, `SaySame.changed` when one place changes,
`SaySame.same` when several do. A single new Record or List has `SaySame.record` and `SaySame.list`, and an answer that does to the store exactly what the steps do has `SaySame.exactly`.

For everything else there is `Agree R τ τ'`: `τ` is the store of the function so far, `τ'` that of the steps so far.
1. It begins with `Agree.start`: both are the store of the call, and all that is in it is related to itself.
2. What is made is a list of new things, each with its address and what is there (`News`). The function has such a list, and the steps have one in which the same things stand in the same order;
   what else they have made for themselves (a Property Descriptor, a List of arguments) needs no place in it (`News.aside`). In what order each of them has made its things, and what changed
   there on the way, is no matter: the list says what there is in the end (`News.add`, `News.change`, `News.these`).
3. `Agree.news` relates the two lists, thing by thing. What has to be shown is that each two of them have the same in them *under the new relation*, so a new object can be in a slot of
   another one that stands before it or behind it, and the two in slots of each other. Values that were the same before are so still (`Val.Same.mono`).
4. What both change at related addresses by the same operation with related values stays related: `Agree.setField`, `Agree.setProp`, `Agree.setBinding`, `Agree.setElems`, `Agree.push`.
   What the steps change where nothing is related to it is no matter either (`Agree.apart`).
5. It ends with `Agree.say`: the two values are the same under the relation, so the answers say the same.
-/

namespace EcmaEngine.ShortcutCorrect

open Ecma Ecma.Machine

variable {M : Model} {σ σ' σ'' τ τ' : M.Store}

/-! ## Lists in pairs -/

/-- Two lists are as long as each other, and what stands at the same place in both is so related. -/
inductive Pairs {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : Pairs R [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} (head : R a b) (tail : Pairs R as bs) : Pairs R (a :: as) (b :: bs)

namespace Pairs
variable {α β γ δ : Type} {R R' : α → β → Prop}

theorem mono (h : ∀ a b, R a b → R' a b) : ∀ {as : List α} {bs : List β}, Pairs R as bs → Pairs R' as bs
  | _, _, .nil => .nil
  | _, _, .cons head tail => .cons (h _ _ head) (tail.mono h)

theorem refl {R : α → α → Prop} : ∀ {as : List α}, (∀ a ∈ as, R a a) → Pairs R as as
  | [], _ => .nil
  | _ :: _, h => .cons (h _ (.head _)) (refl fun a ha => h a (.tail _ ha))

theorem append : ∀ {as : List α} {bs : List β} {as' : List α} {bs' : List β}, Pairs R as bs → Pairs R as' bs' → Pairs R (as ++ as') (bs ++ bs')
  | _, _, _, _, .nil, h => h
  | _, _, _, _, .cons head tail, h => .cons head (tail.append h)

theorem length : ∀ {as : List α} {bs : List β}, Pairs R as bs → as.length = bs.length
  | _, _, .nil => rfl
  | _, _, .cons _ tail => congrArg (· + 1) tail.length

/-- The parts of two lists whose first ones are as long as each other. -/
theorem parts : ∀ {as : List α} {bs : List β} {as' : List α} {bs' : List β}, as.length = bs.length → Pairs R (as ++ as') (bs ++ bs') → Pairs R as bs ∧ Pairs R as' bs'
  | [], [], _, _, _, h => ⟨.nil, h⟩
  | _ :: _, _ :: _, _, _, e, .cons head tail => have h := parts (Nat.succ.inj e) tail; ⟨.cons head h.1, h.2⟩

theorem map {f : α → γ} {g : β → δ} {S : γ → δ → Prop} (h : ∀ a b, R a b → S (f a) (g b)) : ∀ {as : List α} {bs : List β}, Pairs R as bs → Pairs S (as.map f) (bs.map g)
  | _, _, .nil => .nil
  | _, _, .cons head tail => .cons (h _ _ head) (tail.map h)

/-- What is in the second list has something in the first one that it is related to. -/
theorem of_mem : ∀ {as : List α} {bs : List β} {b : β}, Pairs R as bs → b ∈ bs → ∃ a ∈ as, R a b
  | _, _, _, .cons head tail, h => by
    cases h with
    | head => exact ⟨_, .head _, head⟩
    | tail _ h => obtain ⟨a, ha, hr⟩ := tail.of_mem h; exact ⟨a, .tail _ ha, hr⟩

theorem eq_of : ∀ {as bs : List α}, Pairs Eq as bs → as = bs
  | _, _, .nil => rfl
  | _, _, .cons head tail => by rw [head, tail.eq_of]

end Pairs

/-! ## Values that are the same but for the addresses in them -/

mutual
/-- A value without its addresses: with 0 for each. -/
def blank {S : Sorts} : Val S → Val S
  | .sym _ => .sym 0
  | .obj _ => .obj 0
  | .list _ => .list 0
  | .record _ => .record 0
  | .node _ n => .node 0 n
  | .completion t v w => .completion t (blank v) (blank w)
  | .closure a vs => .closure a (blankAll vs)
  | .rest vs => .rest (blankAll vs)
  | .prop _ k => .prop 0 (blank k)
  | v => v
/-- The same for some values. -/
def blankAll {S : Sorts} : List (Val S) → List (Val S)
  | [] => []
  | v :: vs => blank v :: blankAll vs
end

/-- Two values are the same but for the addresses in them, and those that stand at the same place are related. -/
structure _root_.Ecma.Val.Same {S : Sorts} (R : Ref → Ref → Prop) (v w : Val S) : Prop where
  blank : blank v = blank w
  refs : Pairs R v.refs w.refs

section
variable {S : Sorts} {R R' : Ref → Ref → Prop} {v w v' w' : Val S}

theorem _root_.Ecma.Val.Same.mono (h : v.Same R w) (hr : ∀ s t, R s t → R' s t) : v.Same R' w := ⟨h.blank, h.refs.mono hr⟩

theorem _root_.Ecma.Val.Same.refl (h : ∀ s ∈ v.refs, R s s) : v.Same R v := ⟨rfl, .refl h⟩

/-- A value that has no address in it is the same as itself, whatever is related. -/
theorem _root_.Ecma.Val.Same.plain (h : v.refs = []) : v.Same R v := .refl fun s hs => by rw [h] at hs; exact absurd hs List.not_mem_nil

theorem same_obj {r r' : Ref} (h : R r r') : (Val.obj r : Val S).Same R (.obj r') := ⟨rfl, .cons h .nil⟩
theorem same_list {r r' : Ref} (h : R r r') : (Val.list r : Val S).Same R (.list r') := ⟨rfl, .cons h .nil⟩
theorem same_record {r r' : Ref} (h : R r r') : (Val.record r : Val S).Same R (.record r') := ⟨rfl, .cons h .nil⟩
theorem same_sym {r r' : Ref} (h : R r r') : (Val.sym r : Val S).Same R (.sym r') := ⟨rfl, .cons h .nil⟩

theorem refs_completion (t : Name) (v w : Val S) : (Val.completion t v w).refs = v.refs ++ w.refs := by
  show Val.addRefs v (Val.addRefs w []) = _; rw [Val.addRefs_eq]; rfl

theorem refsOfList_cons (v : Val S) (vs : List (Val S)) : Val.refsOfList (v :: vs) = Val.refsOfList vs ++ v.refs := by
  show Val.addRefsOfList vs (Val.addRefs v []) = _; rw [Val.addRefsOfList_eq]; rfl

theorem same_completion {t : Name} (h : v.Same R w) (h' : v'.Same R w') : (Val.completion t v v').Same R (.completion t w w') :=
  ⟨by simp only [ShortcutCorrect.blank]; rw [h.blank, h'.blank], by rw [refs_completion, refs_completion]; exact h.refs.append h'.refs⟩

/-- A normal completion. -/
theorem same_normal (h : v.Same R w) : (Val.normal v).Same R (.normal w) := same_completion h (.plain rfl)

theorem same_all : ∀ {vs ws : List (Val S)}, Pairs (Val.Same R) vs ws → blankAll vs = blankAll ws ∧ Pairs R (Val.refsOfList vs) (Val.refsOfList ws)
  | _, _, .nil => ⟨rfl, .nil⟩
  | _, _, .cons head tail => by
    have h := same_all tail
    refine ⟨by simp only [blankAll]; rw [head.blank, h.1], ?_⟩
    rw [refsOfList_cons, refsOfList_cons]
    exact h.2.append head.refs

/-- An Abstract Closure, by what it has captured. -/
theorem same_closure {a : AlgId} {vs ws : List (Val S)} (h : Pairs (Val.Same R) vs ws) : (Val.closure a vs).Same R (.closure a ws) :=
  ⟨by simp only [ShortcutCorrect.blank]; rw [(same_all h).1], (same_all h).2⟩

mutual
/-- As many addresses are in two values that are the same but for them. -/
theorem refs_length : ∀ {v w : Val S}, blank v = blank w → v.refs.length = w.refs.length
  | .completion _ v v', w, h => by
    cases w <;> simp only [blank, reduceCtorEq, Val.completion.injEq] at h
    rw [refs_completion, refs_completion, List.length_append, List.length_append, refs_length h.2.1, refs_length h.2.2]
  | .closure _ vs, w, h => by
    cases w <;> simp only [blank, reduceCtorEq, Val.closure.injEq] at h
    exact refsOfList_length h.2
  | .rest vs, w, h => by
    cases w <;> simp only [blank, reduceCtorEq, Val.rest.injEq] at h
    exact refsOfList_length h
  | .prop _ k, w, h => by
    cases w <;> simp only [blank, reduceCtorEq, Val.prop.injEq] at h
    exact congrArg (· + 1) (refs_length h.2)
  | .sym _, w, h | .obj _, w, h | .list _, w, h | .record _, w, h | .node _ _, w, h => by cases w <;> simp only [blank, reduceCtorEq] at h <;> rfl
  | .undefined, w, h | .null, w, h | .bool _, w, h | .str _, w, h | .num _, w, h | .big _, w, h | .math _, w, h | .enum _, w, h | .alg _, w, h | .text _, w, h | .real _, w, h
  | .charSet _, w, h | .interval _ _ _, w, h | .absent, w, h => by cases w <;> simp only [blank, reduceCtorEq] at h <;> rfl
theorem refsOfList_length : ∀ {vs ws : List (Val S)}, blankAll vs = blankAll ws → (Val.refsOfList vs).length = (Val.refsOfList ws).length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp only [blankAll, reduceCtorEq] at h
  | _ :: _, [], h => by simp only [blankAll, reduceCtorEq] at h
  | v :: vs, w :: ws, h => by
    simp only [blankAll, List.cons.injEq] at h
    rw [refsOfList_cons, refsOfList_cons, List.length_append, List.length_append, refsOfList_length h.2, refs_length h.1]
end

mutual
/-- Two values with the same addresses at the same places, and the same but for them, are the same one. -/
theorem eq_of_blank : ∀ {v w : Val S}, blank v = blank w → v.refs = w.refs → v = w
  | .completion _ v v', w, h, e => by
    cases w <;> simp only [blank, reduceCtorEq, Val.completion.injEq] at h
    rw [refs_completion, refs_completion] at e
    have e := List.append_inj e (refs_length h.2.1)
    rw [h.1, eq_of_blank h.2.1 e.1, eq_of_blank h.2.2 e.2]
  | .closure _ vs, w, h, e => by
    cases w <;> simp only [blank, reduceCtorEq, Val.closure.injEq] at h
    rw [h.1, eq_of_blankAll h.2 e]
  | .rest vs, w, h, e => by
    cases w <;> simp only [blank, reduceCtorEq, Val.rest.injEq] at h
    rw [eq_of_blankAll h e]
  | .prop o k, w, h, e => by
    cases w <;> simp only [blank, reduceCtorEq, Val.prop.injEq] at h
    rename_i o' k'
    have e : o :: k.refs = o' :: k'.refs := e
    rw [(List.cons.inj e).1, eq_of_blank h.2 (List.cons.inj e).2]
  | .sym _, w, h, e | .obj _, w, h, e | .list _, w, h, e | .record _, w, h, e => by
    cases w <;> simp only [blank, reduceCtorEq] at h <;> rw [(List.cons.inj e).1]
  | .node r _, w, h, e => by
    cases w <;> simp only [blank, reduceCtorEq, Val.node.injEq] at h
    rename_i r' n'
    have e : [r] = [r'] := e
    rw [(List.cons.inj e).1, h.2]
  | .undefined, w, h, _ | .null, w, h, _ | .bool _, w, h, _ | .str _, w, h, _ | .num _, w, h, _ | .big _, w, h, _ | .math _, w, h, _ | .enum _, w, h, _ | .alg _, w, h, _
  | .text _, w, h, _ | .real _, w, h, _ | .charSet _, w, h, _ | .interval _ _ _, w, h, _ | .absent, w, h, _ => by
    cases w <;> simp only [blank, reduceCtorEq] at h <;> first | rfl | exact h
theorem eq_of_blankAll : ∀ {vs ws : List (Val S)}, blankAll vs = blankAll ws → Val.refsOfList vs = Val.refsOfList ws → vs = ws
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp only [blankAll, reduceCtorEq] at h
  | _ :: _, [], h, _ => by simp only [blankAll, reduceCtorEq] at h
  | v :: vs, w :: ws, h, e => by
    simp only [blankAll, List.cons.injEq] at h
    rw [refsOfList_cons, refsOfList_cons] at e
    have e := List.append_inj e (refsOfList_length h.2)
    rw [eq_of_blank h.1 e.2, eq_of_blankAll h.2 e.1]
end

/-- The same addresses, the same value. -/
theorem _root_.Ecma.Val.Same.eq (h : v.Same Eq w) : v = w := eq_of_blank h.blank h.refs.eq_of

theorem blank_isAbsent : ∀ v : Val S, (blank v).isAbsent = v.isAbsent := fun v => by cases v <;> rfl

theorem _root_.Ecma.Val.Same.isAbsent (h : v.Same R w) : v.isAbsent = w.isAbsent := by rw [← blank_isAbsent, h.blank, blank_isAbsent]

end

/-! ## What there is at two addresses -/

/-- Two activations are the same but for the addresses in them. -/
inductive FrameSame {S : Sorts} (R : Ref → Ref → Prop) : Frame S → Frame S → Prop where
  | alg {a : AlgId} {pc dst : Nat} {L L' : Array (Val S)} (h : Pairs (Val.Same R) L.toList L'.toList) : FrameSame R (.alg a pc L dst) (.alg a pc L' dst)
  | resumed {c c' : Ref} {dst : Nat} (h : R c c') : FrameSame R (.resumed c dst) (.resumed c' dst)

/-- Two own properties are the same but for the addresses in them. -/
inductive PropertySame {S : Sorts} (R : Ref → Ref → Prop) : Property S → Property S → Prop where
  | data {v v' : LanguageValue S} {w e c : Bool} (h : v.val.Same R v'.val) : PropertySame R (.data v w e c) (.data v' w e c)
  | accessor {g g' s s' : LanguageValue S} {e c : Bool} (get : g.val.Same R g'.val) (set : s.val.Same R s'.val) : PropertySame R (.accessor g s e c) (.accessor g' s' e c)

/-- Two bindings are the same but for the addresses in them. -/
inductive BindingSame {S : Sorts} (R : Ref → Ref → Prop) : Binding S → Binding S → Prop where
  | direct {v v' : LanguageValue S} {m s d : Bool} (h : v.val.Same R v'.val) : BindingSame R (.direct v m s d) (.direct v' m s d)
  | uninitialized {m s d : Bool} : BindingSame R (.uninitialized m s d) (.uninitialized m s d)
  | indirect {m m' : Val S} {n : S.Str} (h : m.Same R m') : BindingSame R (.indirect m n) (.indirect m' n)

/-- Nothing on both sides, or two things that are so related. -/
inductive Both {α : Type} (R : α → α → Prop) : Option α → Option α → Prop where
  | none : Both R none none
  | some {a b : α} (h : R a b) : Both R (some a) (some b)

/-- What there is at two addresses is the same but for the addresses in it. The properties are said key by key: an object has none but those (`Laws.prop_isSome`). -/
structure _root_.Ecma.Contents.Same {S : Sorts} (R : Ref → Ref → Prop) (c c' : Contents S) : Prop where
  kind : c.kind = c'.kind
  fields : Pairs (fun p q => p.1 = q.1 ∧ p.2.Same R q.2) c.fields c'.fields
  elems : Pairs (Val.Same R) c.elems c'.elems
  props : Pairs (fun k k' : Key S => k.val.Same R k'.val ∧ Both (PropertySame R) (c.prop k) (c'.prop k')) c.propKeys c'.propKeys
  binding : ∀ n, Both (BindingSame R) (c.binding n) (c'.binding n)
  suspended : Pairs (FrameSame R) c.suspended c'.suspended

/-- What there is at an address refers to `s`. -/
inductive RefersTo {S : Sorts} (c : Contents S) (s : Ref) : Prop where
  | field {f : Name} {v : Val S} (h : (f, v) ∈ c.fields) (hs : s ∈ v.refs)
  | elem {v : Val S} (h : v ∈ c.elems) (hs : s ∈ v.refs)
  | prop {k : Key S} {p : Property S} (h : c.prop k = some p) (hs : s ∈ p.refs)
  | key {k : Key S} (h : k ∈ c.propKeys) (hs : s ∈ k.val.refs)
  | binding {n : S.Str} {b : Binding S} (h : c.binding n = some b) (hs : s ∈ b.refs)
  | frame {f : Frame S} (h : f ∈ c.suspended) (hs : s ∈ f.refs)

section
variable {S : Sorts} {R R' : Ref → Ref → Prop}

theorem Both.mono {α : Type} {Q Q' : α → α → Prop} (h : ∀ a b, Q a b → Q' a b) {a b : Option α} : Both Q a b → Both Q' a b
  | .none => .none
  | .some hq => .some (h _ _ hq)

/-- Something on the right has something on the left. -/
theorem Both.left {α : Type} {Q : α → α → Prop} {a : Option α} {b : α} (h : Both Q a (Option.some b)) : ∃ x, a = Option.some x ∧ Q x b := by
  generalize e : Option.some b = o at h
  cases h with
  | none => cases e
  | some h => cases e; exact ⟨_, rfl, h⟩

theorem Both.refl {α : Type} {Q : α → α → Prop} {a : Option α} (h : ∀ x, a = Option.some x → Q x x) : Both Q a a := by
  cases a with
  | none => exact .none
  | some x => exact .some (h x rfl)

theorem FrameSame.mono (hr : ∀ s t, R s t → R' s t) {f f' : Frame S} : FrameSame R f f' → FrameSame R' f f'
  | .alg h => .alg (h.mono fun _ _ h => h.mono hr)
  | .resumed h => .resumed (hr _ _ h)

theorem PropertySame.mono (hr : ∀ s t, R s t → R' s t) {p p' : Property S} : PropertySame R p p' → PropertySame R' p p'
  | .data h => .data (h.mono hr)
  | .accessor g s => .accessor (g.mono hr) (s.mono hr)

theorem BindingSame.mono (hr : ∀ s t, R s t → R' s t) {b b' : Binding S} : BindingSame R b b' → BindingSame R' b b'
  | .direct h => .direct (h.mono hr)
  | .uninitialized => .uninitialized
  | .indirect h => .indirect (h.mono hr)

/-- A larger relation keeps what is the same. -/
theorem _root_.Ecma.Contents.Same.mono {c c' : Contents S} (h : c.Same R c') (hr : ∀ s t, R s t → R' s t) : c.Same R' c' where
  kind := h.kind
  fields := h.fields.mono fun _ _ h => ⟨h.1, h.2.mono hr⟩
  elems := h.elems.mono fun _ _ h => h.mono hr
  props := h.props.mono fun _ _ h => ⟨h.1.mono hr, h.2.mono fun _ _ h => h.mono hr⟩
  binding n := (h.binding n).mono fun _ _ h => h.mono hr
  suspended := h.suspended.mono fun _ _ h => h.mono hr

theorem FrameSame.refl {f : Frame S} (h : ∀ s ∈ f.refs, R s s) : FrameSame R f f := by
  cases f with
  | alg a pc L dst => exact .alg (.refl fun v hv => .refl fun s hs => h s (Val.mem_refsOfList.2 ⟨v, hv, hs⟩))
  | resumed c dst => exact .resumed (h c (.head _))

theorem PropertySame.refl {p : Property S} (h : ∀ s ∈ p.refs, R s s) : PropertySame R p p := by
  cases p with
  | data v w e c => exact .data (.refl h)
  | accessor g s e c => exact .accessor (.refl fun t ht => h t (List.mem_append_left _ ht)) (.refl fun t ht => h t (List.mem_append_right _ ht))

theorem BindingSame.refl {b : Binding S} (h : ∀ s ∈ b.refs, R s s) : BindingSame R b b := by
  cases b with
  | direct v m s d => exact .direct (.refl h)
  | uninitialized m s d => exact .uninitialized
  | indirect m n => exact .indirect (.refl h)

/-- What refers to nothing but what is related to itself is the same as itself. -/
theorem _root_.Ecma.Contents.Same.refl {c : Contents S} (h : ∀ s, RefersTo c s → R s s) : c.Same R c where
  kind := rfl
  fields := .refl fun p hp => ⟨rfl, .refl fun s hs => h s (.field (f := p.1) (v := p.2) hp hs)⟩
  elems := .refl fun _ hv => .refl fun s hs => h s (.elem hv hs)
  props := .refl fun _ hk => ⟨.refl fun s hs => h s (.key hk hs), .refl fun _ hp => .refl fun s hs => h s (.prop hp hs)⟩
  binding _ := .refl fun _ hb => .refl fun s hs => h s (.binding hb hs)
  suspended := .refl fun _ hf => .refl fun s hs => h s (.frame hf hs)

/-- An address in the second one of two that are the same has one in the first that it is related to. -/
theorem _root_.Ecma.Val.Same.back {v w : Val S} (h : v.Same R w) {t : Ref} (ht : t ∈ w.refs) : ∃ s ∈ v.refs, R s t := h.refs.of_mem ht

theorem PropertySame.back {p p' : Property S} {t : Ref} (h : PropertySame R p p') (ht : t ∈ p'.refs) : ∃ s, R s t := by
  cases h with
  | data h => obtain ⟨s, _, hs⟩ := h.back ht; exact ⟨s, hs⟩
  | accessor g s =>
    rcases List.mem_append.1 ht with ht | ht
    · obtain ⟨s, _, hs⟩ := g.back ht; exact ⟨s, hs⟩
    · obtain ⟨s, _, hs⟩ := s.back ht; exact ⟨s, hs⟩

theorem BindingSame.back {b b' : Binding S} {t : Ref} (h : BindingSame R b b') (ht : t ∈ b'.refs) : ∃ s, R s t := by
  cases h with
  | direct h => obtain ⟨s, _, hs⟩ := h.back ht; exact ⟨s, hs⟩
  | uninitialized => exact absurd ht List.not_mem_nil
  | indirect h => obtain ⟨s, _, hs⟩ := h.back ht; exact ⟨s, hs⟩

theorem FrameSame.back {f f' : Frame S} {t : Ref} (h : FrameSame R f f') (ht : t ∈ f'.refs) : ∃ s, R s t := by
  cases h with
  | alg h =>
    obtain ⟨w, hw, ht⟩ := Val.mem_refsOfList.1 ht
    obtain ⟨v, _, h⟩ := h.of_mem hw
    obtain ⟨s, _, hs⟩ := h.back ht
    exact ⟨s, hs⟩
  | resumed h => rw [List.mem_singleton.1 ht]; exact ⟨_, h⟩

end

/-! ## What stays in the store -/

/-- There is something at an address. -/
abbrev There (σ : M.Store) (r : Ref) : Prop := M.contents σ r ≠ .none M.toSorts

/-- What was in the store is there still, and is the same. -/
def Keeps (σ σ' : M.Store) : Prop := ∀ r, M.contents σ r ≠ .none M.toSorts → M.contents σ' r = M.contents σ r

theorem Keeps.refl (σ : M.Store) : Keeps σ σ := fun _ _ => rfl

theorem Keeps.trans (h : Keeps σ σ') (h' : Keeps σ' σ'') : Keeps σ σ'' := fun r hr =>
  (h' r (by rw [h r hr]; exact hr)).trans (h r hr)

theorem Keeps.there (h : Keeps σ σ') {r : Ref} (hr : There σ r) : There σ' r := by show M.contents σ' r ≠ _; rw [h r hr]; exact hr

/-! ## Two stores that agree -/

/-- An address that is known when an algorithm is called with the values `vs` and the store `σ`: something is there, or something that is there refers to it, or an argument does. -/
inductive Known (σ : M.Store) (vs : List (Value M)) (s : Ref) : Prop where
  | there (h : M.contents σ s ≠ .none M.toSorts)
  | from_ {t : Ref} (h : RefersTo (M.contents σ t) s)
  | argument {v : Value M} (h : v ∈ vs) (hs : s ∈ v.refs)

/-- Nothing that is known when an algorithm is called leads to an address where nothing is. No law of a model says it: with a reference that leads nowhere, the next `alloc` may give just that address. -/
def Closed (σ : M.Store) (vs : List (Value M)) : Prop := ∀ s, Known σ vs s → M.contents σ s ≠ .none M.toSorts

/-- Two addresses are related, or they are the same one, which was known and leads nowhere. Where all that is known is in the store there is no such address (`orLost_closed`). -/
def orLost (σ : M.Store) (vs : List (Value M)) (R : Ref → Ref → Prop) (s t : Ref) : Prop := R s t ∨ s = t ∧ Known σ vs s ∧ M.contents σ s = .none M.toSorts

/-- What was there, and it is the same address on both sides. -/
def itself (σ : M.Store) (s t : Ref) : Prop := s = t ∧ There σ s

/-- The stores `τ` of the function and `τ'` of the steps, which began as `σ` when the algorithm was called with the values `vs`, are the same but for their addresses, as far as `R` goes. -/
structure Agree (σ : M.Store) (vs : List (Value M)) (R : Ref → Ref → Prop) (τ τ' : M.Store) : Prop where
  /-- What was there is related to itself. -/
  own : ∀ {s : Ref}, There σ s → R s s
  /-- Each address is related to one at most, in both directions. -/
  one : ∀ {s t t' : Ref}, R s t → R s t' → t = t'
  only : ∀ {s s' t : Ref}, R s t → R s' t → s = s'
  /-- Something is there. -/
  there : ∀ {s t : Ref}, R s t → There τ s ∧ There τ' t
  same : ∀ {s t : Ref}, R s t → (M.contents τ s).Same (orLost σ vs R) (M.contents τ' t)

section
variable {vs : List (Value M)} {R R' : Ref → Ref → Prop}

theorem there_of_kind {r : Ref} (h : M.kind σ r ≠ none) : There σ r := fun e => h (congrArg Contents.kind e)

/-- What is somewhere else than where the change is was there before it. -/
theorem there_before {r s : Ref} {c : Contents M.toSorts} (hc : M.Changed σ σ' r c) (ne : s ≠ r) (h : There σ' s) : There σ s := by
  have at_ := hc s
  rw [ite_eq_right ne] at at_
  exact fun e => h (at_.trans e)

theorem orLost.mono (hr : ∀ s t, R s t → R' s t) (s t : Ref) (h : orLost σ vs R s t) : orLost σ vs R' s t := h.imp (hr s t) id

theorem orLost_closed (closed : Closed σ vs) {s t : Ref} (h : orLost σ vs R s t) : R s t := h.resolve_right fun h => closed s h.2.1 h.2.2

/-- An address that was known is the same on both sides. -/
theorem orLost_known (own : ∀ {s : Ref}, There σ s → R s s) {s : Ref} (h : Known σ vs s) : orLost σ vs R s s := by
  by_cases e : M.contents σ s = .none M.toSorts
  · exact .inr ⟨rfl, h, e⟩
  · exact .inl (own e)

/-- A value that was known. -/
theorem Agree.known (h : Agree σ vs R τ τ') {v : Value M} (hv : ∀ s ∈ v.refs, Known σ vs s) : v.Same (orLost σ vs R) v := .refl fun s hs => orLost_known h.own (hv s hs)

/-- An argument of the call. -/
theorem Agree.argument (h : Agree σ vs R τ τ') {v : Value M} (hv : v ∈ vs) : v.Same (orLost σ vs R) v := h.known fun _ hs => .argument hv hs

/-- Nothing was there where one of two new things is. -/
theorem Agree.unrelated (h : Agree σ vs R τ τ') {t : Ref} (ht : M.contents τ' t = .none M.toSorts) (s : Ref) : ¬ R s t := fun hs => (h.there hs).2 ht

/-- Before anything happens. -/
theorem Agree.start (σ : M.Store) (vs : List (Value M)) : Agree σ vs (itself σ) σ σ where
  own h := ⟨rfl, h⟩
  one h h' := h.1.symm.trans h'.1
  only h h' := h.1.trans h'.1.symm
  there h := ⟨h.2, h.1 ▸ h.2⟩
  same {s t} h := by obtain ⟨rfl, _⟩ := h; exact .refl fun u hu => orLost_known (fun h => ⟨rfl, h⟩) (.from_ hu)

/-- The steps have made more, or changed what isn't related, and what is related is as it was. -/
theorem Agree.beside (h : Agree σ vs R τ τ') {τ₁ : M.Store} (hk : ∀ s t, R s t → M.contents τ₁ t = M.contents τ' t) : Agree σ vs R τ τ₁ where
  own := h.own
  one := h.one
  only := h.only
  there {s t} hr := ⟨(h.there hr).1, by show M.contents τ₁ t ≠ _; rw [hk s t hr]; exact (h.there hr).2⟩
  same {s t} hr := by rw [hk s t hr]; exact h.same hr

/-- The steps have made more. -/
theorem Agree.aside (h : Agree σ vs R τ τ') {τ₁ : M.Store} (hk : Keeps τ' τ₁) : Agree σ vs R τ τ₁ := h.beside fun _ t hr => hk t (h.there hr).2

/-! ### What is new -/

/-- What has been made since the store `τ`, each thing with its address: nothing was there, and now there is this. What was there is as it was. Something else can be new, too. -/
structure News (τ τ₁ : M.Store) (ts : List (Ref × Contents M.toSorts)) : Prop where
  keeps : Keeps τ τ₁
  apart : (ts.map (·.1)).Nodup
  new : ∀ t ∈ ts, M.contents τ t.1 = .none M.toSorts
  has : ∀ t ∈ ts, M.contents τ₁ t.1 = t.2 ∧ t.2.kind ≠ none

section
variable {τ₁ τ₂ τ₁' : M.Store} {ts ts' as bs : List (Ref × Contents M.toSorts)} {r r' : Ref} {c c' : Contents M.toSorts}

theorem News.none (τ : M.Store) : News τ τ [] := ⟨.refl τ, .nil, nofun, nofun⟩

theorem News.there (h : News τ τ₁ ts) {t : Ref × Contents M.toSorts} (ht : t ∈ ts) : There τ₁ t.1 := fun e => (h.has t ht).2 (by rw [← (h.has t ht).1, e]; rfl)

/-- More has been made, and what was there is as it was. -/
theorem News.aside (h : News τ τ₁ ts) (hk : Keeps τ₁ τ₂) : News τ τ₂ ts :=
  ⟨h.keeps.trans hk, h.apart, h.new, fun t ht => ⟨(hk t.1 (h.there ht)).trans (h.has t ht).1, (h.has t ht).2⟩⟩

/-- Something that was not there. -/
theorem News.add (h : News τ τ₁ ts) (new : M.contents τ₁ r = .none M.toSorts) (hk : Keeps τ₁ τ₂) (has : M.contents τ₂ r = c) (is : c.kind ≠ .none) : News τ τ₂ ((r, c) :: ts) where
  keeps := h.keeps.trans hk
  apart := List.nodup_cons.2 ⟨fun hm => by
    obtain ⟨t, ht, e⟩ := List.mem_map.1 hm
    exact h.there ht (by rw [e]; exact new), h.apart⟩
  new t ht := by
    rcases List.mem_cons.1 ht with rfl | ht
    · by_cases e : M.contents τ r = .none M.toSorts
      · exact e
      · exact absurd new (h.keeps.there e)
    · exact h.new t ht
  has t ht := by
    rcases List.mem_cons.1 ht with rfl | ht
    · exact ⟨has, is⟩
    · exact (h.aside hk).has t ht

/-- One of the things has something else in it now. -/
theorem News.change (h : News τ τ₁ (as ++ (r, c) :: bs)) (hc : M.Changed τ₁ τ₂ r c') (is : c'.kind ≠ .none) : News τ τ₂ (as ++ (r, c') :: bs) := by
  have names : (as ++ (r, c') :: bs).map (·.1) = (as ++ (r, c) :: bs).map (·.1) := by simp only [List.map_append, List.map_cons]
  have apart := h.apart
  simp only [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at apart
  have other : ∀ t, t ∈ as ∨ t ∈ bs → t.1 ≠ r ∧ t ∈ as ++ (r, c) :: bs := by
    rintro t (ht | ht)
    · exact ⟨apart.2.2 t.1 (List.mem_map_of_mem ht) r (.head _), List.mem_append_left _ ht⟩
    · exact ⟨fun e => apart.2.1.1 (e ▸ List.mem_map_of_mem ht), List.mem_append_right _ (.tail _ ht)⟩
  have split : ∀ t, t ∈ as ++ (r, c') :: bs → t = (r, c') ∨ t ∈ as ∨ t ∈ bs := fun t ht => by
    rcases List.mem_append.1 ht with ht | ht
    · exact .inr (.inl ht)
    · rcases List.mem_cons.1 ht with ht | ht
      · exact .inl ht
      · exact .inr (.inr ht)
  have here : (r, c) ∈ as ++ (r, c) :: bs := List.mem_append_right _ (.head _)
  exact {
    keeps := fun s hs => by rw [hc s, ite_eq_right (by rintro rfl; exact hs (h.new _ here))]; exact h.keeps s hs
    apart := names ▸ h.apart
    new := fun t ht => by
      rcases split t ht with rfl | ht
      · exact h.new (r, c) here
      · exact h.new t (other t ht).2
    has := fun t ht => by
      rcases split t ht with rfl | ht
      · exact ⟨by rw [hc r, ite_eq_left rfl], is⟩
      · exact ⟨by rw [hc t.1, ite_eq_right (other t ht).1]; exact (h.has t (other t ht).2).1, (h.has t (other t ht).2).2⟩ }

/-- Some of the things, or all of them in another order. -/
theorem News.these (h : News τ τ₁ ts) (apart : (ts'.map (·.1)).Nodup) (sub : ∀ t ∈ ts', t ∈ ts) : News τ τ₁ ts' :=
  ⟨h.keeps, apart, fun t ht => h.new t (sub t ht), fun t ht => h.has t (sub t ht)⟩

/-- All of them in another order. -/
theorem News.perm (h : News τ τ₁ ts) (p : ts.Perm ts') : News τ τ₁ ts' := h.these ((p.map (·.1)).nodup_iff.1 h.apart) fun _ ht => p.mem_iff.2 ht

/-- What is made in two parts, the second one after the first. -/
theorem News.append (h : News τ τ₁ ts) (h' : News τ₁ τ₂ ts') : News τ τ₂ (ts ++ ts') where
  keeps := h.keeps.trans h'.keeps
  apart := by
    rw [List.map_append, List.nodup_append]
    refine ⟨h.apart, h'.apart, fun a ha b hb e => ?_⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ha
    obtain ⟨t', ht', rfl⟩ := List.mem_map.1 hb
    exact h.there ht (by rw [e]; exact h'.new t' ht')
  new t ht := by
    rcases List.mem_append.1 ht with ht | ht
    · exact h.new t ht
    · by_cases e : M.contents τ t.1 = .none M.toSorts
      · exact e
      · exact absurd (h'.new t ht) (h.keeps.there e)
  has t ht := by
    rcases List.mem_append.1 ht with ht | ht
    · exact (h.aside h'.keeps).has t ht
    · exact h'.has t ht

/-- Two addresses stand at the same place in two lists of new things. -/
inductive Beside : List (Ref × Contents M.toSorts) → List (Ref × Contents M.toSorts) → Ref → Ref → Prop where
  | here {s t : Ref} {c c' : Contents M.toSorts} {ts ts' : List (Ref × Contents M.toSorts)} : Beside ((s, c) :: ts) ((t, c') :: ts') s t
  | next {s t : Ref} {x y : Ref × Contents M.toSorts} {ts ts' : List (Ref × Contents M.toSorts)} (h : Beside ts ts' s t) : Beside (x :: ts) (y :: ts') s t

theorem Beside.mem : ∀ {ts ts' : List (Ref × Contents M.toSorts)} {s t : Ref}, Beside ts ts' s t → s ∈ ts.map (·.1) ∧ t ∈ ts'.map (·.1)
  | _, _, _, _, .here => ⟨.head _, .head _⟩
  | _, _, _, _, .next h => ⟨.tail _ h.mem.1, .tail _ h.mem.2⟩

theorem Beside.one : ∀ {ts ts' : List (Ref × Contents M.toSorts)} {s t t' : Ref}, (ts.map (·.1)).Nodup → Beside ts ts' s t → Beside ts ts' s t' → t = t'
  | _, _, _, _, _, _, .here, .here => rfl
  | _, _, _, _, _, a, .here, .next h => absurd h.mem.1 (List.nodup_cons.1 a).1
  | _, _, _, _, _, a, .next h, .here => absurd h.mem.1 (List.nodup_cons.1 a).1
  | _, _, _, _, _, a, .next h, .next h' => h.one (List.nodup_cons.1 a).2 h'

theorem Beside.only : ∀ {ts ts' : List (Ref × Contents M.toSorts)} {s s' t : Ref}, (ts'.map (·.1)).Nodup → Beside ts ts' s t → Beside ts ts' s' t → s = s'
  | _, _, _, _, _, _, .here, .here => rfl
  | _, _, _, _, _, a, .here, .next h => absurd h.mem.2 (List.nodup_cons.1 a).1
  | _, _, _, _, _, a, .next h, .here => absurd h.mem.2 (List.nodup_cons.1 a).1
  | _, _, _, _, _, a, .next h, .next h' => h.only (List.nodup_cons.1 a).2 h'

/-- What is there, for two things at the same place. -/
theorem Beside.pair {Q : Ref × Contents M.toSorts → Ref × Contents M.toSorts → Prop} : ∀ {ts ts' : List (Ref × Contents M.toSorts)} {s t : Ref}, Pairs Q ts ts' → Beside ts ts' s t →
    ∃ c c', (s, c) ∈ ts ∧ (t, c') ∈ ts' ∧ Q (s, c) (t, c')
  | _, _, _, _, .cons head _, .here => ⟨_, _, .head _, .head _, head⟩
  | _, _, _, _, .cons _ tail, .next h => by obtain ⟨c, c', hs, ht, hq⟩ := h.pair tail; exact ⟨c, c', .tail _ hs, .tail _ ht, hq⟩

/-- Places in a part of the lists, when the parts before them are as long as each other. -/
theorem Beside.behind : ∀ {as as' ts ts' : List (Ref × Contents M.toSorts)} {s t : Ref}, as.length = as'.length → Beside ts ts' s t → Beside (as ++ ts) (as' ++ ts') s t
  | [], [], _, _, _, _, _, h => h
  | _ :: _, _ :: _, _, _, _, _, e, h => .next (h.behind (Nat.succ.inj e))

theorem Beside.before : ∀ {ts ts' bs bs' : List (Ref × Contents M.toSorts)} {s t : Ref}, Beside ts ts' s t → Beside (ts ++ bs) (ts' ++ bs') s t
  | _, _, _, _, _, _, .here => .here
  | _, _, _, _, _, _, .next h => .next h.before

/-- The relation `R` with the new things on both sides, each with the one at the same place. -/
def also (R : Ref → Ref → Prop) (ts ts' : List (Ref × Contents M.toSorts)) (s t : Ref) : Prop := R s t ∨ Beside ts ts' s t

/-- Both have made the same things. What is in them can refer to what was related before, to what was known, and to all that is new, in any order. -/
theorem Agree.news (h : Agree σ vs R τ τ') (n : News τ τ₁ ts) (n' : News τ' τ₁' ts') (same : Pairs (fun t t' => t.2.Same (orLost σ vs (also R ts ts')) t'.2) ts ts') :
    Agree σ vs (also R ts ts') τ₁ τ₁' := by
  have new {s : Ref} (hs : s ∈ ts.map (·.1)) : M.contents τ s = .none M.toSorts := by obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs; exact n.new t ht
  have new' {s : Ref} (hs : s ∈ ts'.map (·.1)) : M.contents τ' s = .none M.toSorts := by obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs; exact n'.new t ht
  exact {
    own := fun hs => .inl (h.own hs)
    one := fun hs ht => by
      rcases hs with hs | hs <;> rcases ht with ht | ht
      · exact h.one hs ht
      · exact absurd (new ht.mem.1) (h.there hs).1
      · exact absurd (new hs.mem.1) (h.there ht).1
      · exact hs.one n.apart ht
    only := fun hs ht => by
      rcases hs with hs | hs <;> rcases ht with ht | ht
      · exact h.only hs ht
      · exact absurd (new' ht.mem.2) (h.there hs).2
      · exact absurd (new' hs.mem.2) (h.there ht).2
      · exact hs.only n'.apart ht
    there := fun hs => by
      rcases hs with hs | hs
      · exact ⟨n.keeps.there (h.there hs).1, n'.keeps.there (h.there hs).2⟩
      · obtain ⟨c, c', hc, hc', _⟩ := hs.pair same; exact ⟨n.there hc, n'.there hc'⟩
    same := fun {s t} hs => by
      rcases hs with hs | hs
      · rw [n.keeps s (h.there hs).1, n'.keeps t (h.there hs).2]; exact (h.same hs).mono (orLost.mono fun _ _ h => .inl h)
      · obtain ⟨c, c', hc, hc', hq⟩ := hs.pair same
        rw [show M.contents τ₁ s = c from (n.has _ hc).1, show M.contents τ₁' t = c' from (n'.has _ hc').1]; exact hq }

end

/-- Both have changed what is at related addresses, and have the same there. -/
theorem Agree.changed (h : Agree σ vs R τ τ') {τ₁ τ₁' : M.Store} {r r' : Ref} (hr : R r r') {c c' : Contents M.toSorts} (hc : M.Changed τ τ₁ r c) (hc' : M.Changed τ' τ₁' r' c')
    (is : c.kind ≠ none) (same : c.Same (orLost σ vs R) c') : Agree σ vs R τ₁ τ₁' := by
  have there : c ≠ .none M.toSorts ∧ c' ≠ .none M.toSorts := ⟨fun e => is (by rw [e]; rfl), fun e => is (by rw [same.kind, e]; rfl)⟩
  exact {
    own := h.own
    one := h.one
    only := h.only
    there := fun {s t} hs => by
      show M.contents τ₁ s ≠ _ ∧ M.contents τ₁' t ≠ _
      rw [hc s, hc' t]
      by_cases e : s = r
      · subst e; obtain rfl := h.one hr hs; rw [ite_eq_left rfl, ite_eq_left rfl]; exact there
      · rw [ite_eq_right e, ite_eq_right (by rintro rfl; exact e (h.only hs hr))]; exact h.there hs
    same := fun {s t} hs => by
      rw [hc s, hc' t]
      by_cases e : s = r
      · subst e; obtain rfl := h.one hr hs; rw [ite_eq_left rfl, ite_eq_left rfl]; exact same
      · rw [ite_eq_right e, ite_eq_right (by rintro rfl; exact e (h.only hs hr))]; exact h.same hs }

/-! ### The operations of a store -/

theorem same_setIn {S : Sorts} {R : Ref → Ref → Prop} {f : Name} {v w : Val S} (hv : v.Same R w) : ∀ {fs gs : List (Name × Val S)}, Pairs (fun p q => p.1 = q.1 ∧ p.2.Same R q.2) fs gs →
    Pairs (fun p q => p.1 = q.1 ∧ p.2.Same R q.2) (setIn f v fs) (setIn f w gs) := by
  have gone : ∀ {fs gs : List (Name × Val S)}, Pairs (fun p q => p.1 = q.1 ∧ p.2.Same R q.2) fs gs → Pairs (fun p q => p.1 = q.1 ∧ p.2.Same R q.2) (without f fs) (without f gs) := by
    intro fs gs h
    induction h with
    | nil => exact .nil
    | @cons a b _ _ head _ ih =>
      obtain ⟨n, x⟩ := a; obtain ⟨n', y⟩ := b
      obtain ⟨rfl, hx⟩ : n = n' ∧ _ := head
      simp only [without]
      cases Nat.beq f n with
      | true => exact ih
      | false => exact .cons ⟨rfl, hx⟩ ih
  have put : ∀ {fs gs : List (Name × Val S)}, Pairs (fun p q => p.1 = q.1 ∧ p.2.Same R q.2) fs gs → Pairs (fun p q => p.1 = q.1 ∧ p.2.Same R q.2) (withField f v fs) (withField f w gs) := by
    intro fs gs h
    induction h with
    | nil => exact .cons ⟨rfl, hv⟩ .nil
    | @cons a b _ _ head tail ih =>
      obtain ⟨n, x⟩ := a; obtain ⟨n', y⟩ := b
      obtain ⟨rfl, hx⟩ : n = n' ∧ _ := head
      simp only [withField]
      cases Nat.beq f n with
      | true => exact .cons ⟨rfl, hv⟩ tail
      | false => exact .cons ⟨rfl, hx⟩ ih
  intro fs gs h
  unfold setIn
  rw [← hv.isAbsent]
  cases v.isAbsent with
  | true => exact gone h
  | false => exact put h

/-- `r.[[f]]` gets related values. -/
theorem Agree.setField (h : Agree σ vs R τ τ') {r r' : Ref} (hr : R r r') (hk : M.kind τ r ≠ none) {f : Name} {v w : Value M} (hv : v.Same (orLost σ vs R) w) :
    Agree σ vs R (M.setField τ r f v) (M.setField τ' r' f w) := by
  have same := h.same hr
  have hk' : M.kind τ' r' ≠ none := by rw [show M.kind τ' r' = M.kind τ r from same.kind.symm]; exact hk
  exact h.changed hr (M.laws.setField_eq τ r f v hk) (M.laws.setField_eq τ' r' f w hk') hk { same with fields := same_setIn hv same.fields }

/-- The elements of a List become others, which are related. -/
theorem Agree.setElems (h : Agree σ vs R τ τ') {r r' : Ref} (hr : R r r') (hk : M.kind τ r ≠ none) {es es' : List (Value M)} (he : Pairs (Val.Same (orLost σ vs R)) es es') :
    Agree σ vs R (M.setElems τ r es) (M.setElems τ' r' es') := by
  have same := h.same hr
  have hk' : M.kind τ' r' ≠ none := by rw [show M.kind τ' r' = M.kind τ r from same.kind.symm]; exact hk
  exact h.changed hr (M.laws.setElems_eq τ r es hk) (M.laws.setElems_eq τ' r' es' hk') hk { same with elems := he }

/-- A List gets one more element. -/
theorem Agree.push (h : Agree σ vs R τ τ') {r r' : Ref} (hr : R r r') (hk : M.kind τ r ≠ none) {v w : Value M} (hv : v.Same (orLost σ vs R) w) :
    Agree σ vs R (M.push τ r v) (M.push τ' r' w) := by
  have same := h.same hr
  have hk' : M.kind τ' r' ≠ none := by rw [show M.kind τ' r' = M.kind τ r from same.kind.symm]; exact hk
  exact h.changed hr (M.laws.push_eq τ r v hk) (M.laws.push_eq τ' r' w hk') hk { same with elems := same.elems.append (.cons hv .nil) }

/-- A variable gets a binding with related values. -/
theorem Agree.setBinding (h : Agree σ vs R τ τ') {r r' : Ref} (hr : R r r') (hk : M.kind τ r ≠ none) (n : M.Str) {b b' : Binding M.toSorts} (hb : BindingSame (orLost σ vs R) b b') :
    Agree σ vs R (M.setBinding τ r n b) (M.setBinding τ' r' n b') := by
  have same := h.same hr
  have hk' : M.kind τ' r' ≠ none := by rw [show M.kind τ' r' = M.kind τ r from same.kind.symm]; exact hk
  refine h.changed hr (M.laws.setBinding_eq τ r n b hk) (M.laws.setBinding_eq τ' r' n b' hk') hk { same with binding := fun m => ?_ }
  show Both _ (if M.strIs m n then some b else M.binding τ r m) (if M.strIs m n then some b' else M.binding τ' r' m)
  split
  · exact .some hb
  · exact same.binding m

/-- Two keys that are the same but for the addresses in them: the same String, or two Symbols that are related. -/
theorem same_key {S : Sorts} {R : Ref → Ref → Prop} {k k' : Key S} (h : k.val.Same R k'.val) : (∃ s, k = .str s ∧ k' = .str s) ∨ ∃ r r', k = .sym r ∧ k' = .sym r' ∧ R r r' := by
  cases k with
  | str s => cases k' with
    | str t => have := h.blank; simp only [Key.val, blank, Val.str.injEq] at this; exact .inl ⟨s, rfl, by rw [this]⟩
    | sym r => have := h.blank; simp only [Key.val, blank, reduceCtorEq] at this
  | sym r => cases k' with
    | str t => have := h.blank; simp only [Key.val, blank, reduceCtorEq] at this
    | sym r' => cases h.refs with | cons hr _ => exact .inr ⟨r, r', rfl, rfl, hr⟩

theorem keyIs_comm (k k' : Key M.toSorts) : M.keyIs k k' = M.keyIs k' k := by
  cases k <;> cases k' <;> try rfl
  · rename_i s t; show M.strIs s t = M.strIs t s; rw [Bool.eq_iff_iff, M.laws.strIs_iff, M.laws.strIs_iff]; exact eq_comm
  · rename_i r t; show Nat.beq r t = Nat.beq t r; rw [Bool.eq_iff_iff, Nat.beq_eq, Nat.beq_eq]; exact eq_comm

theorem keyIs_self (k : Key M.toSorts) : M.keyIs k k = true := by
  cases k with
  | str s => exact (M.laws.strIs_iff s s).2 rfl
  | sym r => exact Nat.beq_refl r

/-- Two keys that a model takes for the same one are. -/
theorem key_eq {k k' : Key M.toSorts} (h : M.keyIs k k' = true) : k = k' := by
  cases k <;> cases k'
  · exact congrArg Key.str (M.laws.strUnits_inj _ _ ((M.laws.strIs_iff _ _).1 h))
  · exact absurd h nofun
  · exact absurd h nofun
  · exact congrArg Key.sym (Nat.eq_of_beq_eq_true h)

/-- What refers to an address in the second one of two places that are the same has its counterpart in the first. -/
theorem same_back {r r' u : Ref} (h : (M.contents τ r).Same R (M.contents τ' r')) (hu : RefersTo (M.contents τ' r') u) : ∃ s, R s u := by
  cases hu with
  | field hf hs => obtain ⟨_, _, _, h⟩ := h.fields.of_mem hf; obtain ⟨s, _, hs⟩ := h.back hs; exact ⟨s, hs⟩
  | elem he hs => obtain ⟨_, _, h⟩ := h.elems.of_mem he; obtain ⟨s, _, hs⟩ := h.back hs; exact ⟨s, hs⟩
  | key hk hs => obtain ⟨_, _, h, _⟩ := h.props.of_mem hk; obtain ⟨s, _, hs⟩ := h.back hs; exact ⟨s, hs⟩
  | frame hf hs => obtain ⟨_, _, h⟩ := h.suspended.of_mem hf; exact h.back hs
  | binding hb hs =>
    have h := h.binding ‹_›
    rw [hb] at h
    obtain ⟨_, _, h⟩ := h.left
    exact h.back hs
  | @prop k p hp hs =>
    have there : ((M.propKeys τ' r').any (M.keyIs k)) = true := by rw [← M.laws.prop_isSome, show M.prop τ' r' k = some p from hp]; rfl
    obtain ⟨k', hk', e⟩ := List.any_eq_true.1 there
    obtain rfl := key_eq e
    obtain ⟨_, _, _, h⟩ := h.props.of_mem hk'
    rw [hp] at h
    obtain ⟨_, _, h⟩ := h.left
    exact h.back hs

/-- A key that is a String, or a Symbol that was there, is found among related keys in one place exactly when it is in the other. -/
theorem Agree.keyIs (h : Agree σ vs R τ τ') {k : Key M.toSorts} (hk : ∀ r, k = .sym r → There σ r) {x x' : Key M.toSorts} (hx : x.val.Same (orLost σ vs R) x'.val) :
    M.keyIs x k = M.keyIs x' k := by
  rcases same_key hx with ⟨s, rfl, rfl⟩ | ⟨r, r', rfl, rfl, hr⟩
  · rfl
  · cases k with
    | str s => rfl
    | sym t =>
      have ht : R t t := h.own (hk t rfl)
      show Nat.beq r t = Nat.beq r' t
      rw [Bool.eq_iff_iff, Nat.beq_eq, Nat.beq_eq]
      rcases hr with hr | ⟨rfl, _⟩
      · exact ⟨fun e => by subst e; exact (h.one hr ht), fun e => by subst e; exact h.only hr ht⟩
      · exact Iff.rfl

/-- An object gets a property under the same key, a String or a Symbol that was there, with related values. -/
theorem Agree.setProp (h : Agree σ vs R τ τ') {r r' : Ref} (hr : R r r') (hk : M.kind τ r ≠ none) {k : Key M.toSorts} (known : ∀ r, k = .sym r → There σ r) {p p' : Property M.toSorts}
    (hp : PropertySame (orLost σ vs R) p p') : Agree σ vs R (M.setProp τ r k p) (M.setProp τ' r' k p') := by
  have same := h.same hr
  have hk' : M.kind τ' r' ≠ none := by rw [show M.kind τ' r' = M.kind τ r from same.kind.symm]; exact hk
  have own : k.val.Same (orLost σ vs R) k.val := by
    cases k with
    | str s => exact .plain rfl
    | sym t => exact same_sym (.inl (h.own (known t rfl)))
  have props : Pairs (fun x x' : Key M.toSorts => x.val.Same (orLost σ vs R) x'.val ∧ Both (PropertySame (orLost σ vs R)) (M.prop τ r x) (M.prop τ' r' x')) (M.propKeys τ r) (M.propKeys τ' r') :=
    same.props
  have put := props.mono (R' := fun x x' : Key M.toSorts => x.val.Same (orLost σ vs R) x'.val ∧
      Both (PropertySame (orLost σ vs R)) (if M.keyIs x k then some p else M.prop τ r x) (if M.keyIs x' k then some p' else M.prop τ' r' x')) fun x x' ⟨hx, hq⟩ => ⟨hx, by
    rw [← h.keyIs known hx]; split
    · exact .some hp
    · exact hq⟩
  have any : (M.propKeys τ r).any (M.keyIs k) = (M.propKeys τ' r').any (M.keyIs k) := by
    revert props
    generalize M.propKeys τ r = ks
    generalize M.propKeys τ' r' = ks'
    intro props
    clear put
    induction props with
    | nil => rfl
    | @cons x x' _ _ head _ ih => rw [List.any_cons, List.any_cons, ih, keyIs_comm k x, keyIs_comm k x', h.keyIs known head.1]
  refine h.changed hr (M.laws.setProp_eq τ r k p hk) (M.laws.setProp_eq τ' r' k p' hk') hk { same with props := ?_ }
  show Pairs _ (if (M.propKeys τ r).any (M.keyIs k) then M.propKeys τ r else M.propKeys τ r ++ [k])
    (if (M.propKeys τ' r').any (M.keyIs k) then M.propKeys τ' r' else M.propKeys τ' r' ++ [k])
  rw [← any]
  split
  · exact put
  · exact put.append (.cons ⟨own, by show Both _ (if M.keyIs k k then _ else _) (if M.keyIs k k then _ else _); rw [keyIs_self]; exact .some hp⟩ .nil)

/-! ### What the steps have for themselves -/

/-- The steps change what they alone have. -/
theorem Agree.apart (h : Agree σ vs R τ τ') {τ₁ : M.Store} {d : Ref} {c : Contents M.toSorts} (hd : ∀ s, ¬ R s d) (hc : M.Changed τ' τ₁ d c) : Agree σ vs R τ τ₁ :=
  h.beside fun s t hr => by rw [hc t, ite_eq_right (by rintro rfl; exact hd s hr)]

end

/-! ### New objects

What a new object has in it is said by its fields and its properties, one after the other. Two that are made at different addresses are the same when these are. -/

/-- The property with a key, among some. -/
def propertyIn (ps : List (Key M.toSorts × Property M.toSorts)) (k : Key M.toSorts) : Option (Property M.toSorts) := (ps.find? fun p => M.keyIs k p.1).map (·.2)

/-- What there is where an object with these internal slots and methods and with these own properties was made. -/
def objectOf (fs : List (Name × Value M)) (ps : List (Key M.toSorts × Property M.toSorts)) : Contents M.toSorts :=
  { Contents.none M.toSorts with kind := some n%"Object", fields := fs, prop := propertyIn ps, propKeys := ps.map (·.1) }

/-- No two of the properties have the same key. -/
def Apart (ps : List (Key M.toSorts × Property M.toSorts)) : Prop := ps.Pairwise fun p q => M.keyIs q.1 p.1 = false

section
variable {fs fs' : List (Name × Value M)} {ps ps' qs : List (Key M.toSorts × Property M.toSorts)} {k : Key M.toSorts} {p : Property M.toSorts} {o : Ref} {R : Ref → Ref → Prop}

theorem propertyIn_none (h : ∀ q ∈ ps, M.keyIs k q.1 = false) : propertyIn ps k = none := by
  unfold propertyIn
  rw [List.find?_eq_none.2 fun q hq => by rw [h q hq]; exact Bool.false_ne_true]; rfl

theorem keyIs_eq_iff (k k' : Key M.toSorts) : M.keyIs k k' = true ↔ k = k' := ⟨key_eq, fun h => h ▸ keyIs_self k⟩

/-- One property more, with a key that no other one has. -/
theorem objectOf_setProp {σ : M.Store} (h : M.contents σ o = objectOf fs ps) (new : ∀ q ∈ ps, M.keyIs k q.1 = false) (p : Property M.toSorts) :
    M.contents (M.setProp σ o k p) o = objectOf fs (ps ++ [(k, p)]) := by
  have hk : M.kind σ o ≠ none := by rw [show M.kind σ o = some n%"Object" from congrArg Contents.kind h]; exact nofun
  have keys : M.propKeys σ o = ps.map (·.1) := congrArg Contents.propKeys h
  rw [M.laws.setProp_eq σ o k p hk o, ite_eq_left rfl, h]
  have any : (M.propKeys σ o).any (M.keyIs k) = false := by
    rw [keys, List.any_eq_false]
    intro x hx
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
    rw [new q hq]; exact Bool.false_ne_true
  have prop : (fun k' => if M.keyIs k' k then some p else M.prop σ o k') = propertyIn (ps ++ [(k, p)]) := by
    funext k'
    rw [show M.prop σ o k' = propertyIn ps k' from congrFun (congrArg Contents.prop h) k']
    unfold propertyIn
    rw [List.find?_append]
    split
    · next e =>
      obtain rfl := key_eq e
      rw [List.find?_eq_none.2 fun q hq => by rw [new q hq]; exact Bool.false_ne_true, List.find?_cons, keyIs_self]; rfl
    · next e =>
      rw [List.find?_cons, show M.keyIs k' (k, p).1 = false from Bool.eq_false_iff.2 e]
      cases ps.find? fun p => M.keyIs k' p.1 <;> rfl
  unfold objectOf
  rw [show M.propKeys σ o = _ from keys] at any ⊢
  simp only [any, prop, List.map_append, List.map_cons, List.map_nil]; rfl

/-- Several properties more. -/
theorem objectOf_setProps : ∀ {ps qs : List (Key M.toSorts × Property M.toSorts)} {σ : M.Store}, M.contents σ o = objectOf fs ps → Apart (ps ++ qs) →
    M.Changed σ (M.setProps σ o qs) o (objectOf fs (ps ++ qs))
  | ps, [], σ, h, _ => fun r => by
    rw [M.laws.setProps_eq, List.append_nil]
    show M.contents σ r = _
    split
    · next e => rw [e]; exact h
    · rfl
  | ps, (k, p) :: qs, σ, h, apart => fun r => by
    have hk : M.kind σ o ≠ none := by rw [show M.kind σ o = some n%"Object" from congrArg Contents.kind h]; exact nofun
    have e : ps ++ (k, p) :: qs = (ps ++ [(k, p)]) ++ qs := by rw [List.append_assoc]; rfl
    have new : ∀ q ∈ ps, M.keyIs k q.1 = false := fun q hq => (List.pairwise_append.1 apart).2.2 q hq (k, p) (.head _)
    have ih := objectOf_setProps (objectOf_setProp h new p) (e ▸ apart) r
    rw [M.laws.setProps_eq] at ih ⊢
    rw [e]
    refine ih.trans ?_
    split
    · rfl
    · next ne => rw [M.laws.setProp_eq σ o k p hk r, ite_eq_right ne]

/-- Two new objects are the same when their fields are, and their properties one by one: with the same keys, which are Strings, or Symbols that are related to themselves. -/
theorem same_object (fields : Pairs (fun p q => p.1 = q.1 ∧ p.2.Same R q.2) fs fs')
    (props : Pairs (fun p q : Key M.toSorts × Property M.toSorts => p.1 = q.1 ∧ p.1.val.Same R p.1.val ∧ PropertySame R p.2 q.2) ps ps') : (objectOf fs ps).Same R (objectOf fs' ps') where
  kind := rfl
  fields := fields
  elems := .nil
  binding _ := .none
  suspended := .nil
  props := by
    have at_ (k : Key M.toSorts) : Both (PropertySame R) (propertyIn ps k) (propertyIn ps' k) := by
      induction props with
      | nil => exact .none
      | @cons p q _ _ head _ ih =>
        unfold propertyIn at ih ⊢
        rw [List.find?_cons, List.find?_cons, head.1]
        cases M.keyIs k q.1 with
        | true => exact .some head.2.2
        | false => exact ih
    have own : ps'.map (·.1) = ps.map (·.1) := by
      clear at_
      induction props with
      | nil => rfl
      | cons head _ ih => rw [List.map_cons, List.map_cons, ih, head.1]
    show Pairs _ (ps.map (·.1)) (ps'.map (·.1))
    rw [own]
    refine .refl fun k hk => ⟨?_, at_ k⟩
    clear at_ own
    induction props with
    | nil => cases hk
    | cons head _ ih =>
      rcases List.mem_cons.1 hk with rfl | hk
      · exact head.2.1
      · exact ih hk

/-- What there is where a List with these elements was made. -/
def listOf (es : List (Value M)) : Contents M.toSorts := { Contents.none M.toSorts with kind := some n%"List", elems := es }

theorem same_listOf {es es' : List (Value M)} (h : Pairs (Val.Same R) es es') : (listOf es).Same R (listOf es') where
  kind := rfl
  fields := .nil
  elems := h
  props := .nil
  binding _ := .none
  suspended := .nil

/-- What there is after `alloc`. -/
theorem alloc_has (σ : M.Store) (k : Name) (fs : List (Name × Value M)) : M.contents (M.alloc σ k fs).2 (M.alloc σ k fs).1 = { Contents.none M.toSorts with kind := some k, fields := present fs } :=
  (M.laws.alloc_contents ..).trans (ite_eq_left rfl)

/-- Something is made by `alloc`. -/
theorem News.alloc {k' : Name} {τ τ₁ : M.Store} {ts : List (Ref × Contents M.toSorts)} (h : News τ τ₁ ts) (keeps : Keeps τ₁ (M.alloc τ₁ k' fs).2) :
    News τ (M.alloc τ₁ k' fs).2 (((M.alloc τ₁ k' fs).1, { Contents.none M.toSorts with kind := some k', fields := present fs }) :: ts) :=
  h.add (M.laws.alloc_new ..) keeps (alloc_has ..) nofun

end

/-! ## Two answers -/

/-- Two answers to a call with the values `vs` and the store `σ` say the same, `v` with the store `τ` after it and `w` with the store `τ'`: they are the same value and the same store, or they
are that but for the addresses of what is new. -/
inductive SaySame (σ : M.Store) (vs : List (Value M)) : (v : Value M) → (τ : M.Store) → (w : Value M) → (τ' : M.Store) → Prop where
  | exactly {v : Value M} {τ : M.Store} : SaySame σ vs v τ v τ
  | but {v w : Value M} {τ τ' : M.Store} {R : Ref → Ref → Prop} (agree : Agree σ vs R τ τ') (value : v.Same (orLost σ vs R) w) : SaySame σ vs v τ w τ'

section
variable {vs : List (Value M)} {v w : Value M}

theorem Agree.say {R : Ref → Ref → Prop} (h : Agree σ vs R τ τ') (value : v.Same (orLost σ vs R) w) : SaySame σ vs v τ w τ' := .but h value

/-- Normal completions with values that say the same -/
theorem SaySame.normal (h : SaySame σ vs v τ w τ') : SaySame σ vs (.normal v) τ (.normal w) τ' := by
  cases h with
  | exactly => exact .exactly
  | but agree value => exact .but agree (same_normal value)

/-- spec 011 FR4: what the steps have made beside an answer is nobody's, when all that is known is in the store. Nothing leads there from what was there when the algorithm was called, nor from the
value: whatever they lead to is related to something that the answer has, and the same is there. -/
theorem SaySame.nobody (closed : Closed σ vs) (h : SaySame σ vs v τ w τ') :
    v = w ∧ τ = τ' ∨ ∃ R : Ref → Ref → Prop, (∀ {s t t'}, R s t → R s t' → t = t') ∧ (∀ {s s' t}, R s t → R s' t → s = s') ∧ (∀ s, There σ s → R s s) ∧ v.Same R w ∧
      (∀ s t, R s t → (M.contents τ s).Same R (M.contents τ' t)) ∧ (∀ t ∈ w.refs, ∃ s, R s t) ∧ ∀ s t u, R s t → RefersTo (M.contents τ' t) u → ∃ s', R s' u := by
  cases h with
  | exactly => exact .inl ⟨rfl, rfl⟩
  | but agree value =>
    rename_i R
    have value := value.mono fun _ _ h => orLost_closed closed h
    have same (s t : Ref) (h : R s t) := (agree.same h).mono fun _ _ h => orLost_closed closed h
    refine .inr ⟨R, agree.one, agree.only, fun _ => agree.own, value, same, fun t ht => ?_, fun s t u h ht => same_back (same s t h) ht⟩
    obtain ⟨s, _, hs⟩ := value.back ht
    exact ⟨s, hs⟩

/-! ### Answers that make nothing -/

/-- The same value, when the two stores have the same in all places where `σ` has something, whether the call has changed it or not. They can have more. Neither the value nor what is in these places
refers to an address that was not known. -/
theorem SaySame.same (known : ∀ s ∈ v.refs, Known σ vs s) (alive : ∀ s, There σ s → There τ s)
    (alike : ∀ s, There σ s → M.contents τ' s = M.contents τ s) (refers : ∀ s t, There σ s → RefersTo (M.contents τ s) t → Known σ vs t) : SaySame σ vs v τ v τ' := by
  have own : ∀ {s : Ref}, There σ s → itself σ s s := fun h => ⟨rfl, h⟩
  exact .but (R := itself σ) {
    own := own
    one := fun h h' => h.1.symm.trans h'.1
    only := fun h h' => h.1.trans h'.1.symm
    there := fun {s t} h => by obtain ⟨rfl, h⟩ := h; exact ⟨alive s h, by show M.contents τ' s ≠ _; rw [alike s h]; exact alive s h⟩
    same := fun {s t} h => by obtain ⟨rfl, h⟩ := h; rw [alike s h]; exact .refl fun u hu => orLost_known own (refers s u h hu) } (.refl fun s hs => orLost_known own (known s hs))

/-- The same value, when neither changes anything. -/
theorem SaySame.unchanged (h : ∀ s ∈ v.refs, Known σ vs s) (hk : Keeps σ τ') : SaySame σ vs v σ v τ' :=
  .same h (fun _ h => h) hk fun _ _ _ h => .from_ h

/-- A value that refers to nothing. -/
theorem SaySame.alone (h : v.refs = []) (hk : Keeps σ τ') : SaySame σ vs v σ v τ' := .unchanged (fun s hs => by rw [h] at hs; exact absurd hs List.not_mem_nil) hk

/-- The same value, when one place that was there is changed, and refers to nothing new. The steps can have made more. -/
theorem SaySame.changed {r : Ref} {c : Contents M.toSorts} (is : c.kind ≠ none) (hc : M.Changed σ τ r c) (hv : ∀ s ∈ v.refs, Known σ vs s)
    (known : ∀ s, RefersTo c s → Known σ vs s) (alike : ∀ s, There σ s → M.contents τ' s = M.contents τ s) : SaySame σ vs v τ v τ' := by
  refine .same hv (fun s h => ?_) alike fun s t _ h => ?_
  · show M.contents τ s ≠ _
    rw [hc s]; split
    · exact fun e => is (by rw [e]; rfl)
    · exact h
  · rw [hc s] at h
    split at h
    · exact known t h
    · exact .from_ h

/-! ### Answers that are something new -/

/-- One thing is new, and what it refers to was known. -/
theorem Agree.one_new {r r' : Ref} {c : Contents M.toSorts} (h : News σ τ [(r, c)]) (h' : News σ τ' [(r', c)]) (known : ∀ s, RefersTo c s → Known σ vs s) :
    Agree σ vs (also (itself σ) [(r, c)] [(r', c)]) τ τ' :=
  (Agree.start σ vs).news h h' (.cons (.refl fun s hs => orLost_known (fun h => .inl ⟨rfl, h⟩) (known s hs)) .nil)

theorem News.of_one {r : Ref} {c : Contents M.toSorts} (new : M.contents σ r = .none M.toSorts) (has : M.contents τ r = c) (is : c.kind ≠ .none) (keeps : Keeps σ τ) : News σ τ [(r, c)] :=
  (News.none σ).add new keeps has is

theorem keeps_of_only {r : Ref} (new : M.contents σ r = .none M.toSorts) (only : ∀ s, s ≠ r → M.contents τ s = M.contents σ s) : Keeps σ τ := fun s hs => only s (by rintro rfl; exact hs new)

/-- Each is a Record that was not in `σ`, with the same fields and nothing else, which refer to what was known, and all that was in `σ` is as it was. -/
theorem SaySame.record {r r' : Ref} {k : Name} {fs : List (Name × Value M)} (new : M.contents σ r = .none M.toSorts) (new' : M.contents σ r' = .none M.toSorts)
    (has : M.contents τ r = { Contents.none M.toSorts with kind := some k, fields := fs }) (has' : M.contents τ' r' = { Contents.none M.toSorts with kind := some k, fields := fs })
    (known : ∀ p ∈ fs, ∀ s ∈ p.2.refs, Known σ vs s) (only : ∀ s, s ≠ r → M.contents τ s = M.contents σ s) (keeps : Keeps σ τ') : SaySame σ vs (.record r) τ (.record r') τ' :=
  .but (Agree.one_new (.of_one new has nofun (keeps_of_only new only)) (.of_one new' has' nofun keeps) fun s hs => by
    cases hs with
    | field h hs => exact known _ h s hs
    | elem h => exact absurd h List.not_mem_nil
    | prop h => exact absurd h nofun
    | key h => exact absurd h List.not_mem_nil
    | binding h => exact absurd h nofun
    | frame h => exact absurd h List.not_mem_nil) (same_record (.inl (.inr .here)))

/-- The same for a List, by its elements. -/
theorem SaySame.list {r r' : Ref} {es : List (Value M)} (new : M.contents σ r = .none M.toSorts) (new' : M.contents σ r' = .none M.toSorts) (has : M.contents τ r = listOf es)
    (has' : M.contents τ' r' = listOf es) (known : ∀ e ∈ es, ∀ s ∈ e.refs, Known σ vs s) (only : ∀ s, s ≠ r → M.contents τ s = M.contents σ s) (keeps : Keeps σ τ') :
    SaySame σ vs (.list r) τ (.list r') τ' :=
  .but (Agree.one_new (.of_one new has nofun (keeps_of_only new only)) (.of_one new' has' nofun keeps) fun s hs => by
    cases hs with
    | field h => exact absurd h List.not_mem_nil
    | elem h hs => exact known _ h s hs
    | prop h => exact absurd h nofun
    | key h => exact absurd h List.not_mem_nil
    | binding h => exact absurd h nofun
    | frame h => exact absurd h List.not_mem_nil) (same_list (.inl (.inr .here)))

end

end EcmaEngine.ShortcutCorrect
