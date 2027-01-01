import Std.Data.HashMap

/-!
# What is computed once

A texture that nothing has written has the same texel everywhere, and one in a compressed format the same block. What such an element stands for takes a long decoding or an exact division, so it is kept the first
time that it is asked for. `mapOnce_eq_map` says that nobody can tell.
-/

namespace Shaders

variable {α β : Type}

/-- One more element. `known` has what the function gives for the keys that were there before. -/
private def mapOnceStep (key : α → Option Nat) (f : α → β) : Array β × Std.HashMap Nat β → α → Array β × Std.HashMap Nat β
  | (out, known), x => match key x with
    | none => (out.push (f x), known)
    | some n => match known[n]? with
      | some y => (out.push y, known)
      | none =>
        let y := f x
        (out.push y, known.insert n y)

/-- `all.map f`, where `f` is computed once for all elements with the same key. An element without a key has its own value. -/
def mapOnce (key : α → Option Nat) (f : α → β) (all : Array α) : Array β :=
  (all.foldl (mapOnceStep key f) (Array.emptyWithCapacity all.size, ∅)).1

/-- What is kept is the value of some element with that key. -/
private def AreKnown (key : α → Option Nat) (f : α → β) (known : Std.HashMap Nat β) : Prop :=
  ∀ n y, known[n]? = some y → ∃ x, key x = some n ∧ f x = y

private theorem foldl_mapOnceStep (key : α → Option Nat) (f : α → β) (h : ∀ x y n, key x = some n → key y = some n → f x = f y) (all : List α) :
    ∀ (out : Array β) (known : Std.HashMap Nat β), AreKnown key f known → (all.foldl (mapOnceStep key f) (out, known)).1 = out ++ (all.map f).toArray := by
  induction all with
  | nil => intro out known _; simp
  | cons x rest ih =>
    intro out known hk
    rw [List.foldl_cons, List.map_cons]
    have push (y : β) : out.push y ++ (rest.map f).toArray = out ++ (y :: rest.map f).toArray := by
      apply Array.toList_inj.mp; simp
    cases hx : key x with
    | none =>
      have : mapOnceStep key f (out, known) x = (out.push (f x), known) := by simp [mapOnceStep, hx]
      rw [this, ih _ _ hk, push]
    | some n =>
      cases hn : known[n]? with
      | some y =>
        have : mapOnceStep key f (out, known) x = (out.push y, known) := by simp [mapOnceStep, hx, hn]
        obtain ⟨x', hx', hy⟩ := hk n y hn
        rw [this, ih _ _ hk, push, ← hy, h x' x n hx' hx]
      | none =>
        have : mapOnceStep key f (out, known) x = (out.push (f x), known.insert n (f x)) := by simp [mapOnceStep, hx, hn]
        rw [this, ih _ _ ?_, push]
        intro m y hm
        rw [Std.HashMap.getElem?_insert] at hm
        split at hm
        · next e => exact ⟨x, by rw [hx]; simpa using e, Option.some.inj hm⟩
        · exact hk m y hm

/-- Nobody can tell that the function was not computed for each element, if it gives the same for all with one key. -/
theorem mapOnce_eq_map (key : α → Option Nat) (f : α → β) (h : ∀ x y n, key x = some n → key y = some n → f x = f y) (all : Array α) : mapOnce key f all = all.map f := by
  have := foldl_mapOnceStep key f h all.toList (Array.emptyWithCapacity all.size) ∅ (by intro n y hn; simp at hn)
  rw [mapOnce, ← Array.foldl_toList, this]
  apply Array.toList_inj.mp; simp

/-! ## Results that are kept -/

/-- What a function gives for some of its arguments. -/
structure Kept [BEq α] [Hashable α] (f : α → β) where
  all : Std.HashMap α β := {}
  areOf : ∀ a b, all[a]? = some b → b = f a := by simp

namespace Kept

variable [BEq α] [Hashable α] {f : α → β}

instance : Inhabited (Kept f) := ⟨{}⟩

/-- What the function gives, computed only if it is not there. -/
def give (kept : Kept f) (a : α) : β := match kept.all[a]? with
  | some b => b
  | none => f a

/-- Nobody can tell whether a result was kept. -/
theorem give_eq (kept : Kept f) (a : α) : kept.give a = f a := by
  unfold give
  split
  · next b h => exact kept.areOf a b h
  · rfl

/-- One more result. -/
def keep [LawfulBEq α] [LawfulHashable α] : Kept f → (a : α) → (b : β) → b = f a → Kept f
  | { all, areOf }, a, b, h => {
    all := all.insert a b
    areOf := by
      intro a' b' h'
      rw [Std.HashMap.getElem?_insert] at h'
      split at h'
      · next e => rw [← eq_of_beq e, ← h]; exact (Option.some.inj h').symm
      · exact areOf a' b' h' }

end Kept

/-- Results that are kept for as long as they are asked for. When those of now weigh too much, they are those of before, whose own predecessors go; one of before that is asked for is one of now again. -/
structure Keeping [BEq α] [Hashable α] (f : α → β) where
  now : Kept f := {}
  before : Kept f := {}
  held : Nat := 0

namespace Keeping

variable [BEq α] [Hashable α] {f : α → β}

instance : Inhabited (Keeping f) := ⟨{}⟩

/-- One more result. `weight` says what one weighs with its argument, and `most` how much those of now may weigh together. -/
def add [LawfulBEq α] [LawfulHashable α] (most : Nat) (weight : β → Nat) (a : α) (own : { b : β // b = f a }) : Keeping f → Keeping f
  | { now, before, held } =>
    let more := weight own.1
    -- What is heavier than all that may be kept is not kept at all.
    if most < more then { now, before, held }
    else if held + more ≤ most then { now := now.keep a own.1 own.2, before, held := held + more }
    else { now := Kept.keep {} a own.1 own.2, before := now, held := more }

/-- The result for an argument, if it is there. -/
def find? [LawfulBEq α] [LawfulHashable α] (most : Nat) (weight : β → Nat) (a : α) : Keeping f → Option { b : β // b = f a } × Keeping f
  | { now, before, held } => match h : now.all[a]? with
    | some b => (some ⟨b, now.areOf a b h⟩, { now, before, held })
    | none => match h : before.all[a]? with
      | some b => let own := ⟨b, before.areOf a b h⟩; (some own, Keeping.add most weight a own { now, before, held })
      | none => (none, { now, before, held })

/-- What the function gives for an argument, and the results with it. -/
def give [LawfulBEq α] [LawfulHashable α] (most : Nat) (weight : β → Nat) (a : α) (kept : Keeping f) : { b : β // b = f a } × Keeping f := match kept.find? most weight a with
  | (some own, kept) => (own, kept)
  | (none, kept) => let own := ⟨f a, rfl⟩; (own, kept.add most weight a own)

/-- What the function gives for some arguments, by themselves. -/
def giveAll [LawfulBEq α] [LawfulHashable α] (most : Nat) (weight : α → β → Nat) (arguments : List α) (kept : Keeping f) : Kept f × Keeping f :=
  arguments.foldl (init := ({}, kept)) fun (all, kept) a => match kept.give most (weight a) a with
    | (own, kept) => (all.keep a own.1 own.2, kept)

end Keeping

/-! ## Things that are compared often -/

/-- Something with its hash, which is worked out when it is asked for first, and then no more: a texture is a part of what every draw is asked with. -/
structure Marked (α : Type) [Hashable α] where
  is : α
  mark : Thunk UInt64 := .mk fun _ => hash is
  isMark : mark.get = hash is := by rfl

namespace Marked

variable {α : Type} [Hashable α]

instance : Hashable (Marked α) := ⟨(·.mark.get)⟩

instance [Inhabited α] : Inhabited (Marked α) := ⟨{ is := default }⟩

private theorem eq_of_is {a b : Marked α} (h : a.is = b.is) : a = b := by
  obtain ⟨x, ⟨m⟩, hm⟩ := a
  obtain ⟨y, ⟨n⟩, hn⟩ := b
  have h : x = y := h
  have e : m = n := funext fun _ => hm.trans ((congrArg hash h).trans hn.symm)
  subst h e
  rfl

/-- Two things with other hashes are not the same one, and need no look at what they are. -/
instance [DecidableEq α] : DecidableEq (Marked α) := fun a b =>
  if h : a.mark.get = b.mark.get then
    if h' : a.is = b.is then isTrue (eq_of_is h') else isFalse fun e => h' (congrArg _ e)
  else isFalse fun e => h (congrArg (·.mark.get) e)

/-- Something else in its place. Who has the only one of it can change it where it is. -/
def change (one : Marked α) (to : α → α) : Marked α := match one with
  | { is, .. } => { is := to is }

end Marked

end Shaders
