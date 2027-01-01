/-!
# The memory of C++

The functions of Node's C++ are Lean functions (spec 021 DEC-11). What has an address is in a store: a list of objects, each the bytes that it has. A pointer
says which object, and how many bytes behind its beginning. So a structure read as another one, a union, or data behind a structure in one piece of memory are
what they are for the compiled program. A function gets the store and gives it back, or stops with the reason.
-/

namespace Node.Cpp

/-- A pointer. -/
inductive Ptr where
  /-- A number as a pointer, that leads to no object. 0 is null; the system has others, such as `MAP_FAILED`. -/
  | address (n : Nat)
  /-- A place in an object of the store: so many bytes behind its beginning. -/
  | to (object : Nat) (at_ : Nat)
  /-- A function, by its number in the program. -/
  | code (function : Nat)
  /-- A value of JavaScript, by its number: what a `v8::Local` leads to. Only V8's API looks behind it. -/
  | handle (value : Nat)
deriving DecidableEq, Repr, Inhabited

@[match_pattern] abbrev Ptr.null : Ptr := .address 0

/-- A byte in memory. -/
inductive Byte where
  /-- Nobody has written it. -/
  | blank
  | number (n : UInt8)
  /-- One of the eight bytes of a pointer: which one. Null is eight zeros. -/
  | pointer (p : Ptr) (i : Nat)
deriving DecidableEq, Repr, Inhabited

/-- Why a function doesn't go on. -/
inductive Stop where
  /-- `CHECK(…)` does not hold, or `abort()` was called. -/
  | check (place : String)
  /-- C++ gives it no meaning. -/
  | undefined (what : String)
  /-- What isn't there yet, by its name. -/
  | missing (what : String)
  /-- What nobody is going to write, by its name (spec 021 FR21). -/
  | unsupported (what : String)
  /-- It never ends. -/
  | forever
deriving DecidableEq, Repr, Inhabited

/-- The objects, each with its bytes; nothing where one has ended. -/
abbrev Store := Array (Option (Array Byte))

/-- What a function of C++ gives: its value with the memory behind it, or why it stopped. -/
inductive Answer (α : Type) where
  | ok (value : α) (σ : Store)
  | error (why : Stop)
deriving Inhabited

/-- The value alone, or why there is none. -/
def Answer.value {α : Type} : Answer α → Except Stop α
  | .ok a _ => .ok a
  | .error why => .error why

/-- A function of C++. -/
def M (α : Type) := Store → Answer α

namespace M

@[always_inline, inline] protected def pure {α : Type} (a : α) : M α := fun σ => .ok a σ
@[always_inline, inline] protected def bind {α β : Type} (x : M α) (f : α → M β) : M β := fun σ => match x σ with
  | .ok a σ => f a σ
  | .error why => .error why
@[always_inline, inline] def run {α : Type} (x : M α) (σ : Store) : Answer α := x σ

end M

instance : Monad M where
  pure := M.pure
  bind := M.bind

section Order

open Lean.Order

/-- The least of all answers is that of a function that never ends. So a function can call itself without a proof that it ends. -/
instance {α : Type} : CCPO (Answer α) := inferInstanceAs (CCPO (FlatOrder (Answer.error Stop.forever : Answer α)))
instance {α : Type} : CCPO (M α) := inferInstanceAs (CCPO (Store → Answer α))

instance : MonoBind M where
  bind_mono_left {_ _ a₁ a₂ f} h := fun σ => by
    have h := h σ
    show (match a₁ σ with | .ok a σ => f a σ | .error why => .error why) ⊑ (match a₂ σ with | .ok a σ => f a σ | .error why => .error why)
    generalize a₁ σ = x at h
    generalize a₂ σ = y at h
    cases h with
    | bot => exact FlatOrder.rel.bot
    | refl => exact FlatOrder.rel.refl
  bind_mono_right {_ _ a f₁ f₂} h := fun σ => by
    show (match a σ with | .ok a σ => f₁ a σ | .error why => .error why) ⊑ (match a σ with | .ok a σ => f₂ a σ | .error why => .error why)
    cases a σ with
    | error _ => exact FlatOrder.rel.refl
    | ok a σ => exact h a σ

end Order

/-- What a loop of C++ goes over: as many rounds as it takes. -/
structure Rounds

/-- A loop. One that never ends is `Stop.forever`; Lean's own `repeat` would give any answer then. -/
@[specialize] def Rounds.go {β : Type} (f : Unit → β → M (ForInStep β)) (b : β) : M β := do
  match ← f () b with
  | .done b => pure b
  | .yield b => Rounds.go f b
partial_fixpoint

@[always_inline, instance_reducible] instance : ForIn M Rounds Unit := ⟨fun _ b f => Rounds.go f b⟩

open Lean.Order in
/-- A loop does more when what is done in it does more. -/
theorem Rounds.go_mono {β : Type} {f g : Unit → β → M (ForInStep β)} (h : ∀ b, f () b ⊑ g () b) : Rounds.go f ⊑ Rounds.go g := by
  refine Rounds.go.fixpoint_induct f (· ⊑ Rounds.go g) (fun c hc hle => csup_le hc hle) fun go ih b => ?_
  show _ ⊑ Rounds.go g b
  rw [Rounds.go]
  refine PartialOrder.rel_trans (MonoBind.bind_mono_left (h b)) (MonoBind.bind_mono_right fun s => ?_)
  cases s with
  | done b => exact PartialOrder.rel_refl
  | yield b => exact ih b

open Lean.Order in
/-- With this, a function can call itself in a loop. -/
@[partial_fixpoint_monotone]
theorem monotone_rounds {γ : Type} [PartialOrder γ] {β : Type} (l : Rounds) (b : β) (f : γ → Unit → β → M (ForInStep β)) (hf : monotone f) :
    monotone fun x => (forIn l b (f x) : M β) := fun _ _ h => Rounds.go_mono (fun b => hf _ _ h () b) b

def stop {α : Type} (why : Stop) : M α := fun _ => .error why
def undefined {α : Type} (what : String) : M α := stop (.undefined what)
def missing {α : Type} (what : String) : M α := stop (.missing what)
def unsupported {α : Type} (what : String) : M α := stop (.unsupported what)

/-! ## Pointers -/

namespace Ptr

/-- So many bytes further. -/
def plus : Ptr → Nat → Ptr
  | .to o k, n => .to o (k + n)
  | .address a, n => .address (a + n)
  | p, _ => p

/-- So many bytes back: from a base to the class that has it. -/
def minus : Ptr → Nat → Ptr
  | .to o k, n => .to o (k - n)
  | .address a, n => .address (a - n)
  | p, _ => p

end Ptr

@[inherit_doc] infixl:65 " +ₚ " => Ptr.plus
@[inherit_doc] infixl:65 " -ₚ " => Ptr.minus

/-- `p + n`, where each element has `size` bytes. -/
def forward (p : Ptr) (n : Int) (size : Nat) : M Ptr := match p with
  | .to o k => if 0 ≤ (k : Int) + n * size then pure (.to o ((k : Int) + n * size).toNat) else undefined "a pointer before its object"
  | .address a => if 0 ≤ (a : Int) + n * size then pure (.address ((a : Int) + n * size).toNat) else undefined "a pointer before all memory"
  | p => if n = 0 then pure p else undefined "a number of elements behind what is no array"

/-- `p - q`, where each element has `size` bytes. -/
def distance (p q : Ptr) (size : Nat) : M Int := match p, q with
  | .to o k, .to o' k' => if o = o' then pure (((k : Int) - (k' : Int)) / size) else undefined "the distance of pointers into two objects"
  | .address a, .address b => pure (((a : Int) - (b : Int)) / size)
  | _, _ => undefined "the distance of pointers into two objects"

/-- `p < q`. For pointers into two objects C++ leaves it open; the order here is that of the objects. -/
def before : Ptr → Ptr → Bool
  | .to o k, .to o' k' => if o = o' then decide (k < k') else decide (o < o')
  | .address a, .address b => decide (a < b)
  | .address _, .to .. => true
  | _, _ => false

/-! ## Objects -/

/-- The object that a number of the store means. -/
def objectOf (σ : Store) (o : Nat) : Except Stop (Array Byte) := match σ[o]? with
  | some (some b) => .ok b
  | _ => .error (.undefined "a place in an object that has ended")

/-- The number that `n` bytes from `k` on are, the lowest one first. -/
def numberAt (b : Array Byte) (k : Nat) : (n : Nat) → Except Stop Nat
  | 0 => .ok 0
  | n + 1 => match b[k]? with
    | some (.number x) => match numberAt b (k + 1) n with
      | .ok rest => .ok (x.toNat + 256 * rest)
      | .error why => .error why
    | some .blank => .error (.undefined "a read of what was never written")
    | some (.pointer ..) => .error (.missing "a number from the bytes of a pointer")
    | none => .error (.undefined "a read outside of an object")

/-- Whether the next `n` bytes are those of a pointer, from its byte `i` on. -/
def goesOn (b : Array Byte) (p : Ptr) (k i : Nat) : (n : Nat) → Bool
  | 0 => true
  | n + 1 => b[k]? == some (.pointer p i) && goesOn b p (k + 1) (i + 1) n

/-- The pointer that the eight bytes from `k` on are. -/
def pointerAt (b : Array Byte) (k : Nat) : Except Stop Ptr := match b[k]? with
  | some (.pointer p 0) => if goesOn b p (k + 1) 1 7 then .ok p else .error (.missing "a pointer with other bytes in it")
  | some (.pointer ..) => .error (.missing "a part of a pointer")
  | _ => (numberAt b k 8).map .address

/-- The lowest `n` bytes of a number. -/
def digits (value : Nat) : (n : Nat) → List Byte
  | 0 => []
  | n + 1 => .number value.toUInt8 :: digits (value / 256) n

/-- The eight bytes of a pointer. -/
def bytesOf : Ptr → List Byte
  | .address n => digits n 8
  | p => [.pointer p 0, .pointer p 1, .pointer p 2, .pointer p 3, .pointer p 4, .pointer p 5, .pointer p 6, .pointer p 7]

/-- An object with other bytes from `k` on. -/
def patch (b : Array Byte) (k : Nat) : List Byte → Array Byte
  | [] => b
  | x :: xs => patch (b.setIfInBounds k x) (k + 1) xs

/-- The bytes of an object, all of them. -/
def objectAt (o : Nat) : M (Array Byte) := fun σ => match objectOf σ o with
  | .ok b => .ok b σ
  | .error why => .error why

/-- How many bytes an object has. -/
def sizeAt (σ : Store) (o : Nat) : Except Stop Nat := match σ[o]? with
  | some (some b) => .ok b.size
  | _ => .error (.undefined "a place in an object that has ended")

/-- Writes bytes one behind the other. -/
def writeBytes (p : Ptr) (bytes : List Byte) : M Unit := fun σ => match p with
  | .to o k => match sizeAt σ o with
    | .ok n => if k + bytes.length ≤ n then .ok () (σ.modify o (·.map (patch · k bytes))) else .error (.undefined "a write outside of an object")
    | .error why => .error why
  | _ => .error (.undefined "a write to what is no object")

/-- `n` bytes as they are, also those that nobody has written. -/
def readBytes (p : Ptr) (n : Nat) : M (List Byte) := fun σ => match p with
  | .to o k => match objectOf σ o with
    | .ok b => if k + n ≤ b.size then .ok (b.extract k (k + n)).toList σ else .error (.undefined "a read outside of an object")
    | .error why => .error why
  | _ => .error (.undefined "a read of what is no object")

/-- `*to = *from` for so many bytes. The two may overlap. -/
def copy (n : Nat) (to_ from_ : Ptr) : M Unit := if n = 0 then pure () else do writeBytes to_ (← readBytes from_ n)

/-- So many zeros. -/
def zero (n : Nat) (p : Ptr) : M Unit := if n = 0 then pure () else writeBytes p (List.replicate n (.number 0))

/-- An object that begins once more: nobody has written its bytes. -/
def blankOut (n : Nat) (p : Ptr) : M Unit := if n = 0 then pure () else writeBytes p (List.replicate n .blank)

/-- A new object, with a pointer to it. -/
def alloc (n : Nat) : M Ptr := fun σ => .ok (.to σ.size 0) (σ.push (some (Array.replicate n .blank)))

/-- A new object with these bytes. -/
def allocWith (b : Array Byte) : M Ptr := fun σ => .ok (.to σ.size 0) (σ.push (some b))

/-- `operator delete(p)` -/
def free (p : Ptr) : M Unit := fun σ => match p with
  | .null => .ok () σ
  | .to o 0 => match σ[o]? with
    | some (some _) => .ok () (σ.setIfInBounds o none)
    | _ => .error (.undefined "memory that was given back already")
  | _ => .error (.undefined "memory that nobody gave")

/-- The beginning of the object that a pointer leads into: what `delete` gives back when it had a base. -/
def beginning (p : Ptr) : M Ptr := match p with
  | .to o _ => pure (.to o 0)
  | p => pure p

/-- How many elements of so many bytes an array from `new T[n]` has. -/

def countOf (p : Ptr) (size : Nat) : M Nat := fun σ => match p with
  | .to o _ => match sizeAt σ o with
    | .ok n => .ok (n / size) σ
    | .error why => .error why
  | _ => .ok 0 σ

/-! ## The variables of a program, as they are before it begins -/

/-- An object with these bytes, and zeros behind them. -/
def filled (size : Nat) (bytes : List Byte) : Option (Array Byte) := some (patch (Array.replicate size (.number 0)) 0 bytes)

def zeros (size : Nat) : Option (Array Byte) := some (Array.replicate size (.number 0))

/-- An array of numbers of `n` bytes, and zeros behind them. -/
def numbers (size n : Nat) (all : List Nat) : Option (Array Byte) := filled size (all.flatMap (digits · n))

/-- A text of C, whose units have `n` bytes each: its characters, all below 128, and a zero behind them. -/
def text (n : Nat) (s : String) : Option (Array Byte) := numbers (n * (s.length + 1)) n (s.toList.map Char.toNat)

/-- An array of structures of `stride` bytes with a number at each of the places `form`, which say how many bytes it has, too. -/
def table (size stride : Nat) (form : List (Nat × Nat)) (all : List Nat) : Option (Array Byte) :=
  some (go (Array.replicate size (.number 0)) 0 form all)
where
  go (b : Array Byte) (start : Nat) : List (Nat × Nat) → List Nat → Array Byte
    | _, [] => b
    | [], v :: all => match form with
      | (k, n) :: rest => go (patch b (start + stride + k) (digits v n)) (start + stride) rest all
      | [] => b
    | (k, n) :: rest, v :: all => go (patch b (start + k) (digits v n)) start rest all

/-- An object with some bytes at some places, and zeros between them. -/
def made (size : Nat) (parts : List (Nat × List Byte)) : Option (Array Byte) :=
  some (parts.foldl (fun b (k, bytes) => patch b k bytes) (Array.replicate size (.number 0)))

end Node.Cpp
