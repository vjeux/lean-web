/-!
# The memory of C++

The functions of Node's C++ are Lean functions (spec 021 DEC-11). What has an address is in a store: a list of objects, each the bytes that it has. A pointer
says which object, and how many bytes behind its beginning. So a structure read as another one, a union, or data behind a structure in one piece of memory are
what they are for the compiled program. A function gets the store and gives it back, or stops with the reason.

Around the store is a world, that C++ hands on without looking into it: what the functions of others work with, the values of JavaScript and the files of a system. Only the memory
of an `ArrayBuffer` is both sides'. It's a block of the world that the store names, and C++ reads and writes its bytes as those of any object.
-/

namespace Node.Cpp

/-- A pointer. -/
inductive Ptr where
  /-- A number as a pointer, that leads to no object. 0 is null; the system has others, such as `MAP_FAILED`. -/
  | address (n : Nat)
  /-- A place in an object of the store: so many bytes behind its beginning. -/
  | to (object : Nat) (at_ : Nat)
  /-- So many bytes before the beginning of an object, at least one. C++ gives such a pointer no meaning ([expr.add], 4), and processors do: merve begins with the one before its text, and goes forward from there. Nothing can be read there. -/
  | ahead (object : Nat) (by_ : Nat)
  /-- A function, by its number in the program. -/
  | code (function : Nat)
  /-- What eight bytes are that nobody has written, for a function that saves them and puts them back, whatever they are (`loadKept`). -/
  | unwritten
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
  /-- What never is, as long as the Lean around it does what it says: a mistake of ours, and nothing that is to be written. -/
  | broken (what : String)
  /-- More than there is room for here: an object of 2^32 bytes, or 2^30 of them. -/
  | limit (what : String)
  /-- It has asked for what takes steps of others, such as a function of JavaScript. What it asks stands in the world, and it begins anew once there is an answer. -/
  | asks
  /-- It never ends. -/
  | forever
deriving DecidableEq, Repr, Inhabited

/-- An object of the store. -/
inductive Object where
  /-- One that has ended. No other object gets its number. -/
  | ended
  /-- One that is C++'s alone, with its bytes. -/
  | bytes (all : Array Byte)
  /-- One whose bytes are a block of the world, by its number there. -/
  | block (number : Nat)
deriving DecidableEq, Repr, Inhabited

/-- The objects, by their numbers. -/
abbrev Store := Array Object

/-- What is around the store: a world, and the blocks of bytes in it. Whoever runs a program of C++ says what its world is, and nothing that is proved of a function here depends on it. The compiler makes
no function anew for a world, since a program has thousands that call each other. -/
@[nospecialize] class Surroundings where
  World : Type
  /-- Some world: what a function that never ends leaves of one. -/
  any : World
  /-- How many bytes a block has. -/
  size : World → (block : Nat) → Nat
  /-- So many bytes of a block from a place on, or fewer where it ends before. -/
  read : World → (block at_ n : Nat) → List UInt8
  /-- The world with other bytes in a block from a place on. -/
  write : World → (block at_ : Nat) → List UInt8 → World

/-- Nothing is around the store. -/
@[instance_reducible] def alone : Surroundings where
  World := Unit
  any := ()
  size _ _ := 0
  read _ _ _ _ := []
  write world _ _ _ := world

variable [Surroundings]

/-- All that a function of C++ gets and gives back. -/
structure State where
  store : Store
  world : Surroundings.World

instance : Inhabited State := ⟨#[], Surroundings.any⟩

/-- What a function of C++ gives: its value, or why it stopped; and what it leaves behind. -/
inductive Answer (α : Type) where
  | ok (value : α) (σ : State)
  | error (why : Stop) (σ : State)

instance {α : Type} : Inhabited (Answer α) := ⟨.error default default⟩

/-- The value alone, or why there is none. -/
def Answer.value {α : Type} : Answer α → Except Stop α
  | .ok a _ => .ok a
  | .error why _ => .error why

/-- A function of C++. -/
def M (α : Type) := State → Answer α

namespace M

@[always_inline, inline] protected def pure {α : Type} (a : α) : M α := fun σ => .ok a σ
@[always_inline, inline] protected def bind {α β : Type} (x : M α) (f : α → M β) : M β := fun σ => match x σ with
  | .ok a σ => f a σ
  | .error why σ => .error why σ
@[always_inline, inline] def run {α : Type} (x : M α) (σ : State) : Answer α := x σ

end M

instance : Monad M where
  pure := M.pure
  bind := M.bind

section Order

open Lean.Order

/-- The least of all answers is that of a function that never ends. So a function can call itself without a proof that it ends. -/
instance {α : Type} : CCPO (Answer α) := inferInstanceAs (CCPO (FlatOrder (Answer.error Stop.forever default : Answer α)))
instance {α : Type} : CCPO (M α) := inferInstanceAs (CCPO (State → Answer α))

instance : MonoBind M where
  bind_mono_left {_ _ a₁ a₂ f} h := fun σ => by
    have h := h σ
    show (match a₁ σ with | .ok a σ => f a σ | .error why σ => .error why σ) ⊑ (match a₂ σ with | .ok a σ => f a σ | .error why σ => .error why σ)
    generalize a₁ σ = x at h
    generalize a₂ σ = y at h
    cases h with
    | bot => exact FlatOrder.rel.bot
    | refl => exact FlatOrder.rel.refl
  bind_mono_right {_ _ a f₁ f₂} h := fun σ => by
    show (match a σ with | .ok a σ => f₁ a σ | .error why σ => .error why σ) ⊑ (match a σ with | .ok a σ => f₂ a σ | .error why σ => .error why σ)
    cases a σ with
    | error _ _ => exact FlatOrder.rel.refl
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

def stop {α : Type} (why : Stop) : M α := fun σ => .error why σ
def undefined {α : Type} (what : String) : M α := stop (.undefined what)
def missing {α : Type} (what : String) : M α := stop (.missing what)
def unsupported {α : Type} (what : String) : M α := stop (.unsupported what)
def broken {α : Type} (what : String) : M α := stop (.broken what)
def limit {α : Type} (what : String) : M α := stop (.limit what)

/-! ## Pointers -/

namespace Ptr

/-- The pointer that is so many bytes from the beginning of an object, behind it or before it. -/
def fromStart (o : Nat) : Int → Ptr
  | .ofNat k => .to o k
  | .negSucc k => .ahead o (k + 1)

/-- The object that a pointer goes with, and how far it is from its beginning. -/
def place? : Ptr → Option (Nat × Int)
  | .to o k => some (o, k)
  | .ahead o k => some (o, -k)
  | _ => none

/-- So many bytes further. -/
def plus : Ptr → Nat → Ptr
  | .to o k, n => .to o (k + n)
  | .address a, n => .address (a + n)
  | .ahead o k, n => fromStart o ((n : Int) - k)
  | p, _ => p

/-- So many bytes back: from a base to the class that has it. -/
def minus : Ptr → Nat → Ptr
  | .to o k, n => fromStart o ((k : Int) - n)
  | .address a, n => .address (a - n)
  | .ahead o k, n => .ahead o (k + n)
  | p, _ => p

end Ptr

@[inherit_doc] infixl:65 " +ₚ " => Ptr.plus
@[inherit_doc] infixl:65 " -ₚ " => Ptr.minus

/-- `p + n`, where each element has `size` bytes. -/
def forward (p : Ptr) (n : Int) (size : Nat) : M Ptr := match p with
  | .to o k => pure (.fromStart o ((k : Int) + n * size))
  | .ahead o k => pure (.fromStart o (n * size - k))
  | .address a => if 0 ≤ (a : Int) + n * size then pure (.address ((a : Int) + n * size).toNat) else undefined "a pointer before all memory"
  | p => if n = 0 then pure p else undefined "a number of elements behind what is no array"

/-- `p - q`, where each element has `size` bytes. -/
def distance (p q : Ptr) (size : Nat) : M Int := match p, q with
  | .to o k, .to o' k' => if o = o' then pure (((k : Int) - (k' : Int)) / size) else undefined "the distance of pointers into two objects"
  | .address a, .address b => pure (((a : Int) - (b : Int)) / size)
  | p, q => match p.place?, q.place? with
    | some (o, i), some (o', j) => if o = o' then pure ((i - j) / size) else undefined "the distance of pointers into two objects"
    | _, _ => undefined "the distance of pointers into two objects"

/-- `p < q`. For pointers into two objects C++ leaves it open; the order here is that of the objects. -/
def before : Ptr → Ptr → Bool
  | .to o k, .to o' k' => if o = o' then decide (k < k') else decide (o < o')
  | .address a, .address b => decide (a < b)
  | .address _, .to .. => true
  | p, q => match p.place?, q.place? with
    | some (o, i), some (o', j) => if o = o' then decide (i < j) else decide (o < o')
    | _, _ => false

/-! ### An address as a number

Which numbers addresses have is open ([expr.reinterpret.cast], 4), but a pointer comes back from its number (5). Here the object `o` begins at 2^62 + 2^32 * o, so that it has every alignment, and a function stands
at a multiple of 16 from 2^61 on. Every other number is the address of nothing. -/

/-- The number of an address. An object with more than 2^32 bytes or one behind 2^30 others has none (`hasNumber`). -/
def Ptr.number : Ptr → Nat
  | .address n => n
  | .to o k => 2 ^ 62 + o * 2 ^ 32 + k
  | .code n => 2 ^ 61 + 16 * n
  | .ahead o k => 2 ^ 62 + o * 2 ^ 32 - k
  | .unwritten => 2 ^ 63

/-- The pointer with a number. -/
def Ptr.ofNumber (n : Nat) : Ptr :=
  if n < 2 ^ 61 ∨ 2 ^ 63 ≤ n then .address n
  else if n < 2 ^ 62 then if (n - 2 ^ 61) % 16 = 0 then .code ((n - 2 ^ 61) / 16) else .address n
  else .to ((n - 2 ^ 62) / 2 ^ 32) ((n - 2 ^ 62) % 2 ^ 32)

/-- Whether a pointer has a number of its own. -/
def Ptr.hasNumber : Ptr → Bool
  | .address n => decide (n < 2 ^ 61 ∨ 2 ^ 63 ≤ n)
  | .to o k => decide (o < 2 ^ 30 ∧ k < 2 ^ 32)
  | .code n => decide (n < 2 ^ 57)
  | .ahead .. | .unwritten => false

omit [Surroundings] in
/-- A pointer comes back from its number. -/
theorem Ptr.ofNumber_number {p : Ptr} (h : p.hasNumber) : Ptr.ofNumber p.number = p := by
  cases p with
  | address n =>
    have h : n < 2 ^ 61 ∨ 2 ^ 63 ≤ n := of_decide_eq_true h
    show Ptr.ofNumber n = _
    unfold Ptr.ofNumber
    split
    · rfl
    · exfalso; omega
  | to o k =>
    have h : o < 2 ^ 30 ∧ k < 2 ^ 32 := of_decide_eq_true h
    show Ptr.ofNumber (2 ^ 62 + o * 2 ^ 32 + k) = _
    unfold Ptr.ofNumber
    split
    · exfalso; omega
    · split
      · exfalso; omega
      · rw [show (2 ^ 62 + o * 2 ^ 32 + k - 2 ^ 62) / 2 ^ 32 = o by omega, show (2 ^ 62 + o * 2 ^ 32 + k - 2 ^ 62) % 2 ^ 32 = k by omega]
  | code n =>
    have h : n < 2 ^ 57 := of_decide_eq_true h
    show Ptr.ofNumber (2 ^ 61 + 16 * n) = _
    unfold Ptr.ofNumber
    split
    · exfalso; omega
    · split
      · split
        · rw [show (2 ^ 61 + 16 * n - 2 ^ 61) / 16 = n by omega]
        · exfalso; omega
      · exfalso; omega
  | ahead => cases h
  | unwritten => cases h

/-! ## Objects -/

/-- The number of a byte. A byte of a pointer is that of its number. -/
def Byte.value : Byte → Except Stop UInt8
  | .number n => .ok n
  | .blank => .error (.undefined "a read of what was never written")
  | .pointer p i => if p.hasNumber then .ok (p.number / 256 ^ i).toUInt8 else .error (.limit "the number of such an address")

/-- The number that `n` bytes from `k` on are, the lowest one first. -/
def numberAt (b : Array Byte) (k : Nat) : (n : Nat) → Except Stop Nat
  | 0 => .ok 0
  | n + 1 => match b[k]? with
    | some x => match x.value with
      | .ok x => match numberAt b (k + 1) n with
        | .ok rest => .ok (x.toNat + 256 * rest)
        | .error why => .error why
      | .error why => .error why
    | none => .error (.undefined "a read outside of an object")

/-- Whether the next `n` bytes are those of a pointer, from its byte `i` on. -/
def goesOn (b : Array Byte) (p : Ptr) (k i : Nat) : (n : Nat) → Bool
  | 0 => true
  | n + 1 => b[k]? == some (.pointer p i) && goesOn b p (k + 1) (i + 1) n

/-- The pointer that the eight bytes from `k` on are. -/
def pointerAt (b : Array Byte) (k : Nat) : Except Stop Ptr := match b[k]? with
  | some (.pointer p 0) => if goesOn b p (k + 1) 1 7 then .ok p else (numberAt b k 8).map .ofNumber
  | _ => (numberAt b k 8).map .ofNumber

/-- The lowest `n` bytes of a number. -/
def digits (value : Nat) : (n : Nat) → List Byte
  | 0 => []
  | n + 1 => .number value.toUInt8 :: digits (value / 256) n

/-- The eight bytes of a pointer. -/
def bytesOf : Ptr → List Byte
  | .address n => digits n 8
  | .unwritten => [.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank]
  | p => [.pointer p 0, .pointer p 1, .pointer p 2, .pointer p 3, .pointer p 4, .pointer p 5, .pointer p 6, .pointer p 7]

/-- An object with other bytes from `k` on. -/
def patch (b : Array Byte) (k : Nat) : List Byte → Array Byte
  | [] => b
  | x :: xs => patch (b.setIfInBounds k x) (k + 1) xs

/-- An answer that changes nothing. -/
@[always_inline, inline] def told {α : Type} (x : Except Stop α) : M α := fun σ => match x with
  | .ok a => .ok a σ
  | .error why => .error why σ

/-- What `f` reads in the object that a pointer leads into. It gets bytes, and where the place is among them: all of the object, or of a block only `n` from the place on, and without `n` all that are behind it. -/
@[inline] def look {α : Type} (p : Ptr) (n : Option Nat) (f : Array Byte → Nat → Except Stop α) : M α := fun σ => match p with
  | .to o k => match σ.store[o]? with
    | some (.bytes b) => told (f b k) σ
    | some (.block r) => told (f ((Surroundings.read σ.world r k (n.getD (Surroundings.size σ.world r - k))).map .number).toArray 0) σ
    | _ => .error (.undefined "a place in an object that has ended") σ
  | _ => .error (.undefined "a read of what is no object") σ

/-- How many bytes an object has. -/
def sizeAt (σ : State) (o : Nat) : Except Stop Nat := match σ.store[o]? with
  | some (.bytes b) => .ok b.size
  | some (.block r) => .ok (Surroundings.size σ.world r)
  | _ => .error (.undefined "a place in an object that has ended")

/-- The block that an object is, if it's one. -/
def blockAt (σ : State) (o : Nat) : Option Nat := match σ.store[o]? with
  | some (.block r) => some r
  | _ => none

/-- Bytes as numbers: those of a pointer are its number's. -/
def numbersOf : List Byte → Except Stop (List UInt8)
  | [] => .ok []
  | b :: rest => match b.value, numbersOf rest with
    | .ok n, .ok rest => .ok (n :: rest)
    | .error why, _ | _, .error why => .error why

/-- Writes bytes one behind the other. -/
def writeBytes (p : Ptr) (bytes : List Byte) : M Unit := fun σ => match p with
  | .to o k => match sizeAt σ o with
    | .ok n => match decide (k + bytes.length ≤ n), blockAt σ o with
      | true, none => .ok () { σ with store := σ.store.modify o fun | .bytes b => .bytes (patch b k bytes) | x => x }
      | true, some r => match numbersOf bytes with
        | .ok all => .ok () { σ with world := Surroundings.write σ.world r k all }
        | .error why => .error why σ
      | false, _ => .error (.undefined "a write outside of an object") σ
    | .error why => .error why σ
  | _ => .error (.undefined "a write to what is no object") σ

/-- `n` bytes as they are, also those that nobody has written. -/
def readBytes (p : Ptr) (n : Nat) : M (List Byte) := look p (some n) fun b k =>
  if k + n ≤ b.size then .ok (b.extract k (k + n)).toList else .error (.undefined "a read outside of an object")

/-- `*to = *from` for so many bytes. The two may overlap. -/
def copy (n : Nat) (to_ from_ : Ptr) : M Unit := if n = 0 then pure () else do writeBytes to_ (← readBytes from_ n)

/-- So many zeros. -/
def zero (n : Nat) (p : Ptr) : M Unit := if n = 0 then pure () else writeBytes p (List.replicate n (.number 0))

/-- An object that begins once more: nobody has written its bytes. -/
def blankOut (n : Nat) (p : Ptr) : M Unit := if n = 0 then pure () else writeBytes p (List.replicate n .blank)

/-- A new object, with a pointer to it. -/
def allocAs (x : Object) : M Ptr := fun σ => .ok (.to σ.store.size 0) { σ with store := σ.store.push x }

/-- A new object whose bytes nobody has written. -/
def alloc (n : Nat) : M Ptr := allocAs (.bytes (Array.replicate n .blank))

/-- A new object with these bytes. -/
def allocWith (b : Array Byte) : M Ptr := allocAs (.bytes b)

/-- `operator delete(p)` -/
def free (p : Ptr) : M Unit := fun σ => match p with
  | .null => .ok () σ
  | .to o 0 => match sizeAt σ o with
    | .ok _ => .ok () { σ with store := σ.store.setIfInBounds o .ended }
    | .error _ => .error (.undefined "memory that was given back already") σ
  | _ => .error (.undefined "memory that nobody gave") σ

/-- The beginning of the object that a pointer leads into: what `delete` gives back when it had a base. -/
def beginning (p : Ptr) : M Ptr := match p with
  | .to o _ => pure (.to o 0)
  | p => pure p

/-- How many elements of so many bytes an array from `new T[n]` has. -/

def countOf (p : Ptr) (size : Nat) : M Nat := fun σ => match p with
  | .to o _ => told ((sizeAt σ o).map (· / size)) σ
  | _ => .ok 0 σ

/-! ## The variables of a program, as they are before it begins -/

/-- An object with these bytes, and zeros behind them. -/
def filled (size : Nat) (bytes : List Byte) : Object := .bytes (patch (Array.replicate size (.number 0)) 0 bytes)

def zeros (size : Nat) : Object := .bytes (Array.replicate size (.number 0))

/-- An array of numbers of `n` bytes, and zeros behind them. -/
def numbers (size n : Nat) (all : List Nat) : Object := filled size (all.flatMap (digits · n))

/-- A text of C, whose units have `n` bytes each: its characters, all below 128, and a zero behind them. -/
def text (n : Nat) (s : String) : Object := numbers (n * (s.length + 1)) n (s.toList.map Char.toNat)

/-- An array of structures of `stride` bytes with a number at each of the places `form`, which say how many bytes it has, too. -/
def table (size stride : Nat) (form : List (Nat × Nat)) (all : List Nat) : Object :=
  .bytes (go (Array.replicate size (.number 0)) 0 form all)
where
  go (b : Array Byte) (start : Nat) : List (Nat × Nat) → List Nat → Array Byte
    | _, [] => b
    | [], v :: all => match form with
      | (k, n) :: rest => go (patch b (start + stride + k) (digits v n)) (start + stride) rest all
      | [] => b
    | (k, n) :: rest, v :: all => go (patch b (start + k) (digits v n)) start rest all

/-- An object with some bytes at some places, and zeros between them. -/
def made (size : Nat) (parts : List (Nat × List Byte)) : Object :=
  .bytes (parts.foldl (fun b (k, bytes) => patch b k bytes) (Array.replicate size (.number 0)))

end Node.Cpp
