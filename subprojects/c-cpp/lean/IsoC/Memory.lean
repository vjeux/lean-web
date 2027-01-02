import Std.Data.TreeMap
import Atomics.Actions
import Atomics.Race
import IsoC.Representation

/-!
# Objects in memory

C23 6.2.4, 6.2.6 and 6.5.1p6, and TS 6010 for what a pointer may be used for. Each object, and each allocation, is a storage instance of its own: so many bytes at an address that nobody knows before, as long as it lives. A pointer knows which
storage instance it is from, and using it for another one, for a place outside of it, after its end, or for a value of another type than the text allows, has no meaning.
-/

namespace IsoC

/-- C23 6.2.4p1/1, 6.2.4p1/2, and the objects with temporary lifetime of C23 6.2.4p8. An object of a thread, or of a block, has the number of the thread (C23 6.2.4p4, 6.2.4p5). -/
inductive Duration where
  /-- C23 6.2.4p3/1 -/
  | static
  /-- C23 6.2.4p4/1, 6.2.4p4/3 -/
  | thread (number : Nat)
  /-- C23 6.2.4p5/1 -/
  | automatic (thread : Nat)
  | allocated
  | temporary
deriving DecidableEq, Repr, Inhabited

/-- A storage instance that lives (TS 6010 6.1.2.1p2) (C23 3.18p1/2). -/
structure Storage where
  /-- C23 6.2.4p2/2 -/
  address : Nat
  /-- C23 6.7.3.2p18/2 -/
  bytes : Array Byte
  duration : Duration
  /-- The declared type of the object, with the lengths of its arrays; none for an allocation (C23 6.5.1p6/1). -/
  declared : Option Ty := none
  /-- The effective types of what was stored where there is no declared one: by the place, the size and the type (C23 6.5.1p6/2). -/
  effective : Std.TreeMap Nat (Nat × Ty) := {}
  /-- A string literal, which nobody may change (C23 6.4.6p7/2). -/
  isLiteral : Bool := false
  /-- Whether something in the declared type is `const` or `volatile`, and whether something in it is atomic. -/
  hasQualified : Bool := false
  hasAtomic : Bool := false
  /-- Whether an integer could have been made of its address, so that a pointer to it can be made from an integer (TS 6010 6.1.2.1p4). -/
  isExposed : Bool := false
  /-- Whether its address is never taken, so that it could be an object with `register` (C23 6.3.3.1p2/4). -/
  isUntouched : Bool := false
  /-- Whether the library allocated it, so that it can be freed (C23 7.24.4.4p2/3). -/
  isFreeable : Bool := false
  /-- The alignment that `aligned_alloc` was asked for (C23 7.24.4.6p2/1). -/
  asked : Option Nat := none
  /-- The paragraph by which a program must not change it, where the library has made it. -/
  readOnly : Option Place := none
  /-- The thread behind whose end nobody may use it, and the paragraph that says so, for what a function of the library returns a pointer to. -/
  reader : Option (Nat × Place) := none
  /-- The paragraph by which nobody may use it any more, since a later call of a function of the library has made another one. -/
  closed : Option Place := none
  /-- How often something was written into it. -/
  version : Nat := 0
  /-- When the block began that it is an object of, by the count of `Memory.time` (C23 6.7.4.2p5). -/
  born : Nat := 0
  /-- The function that defines it in a block, where it has static or thread storage duration, and whether it is declared with `constexpr`. -/
  owner : Option Nat := none
  isConstexpr : Bool := false
  /-- Parts that a stream has as its buffer, each by its place and its size: what is there is unspecified at any time (C23 7.23.5.6p2/6). -/
  buffers : List (Nat × Nat) := []
deriving Inhabited

/-! ## What values come from

C23 5.2.2.5p14 says when an evaluation carries a dependency to another one, and C23 7.17.3.1p13 that no value comes from itself. Both ask for the same: of each value, from which loads it was computed. -/

/-- A load that has taken a value from a store that is still to come (C23 7.17.3.1p13). -/
structure Ahead where
  /-- Its number among the events of `Atomics`. -/
  event : Nat
  thread : Nat
  place : Nat × Nat
  bytes : List Byte
  order : Atomics.Order
  /-- What the value of that store comes from, when it is there. -/
  sources : Option (List Nat) := none
deriving Inhabited

/-- A load whose value has to be followed. -/
inductive Followed where
  /-- One with `memory_order_consume`: what is dependency-ordered before it, and so before everything to which it carries a dependency in its thread (C23 5.2.2.5p15). -/
  | consumed (thread : Nat) (message : Atomics.Message)
  | ahead (own : Ahead)
deriving Inhabited

/-- What the threads of a program have done, as soon as there is more than one (C23 5.2.2.5). -/
structure Shared where
  /-- What they know of one another, and what each atomic object has had, by its storage instance and its place there. -/
  atomics : Atomics.State (Nat × Nat) (List Byte) := { rules := .c }
  /-- Who has touched a byte, by the storage instance and its place there. -/
  accesses : Std.HashMap Nat (Std.HashMap Nat Atomics.Accesses) := {}
  /-- The same for what functions of the library keep for all threads, by its name. -/
  library : Std.HashMap String Atomics.Accesses := {}
  /-- The atomic objects of a storage instance that were used as such, by their places and sizes. -/
  objects : Std.HashMap Nat (List (Nat × Nat)) := {}
  /-- Where storage was that somebody has given back, by the address and the size, and what that gives to the next one that gets it (C23 7.24.4.1p2/3). -/
  free : List (Nat × Nat × Atomics.Message) := []
  /-- The loads whose values are followed, and by their numbers there which bytes of a storage instance have come from them, and what the stores in atomic objects have. -/
  sources : Array Followed := #[]
  values : Std.HashMap Nat (Std.HashMap Nat (List Nat)) := {}
  stored : Std.HashMap Nat (List Nat) := {}
deriving Inhabited

/-! ## `restrict`

C23 6.7.4.2: as long as the block of a restricted pointer lasts, what is accessed by an lvalue that is based on it, and is modified by anything, is accessed by such lvalues only. So each byte knows by which lvalues it was accessed and when, and each restricted
pointer since when its block lasts. -/

/-- A restricted pointer: where it is, and the storage instance of the identifier by which the program designates it (C23 6.7.4.2p1). -/
structure Restricted where
  storage : Nat
  offset : Nat
  root : Nat
  size : Nat
  /-- Whether what it points to has a type with `const`. -/
  isConst : Bool
  /-- What the lvalue for itself is based on. -/
  based : List Nat
  /-- Whether it isn't any, but a parameter of a call that is watched. -/
  isParameter : Bool := false
deriving Repr, Inhabited

/-- The accesses to a byte, by what their lvalues are based on: when the last one was that read it, and the last one that wrote it. -/
structure Accessed where
  by_ : List (List Nat × Nat × Nat) := []
  /-- When something based on a restricted pointer was last modified, if the byte is a part of that (C23 6.7.4.2p4/2). -/
  modified : Nat := 0
deriving Repr, Inhabited

/-- C23 6.7.4.1p9/1, 6.7.4.1p9/2 -/
structure Restrictions where
  /-- The storage instances of the pointer parameters of calls that are watched, with the numbers of these. -/
  parameters : Std.HashMap Nat Nat := {}
  /-- By their numbers, from 1 on. -/
  pointers : Array Restricted := #[default]
  numbers : Std.HashMap (Nat × Nat × Nat) Nat := {}
  accesses : Std.HashMap Nat (Std.HashMap Nat Accessed) := {}
deriving Inhabited

/-! ## Functions that say what they do

C23 6.7.13.8.1: a call by a type with `reproducible` or `unsequenced` has to be what that says. So everything that such a call touches outside of itself is remembered, and looked at when it returns. -/

/-- A byte that a call has touched and that isn't its own. -/
structure Seen where
  /-- What it had before the call (C23 6.7.13.8.1p6/1). -/
  before : Byte
  /-- The pointer parameters on which each lvalue for it was based. -/
  common : List Nat
  isWritten : Bool := false
deriving Inhabited

/-- A call that is watched (C23 6.7.13.8.1p4/1, 6.7.13.8.1p4/2). -/
structure Watch where
  thread : Nat
  /-- The execution of its function, and the number of that. -/
  activation : Nat
  function : Nat
  property : Property
  /-- Every storage instance with a number from this one on is its own (C23 6.7.13.8.1p4/4). -/
  first : Nat
  /-- The numbers by which pointers say that they are based on its parameters. -/
  parameters : List Nat := []
  seen : Std.HashMap (Nat × Nat) Seen := {}
deriving Inhabited

/-- What all calls of a function that is `unsequenced` have read of a byte: its value, whether that was another one in some call, and whether it was read by an lvalue that isn't based on a parameter (C23 6.7.13.8.1p6/2). -/
structure Constant where
  value : Byte
  isVarying : Bool := false
  isByOther : Bool := false
deriving Inhabited

structure Watching where
  /-- The innermost one first. -/
  calls : List Watch := []
  /-- The functions of which a call is active. -/
  active : List Nat := []
  constants : Std.HashMap Nat (Std.HashMap (Nat × Nat) Constant) := {}
  /-- Objects that a function defines in itself, for which it broke its word: that is no matter as long as nobody touches them outside of it (C23 6.7.13.8.1p4/3). -/
  pending : List Nat := []
  /-- The calls that are over that touched a byte, by the thread and the numbers of what that did last before the call and in it (C23 6.7.13.8.1p4/5). -/
  calledBy : Std.HashMap (Nat × Nat) (List (Nat × Nat)) := {}
deriving Inhabited

/-- A handler for a signal that came from outside (C23 5.2.2.4p5): all storage instances with a number from this one on are its own, and it has changed some bytes of other ones. -/
structure Interrupted where
  first : Nat
  written : Std.HashSet (Nat × Nat) := {}
deriving Inhabited

structure Memory where
  /-- By their numbers. One that is over is not there any more. -/
  storages : Std.HashMap Nat Storage := {}
  /-- Those that `free` or `realloc` has given back. -/
  givenBack : Std.HashSet Nat := {}
  /-- The thread that does the next thing. -/
  current : Nat := 0
  /-- None as long as there has been one thread only. -/
  shared : Option Shared := none
  /-- How many there have been. -/
  count : Nat := 0
  /-- An address behind all of them. -/
  next : Nat := 0x10000
  /-- What the operation that is done now has for its operands, and what it has read. -/
  sources : List Nat := []
  /-- How often something was stored, or happened that another thread or the one who runs the program can see. -/
  changes : Nat := 0
  /-- Whether a load can take its value from a store that is still to come (C23 7.17.3.1p13). Without it there are fewer runs than the text allows, and none that ends as `impossible` for a wrong guess. -/
  looksAhead : Bool := true
  /-- How many accesses and blocks there have been, and what is known for `restrict`: none for a program that has no restricted pointer. -/
  time : Nat := 1
  restrictions : Option Restrictions := none
  /-- For a program with such functions. -/
  watching : Option Watching := none
  /-- The handlers that are running for signals from outside, the last one first. -/
  interrupted : List Interrupted := []
  /-- The threads that are over. -/
  over : List Nat := []
deriving Inhabited

/-- What is done in the memory: it can ask, and it can stop. -/
abbrev InMemory := StateT Memory Open

/-- What a run knows of a program's types: with the places of the members of all its structures and unions, which don't change any more. -/
structure Types where
  profile : Profile
  tags : Tags
  layouts : Array (Option Layout)

/-- What is known of the types of a program. -/
def Types.of (profile : Profile) (tags : Tags) : Types :=
  { profile, tags, layouts := ((List.range tags.records.size).map (layout? profile tags ·)).toArray }

/-- The extent of a complete type whose lengths are known. -/
def Types.extent (types : Types) : Ty → Option Extent
  | .record number => ((types.layouts[number]?).bind id).map (·.extent)
  | .array element (.known count) => (types.extent element).map fun one => ⟨count * one.size, one.alignment⟩
  | .atomic own => (types.extent own).map fun one => let (size, alignment) := types.profile.storage.atomic (one.size, one.alignment); ⟨size, alignment⟩
  | .qualified _ own => types.extent own
  | .integer own => some (integerExtent types.profile own)
  | .pointer _ => let (size, alignment) := types.profile.storage.pointer; some ⟨size, alignment⟩
  | own => extent? types.profile types.tags own

/-- The size of a complete type (C23 6.5.4.5p2). -/
def Types.size (types : Types) (type : Ty) : Nat := ((types.extent type).map (·.size)).getD 0

/-! ## Which types can touch what -/

/-- Whether the stored value of an object with this effective type can be accessed by an lvalue of a type (C23 6.5.1p7/1 to 6.5.1p7/7): a compatible one, one that differs in its sign, a structure or a union with such a member, or a
character type. -/
def canAccess (tags : Tags) (fuel : Nat) (lvalue effective : Ty) : Bool :=
  lvalue = effective || lvalue.isCharacter || tags.compatibleUnqualified lvalue effective
  || (!lvalue.isAtomic && !effective.isAtomic && match tags.integer lvalue, tags.integer effective with
    | some a, some b => a ≠ .bool && b ≠ .bool && a ≠ .char && b ≠ .char && a.toUnsigned = b.toUnsigned
    | _, _ => false)
  || match fuel, lvalue.unqualified with
    | fuel + 1, .record number => ((tags.members number).getD []).any fun member => canAccess tags fuel member.type effective
    | fuel + 1, .array element _ => canAccess tags fuel element effective
    | _, _ => false

/-- Whether an lvalue of a type can access so many bytes of an object of a declared type: every object in it that it touches has to be one that it can access. Of a union one member is enough (C23 6.5.3.4p6/1, 6.5.3.4p6/2). -/
def reaches (types : Types) (fuel : Nat) (declared lvalue : Ty) (offset size : Nat) : Bool :=
  canAccess types.tags deepest lvalue declared || match fuel, declared.unqualified with
  | fuel + 1, .array element _ =>
    let one := max 1 (types.size element)
    let (first, last) := (offset / one, (offset + size - 1) / one)
    if first = last then reaches types fuel element lvalue (offset % one) size
    else reaches types fuel element lvalue 0 one
  | fuel + 1, .record number =>
    let members := (((types.layouts[number]?).bind id).map (·.members)).getD []
    let bits := types.profile.integers.byteBits
    let touched := members.filterMap fun own =>
      let start := own.offset / bits
      let length := match own.member.bits with
        | some width => (own.offset % bits + width + bits - 1) / bits
        | none => match own.member.type.unqualified with
          -- An array without a length has all that is behind it.
          | .array _ .unknown => offset + size - min start (offset + size)
          | _ => types.size own.member.type
      if start < offset + size && offset < start + length then some (own.member, offset - min offset start, min size (offset + size - max offset start)) else none
    let holds := fun (own : Member × Nat × Nat) => reaches types fuel (match own.1.type with | .array element .unknown => .array element (.known (own.2.1 + own.2.2)) | type => type) lvalue own.2.1 own.2.2
    if types.tags.isUnion number then touched.any holds else touched.all holds
  | _, _ => false

/-- Whether something in so many bytes of an object is declared with a qualifier (C23 6.7.4.1p7). Of a union, all that share these bytes have to be. -/
def isQualifiedAt (types : Types) (has : Qualifiers → Bool) (fuel : Nat) (declared : Ty) (offset size : Nat) : Bool :=
  has declared.qualifiers || match fuel, declared.unqualified with
  | fuel + 1, .array element _ => isQualifiedAt types has fuel element (offset % max 1 (types.size element)) size
  | fuel + 1, .record number =>
    let members := (((types.layouts[number]?).bind id).map (·.members)).getD []
    let bits := types.profile.integers.byteBits
    let touched := members.filter fun own => own.offset / bits < offset + size && offset < own.offset / bits + max 1 (types.size own.member.type)
    let holds := fun (own : Placed) => isQualifiedAt types has fuel own.member.type (offset - min offset (own.offset / bits)) size
    if types.tags.isUnion number then !touched.isEmpty && touched.all holds else touched.any holds
  | _, _ => false

/-- Whether a type has a qualified type in it. -/
def mentionsQualified (tags : Tags) (fuel : Nat) (type : Ty) : Bool :=
  type.qualifiers.isConst || type.qualifiers.isVolatile || match fuel, type.unqualified with
  | fuel + 1, .array element _ => mentionsQualified tags fuel element
  | fuel + 1, .record number => ((tags.members number).getD []).any fun member => mentionsQualified tags fuel member.type
  | _, _ => false

/-- Whether a type is atomic or has something atomic in it. -/
def mentionsAtomic (tags : Tags) (fuel : Nat) (type : Ty) : Bool :=
  type.isAtomic || match fuel, type.unqualified with
  | fuel + 1, .array element _ => mentionsAtomic tags fuel element
  | fuel + 1, .record number => ((tags.members number).getD []).any fun member => mentionsAtomic tags fuel member.type
  | _, _ => false

namespace Memory

/-! ## Storage instances -/

/-- The first address from a given one on, and behind the last one from the beginning again, where so many bytes are free: 0 is none of these. -/
def freeFrom (storages : Std.HashMap Nat Storage) (size alignment limit : Nat) : (fuel : Nat) → (address : Nat) → Option Nat
  | 0, _ => none
  | fuel + 1, address =>
    let address := if address = 0 || limit < address + size then alignment else address
    let stop := storages.fold (fun stop _ other =>
      if address < other.address + max 1 other.bytes.size && other.address < address + max 1 size then max stop (other.address + max 1 other.bytes.size) else stop) 0
    if stop = 0 then some address else freeFrom storages size alignment limit fuel (alignUp stop alignment)

/-- New storage of so many bytes. Where it is, nobody knows (TS 6010 6.1.2.1p3): any address that isn't 0, that has the alignment, and that belongs to nothing else that lives. An answer that gives one where something is means the next one
that is free (C23 6.2.8p2/2). -/
def allocate (types : Types) (bytes : Array Byte) (alignment : Nat) (own : Storage) : InMemory Nat := do
  let memory ← get
  let alignment := max 1 alignment
  let highest := types.profile.integers.greatestOf types.profile.integers.sizes |>.toNat
  let first := alignUp memory.next alignment
  let count := max 1 ((min highest (2 ^ 47)) / alignment)
  let answer ← ask "6.2.4" 2 count
  let address ← if answer = 0 then pure first else
    match freeFrom memory.storages bytes.size alignment (count * alignment) (2 * memory.storages.size + 3) ((first / alignment + answer) % count * alignment) with
    | some own => pure own
    | none => impossible "6.2.4" 2
  let stop := address + bytes.size
  let number := memory.count
  set { memory with storages := memory.storages.insert number { own with address, bytes, born := memory.time }, count := number + 1, next := max memory.next (stop + 1) }
  return number

/-- C23 6.2.4p2/1 -/
def release (number : Nat) : InMemory Unit :=
  modify fun memory =>
    let shared := memory.shared.map fun own =>
      { own with accesses := own.accesses.erase number, values := own.values.erase number, objects := own.objects.erase number
                 atomics := ((own.objects[number]?).getD []).foldl (fun atomics (offset, _) => atomics.forget (number, offset)) own.atomics }
    { memory with storages := memory.storages.erase number, shared, restrictions := memory.restrictions.map fun own => { own with accesses := own.accesses.erase number } }

/-- The address of a storage instance has become a number that the program can have. -/
def expose (number : Nat) : InMemory Unit := do
  if let some own := (← get).storages[number]? then
    if !own.isExposed then modify fun memory => { memory with storages := memory.storages.insert number { own with isExposed := true } }

/-- The pointer to the beginning of a storage instance. -/
def start (number : Nat) : InMemory Pointer := do
  match (← get).storages[number]? with
  | some own => return { origin := .storage number, address := own.address, range := some (own.address, own.bytes.size), root := if (← get).restrictions.isSome then some number else none }
  | none => critical "6.2.4" 2

/-- What an address can belong to that was made from an integer: a storage instance that lives and was exposed, and has the address in it or right behind it (TS 6010 6.2.1.2p2). -/
def ownerOf (address : Nat) : InMemory Origin := do
  let found := (← get).storages.fold (fun (found : List (Nat × Bool)) number own =>
    if own.isExposed && own.address ≤ address && address ≤ own.address + own.bytes.size then (number, address < own.address + own.bytes.size) :: found else found) []
  match found with
  | [] => return .none
  | [(one, _)] => return .storage one
  -- The one that ends there is first.
  | (one, isIn) :: (other, _) :: _ => return if isIn then .either other one else .either one other

/-- Which storage instance a pointer is used for, where that is only known now (TS 6010 6.2.1.2p7). `isInside` is whether the use needs an object at the address, or something behind it. -/
def settle (pointer : Pointer) (isInside : Bool) : Pointer :=
  match pointer.origin with
  | .either one other => { pointer with origin := .storage (if isInside then other else one) }
  | _ => pointer

/-- The storage instance that a pointer is from, and how far behind its beginning it points. With so many bytes there, a pointer that isn't for them has no meaning: its object is over, there is none, or it is right behind the elements of an array
(C23 L.2p2/2, L.2p2/5, L.2p2/7, L.2p2/8). -/
def locate (pointer : Pointer) (size : Nat) : InMemory (Nat × Nat) := do
  let pointer := settle pointer true
  match pointer.origin with
  | .storage number =>
    match (← get).storages[number]? with
    -- C23 6.2.4p2/3
    | none => critical "6.2.4" 2
    | some own =>
      -- C23 7.11.2p8/3, 7.26.6.3p4/3, 7.29.3.1p2/6
      if let some place := own.closed then throw (.undefined place)
      if let some (thread, place) := own.reader then
        if (← get).over.contains thread then throw (.undefined place)
      -- An array without any room: one of no bytes that somebody has allocated, or a flexible one behind the end of its object (C23 7.24.4.1p1/8, 6.7.3.2p20/6).
      if let some (_, length) := pointer.range then
        if length = 0 && 0 < size then (if own.bytes.size = 0 then critical "7.24.4.1" 1 else critical "6.7.3.2" 20)
      -- C23 6.5.7p9/7: right behind the elements of an array there is no other one of them.
      if let some (begin_, length) := pointer.range then
        if pointer.address < begin_ || begin_ + length < pointer.address + size then critical "6.5.7" 9
      -- C23 6.3.3.1p1/2
      if pointer.address < own.address || own.address + own.bytes.size < pointer.address + size then critical "6.3.3.1" 1
      return (number, pointer.address - own.address)
  -- C23 6.5.4.3p4/4
  | _ => critical "6.5.4.3" 4

/-! ## Threads -/

/-- What is dependency-ordered before the operation that is done now (C23 5.2.2.5p15/3). -/
def dependencyOf (memory : Memory) (shared : Shared) : Atomics.Message :=
  memory.sources.foldl (fun (found : Atomics.Message) number => match shared.sources[number]? with
    | some (Followed.consumed thread message) => if thread = memory.current then found.join message else found
    | _ => found) {}

/-- Something comes from a load more. -/
def comesFrom (sources : List Nat) : InMemory Unit :=
  if sources.isEmpty then pure () else modify fun memory => { memory with sources := (sources ++ memory.sources).eraseDups }

/-- The operation that is done now reads some bytes, and has what these come from (C23 5.2.2.5p14/8). -/
def readSources (number offset size : Nat) : InMemory Unit := do
  let some shared := (← get).shared | return
  if let some own := shared.values[number]? then
    comesFrom (((List.range size).flatMap fun i => (own[offset + i]?).getD []).eraseDups)

/-- It writes some. -/
def writeSources (number offset size : Nat) : InMemory Unit := do
  let some shared := (← get).shared | return
  let sources := (← get).sources
  if !sources.isEmpty || shared.values.contains number then
    let own := (shared.values[number]?).getD {}
    let own := (List.range size).foldl (fun own i => if sources.isEmpty then own.erase (offset + i) else own.insert (offset + i) sources) own
    modify fun memory => { memory with shared := memory.shared.map fun shared => { shared with values := shared.values.insert number own } }

/-- This thread touches some bytes. If another one has touched them, one of the two changes them, one isn't atomic, and neither happens before the other, that is a data race (C23 5.2.2.5p35/2). `stamp` is the number of an atomic operation
among what its thread does. -/
def note (number offset size : Nat) (isWrite : Bool) (stamp : Option Nat := none) : InMemory Unit := do
  let some shared := (← get).shared | return
  let current := (← get).current
  let dependency := dependencyOf (← get) shared
  modify fun memory => { memory with shared := none }
  let clock := (shared.atomics.knowledge current).clock.join dependency.clock
  let { atomics, accesses, library, objects, free, sources, values, stored } := shared
  let mut own := (accesses[number]?).getD {}
  let accesses := accesses.erase number
  for at_ in [offset : offset + size] do
    match ((own[at_]?).getD {}).note stamp.isSome isWrite current (stamp.getD (clock.count current + 1)) clock with
    | some new => own := own.insert at_ new
    | none => undefined "5.2.2.5" 35
  modify fun memory => { memory with shared := some { atomics, accesses := accesses.insert number own, library, objects, free, sources, values, stored } }

/-- A function touches what the library keeps for all threads, and doesn't have to avoid data races with others that do: the paragraph says so (C23 7.1.4p4). -/
def noteLibrary (name : String) (isWrite : Bool) (clause : String) (paragraph : Nat) : InMemory Unit := do
  let some shared := (← get).shared | return
  let current := (← get).current
  let clock := (shared.atomics.knowledge current).clock
  match ((shared.library[name]?).getD {}).note false isWrite current (clock.count current + 1) clock with
  | some new => modify fun memory => { memory with shared := memory.shared.map fun own => { own with library := own.library.insert name new } }
  | none => undefined clause paragraph

/-- What something gives to a thread that it synchronizes with, and how that gets it (C23 5.2.2.5p11/1). -/
def give : InMemory Atomics.Message := do
  let some shared := (← get).shared | return {}
  let (atomics, message) := shared.atomics.give (← get).current
  modify fun memory => { memory with shared := some { shared with atomics } }
  return message

/-- This thread gets what another one gives to it (C23 5.2.2.5p11). -/
def take (message : Atomics.Message) : InMemory Unit :=
  modify fun memory => { memory with shared := memory.shared.map fun own => { own with atomics := own.atomics.take memory.current message } }

/-- Storage is given back. That can change it, and comes before whatever is done with the same storage when somebody gets it again (C23 7.24.4.1p2/2). -/
def giveBack (number : Nat) : InMemory Unit := do
  modify fun memory => { memory with givenBack := memory.givenBack.insert number }
  if (← get).shared.isSome then
    let some own := (← get).storages[number]? | return
    let (start, size) := (own.address, own.bytes.size)
    note number 0 size true
    let message ← give
    modify fun memory => { memory with shared := memory.shared.map fun own => { own with free := (start, size, message) :: own.free } }
  release number

/-- New storage is where such storage was. -/
def getAgain (number : Nat) : InMemory Unit := do
  let some shared := (← get).shared | return
  let some own := (← get).storages[number]? | return
  for (start, size, message) in shared.free do
    if start < own.address + own.bytes.size && own.address < start + size then take message

/-- A new thread begins, behind what this one has done (C23 7.28.5.1p2/4). -/
def fork : InMemory Unit :=
  modify fun memory => let own := memory.shared.getD {}; { memory with shared := some { own with atomics := (own.atomics.fork memory.current).1 } }

/-! ## Reading and writing -/

/-- Something else than an atomic operation writes into some bytes: what atomic objects there had before is no matter any more. -/
def forget (number offset size : Nat) : InMemory Unit := do
  let some shared := (← get).shared | return
  let all := (shared.objects[number]?).getD []
  let isIn (own : Nat × Nat) : Bool := own.1 < offset + size && offset < own.1 + own.2
  if all.any isIn then
    modify fun memory => { memory with shared := memory.shared.map fun own =>
      { own with objects := own.objects.insert number (all.filter (!isIn ·)), atomics := (all.filter isIn).foldl (fun atomics (offset, _) => atomics.forget (number, offset)) own.atomics } }

/-- The bytes that a handler finds in an object that isn't its own, and to which it has written nothing. -/
def hidden (number offset : Nat) (bytes : List Byte) : InMemory (List Byte) := do
  let some own := (← get).interrupted.head? | return bytes
  let isOpen := (((← get).storages[number]?).map fun storage => storage.isConstexpr).getD false
  if own.first ≤ number || isOpen then return bytes
  return bytes.zipIdx.map fun (byte, i) => if own.written.contains (number, offset + i) then byte else .indeterminate

/-- Somebody looks at some bytes: what in them has a value that the text leaves unspecified has it from now on (C23 3.22.2p1/2, 6.2.6.1p6/1). A structure as a whole can be copied without that, for its copy has other ones in its padding. -/
def settleAt (number offset size : Nat) : InMemory Unit := do
  let some own := (← get).storages[number]? | return
  let isOpen (at_ : Nat) : Bool := match own.bytes[at_]? with | some (.partly _ _ stays) => stays ≠ 0 | _ => false
  for at_ in (List.range size).map (offset + ·) do
    if isOpen at_ then
      let answer := UInt8.ofNat (← ask "6.2.6.1" 6 256)
      let settled (byte : Byte) : Byte := match byte with | .partly own known stays => .of (own ||| (answer &&& stays)) (known ||| stays) 0 | byte => byte
      modify fun memory => { memory with storages := memory.storages.modify number fun own => { own with bytes := own.bytes.modify at_ settled } }

/-- The bytes that are stored somewhere. -/
def readBytes (number offset size : Nat) (settles : Bool := true) : InMemory (List Byte) := do
  if settles then settleAt number offset size
  note number offset size false
  readSources number offset size
  match (← get).storages[number]? with
  | some own =>
    let bytes := (own.bytes.extract offset (offset + size)).toList
    let isInBuffer (at_ : Nat) : Bool := own.buffers.any fun (start, length) => start ≤ at_ && at_ < start + length
    hidden number offset (if own.buffers.isEmpty then bytes else bytes.zipIdx.map fun (byte, i) => if isInBuffer (offset + i) then .unspecified else byte)
  | none => critical "6.2.4" 2

/-- The same bytes, where nothing else is done to them. -/
def setBytes (number offset : Nat) (bytes : List Byte) : InMemory Unit :=
  modify fun memory => { memory with changes := memory.changes + 1, storages := memory.storages.modify number fun own =>
    { own with bytes := (bytes.foldl (fun (all, at_) byte => (all.setIfInBounds at_ byte, at_ + 1)) (own.bytes, offset)).1, version := own.version + 1 } }

/-- Bytes go into a storage instance. -/
def writeBytes (number offset : Nat) (bytes : List Byte) : InMemory Unit := do
  note number offset bytes.length true
  forget number offset bytes.length
  writeSources number offset bytes.length
  setBytes number offset bytes

/-- A bit-field is touched, and with it all of the memory location that it is in, which the range of the pointer to it has (C23 3.17p1, 5.2.2.5p4). -/
def noteBits (pointer : Pointer) (number offset size : Nat) (isWrite : Bool) : InMemory Unit := do
  if (← get).shared.isSome then
    match pointer.range with
    | some (start, length) => note number (offset - (pointer.address - start)) length isWrite
    | none => note number offset size isWrite

/-- The effective types of an allocation without those that touch some bytes (C23 6.5.1p6). -/
def without (effective : Std.TreeMap Nat (Nat × Ty)) (offset size : Nat) : Std.TreeMap Nat (Nat × Ty) :=
  let rec go : Nat → Std.TreeMap Nat (Nat × Ty) → Std.TreeMap Nat (Nat × Ty)
    | 0, own => own
    | fuel + 1, own => match own.getEntryLT? (offset + size) with
      | some (start, length, _) => if offset < start + length then go fuel (own.erase start) else own
      | none => own
  go (size + 1) effective

/-- The effective types of what touches some bytes (C23 6.5.1p6). -/
def touching (effective : Std.TreeMap Nat (Nat × Ty)) (offset size : Nat) : List (Nat × Nat × Ty) :=
  let rec go : Nat → Nat → List (Nat × Nat × Ty) → List (Nat × Nat × Ty)
    | 0, _, found => found
    | fuel + 1, stop, found => match effective.getEntryLT? stop with
      | some (start, length, type) => if offset < start + length then go fuel start ((start, length, type) :: found) else found
      | none => found
  go (size + 1) (offset + size) []

/-- The lvalue for a restricted pointer, by its number (C23 6.7.4.2p1). Without an identifier there is none. -/
def restrictedAt (pointer : Pointer) (number offset size : Nat) (type : Ty) : InMemory (Option Nat) := do
  let some own := (← get).restrictions | return none
  let some root := pointer.root | return none
  let some to := if type.qualifiers.isRestrict then type.referenced else none | return none
  if !(← get).storages.contains root then return none
  match own.numbers[(number, offset, root)]? with
  | some found => return some found
  | none =>
    let found := own.pointers.size
    modify fun memory => { memory with restrictions := memory.restrictions.map fun own =>
      { own with pointers := own.pointers.push { storage := number, offset, root, size, isConst := to.qualifiers.isConst, based := pointer.based }, numbers := own.numbers.insert (number, offset, root) found } }
    return some found

/-- What a restricted pointer points to is modified, and this counts for the pointer, and for one that it is based on itself (C23 6.7.4.2p4/2). -/
def modifyRestricted (time : Nat) : (fuel : Nat) → List Nat → Restrictions → Restrictions
  | 0, _, own => own
  | fuel + 1, based, own => based.foldl (fun (own : Restrictions) number =>
      match own.pointers[number]? with
      | some pointer => if number = 0 then own else
        let bytes := (own.accesses[pointer.storage]?).getD {}
        let bytes := (List.range pointer.size).foldl (fun (bytes : Std.HashMap Nat Accessed) i => bytes.insert (pointer.offset + i) { (bytes[pointer.offset + i]?).getD {} with modified := time }) bytes
        modifyRestricted time fuel (pointer.based.filter (· ≠ number)) { own with accesses := own.accesses.insert pointer.storage bytes }
      | none => own) own

/-- An lvalue that is based on some restricted pointers accesses some bytes (C23 6.7.4.2p4/1, 6.7.4.2p4/4). -/
def checkRestrict (based : List Nat) (number offset size : Nat) (isWrite : Bool) : InMemory Unit := do
  let some own := (← get).restrictions | return
  modify fun memory => { memory with restrictions := none, time := memory.time + 1 }
  let memory ← get
  let time := memory.time
  let mut bytes := (own.accesses[number]?).getD {}
  for at_ in [offset : offset + size] do
    let before := (bytes[at_]?).getD {}
    let (read, written) := ((before.by_.lookup based).map fun (read, written) => if isWrite then (read, time) else (time, written)).getD (if isWrite then (0, time) else (time, 0))
    let all := (based, read, written) :: before.by_.filter (·.1 ≠ based)
    bytes := bytes.insert at_ { before with by_ := all }
    for pointer in (all.flatMap (·.1)).eraseDups do
      if let some restricted := own.pointers[pointer]? then
        if let some root := if pointer = 0 || restricted.isParameter then none else memory.storages[restricted.root]? then
          let since := all.filter fun (_, read, written) => root.born ≤ read || root.born ≤ written
          let isModified := root.born ≤ before.modified && before.modified ≠ 0 || all.any fun (_, _, written) => root.born ≤ written && written ≠ 0
          if isModified && since.any (·.1.contains pointer) then
            if restricted.isConst then undefined "6.7.4.2" 4
            for (other, _, _) in since do
              if !other.contains pointer then
                -- Nobody has followed what a pointer is based on that went through an integer.
                if other.contains 0 then unsupported "6.7.4.2" 3 else undefined "6.7.4.2" 4
  let own := { own with accesses := own.accesses.insert number bytes }
  modify fun memory => { memory with restrictions := some (if isWrite then modifyRestricted time 8 based own else own) }

/-- A restricted pointer gets a value that is based on other ones: each of these has a block that began before its own one (C23 6.7.4.2p4/3). -/
def assignRestricted (pointer : Pointer) (number offset size : Nat) (type : Ty) (value : Value) : InMemory Unit := do
  let .pointer value := value | return
  let some own ← restrictedAt pointer number offset size type | return
  let some restrictions := (← get).restrictions | return
  let bornAt (number : Nat) (memory : Memory) : Option Nat := do (← memory.storages[(← restrictions.pointers[number]?).root]?).born
  let memory ← get
  for other in value.based do
    if other ≠ own && other ≠ 0 then
      if let (some a, some b) := (bornAt other memory, bornAt own memory) then
        if b ≤ a then undefined "6.7.4.2" 4

/-- A function doesn't do what its type says (C23 6.7.13.8.1p3/3): for an object of its own that is a matter of later. -/
def breaksWord (watch : Watch) (number : Nat) : InMemory Unit := do
  if (((← get).storages[number]?).bind (·.owner)) = some watch.function then
    modify fun memory => { memory with watching := memory.watching.map fun own => { own with pending := number :: own.pending } }
  else undefined "6.7.13.8.1" 3

/-- Some bytes are touched: a call that is watched remembers it. -/
def watch (based : List Nat) (number offset size : Nat) (isWrite : Bool) : InMemory Unit := do
  let some own := (← get).watching | return
  let some storage := (← get).storages[number]? | return
  -- C23 6.7.13.8.1p4/3
  if storage.owner.any (!own.active.contains ·) && own.pending.contains number then undefined "6.7.13.8.1" 3
  let current := (← get).current
  if let some shared := (← get).shared then
    -- C23 6.7.13.8.1p4/5: what isn't in a call comes before or behind all of it.
    let clock := (shared.atomics.knowledge current).clock
    for i in [offset : offset + size] do
      if ((own.calledBy[(number, i)]?).getD []).any fun (thread, last) => thread ≠ current && !clock.has thread last then undefined "6.7.13.8.1" 3
  let mut calls : List Watch := []
  for call in own.calls do
    if call.thread = current && number < call.first then
      let parameters := based.filter call.parameters.contains
      let mut seen := call.seen
      for i in [offset : offset + size] do
        let now := storage.bytes.getD i .indeterminate
        let old := seen[(number, i)]?
        let common := match old with | some old => old.common.filter parameters.contains | none => parameters
        seen := seen.insert (number, i) { before := (old.map (·.before)).getD now, common, isWritten := isWrite || old.any (·.isWritten) }
        if call.property = .unsequenced then
          -- C23 6.7.13.8.1p6/2
          if common.isEmpty && (!parameters.isEmpty || old.any (!·.common.isEmpty)) then breaksWord call number
          if !isWrite then
            let all := ((← get).watching.bind (·.constants[call.function]?)).getD {}
            let constant := match all[(number, i)]? with
              | some known => { known with isVarying := known.isVarying || known.value ≠ now, isByOther := known.isByOther || parameters.isEmpty }
              | none => { value := now, isByOther := parameters.isEmpty }
            if constant.isVarying && constant.isByOther then breaksWord call number
            modify fun memory => { memory with watching := memory.watching.map fun own => { own with constants := own.constants.insert call.function (all.insert (number, i) constant) } }
      calls := calls ++ [{ call with seen }]
    else calls := calls ++ [call]
  modify fun memory => { memory with watching := memory.watching.map fun own => { own with calls } }

/-- A call begins. What it has for its own are all storage instances from here on (C23 6.7.4.2p2). -/
def beginCall (property : Property) (activation function : Nat) : InMemory Unit :=
  modify fun memory => { memory with watching := memory.watching.map fun own =>
    { own with active := function :: own.active, calls := if property = .none then own.calls else { thread := memory.current, activation, function, property, first := memory.count } :: own.calls } }

/-- A pointer parameter of it is in this storage instance (C23 6.7.4.2p2/2). -/
def watchParameter (storage : Nat) : InMemory Unit :=
  modify fun memory => match memory.restrictions, memory.watching with
    | some own, some { calls := call :: rest, active, constants, pending, calledBy } =>
      let number := own.pointers.size
      let pointers := own.pointers.push { storage, offset := 0, root := storage, size := 0, isConst := false, based := [], isParameter := true }
      { memory with restrictions := some { own with pointers, parameters := own.parameters.insert storage number }
                    watching := some { calls := { call with parameters := number :: call.parameters } :: rest, active, constants, pending, calledBy } }
    | _, _ => memory

/-- It is over, for whatever reason. The result is what was watched. -/
def endCall (activation function : Nat) : InMemory (Option Watch) := do
  let some own := (← get).watching | return none
  let found := own.calls.find? (·.activation = activation)
  let memory ← get
  let count := (memory.shared.map fun shared => (shared.atomics.knowledge memory.current).clock.count memory.current + 1).getD 0
  let calledBy := match found, memory.shared with
    | some call, some _ => call.seen.fold (fun (all : Std.HashMap (Nat × Nat) (List (Nat × Nat))) place _ => all.insert place ((memory.current, count) :: ((all[place]?).getD []).filter (·.1 ≠ memory.current))) own.calledBy
    | _, _ => own.calledBy
  set { memory with watching := some { own with active := own.active.erase function, calls := own.calls.filter (·.activation ≠ activation), calledBy } }
  return found

/-- Whether a call was effectless (C23 6.7.13.8.1p7/1 to 6.7.13.8.1p7/3): what it has changed at its end was touched by lvalues that are all based on one of its parameters. The result is whether it has stored anything that is still there.
-/
def checkEffects (call : Watch) : InMemory Bool := do
  let mut hasStored := false
  for ((number, offset), seen) in call.seen do
    if seen.isWritten then
      if let some own := (← get).storages[number]? then
        hasStored := true
        if own.bytes.getD offset .indeterminate ≠ seen.before && seen.common.isEmpty && own.owner ≠ some call.function then undefined "6.7.13.8.1" 3
  return hasStored

/-! ## Signals

C23 7.14.2.1p5: of what lasts longer than itself a handler for a signal from outside only uses lock-free atomic objects, `constexpr` ones, and for a store those of type `volatile sig_atomic_t`. What any other object has nobody knows there, and what it
has of the handler nobody knows behind it (C23 5.2.2.4p5). -/

/-- A handler begins: what it writes from here on is counted for it (C23 5.2.2.4p5). -/
def interrupt : InMemory Unit := modify fun memory => { memory with interrupted := { first := memory.count } :: memory.interrupted }

/-- The handler is over, and what it has written is indeterminate (C23 5.2.2.4p5). -/
def endInterrupt : InMemory Unit := do
  let some own := (← get).interrupted.head? | return
  modify fun memory => { memory with interrupted := memory.interrupted.tail }
  for (number, offset) in own.written do
    modify fun memory => { memory with storages := memory.storages.modify number fun own => { own with bytes := own.bytes.setIfInBounds offset .indeterminate } }

def checkInterrupted (types : Types) (number offset size : Nat) (type : Ty) (isWrite : Bool) : InMemory Unit := do
  let some own := (← get).interrupted.head? | return
  if own.first ≤ number then return
  let some storage := (← get).storages[number]? | return
  -- C23 7.17.2.1p2/2
  if type.isAtomic && (storage.bytes.extract offset (offset + size)).any (·.isOpen) then undefined "7.17.2.1" 2
  let isForSignals := type.qualifiers.isVolatile && type.unqualified = .integer types.profile.integers.signals
  let isLockFree := type.isAtomic && types.profile.storage.lockFree (types.size type) = 2
  if isLockFree || (isWrite && isForSignals) || (!isWrite && storage.isConstexpr) then return
  match storage.duration with
  | .static | .thread _ => undefined "7.14.2.1" 5
  | _ =>
    if isWrite then
      modify fun memory => { memory with interrupted := match memory.interrupted with
        | first :: rest => { first with written := (List.range size).foldl (fun written i => written.insert (number, offset + i)) first.written } :: rest
        | [] => [] }

/-- Whether an lvalue of a type can access what is stored in some bytes (C23 6.5.1p7), and whether the qualifiers of what was declared allow it (C23 6.7.4.1p7/1, 6.7.4.1p7/2, 6.5.1p6/4). What an access changes that isn't to be changed is
in the list of Annex L (C23 L.2p2/6, L.2p2/9). -/
def checkAccess (types : Types) (pointer : Pointer) (number offset size : Nat) (type : Ty) (isWrite : Bool) : InMemory Unit := do
  checkRestrict pointer.based number offset size isWrite
  watch pointer.based number offset size isWrite
  checkInterrupted types number offset size type isWrite
  let some own := (← get).storages[number]? | critical "6.2.4" 2
  if !types.profile.storage.sharesThreads then
    -- C23 6.2.4p4/4, 6.2.4p5/2
    match own.duration with
    | .thread owner => if owner ≠ (← get).current then undefined "6.2.4" 4
    | .automatic owner => if owner ≠ (← get).current then undefined "6.2.4" 5
    | _ => pure ()
  if isWrite && own.isLiteral then critical "6.4.6" 7
  if isWrite then
    if let some place := own.readOnly then throw (.undefined place)
  -- C23 6.2.4p8/4
  if isWrite && own.duration = .temporary then undefined "6.2.4" 8
  match own.declared with
  | some declared =>
    if declared ≠ type && !reaches types deepest declared type offset size then undefined "6.5.1" 7
    if own.hasQualified then
      if isWrite && isQualifiedAt types (·.isConst) deepest declared offset size then critical "6.7.4.1" 7
      if !type.qualifiers.isVolatile && isQualifiedAt types (·.isVolatile) deepest declared offset size then undefined "6.7.4.1" 7
  | none =>
    if !isWrite && !type.isCharacter then
      if (touching own.effective offset size).any fun (_, _, effective) => !canAccess types.tags deepest type effective then undefined "6.5.1" 7

/-- The address of an object of a type has to fit its alignment (C23 6.5.4.3p4/4, 3.2p1/2, 6.2.8p5/1 to 6.2.8p5/3, L.2p2/7). -/
def checkAlignment (types : Types) (pointer : Pointer) (type : Ty) : InMemory Unit := do
  match types.extent type with
  | some own => if own.alignment ≠ 0 && pointer.address % own.alignment ≠ 0 then critical "6.5.4.3" 4
  | none => undefined "6.3.3.1" 2

/-- Any value of a type, where nobody knows which one is there (C23 3.22.2p1/2). A type that has representations without a value has none that could be counted on (C23 6.2.6.1p5/2). Where some bits of its bytes are known, it is one that has
these. -/
def anyValue (types : Types) (type : Ty) (bytes : List Byte := []) : InMemory Value := do
  let profile := types.profile
  let known := bytes.any fun byte => match byte with | .indeterminate => false | _ => true
  match type.nonAtomic with
  | .floating own =>
    if profile.format own = .extended80 then undefined "6.2.6.1" 5
    let size := (floatingExtent profile own).size
    return .floating (floatingOfBytes profile own (toBytes size (← ask "6.2.6.1" 5 (256 ^ size))))
  | other =>
    match types.tags.integer other with
    | some .bool | none => undefined "6.2.6.1" 5
    | some own =>
      let width := profile.integers.width own
      if known then
        -- The bits that nobody knows, one after the other.
        let all ← (profile.ordered bytes).zipIdx.mapM fun (byte, number) => do
          let (value, mask) := match byte with
            | .indeterminate => (0, 0)
            | .partly value mask _ => (value, mask)
            | byte => ((byte.number?).getD 0, 255)
          let wanted := valueBits profile own number
          if wanted &&& mask = wanted then return value
          return value ||| (UInt8.ofNat (← ask "6.2.6.1" 5 256) &&& (mask ^^^ 255))
        match integerOfBytes profile own all with
        | some n => return .integer n
        | none => undefined "6.2.6.1" 5
      let n ← ask "6.2.6.1" 5 (2 ^ width)
      return .integer (if profile.integers.isSigned own && 2 ^ (width - 1) ≤ n then (n : Int) - 2 ^ width else n)

/-- A pointer that was put together from bytes, and not stored as one: it is from what was exposed at its address (TS 6010 6.2.1.1p3). -/
def synthesized (types : Types) (pointer : Pointer) : InMemory Pointer := do
  if pointer.origin ≠ .none || pointer.address = types.profile.storage.null then return pointer
  return { pointer with origin := ← ownerOf pointer.address }

/-- The value that some bytes of an object are (C23 6.3.3.1p2). -/
def valueOf (types : Types) (type : Ty) (isUntouched : Bool) (bytes : List Byte) : InMemory Value := do
  -- A byte of a pointer that is looked at as anything else tells where that points to (TS 6010 6.1.2.1p4).
  if !type.isPointer && !type.isRecord then
    for byte in bytes do
      if let .pointer { origin := .storage other, .. } _ := byte then expose other
  match decode types.profile types.tags type bytes with
  | .value (.pointer own) => return .pointer (← synthesized types own)
  | .value own => return own
  | .noValue =>
    if !bytes.any (·.isOpen) then (if type.isNullptr then undefined "7.21.3" 3 else undefined "6.2.6.1" 5)
    -- C23 6.3.3.1p2/4
    if isUntouched then undefined "6.3.3.1" 2
    anyValue types type bytes

/-- The effective type that an object without a declared one has behind a store (C23 6.5.1p6/2). A character type gives none, and takes away the one that was there. -/
def setEffective (number offset size : Nat) (type : Ty) : InMemory Unit :=
  modify fun memory => { memory with storages := memory.storages.modify number fun own =>
    if own.declared.isSome then own
    else
      let rest := without own.effective offset size
      { own with effective := if type.isCharacter && !type.isAtomic then rest else rest.insert offset (size, type.unqualified) } }

/-! ### Atomic objects -/

/-- An operation on an atomic object that has begun: where that is, what it had before all that is known of it, and what the operation reads. -/
structure Begun where
  number : Nat
  offset : Nat
  size : Nat
  initial : List Byte
  /-- The store that it reads, by its place in the modification order; none for one that is still to come. -/
  position : Option Nat := some 0
  bytes : List Byte
deriving Inhabited

/-- A value that a load takes from a store that is still to come. -/
def valueAhead (types : Types) (type : Ty) : InMemory (List Byte) := do
  match types.tags.integer type with
  | some own =>
    let width := if own = .bool then 1 else types.profile.integers.width own
    return (integerBytes types.profile own (← ask "7.17.3.1" 13 (2 ^ width))) ++ List.replicate (types.size type - (integerExtent types.profile own).size) .indeterminate
  | none => unsupported "7.17.3.1" 13

/-- Begins an operation: it reads one of the stores that the text allows (C23 5.2.2.5p23), the last one if there is only one thread. An object in storage that somebody has allocated is no atomic one before it gets a value as such (C23 7.17.2.1p1/1). `stores` says
of what it reads whether it stores something then, for which it can't read a store behind which one comes that has read that (C23 7.17.3.1p12). -/
def begin_ (types : Types) (pointer : Pointer) (type : Ty) (isWrite : Bool) (reads : Bool := true) (stores : List Byte → Bool := fun _ => false) : InMemory Begun := do
  checkAlignment types pointer type
  let size := types.size type
  let (number, offset) ← locate pointer size
  checkAccess types pointer number offset size type isWrite
  let some own := (← get).storages[number]? | critical "6.2.4" 2
  let isThere := own.declared.isSome || (own.effective.get? offset).any fun (_, effective) => effective.isAtomic
  let initial := if isThere then (own.bytes.extract offset (offset + size)).toList else List.replicate size .indeterminate
  let begun : Begun := { number, offset, size, initial, bytes := initial }
  match (← get).shared with
  | none => return begun
  | some shared =>
    if !reads then return begun
    let place := (number, offset)
    let isAhead ← if (← get).looksAhead then (· == 1) <$> ask "7.17.3.1" 13 2 else pure false
    if isAhead then
      if isWrite then unsupported "7.17.3.1" 13
      return { begun with position := none, bytes := ← valueAhead types type }
    let history := shared.atomics.history place initial
    let dependency := dependencyOf (← get) shared
    let all := (shared.atomics.readable (← get).current place initial (dependency := dependency.clock)).filter fun i => !shared.atomics.isUpdateAt history (i + 1) || !stores (shared.atomics.valueAt place initial i)
    let position := all.getD (← ask "5.2.2.5" 23 all.length) 0
    comesFrom ((history[position]?).bind (fun own => shared.stored[own.event]?) |>.getD [])
    return { begun with position := some position, bytes := shared.atomics.valueAt place initial position }

/-- Whether what some values come from has a load in it. -/
def comesBack (shared : Shared) (target : Nat) : Nat → List Nat → Bool
  | 0, _ => true
  | fuel + 1, sources => sources.any fun number => number = target || match shared.sources[number]? with
    | some (.ahead { sources := some more, .. }) => comesBack shared target fuel more
    | _ => false

/-- Loads that have waited for a store can take their values from this one, which has just come to a place of the modification order (C23 7.17.3.1p13/1 to 7.17.3.1p13/4). -/
def serveAhead (own : Begun) (at_ : Nat) (bytes : List Byte) (from_ : List Nat) : InMemory Unit := do
  let some shared := (← get).shared | return
  let current := (← get).current
  for (source, number) in shared.sources.zipIdx do
    if let .ahead load := source then
      let isSame := load.sources.isNone && load.thread ≠ current && load.place = (own.number, own.offset) && load.bytes.length = bytes.length && (load.bytes.zip bytes).all fun (x, y) => x.number? = y.number?
      let some now := (← get).shared | return
      if isSame && !comesBack now number (now.sources.size + 1) from_ then
        if (← ask "7.17.3.1" 13 2) = 0 then
          match now.atomics.keepPromise load.event load.place own.initial at_ (load.order.acquires || load.order = .consume) with
          | some atomics =>
            modify fun memory => { memory with shared := some { now with atomics, sources := now.sources.setIfInBounds number (.ahead { load with sources := some from_ }) } }
          | none => impossible "7.17.3.1" 13

/-- Whether some load still has no store that its value is from: then this is no execution (C23 5.2.2.5p23). -/
def isOpen (memory : Memory) : Bool := memory.shared.any fun own => own.sources.any fun source => match source with | .ahead { sources := none, .. } => true | _ => false
/-- Ends it: it has read something or not, and stores these bytes or none, with this order (C23 7.17.2.1p2/1). -/
def finish (types : Types) (own : Begun) (type : Ty) (order : Atomics.Order) (reads : Bool) (new : Option (List Byte)) : InMemory Unit := do
  let _ := types
  let some shared := (← get).shared |
    if let some bytes := new then
      setBytes own.number own.offset bytes
      setEffective own.number own.offset own.size type
  let current := (← get).current
  let place := (own.number, own.offset)
  let count := (shared.atomics.history place own.initial).size
  let from_ := (← get).sources
  let dependency := dependencyOf (← get) shared
  let used (shared : Shared) : Shared :=
    let objects := (shared.objects[own.number]?).getD []
    { shared with objects := if objects.contains (own.offset, own.size) then shared.objects else shared.objects.insert own.number ((own.offset, own.size) :: objects) }
  if reads && own.position.isNone then
    let (atomics, event, clock) := shared.atomics.promise current place (order = .seqCst) dependency
    comesFrom [shared.sources.size]
    modify fun memory => { memory with shared := some (used { shared with atomics, sources := shared.sources.push (.ahead { event, thread := current, place, bytes := own.bytes, order }) }) }
    note own.number own.offset own.size false (some (clock.count current))
    return
  let position := own.position.getD 0
  let at_ ← match new with
    | none => pure 0
    | some _ =>
      if reads then
        pure (position + 1)
      else
        -- C23 5.2.2.5p7/1
        let all := shared.atomics.positions current place own.initial dependency.clock
        pure (all.getD (← ask "5.2.2.5" 7 all.length) count)
  match shared.atomics.act current place own.initial order (if reads then some position else none) (new.map (at_, ·)) dependency with
  -- C23 7.17.3.1p6/1
  | none => impossible "7.17.3.1" 6
  | some (atomics, clock) =>
    let event := shared.atomics.events.size
    let message := if reads && order = .consume then shared.atomics.consumed place own.initial position else {}
    let isConsumed := !message.clock.counts.isEmpty
    modify fun memory => { memory with shared := some (used
      { shared with atomics, stored := if new.isSome && !from_.isEmpty then shared.stored.insert event from_ else shared.stored
                    sources := if isConsumed then shared.sources.push (.consumed current message) else shared.sources }) }
    -- Before an atomic object has a value, an atomic operation is as good as another access: with that of another thread beside it, it is a data race (C23 7.17.2.1p2/1).
    let isReady := own.initial.any (· ≠ .indeterminate)
    note own.number own.offset own.size new.isSome (if isReady then some (clock.count current) else none)
    if let some bytes := new then
      if at_ = count then
        setBytes own.number own.offset bytes
        setEffective own.number own.offset own.size type
      serveAhead own at_ bytes from_
    if isConsumed then comesFrom [shared.sources.size]

/-- The value that an atomic object has for this thread (C23 7.17.7.3). -/
def loadAtomic (types : Types) (pointer : Pointer) (type : Ty) (order : Atomics.Order) : InMemory Value := do
  let own ← begin_ types pointer type false
  finish types own type order true none
  valueOf types type false own.bytes

def storeAtomic (types : Types) (pointer : Pointer) (type : Ty) (order : Atomics.Order) (value : Value) : InMemory Unit := do
  let own ← begin_ types pointer type true false
  let some bytes := bytesOf types.profile types.tags type value | unsupported "6.2.6.1" 4
  finish types own type order false (some (bytes ++ List.replicate (own.size - bytes.length) .indeterminate))

/-! ### Other ones -/

/-- The objects with a wanted type in some bytes of an object that is declared, by their places and sizes. -/
def within (types : Types) (isWanted : Ty → Bool) (fuel : Nat) (declared : Ty) (offset size : Nat) : List (Nat × Nat) :=
  if isWanted declared.unqualified then [(0, types.size declared)]
  else match fuel, declared.unqualified with
  | fuel + 1, .array element _ =>
    let one := max 1 (types.size element)
    ((List.range ((offset + size - 1) / one + 1 - offset / one)).map (offset / one + ·)).flatMap fun i =>
      (within types isWanted fuel element (offset - min offset (i * one)) (offset + size - max offset (i * one))).map fun (start, length) => (i * one + start, length)
  | fuel + 1, .record number =>
    let members := (((types.layouts[number]?).bind id).map (·.members)).getD []
    members.flatMap fun own =>
      let start := own.offset / types.profile.integers.byteBits
      if start < offset + size && offset < start + max 1 (types.size own.member.type) then
        (within types isWanted fuel own.member.type (offset - min offset start) (offset + size - max offset start)).map fun (inner, length) => (start + inner, length)
      else []
  | _, _ => []

/-- Something else than an atomic store or an initialization has written into some bytes: atomic objects that have one of them have no value any more (C23 7.17.2.1p1/1). -/
def spoil (types : Types) (number offset size : Nat) : InMemory Unit := do
  let some own := (← get).storages[number]? | return
  let all : List (Nat × Nat) := match own.declared with
    | some declared => if own.hasAtomic && 0 < size then within types (·.isAtomic) deepest declared offset size else []
    | none => (touching own.effective offset size).filterMap fun (start, length, effective) => if effective.isAtomic then some (start, length) else none
  for (start, length) in all do setBytes number start (List.replicate length .indeterminate)

/-- A pointer that was read from an object knows by which identifier that was, and is based on it if it is a restricted one (C23 6.7.4.2p3). -/
def follow (pointer : Pointer) (number offset size : Nat) (type : Ty) (value : Value) : InMemory Value := do
  if (← get).restrictions.isNone then return value
  let .pointer own := value | return value
  let based := match ← restrictedAt pointer number offset size type with
    | some number => if own.based.contains number then own.based else number :: own.based
    | none => own.based
  let based := match (← get).restrictions.bind (·.parameters[number]?) with
    | some number => if based.contains number then based else number :: based
    | none => based
  return .pointer { own with root := pointer.root, based }

/-- The value of an object, or of a bit-field in it, by an lvalue of a type (C23 6.3.3.1p2). An atomic one is read as by `atomic_load` (C23 6.2.6.1p9, 5.2.2.5p2, 5.2.2.5p20/1 to 5.2.2.5p20/4, 3.1p1/2). -/
def load (types : Types) (pointer : Pointer) (bits : Option (Nat × Nat)) (type : Ty) : InMemory Value := do
  let profile := types.profile
  if bits.isNone && type.isAtomic then return ← loadAtomic types pointer type .seqCst
  let byteBits := profile.integers.byteBits
  let size := match bits with
    | some (first, width) => (first + width + byteBits - 1) / byteBits
    | none => types.size type
  if bits.isNone then checkAlignment types pointer type
  let (number, offset) ← locate pointer size
  checkAccess types pointer number offset size type false
  match bits with
  | some (first, width) =>
    noteBits pointer number offset size false
    readSources number offset size
    let some own := (← get).storages[number]? | critical "6.2.4" 2
    if (readBits profile own.bytes (offset * byteBits + first) width).isNone then settleAt number offset size
    let some own := (← get).storages[number]? | critical "6.2.4" 2
    match readBits profile own.bytes (offset * byteBits + first) width with
    | some n => return .integer (bitFieldValue profile types.tags type width n)
    | none =>
      if own.isUntouched then undefined "6.3.3.1" 2
      anyValue types type
  | none =>
    let bytes ← readBytes number offset size (settles := false)
    let isOpen := match decode profile types.tags type bytes with | .noValue => true | _ => false
    let bytes ← if isOpen then readBytes number offset size else pure bytes
    let value ← valueOf types type (((← get).storages[number]?).any (·.isUntouched)) bytes
    follow pointer number offset size type value

/-- A value goes into an object, or into a bit-field of one (C23 6.2.6.1), into an atomic one as by `atomic_store` (C23 6.2.6.1p9). Padding gets unspecified values, which are the ones that nobody has set (C23 6.2.6.1p6, 6.2.6.1p7): `beside`
is where that is, by address and length (C23 6.2.6.1p5/3). -/
def store (types : Types) (pointer : Pointer) (bits : Option (Nat × Nat)) (type : Ty) (value : Value) (beside : List (Nat × Nat) := []) : InMemory Unit := do
  let profile := types.profile
  let byteBits := profile.integers.byteBits
  let size := match bits with
    | some (first, width) => (first + width + byteBits - 1) / byteBits
    | none => types.size type
  if bits.isNone && type.isAtomic then
    storeAtomic types pointer type .seqCst value
    if let .storage number := (settle pointer true).origin then clear number
    return
  if bits.isNone then checkAlignment types pointer type
  let (number, offset) ← locate pointer size
  checkAccess types pointer number offset size type true
  assignRestricted pointer number offset size type value
  match bits, value with
  | some (first, width), .integer n =>
    noteBits pointer number offset size true
    writeSources number offset size
    modify fun memory => { memory with changes := memory.changes + 1, storages := memory.storages.modify number fun own =>
      { own with bytes := writeBits profile own.bytes (offset * byteBits + first) width (n % 2 ^ width).toNat, version := own.version + 1 } }
  | some _, _ => unsupported "6.7.3.2" 12
  | none, value =>
    match bytesOf profile types.tags type value with
    | some bytes =>
      writeBytes number offset bytes
      spoil types number offset size
    | none => unsupported "6.2.6.1" 4
  clear number
  setEffective number offset size type
where
  clear (number : Nat) : InMemory Unit :=
    if beside.isEmpty then pure ()
    else modify fun memory => { memory with storages := memory.storages.modify number fun own =>
      { own with bytes := beside.foldl (fun bytes (start, length) => (List.range length).foldl (fun (bytes : Array Byte) i => bytes.setIfInBounds (start - own.address + i) .unspecified) bytes) own.bytes } }

/-! ## Pointers -/

/-- A pointer that goes so many bytes forward or back. It stays in its array, or comes right behind its end (C23 6.5.7p9/5, 6.5.7p9/2 to 6.5.7p9/4, 6.5.7p9/6), and in its storage instance. -/
def move (pointer : Pointer) (distance : Int) : InMemory Pointer := do
  if distance = 0 then return pointer
  let pointer := settle pointer (0 < distance)
  let .storage number := pointer.origin | throw (.undefined ⟨"6.5.7", 9⟩)
  let some own := (← get).storages[number]? | critical "6.2.4" 2
  let (start, length) := pointer.range.getD (own.address, own.bytes.size)
  if length = 0 && own.bytes.size ≠ 0 then undefined "6.7.3.2" 20
  let address : Int := pointer.address + distance
  if address < start ∨ start + length < address then throw (.undefined ⟨"6.5.7", 9⟩)
  return { pointer with address := address.toNat }

/-- Whether a pointer is a null pointer, or points into or right behind something that lives (TS 6010 6.1.1p10). Any other one can't be used at all once the object is over (C23 6.2.4p2/4, 6.2.4p2/5). -/
def checkUsable (pointer : Pointer) (isForObject : Bool := false) : InMemory Unit := do
  match pointer.origin with
  -- Where nothing is done but that the value is used, only what `free` or `realloc` has given back is in the list of Annex L (C23 L.2p2/12).
  | .storage number => if !(← get).storages.contains number then (if isForObject || (← get).givenBack.contains number then critical "6.2.4" 2 else undefined "6.2.4" 2)
  | _ => pure ()

/-- The order of two pointers into the same object (C23 6.5.9p6/1 to 6.5.9p6/5). Others have none. -/
def order (a b : Pointer) : InMemory Ordering := do
  checkUsable a
  checkUsable b
  let isSame := match a.origin, b.origin with
    | .storage x, .storage y => x = y
    | .either x y, .storage z | .storage z, .either x y => x = z || y = z
    | .either .., .either .. => true
    | _, _ => false
  if !isSame then undefined "6.5.9" 6
  return compare a.address b.address

/-- Whether two pointers compare equal (C23 6.5.10p7, 6.3.3.3p4/2): they have the same address, or are the same function. -/
def isEqual (a b : Pointer) : InMemory Bool := do
  checkUsable a
  checkUsable b
  match a.origin, b.origin with
  | .function x, .function y => return x = y
  | .function _, _ | _, .function _ => return false
  | _, _ => return a.address = b.address

/-- How many elements are between two pointers into the same array (C23 6.5.7p10/1, 6.5.7p10/4, 6.5.7p10/5). -/
def difference (a b : Pointer) (size : Nat) : InMemory Int := do
  checkUsable a
  checkUsable b
  let isSame := match a.origin, b.origin with
    | .storage x, .storage y => x = y
    | .either x y, .storage z | .storage z, .either x y => x = z || y = z
    | .either .., .either .. => true
    | _, _ => false
  -- Two that are known to point into different arrays of one object.
  let isApart := match a.range, b.range with
    | some (x, n), some (y, m) => (x, n) ≠ (y, m) && (x + n ≤ y || y + m ≤ x) && a.address ≠ b.address
    | _, _ => false
  if !isSame || isApart then undefined "6.5.7" 10
  let bytes : Int := a.address - b.address
  if size = 0 || bytes % size ≠ 0 then undefined "6.5.7" 10
  return bytes / size

end Memory

end IsoC
