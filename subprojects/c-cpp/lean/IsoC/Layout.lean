import IsoC.Conversions

/-!
# How objects are stored

Sizes and alignments (C23 6.2.6.1, 6.2.8), and where the members of a structure or a union are (C23 6.7.3.2p13 to 6.7.3.2p20).
-/

namespace IsoC

/-- A number that is a multiple of an alignment, and not less than this one. -/
def alignUp (n alignment : Nat) : Nat :=
  if alignment = 0 then n else (n + alignment - 1) / alignment * alignment

/-- How many bytes a complete type of an object takes, and how it is aligned. -/
structure Extent where
  size : Nat
  /-- C23 3.2p1/2, 6.2.8p1/3 -/
  alignment : Nat
deriving DecidableEq, Repr, Inhabited

/-- Where a member is: how many bits behind the beginning, and how many bits a bit-field has. -/
structure Placed where
  member : Member
  offset : Nat
  /-- Of a bit-field the bytes of the memory location that it is in, by the first one and how many they are: that of all bit-fields next to it, up to one without any bits (C23 3.17p1/2). -/
  location : Option (Nat × Nat) := none
  /-- The number of the row of bit-fields that it is in: one without any bits, or something else, begins a new one. -/
  row : Nat := 0
  /-- Whether it is one of an atomic structure or union without a tag, which no program can touch (C23 6.5.3.4p5). -/
  isInAtomic : Bool := false
deriving Repr, Inhabited

/-- The byte that a member begins in. -/
def Placed.byte (profile : Profile) (own : Placed) : Nat := own.offset / profile.integers.byteBits

/-- The extent of an integer type (C23 6.2.6.1p2/1, 6.2.8p1/2). The character types take one byte, and have the weakest alignment (C23 6.5.4.5p4/1, 6.2.8p6/2); an unsigned type is as the one with a sign (C23 6.2.5p8/1, 6.2.5p7/1). -/
def integerExtent (profile : Profile) : IntegerType → Extent
  | .char | .standard _ .signedChar => ⟨1, 1⟩
  | .standard _ .short => of 0
  | .standard _ .int => of 1
  | .standard _ .long => of 2
  | .standard _ .longLong => of 3
  | .bool => of 4
  | .bitPrecise _ width => let (size, alignment) := profile.integers.bitPreciseLayout width; ⟨size, alignment⟩
  | .extended _ number =>
    let size := (profile.integers.extended.getD number 8 + profile.integers.byteBits - 1) / profile.integers.byteBits
    ⟨size, min size profile.storage.greatestAlignment⟩
where
  of (place : Nat) : Extent := let (size, alignment) := profile.storage.integers.getD place (1, 1); ⟨size, alignment⟩

/-- The extent of a real floating type. That of `_FloatN` and the others of Annex H is as wide as its format (C23 H.2.2p3/6). -/
def floatingExtent (profile : Profile) : FloatingType → Extent
  | .float => of 0
  | .double => of 1
  | .longDouble => of 2
  | .decimal32 => ⟨4, 4⟩
  | .decimal64 => ⟨8, 8⟩
  | .decimal128 => ⟨16, 16⟩
  | .interchange width | .decimalInterchange width => ofWidth width
  | .extended width =>
    let format := profile.format (.extended width)
    if format = profile.floating.double then of 1 else if format = profile.floating.longDouble then of 2 else ofWidth (format.width?.getD 256)
  | .decimalExtended width => ofWidth ((profile.format (.decimalExtended width)).width?.getD 256)
where
  ofWidth (width : Nat) : Extent := ⟨width / 8, min (width / 8) profile.storage.greatestAlignment⟩
  of (place : Nat) : Extent := let (size, alignment) := profile.storage.floating.getD place (4, 4); ⟨size, alignment⟩

/-- The extent of a structure or a union, and the places of its members. -/
structure Layout where
  /-- C23 7.21.3p3/1, 7.21.3p3/2 -/
  extent : Extent
  members : List Placed
deriving Repr, Inhabited

/-- What has been laid out of a structure: the next free bit, and its alignment so far (C23 6.7.3.2p17, 6.7.3.2p18). -/
structure Laid where
  next : Nat := 0
  alignment : Nat := 1
  /-- The size of a union so far, in bits. -/
  greatest : Nat := 0
  /-- The number of the row of bit-fields that the next one is in. -/
  row : Nat := 0
  members : List Placed := []

/-- One more member behind the others, or beside them in a union.  A member that is no bit-field begins at the next place with its alignment (C23 6.7.3.2p16, 6.7.3.2p17/1). A bit-field goes into what is left of a unit of its type, and
begins another one when it doesn't fit there and the profile doesn't let it straddle (C23 6.7.3.2p13/1, 6.7.3.2p13/2, 6.7.3.2p13/5); one without a width ends the unit (C23 6.7.3.2p14/2, 6.7.3.2p7, 6.7.3.2p17/2, 6.7.3.2p17/3, 6.7.3.2p18/1,
6.7.3.2p18/3, 6.7.3.2p18/4). -/
def Laid.put (profile : Profile) (isUnion : Bool) (laid : Laid) (member : Member) (own : Extent) : Laid :=
  let bits := profile.integers.byteBits
  let start := if isUnion then 0 else laid.next
  match member.bits with
  | none =>
    let alignment := max own.alignment (member.alignment.getD 0)
    let offset := alignUp start (alignment * bits)
    let stop := offset + own.size * bits
    { next := stop, alignment := max laid.alignment alignment, greatest := max laid.greatest stop, row := laid.row + 1, members := { member, offset } :: laid.members }
  | some 0 => { laid with next := alignUp start (own.alignment * bits), row := laid.row + 1 }
  | some width =>
    let unit := own.size * bits
    let offset := if start / unit = (start + width - 1) / unit || profile.storage.straddles then start else alignUp start (own.alignment * bits)
    let stop := offset + width
    { next := stop
      -- A field without a name doesn't ask for its alignment.
      alignment := if member.name.isSome then max laid.alignment own.alignment else laid.alignment
      greatest := max laid.greatest stop, row := laid.row, members := { member, offset, row := laid.row } :: laid.members }

mutual

/-- The extent of a type (C23 6.5.4.5p2, 6.5.4.5p3); none where it is incomplete or a function. `lengths` are those of variable length arrays, by their numbers. An array is as long as its elements together, and aligned as they
are (C23 6.5.4.5p3/3, 6.5.4.5p4/2); qualifiers change nothing (C23 6.2.5p31/3). -/
def extentOf (profile : Profile) (tags : Tags) (lengths : Nat → Option Nat) (fuel : Nat) (type : Ty) : Option Extent :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match type with
    | .void | .function .. => none
    | .integer own => some (integerExtent profile own)
    | .floating own => some (floatingExtent profile own)
    -- As an array of two elements (C23 6.2.5p17); an imaginary one is as its real type (C23 G.2p3).
    | .complex own => let one := floatingExtent profile own; some ⟨2 * one.size, one.alignment⟩
    | .imaginary own => some (floatingExtent profile own)
    | .nullptr | .pointer _ => let (size, alignment) := profile.storage.pointer; some ⟨size, alignment⟩
    | .enumeration number => (tags.enumerations[number]?.bind (·.underlying)).map (integerExtent profile)
    | .record number => (layoutOf profile tags lengths fuel number).map (·.extent)
    | .array element length => do
      let one ← extentOf profile tags lengths fuel element
      let count ← match length with
        | .known count => some count
        | .computed number => lengths number
        | _ => none
      return ⟨count * one.size, one.alignment⟩
    | .atomic own => do
      let one ← extentOf profile tags lengths fuel own
      let (size, alignment) := profile.storage.atomic (one.size, one.alignment)
      return ⟨size, alignment⟩
    | .qualified _ own => extentOf profile tags lengths fuel own

/-- Where the members of a complete structure or union are. There is padding behind them, so that the next one in an array is aligned, too (C23 6.7.3.2p18/5, 6.7.3.2p19). The last member can be an array without a length, which takes nothing
(C23 6.7.3.2p20/3, 6.5.4.5p4/3, 6.7.3.2p20/2). -/
def layoutOf (profile : Profile) (tags : Tags) (lengths : Nat → Option Nat) (fuel : Nat) (number : Nat) : Option Layout :=
  match fuel with
  | 0 => none
  | fuel + 1 => do
    let isUnion := tags.isUnion number
    let laid ← layMembers profile tags lengths fuel isUnion (← tags.members number) {}
    let bits := profile.integers.byteBits
    let size := if isUnion then laid.greatest else laid.next
    return ⟨⟨alignUp ((size + bits - 1) / bits) laid.alignment, laid.alignment⟩, laid.members.reverse⟩

/-- One member behind the other, or all of them from the beginning on in a union (C23 6.7.3.2p17, 6.7.3.2p18). -/
def layMembers (profile : Profile) (tags : Tags) (lengths : Nat → Option Nat) (fuel : Nat) (isUnion : Bool) (members : List Member) (laid : Laid) : Option Laid :=
  match fuel, members with
  | _, [] => some laid
  | 0, _ => none
  | fuel + 1, member :: rest => do
    let own ← match member.type with
      | .array element .unknown | .qualified _ (.array element .unknown) => (extentOf profile tags lengths fuel element).map fun one => ⟨0, one.alignment⟩
      | type => extentOf profile tags lengths fuel type
    layMembers profile tags lengths fuel isUnion rest (laid.put profile isUnion member own)

end

/-- The lengths of no variable length array. -/
def noLengths : Nat → Option Nat := fun _ => none

/-- The size and the alignment of a type that has them. -/
def extent? (profile : Profile) (tags : Tags) (type : Ty) (lengths : Nat → Option Nat := noLengths) : Option Extent :=
  extentOf profile tags lengths deepest type

/-- Where the members of a structure or a union are, and its own extent. -/
def layout? (profile : Profile) (tags : Tags) (number : Nat) (lengths : Nat → Option Nat := noLengths) : Option Layout :=
  layoutOf profile tags lengths deepest number

/-- The memory location of a bit-field among the members of a structure (C23 3.17p1). -/
def locationOf (profile : Profile) (members : List Placed) (own : Placed) : Option (Nat × Nat) :=
  let all := members.filter fun other => other.member.bits.isSome && other.row = own.row
  match all.head?, all.getLast? with
  | some first, some last =>
    let bits := profile.integers.byteBits
    let start := first.offset / bits
    some (start, (last.offset + (last.member.bits.getD 0) + bits - 1) / bits - start)
  | _, _ => none

/-- A member by its name, also of an anonymous structure or union in it: where it is, in bits, and what it is (C23 6.7.3.2p15/2, 6.2.3p1/5, 6.7.3.2p15/3). -/
def findMember (profile : Profile) (tags : Tags) (lengths : Nat → Option Nat) (fuel : Nat) (number : Nat) (name : String) : Option Placed :=
  match fuel with
  | 0 => none
  | fuel + 1 => do
    let layout ← layout? profile tags number lengths
    layout.members.findSome? fun own =>
      if own.member.name = some name then some (if own.member.bits.isNone || tags.isUnion number then own else { own with location := locationOf profile layout.members own })
      -- What makes one anonymous is its specifier, whatever qualifies it (C23 6.7.3.2p15/1); which member of an atomic one is touched is another question (C23 6.5.3.4p5).
      else match own.member.name, own.member.type.nonAtomic.unqualified with
        | none, .record inner => do
          let found ← findMember profile tags lengths fuel inner name
          -- What is qualified has qualified members.
          return { found with
            isInAtomic := found.isInAtomic || own.member.type.isAtomic
            member := { found.member with type := found.member.type.qualify own.member.type.qualifiers }, offset := own.offset + found.offset
            location := found.location.map fun (start, size) => (own.offset / profile.integers.byteBits + start, size) }
        | _, _ => none

/-- The bytes of a structure that belong to no member, by their places and lengths; and of a union, those behind a member (C23 6.2.6.1p6, 6.2.6.1p7). A byte with a bit-field in it belongs to that. -/
def paddingBeside (profile : Profile) (tags : Tags) (number : Nat) (own : Placed) : List (Nat × Nat) :=
  match layout? profile tags number with
  | none => []
  | some layout =>
    let bits := profile.integers.byteBits
    let extentOf (placed : Placed) : Nat × Nat :=
      let start := placed.offset / bits
      match placed.member.bits with
      | some width => (start, (placed.offset + width + bits - 1) / bits - start)
      | none => (start, ((extent? profile tags placed.member.type).map (·.size)).getD 0)
    if tags.isUnion number then
      let (start, size) := extentOf own
      if start + size < layout.extent.size then [(start + size, layout.extent.size - start - size)] else []
    else
      let (gaps, last) := layout.members.foldl (fun (gaps, last) placed =>
        let (start, size) := extentOf placed
        (if last < start then gaps ++ [(last, start - last)] else gaps, max last (start + size))) (([] : List (Nat × Nat)), 0)
      let isOpen := layout.members.getLast?.any fun placed => match placed.member.type.unqualified with
        | .array _ .unknown => true
        | _ => false
      if last < layout.extent.size && !isOpen then gaps ++ [(last, layout.extent.size - last)] else gaps

end IsoC
