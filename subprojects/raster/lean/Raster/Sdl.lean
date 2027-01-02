import Raster.Layout
import Std.Data.HashMap

/-!
# Classes of the syntax description language

ISO/IEC 14496-1, clause 8 has a language for what stands in a piece of a file, bit after bit: classes with fields, conditions and loops. The texts of ISO about files, video and images write
their boxes in it, and so do those of AV1. The crate `boxes` of `Codecs` reads the classes from a text and writes them down as they are here; `Class.read` and `Class.write` take the values of one from bytes and give them back.

A value has the names that the class has: `Fields.number? "item_count"`. What stands in a condition or in a loop is in a record of its own, whose name is empty or that of the loop's
counter, and `Fields.find?` looks into the ones without a name.

What this module does not know, because the texts say it beside their classes, is given to it: the numbers of flags by their names, what a class takes from another one, and how many bytes
something has that is described elsewhere (`Outside`).
-/

namespace Raster.Sdl

/-! ## The language -/

/-- The signs between two numbers. -/
inductive Sign where
  | plus | minus | times | over | rest | bitAnd | bitOr | bitXor | left | right | equal | notEqual | less | atMost | more | atLeast | and | or
deriving Repr, DecidableEq

inductive Expression where
  | number (own : Nat)
  /-- Characters, which are a number of as many bytes: `'iloc'`. -/
  | code (own : String)
  /-- A field, a parameter or a counter; with a point in it a field of another class. -/
  | name (own : String)
  /-- One of an array: `pattern_length[j]`. -/
  | at_ (name : String) (place : Expression)
  | call (name : String) (arguments : List Expression)
  | negative (own : Expression)
  | not (own : Expression)
  | two (sign : Sign) (a b : Expression)
  | choice (condition a b : Expression)
  | list (all : List Expression)
  /-- What a text says in words. -/
  | words (own : String)
deriving Repr, Inhabited

/-- A class with what its parameters are given, each with its name or in its order. -/
structure Call where
  class_ : String
  arguments : List (Option String × Expression)
deriving Repr, Inhabited

inductive Kind where
  | unsigned (width : Expression)
  | signed (width : Expression)
  | float (width : Expression)
  /-- Characters up to a zero byte: `utf8string`, `string` and others. -/
  | text (name : String)
  /-- Bits of value 0 up to the next whole byte, none at one: `trailing_bits()` (ISO/IEC 23008-12, Annex O.3.3). -/
  | padding
  | class_ (own : Call)
deriving Repr, Inhabited

structure Field where
  kind : Kind
  name : String
  /-- What stands in its brackets: how many there are, or nothing where they go on to the end. -/
  size : Option (Option Expression) := none
  /-- Which one of an array it is: `item_id[[i]]`. -/
  place : Option Expression := none
  /-- The only value that it has. -/
  value : Option Expression := none
  /-- Whether it can be missing, at the end or where something else stands. -/
  isOptional : Bool := false
deriving Repr, Inhabited

inductive Member where
  | field (own : Field)
  /-- A number that no bits stand for. -/
  | set (name : String) (value : Expression)
  | if_ (condition : Expression) (then_ else_ : List Member)
  /-- A counter with its first value and its step, and how long the loop goes on: without a condition to the end. -/
  | for_ (counter : String) (start : Option Expression) (goesOn : Option Expression) (step : Option Expression) (body : List Member)
  | while_ (condition : Expression) (body : List Member)
  | do_ (body : List Member) (condition : Option Expression)
  | repeat_ (body : List Member) (count : Expression)
  | switch (subject : Expression) (cases : List (Option Expression × List Member))
  | break_
deriving Repr, Inhabited

structure Class where
  name : String
  parameters : List String := []
  /-- The class that it extends, with what that is given. -/
  parent : Option Call := none
  body : List Member
deriving Repr, Inhabited

/-! ## Values -/

/-- What stands in some bits. -/
inductive Value where
  | number (own : Int)
  | bytes (own : ByteArray)
  | list (all : List Value)
  | record (all : List (String × Value))
deriving Inhabited

/-- What a class has, in its order. -/
abbrev Fields := List (String × Value)

mutual
/-- Whether two values are the same. -/
def Value.same : Value → Value → Bool
  | .number a, .number b => a == b
  | .bytes a, .bytes b => a == b
  | .list a, .list b => sameAll a b
  | .record a, .record b => sameFields a b
  | _, _ => false

def sameAll : List Value → List Value → Bool
  | [], [] => true
  | a :: as, b :: bs => a.same b && sameAll as bs
  | _, _ => false

def sameFields : List (String × Value) → List (String × Value) → Bool
  | [], [] => true
  | (n, a) :: as, (m, b) :: bs => n == m && a.same b && sameFields as bs
  | _, _ => false
end

mutual
/-- The first value of a name, also in the records without one. -/
def Fields.find? (name : String) : (own : Fields) → Option Value
  | [] => none
  | (own, value) :: more =>
    if own == name then some value
    else if own.isEmpty then (value.find? name).or (Fields.find? name more)
    else Fields.find? name more

def Value.find? (name : String) : Value → Option Value
  | .record all => Fields.find? name all
  | _ => none
end

/-- A name in a class, with the type of what stands under it. The generated modules have one for each name of each class. -/
structure Name (α : Type) where
  own : String

/-- What a value is for whoever reads it. -/
class OfValue (α : Type) where
  of? : Value → Option α
  /-- What stands for a name that isn't there. -/
  nothing : α

instance : OfValue Int where
  of?
    | .number n => some n
    | _ => none
  nothing := 0

instance : OfValue Nat where
  of?
    | .number n => some n.toNat
    | _ => none
  nothing := 0

instance : OfValue ByteArray where
  of?
    | .bytes b => some b
    | _ => none
  nothing := .empty

instance : OfValue (List Value) where
  of?
    | .list all => some all
    | _ => none
  nothing := []

/-- The rounds of a loop. -/
instance : OfValue (List Fields) where
  of?
    | .list all => some (all.filterMap fun
      | .record own => some own
      | _ => none)
    | _ => none
  nothing := []

instance : OfValue Value where
  of? := some
  nothing := .record []

/-- What stands under a name; none where the class's conditions leave it out. -/
def Fields.get? {α : Type} [OfValue α] (own : Fields) (name : Name α) : Option α := (Fields.find? name.own own).bind OfValue.of?

/-- The same where the class has it always, or its text says that it is 0 or empty else. -/
def Fields.get {α : Type} [OfValue α] (own : Fields) (name : Name α) : α := (own.get? name).getD OfValue.nothing

/-- The numbers of an array. -/
def numbers (all : List Value) : List Nat := all.filterMap OfValue.of?

/-- The fields of a class that stands among others. -/
def Value.fields : Value → Fields
  | .record all => all
  | _ => []

mutual
theorem Value.same_iff : (a b : Value) → (a.same b = true ↔ a = b)
  | .number a, b => by cases b <;> simp [Value.same]
  | .bytes a, b => by cases b <;> simp [Value.same]
  | .list a, b => by cases b <;> simp [Value.same, sameAll_iff a]
  | .record a, b => by cases b <;> simp [Value.same, sameFields_iff a]

theorem sameAll_iff : (a b : List Value) → (sameAll a b = true ↔ a = b)
  | [], b => by cases b <;> simp [sameAll]
  | a :: as, b => by cases b <;> simp [sameAll, Value.same_iff a, sameAll_iff as]

theorem sameFields_iff : (a b : List (String × Value)) → (sameFields a b = true ↔ a = b)
  | [], b => by cases b <;> simp [sameFields]
  | (n, a) :: as, b => by
    cases b with
    | nil => simp [sameFields]
    | cons one bs => obtain ⟨m, b⟩ := one; simp [sameFields, Value.same_iff a, sameFields_iff as, and_assoc]
end

/-! ## Numbers of expressions -/

/-- What a text says beside its classes. -/
structure Outside where
  /-- Numbers by their names: flags, and fields of other classes as `Record.field`. -/
  numbers : List (String × Int) := []
  /-- Functions that the classes call. -/
  functions : List (String × (List Int → Option Int)) := []
deriving Inhabited

/-- What is known at a place: each name with its last number, and those of an array by their places, the last one first. -/
structure Known where
  numbers : List (String × Int) := []
  arrays : List (String × Int × Int) := []
deriving Inhabited

/-- With another number for a name. Each name is there once, so that a loop with many rounds takes no longer at its end. -/
def Known.set (own : Known) (name : String) (n : Int) : Known :=
  { own with numbers := if own.numbers.any (·.1 == name) then own.numbers.map fun (one, m) => (one, if one == name then n else m) else (name, n) :: own.numbers }

/-- The number of a code, a byte for each character. -/
def codeNumber (own : String) : Int := own.toUTF8.toList.foldl (fun n b => 256 * n + b.toNat) 0

def Sign.of (own : Sign) (a b : Int) : Option Int :=
  let truth (is : Bool) : Option Int := some (if is then 1 else 0)
  match own with
  | .plus => some (a + b)
  | .minus => some (a - b)
  | .times => some (a * b)
  | .over => if b = 0 then none else some (a.tdiv b)
  | .rest => if b = 0 then none else some (a.tmod b)
  | .bitAnd => some (a.toNat &&& b.toNat : Nat)
  | .bitOr => some (a.toNat ||| b.toNat : Nat)
  | .bitXor => some (a.toNat ^^^ b.toNat : Nat)
  | .left => if b < 0 || 4096 < b then none else some (a * 2 ^ b.toNat)
  | .right => if b < 0 || 4096 < b then none else some (a / 2 ^ b.toNat)
  | .equal => truth (a == b)
  | .notEqual => truth (a != b)
  | .less => truth (a < b)
  | .atMost => truth (a ≤ b)
  | .more => truth (b < a)
  | .atLeast => truth (b ≤ a)
  | .and => truth (a != 0 && b != 0)
  | .or => truth (a != 0 || b != 0)

mutual
/-- The number of an expression, or none where a name in it stands for nothing. `isMore` says whether anything is left, for `MoreDataInItem()`. -/
def Expression.of (outside : Outside) (known : Known) (isMore : Bool) : Expression → Option Int
  | .number own => some own
  | .code own => some (codeNumber own)
  | .name own => (known.numbers.lookup own).or (outside.numbers.lookup own)
  | .at_ name place => do
    let place ← place.of outside known isMore
    (known.arrays.find? fun (own, at_, _) => own == name && at_ == place).map (·.2.2)
  | .call name arguments => do
    let arguments ← ofAll outside known isMore arguments
    if name == "MoreDataInItem" then some (if isMore then 1 else 0) else (← outside.functions.lookup name) arguments
  | .negative own => (own.of outside known isMore).map (- ·)
  | .not own => (own.of outside known isMore).map fun n => if n = 0 then 1 else 0
  | .two sign a b => do
    let a ← a.of outside known isMore
    -- What decides alone needs no other: `flags & 1 || missing`.
    match sign with
    | .and => if a = 0 then return 0
    | .or => if a != 0 then return 1
    | _ => pure ()
    sign.of a (← b.of outside known isMore)
  | .choice condition a b => do if (← condition.of outside known isMore) != 0 then a.of outside known isMore else b.of outside known isMore
  | .list _ | .words _ => none

def ofAll (outside : Outside) (known : Known) (isMore : Bool) : List Expression → Option (List Int)
  | [] => some []
  | own :: more => do return (← own.of outside known isMore) :: (← ofAll outside known isMore more)
end

/-! ## Bits -/

/-- The bit at a place, the most significant one of each byte first. -/
def bitAt (data : ByteArray) (i : Nat) : Bool := (data[i / 8]?.getD 0).toNat.testBit (7 - i % 8)

/-- The number in the `count` bits from a place on. -/
def bitsAt (data : ByteArray) (i : Nat) : (count : Nat) → Nat
  | 0 => 0
  | count + 1 => 2 * bitsAt data i count + (bitAt data (i + count)).toNat

/-- The same: whole bytes at once where they are whole. [ISO/IEC 14496-12: 4.2.1/3 to 5] -/
def numberAt (data : ByteArray) (i count : Nat) : Nat :=
  if i % 8 = 0 && count % 8 = 0 && i + count ≤ 8 * data.size then bigEndian data (i / 8) (count / 8) else bitsAt data i count

/-- Bits as a signed number. -/
def signedOf (width value : Nat) : Int := if 2 * value < 2 ^ width then value else (value : Int) - 2 ^ width

/-- Bits that are being written: whole bytes, and up to seven bits behind them with their number. -/
structure Writer where
  bytes : ByteArray := .empty
  count : Nat := 0
  last : Nat := 0
deriving Inhabited

/-- So many bits of a number behind the others. -/
def Writer.number (own : Writer) (width value : Nat) : Writer :=
  let count := own.count + width
  let value := own.last * 2 ^ width + value % 2 ^ width
  let left := count % 8
  ⟨own.bytes ++ bigEndianBytes (count / 8) (value / 2 ^ left), left, value % 2 ^ left⟩

/-- Whole bytes behind the others. -/
def Writer.whole (own : Writer) (b : ByteArray) : Writer :=
  if own.count = 0 then { own with bytes := own.bytes ++ b } else b.toList.foldl (fun own b => own.number 8 b.toNat) own

/-- The bytes, the last one with zeros behind its bits if there are fewer than eight: a class ends with a whole byte, whatever its fields have (ISO/IEC 14496-12, 8.7.3.3.2). -/
def Writer.finished (own : Writer) : ByteArray := (own.number ((8 - own.count) % 8) 0).bytes

/-- Whether a string has characters of 16 bits: one of the type that can be either, when it begins with a byte order mark (ISO/IEC 14496-12, 4.2.1, unit 9). -/
def isWide (type : String) (b : ByteArray) : Bool := type == "utfstring" && 2 ≤ b.size && (b[0]! = 0xFE && b[1]! = 0xFF || b[0]! = 0xFF && b[1]! = 0xFE)

/-- A string from a place on, and where the next value is: behind the zero that ends it. None without one before `stop`. [ISO/IEC 14496-12: 4.2.1/7] -/
def textAt (type : String) (data : ByteArray) (i stop : Nat) : Option (ByteArray × Nat) :=
  if isWide type (data.extract i (min stop (i + 2))) then (Layout.zerosFrom data ((stop - i) / 2) i).map fun mark => (data.extract i mark, mark + 2)
  else (Layout.zeroFrom data (stop - i) i).map fun mark => (data.extract i mark, mark + 1)

/-! ## Classes among each other -/

/-- What a program reads by: the classes of the texts by their names, and what stands beside them. -/
structure Language where
  classes : Std.HashMap String Class := {}
  outside : Outside := {}
deriving Inhabited

/-- The language of some classes. Of two with one name the first one is it. -/
def Language.of (classes : List Class) (outside : Outside := {}) : Language :=
  { classes := classes.foldl (init := {}) fun all own => all.insertIfNew own.name own, outside }

def Language.class? (own : Language) (name : String) : Option Class := own.classes[name]?

/-- Whether a class is a box: it extends `Box`, or a class that does. -/
def Language.isBox (own : Language) : (fuel : Nat) → String → Bool
  | 0, _ => false
  | fuel + 1, name => name == "Box" || name == "FullBox" || match (own.class? name).bind (·.parent) with
    | some parent => own.isBox fuel parent.class_
    | none => false

/-- The type of a class of boxes, if it is one for all of them: `'pitm'` of `PrimaryItemBox`, and none of `Box` and of what has it as a parameter. -/
def Language.boxType? (own : Language) (name : String) : Option Int :=
  if own.isBox 16 name then match (own.class? name).bind (·.parent) with
    | some ⟨_, (_, .code code) :: _⟩ => some (codeNumber code)
    | _ => none
  else none

/-- How many bytes a box in another one has, by its `size` and `largesize` (ISO/IEC 14496-12, 4.2.2). Only one that is in no other can go to the end without saying where that is. -/
def boxSize? (data : ByteArray) (i stop : Nat) : Option Nat := do
  guard (i + 8 ≤ stop)
  let size := bigEndian data i 4
  let size ← if size = 1 then (if i + 16 ≤ stop then some (bigEndian data (i + 8) 8) else none) else some size
  guard ((if bigEndian data i 4 = 1 then 16 else 8) ≤ size && i + size ≤ stop)
  return size

/-- What is known in a class: what its parameters are given, by their names or their order, over what is known around it. An argument without a number, as `version` in
`FullBox('iloc', version, 0)`, says nothing. -/
def Known.within (known : Known) (outside : Outside) (parameters : List String) (arguments : List (Option String × Expression)) : Known :=
  arguments.zipIdx.foldl (init := known) fun inner ((name, value), i) =>
    match name.or parameters[i]?, value.of outside known true with
    | some name, some n => inner.set name n
    | _, _ => inner

/-- What names stand for that a class gives to the one that it extends, once that is read: in `FullBox('trun', version, tr_flags)` the flags are called `tr_flags`. -/
def Known.back (known : Known) (parameters : List String) (arguments : List (Option String × Expression)) : Known :=
  arguments.zipIdx.foldl (init := known) fun known ((name, value), i) =>
    match name.or parameters[i]?, value with
    | some name, .name own => match known.numbers.lookup name with
      | some n => known.set own n
      | none => known
    | _, _ => known

/-- What `FullBox` is given, by the names of what it reads: its own text calls the last two `v` and `f`. -/
def fullBoxParameters : List String := ["boxtype", "version", "flags"]

/-- The version that a class names for `FullBox`, if it names one: the text defines no other (ISO/IEC 14496-12, 4.2.2). -/
def Call.version? (own : Call) (outside : Outside) (known : Known) : Option Int :=
  match own.arguments.zipIdx.find? fun ((name, _), i) => name == some "version" || name == some "v" || name.isNone && i = 1 with
  | some ((_, value), _) => match value with
    -- `version` is whatever stands there, unless the class that extends this one says more.
    | .name _ => (known.numbers.lookup "version")
    | value => value.of outside known true
  | none => none

/-- Whether a type is a box of one type, and at a place in the bytes there is one of another type. -/
def Language.isElse (own : Language) (kind : Kind) (data : ByteArray) (i stop : Nat) : Bool := match kind with
  | .class_ call => match own.boxType? call.class_ with
    | some type => i + 64 ≤ stop && Int.ofNat (bigEndian data (i / 8 + 4) 4) != type
    | none => false
  | _ => false

/-! ## Reading -/

/-- Where a value ends, and what is known behind it. -/
structure After where
  place : Nat
  known : Known
  /-- Whether a `break` has ended the loop around it. -/
  isBroken : Bool := false

/-- What a field adds to what is known: its number by its name, and by its place where it is one of an array. The numbers of a class have its name before theirs, `version.minimum_version`. -/
def Known.withField (known : Known) (name : String) (place : Option Int) : Value → Known
  | .number n => let known := known.set name n
    match place with
    | some place => { known with arrays := (name, place, n) :: known.arrays }
    | none => known
  | .list all => { known with arrays := (all.zipIdx.filterMap fun (value, at_) => match value with
      | .number n => some (name, (at_ : Int), n)
      | _ => none).reverse ++ known.arrays }
  | .record all => all.foldl (init := known) fun known (own, value) => match value with
    | .number n => known.set (name ++ "." ++ own) n
    | _ => known
  | _ => known

/-- Whether an array of a type is kept as bytes, and not as a list of numbers. -/
def Kind.isByte : Kind → Bool
  | .unsigned (.number 8) => true
  | _ => false

/-- The members of the case that a number chooses, without the `break` at their end. -/
def taken (own : Language) (subject : Int) (known : Known) (all : List (Option Expression × List Member)) : List Member :=
  let is (one : Option Expression × List Member) : Bool := match one.1 with
    | some case => case.of own.outside known true == some subject
    | none => false
  let body : List Member := match all.find? is with
    | some one => one.2
    | none => match all.find? fun (one : Option Expression × List Member) => one.1.isNone with
      | some one => one.2
      | none => []
  body.filter fun one => !(one matches .break_)

/-- Whether a value is the one that its field has always, where it has one. Of an array each number has to be it. [ISO/IEC 14496-12: 4.2.4/15, 16, 21, 27, 38] -/
def Field.allows (own : Field) (outside : Outside) (known : Known) (value : Value) : Bool :=
  match own.value.bind fun only => only.of outside known true with
  | none => true
  | some only => match value with
    | .number n => n == only
    | .list all => all.all fun
      | .number n => n == only
      | _ => true
    | _ => true

mutual
/-- One value of a type. -/
def readKind (own : Language) (data : ByteArray) (stop : Nat) : (fuel : Nat) → Kind → Known → (i : Nat) → Option (Value × Nat)
  | 0, _, _, _ => none
  | fuel + 1, kind, known, i =>
    let number (width : Expression) (of : Nat → Nat → Int) : Option (Value × Nat) := do
      let width ← width.of own.outside known (i < stop)
      guard (0 ≤ width && i + width.toNat ≤ stop)
      return (.number (of width.toNat (numberAt data i width.toNat)), i + width.toNat)
    match kind with
    | .unsigned width | .float width => number width fun _ n => n
    | .signed width => number width signedOf
    | .text type => do
      guard (i % 8 = 0)
      let (own, next) ← textAt type data (i / 8) (stop / 8)
      return (.bytes own, 8 * next)
    | .padding => do
      let count := (8 - i % 8) % 8
      guard (i + count ≤ stop && numberAt data i count = 0)
      return (.number 0, i + count)
    | .class_ call =>
      -- A box among other fields is its bytes: what it has is read by its own type.
      if own.isBox 16 call.class_ then do
        guard (i % 8 = 0)
        let size ← boxSize? data (i / 8) (stop / 8)
        guard ((own.boxType? call.class_).all (· == Int.ofNat (bigEndian data (i / 8 + 4) 4)))
        return (.bytes (data.extract (i / 8) (i / 8 + size)), i + 8 * size)
      else do
        let class_ ← own.class? call.class_
        let (all, after) ← readClass own data stop fuel class_ (known.within own.outside class_.parameters call.arguments) i
        return (.record all, after.place)

/-- So many values one after the other, behind those that were read before, the last one first. -/
def readTimes (own : Language) (data : ByteArray) (stop : Nat) : (fuel : Nat) → (count : Nat) → Kind → Known → (i : Nat) → List Value → Option (List Value × Nat)
  | 0, _, _, _, _, _ => none
  | _, 0, _, _, i, before => some (before.reverse, i)
  | fuel + 1, count + 1, kind, known, i, before =>
    match readKind own data stop fuel kind known i with
    | some (value, i) => readTimes own data stop fuel count kind known i (value :: before)
    | none => none

/-- Values one after the other up to the end, behind those that were read before, the last one first. -/
def readToEnd (own : Language) (data : ByteArray) (stop : Nat) : (fuel : Nat) → Kind → Known → (i : Nat) → List Value → Option (List Value × Nat)
  | 0, _, _, _, _ => none
  | fuel + 1, kind, known, i, before =>
    if stop ≤ i then some (before.reverse, i)
    else match readKind own data stop fuel kind known i with
      | some (value, next) => if i < next then readToEnd own data stop fuel kind known next (value :: before) else none
      | none => none

/-- The fields of a class: first those of the one that it extends. Of a box they are what stands behind its header. -/
def readClass (own : Language) (data : ByteArray) (stop : Nat) : (fuel : Nat) → Class → Known → (i : Nat) → Option (Fields × After)
  | 0, _, _, _ => none
  | fuel + 1, class_, known, i => do
    let (first, after) ← match class_.parent with
      | none => pure ([], ⟨i, known, false⟩)
      | some call =>
        if call.class_ == "Box" then pure ([], ⟨i, known, false⟩)
        else if call.class_ == "FullBox" then
          guard (i + 32 ≤ stop)
          let version : Int := numberAt data i 8
          guard ((call.version? own.outside known).all (· == version))
          let flags : Int := numberAt data (i + 8) 24
          let known := ((known.set "version" version).set "flags" flags).back fullBoxParameters call.arguments
          pure ([("version", .number version), ("flags", .number flags)], ⟨i + 32, known, false⟩)
        else
          let parent ← own.class? call.class_
          let (first, after) ← readClass own data stop fuel parent (known.within own.outside parent.parameters call.arguments) i
          pure (first, { after with known := after.known.back parent.parameters call.arguments })
    let (all, after) ← readMembers own data stop fuel class_.body after.known after.place
    return (first ++ all, after)

def readMembers (own : Language) (data : ByteArray) (stop : Nat) : (fuel : Nat) → List Member → Known → (i : Nat) → Option (Fields × After)
  | 0, _, _, _ => none
  | _, [], known, i => some ([], ⟨i, known, false⟩)
  | fuel + 1, member :: more, known, i => do
    let isMore : Bool := i < stop
    let on (entry : Option (String × Value)) (known : Known) (i : Nat) : Option (Fields × After) := do
      let (rest, after) ← readMembers own data stop fuel more known i
      return (entry.toList ++ rest, after)
    match member with
    | .set name value => on none (known.set name (← value.of own.outside known isMore)) i
    | .break_ => return ([], ⟨i, known, true⟩)
    | .if_ condition then_ else_ =>
      let (inside, after) ← readMembers own data stop fuel (if (← condition.of own.outside known isMore) != 0 then then_ else else_) known i
      if after.isBroken then return ([("", .record inside)], after)
      on (some ("", .record inside)) after.known after.place
    | .switch subject cases =>
      let (inside, after) ← readMembers own data stop fuel (taken own (← subject.of own.outside known isMore) known cases) known i
      on (some ("", .record inside)) after.known after.place
    | .for_ counter start goesOn step body =>
      let known ← match start with
        | some start => do pure (known.set counter (← start.of own.outside known isMore))
        | none => pure known
      let (rounds, after) ← readRounds own data stop fuel counter goesOn step body known i []
      on (some (counter, .list rounds)) after.known after.place
    | .while_ condition body =>
      let (rounds, after) ← readRounds own data stop fuel "" (some condition) none body known i []
      on (some ("", .list rounds)) after.known after.place
    | .do_ body condition =>
      -- At least one round, and with no condition as many as there are up to the end.
      let (inside, after) ← readMembers own data stop fuel body known i
      let (rounds, after) ← readRounds own data stop fuel "" condition none body after.known after.place [.record inside]
      on (some ("", .list rounds)) after.known after.place
    | .repeat_ body count =>
      let count ← count.of own.outside known isMore
      let (rounds, after) ← readRounds own data stop fuel "[]" (some (.two .less (.name "[]") (.number count.toNat))) (some (.two .plus (.name "[]") (.number 1))) body
        (known.set "[]" 0) i []
      on (some ("[]", .list rounds)) after.known after.place
    | .field field =>
      let kind := field.kind
      -- What can be missing is missing at the end, and where a box of another type stands.
      if field.isOptional && (!isMore || own.isElse kind data i stop) then on none known i
      else match field.size with
      | none =>
        let (value, next) ← readKind own data stop fuel kind known i
        guard (field.allows own.outside known value)
        let place ← match field.place with
          | some place => do pure (some (← place.of own.outside known isMore))
          | none => pure none
        on (some (field.name, value)) (known.withField field.name place value) next
      | some size =>
        let (value, next) ← match size with
          | some size => do
            let size ← size.of own.outside known isMore
            guard (0 ≤ size)
            if kind.isByte && i % 8 == 0 then
              guard (i + 8 * size.toNat ≤ stop)
              pure (Value.bytes (data.extract (i / 8) (i / 8 + size.toNat)), i + 8 * size.toNat)
            else
              let (all, next) ← readTimes own data stop fuel size.toNat kind known i []
              pure (Value.list all, next)
          | none =>
            if kind.isByte && i % 8 == 0 then pure (Value.bytes (data.extract (i / 8) (stop / 8)), max i (8 * (stop / 8)))
            else do
              let (all, next) ← readToEnd own data stop fuel kind known i []
              pure (Value.list all, next)
        guard (field.allows own.outside known value)
        on (some (field.name, value)) (known.withField field.name none value) next

/-- The rounds of a loop, each with its own fields, behind those that were read before, the last one first. -/
def readRounds (own : Language) (data : ByteArray) (stop : Nat) : (fuel : Nat) → (counter : String) → (goesOn step : Option Expression) → List Member → Known → (i : Nat) →
    List Value → Option (List Value × After)
  | 0, _, _, _, _, _, _, _ => none
  | fuel + 1, counter, goesOn, step, body, known, i, before =>
    -- Without a condition the loop goes to the end.
    let isOn : Option Bool := match goesOn with
      | some goesOn => (goesOn.of own.outside known (i < stop)).map (· != 0)
      | none => some (i < stop)
    match isOn with
    | none => none
    | some false => some (before.reverse, ⟨i, known, false⟩)
    | some true => match readMembers own data stop fuel body known i with
      | none => none
      | some (inside, after) =>
        if after.isBroken then some ((.record inside :: before).reverse, { after with isBroken := false })
        -- A round without a bit and without a step would come again for ever.
        else if after.place = i && step.isNone then none
        else match step with
          | none => readRounds own data stop fuel counter goesOn step body after.known after.place (.record inside :: before)
          | some next => match next.of own.outside after.known (after.place < stop) with
            | none => none
            | some n => readRounds own data stop fuel counter goesOn step body (after.known.set counter n) after.place (.record inside :: before)
end

/-! ## Writing -/

mutual
def writeKind (own : Language) : (fuel : Nat) → Kind → Known → Value → Writer → Option Writer
  | 0, _, _, _, _ => none
  | fuel + 1, kind, known, value, out => match kind, value with
    | .unsigned width, .number n | .float width, .number n | .signed width, .number n => do
      let width ← width.of own.outside known true
      guard (0 ≤ width)
      return out.number width.toNat (n % 2 ^ width.toNat).toNat
    | .text type, .bytes b => some ((out.whole b).number (if isWide type b then 16 else 8) 0)
    | .padding, .number 0 => some (out.number ((8 - out.count) % 8) 0)
    | .class_ call, value => if own.isBox 16 call.class_ then match value with
        | .bytes b => some (out.whole b)
        | _ => none
      else match own.class? call.class_, value with
        | some class_, .record all => do
          let (left, _, out) ← writeClass own fuel class_ (known.within own.outside class_.parameters call.arguments) all out
          guard left.isEmpty
          return out
        | _, _ => none
    | _, _ => none

def writeAll (own : Language) : (fuel : Nat) → Kind → Known → List Value → Writer → Option Writer
  | 0, _, _, _, _ => none
  | _, _, _, [], out => some out
  | fuel + 1, kind, known, value :: more, out => match writeKind own fuel kind known value out with
    | some out => writeAll own fuel kind known more out
    | none => none

/-- The fields of a class, and which of those that are given are none of it. -/
def writeClass (own : Language) : (fuel : Nat) → Class → Known → Fields → Writer → Option (Fields × Known × Writer)
  | 0, _, _, _, _ => none
  | fuel + 1, class_, known, all, out => do
    let first : Option (Fields × Known × Writer) := match class_.parent with
      | none => some (all, known, out)
      | some call =>
        if call.class_ == "Box" then some (all, known, out)
        else if call.class_ == "FullBox" then match all with
          | ("version", .number version) :: ("flags", .number flags) :: more =>
            some (more, ((known.set "version" version).set "flags" flags).back fullBoxParameters call.arguments, (out.number 8 version.toNat).number 24 flags.toNat)
          | _ => none
        else (own.class? call.class_).bind fun parent =>
          (writeClass own fuel parent (known.within own.outside parent.parameters call.arguments) all out).map fun (left, known, out) =>
            (left, known.back parent.parameters call.arguments, out)
    let (all, known, out) ← first
    writeMembers own fuel class_.body known all out

def writeMembers (own : Language) : (fuel : Nat) → List Member → Known → Fields → Writer → Option (Fields × Known × Writer)
  | 0, _, _, _, _ => none
  | _, [], known, all, out => some (all, known, out)
  | fuel + 1, member :: more, known, all, out => match member, all with
    | .set name value, all => do writeMembers own fuel more (known.set name (← value.of own.outside known true)) all out
    | .break_, all => some (all, known, out)
    | .if_ condition then_ else_, ("", .record inside) :: all => do
      let (left, known, out) ← writeMembers own fuel (if (← condition.of own.outside known true) != 0 then then_ else else_) known inside out
      guard left.isEmpty
      writeMembers own fuel more known all out
    | .switch subject cases, ("", .record inside) :: all => do
      let (left, known, out) ← writeMembers own fuel (taken own (← subject.of own.outside known true) known cases) known inside out
      guard left.isEmpty
      writeMembers own fuel more known all out
    | .for_ counter start _ step body, (_, .list rounds) :: all => do
      let known ← match start with
        | some start => do pure (known.set counter (← start.of own.outside known true))
        | none => pure known
      let (known, out) ← writeRounds own fuel counter step body known rounds out
      writeMembers own fuel more known all out
    | .while_ _ body, (_, .list rounds) :: all | .do_ body _, (_, .list rounds) :: all => do
      let (known, out) ← writeRounds own fuel "" none body known rounds out
      writeMembers own fuel more known all out
    | .repeat_ body _, (_, .list rounds) :: all => do
      let (known, out) ← writeRounds own fuel "[]" (some (.two .plus (.name "[]") (.number 1))) body (known.set "[]" 0) rounds out
      writeMembers own fuel more known all out
    | .field field, all => match all with
      | (found, value) :: rest =>
        if found != field.name then if field.isOptional then writeMembers own fuel more known all out else none
        else match field.size, value with
          | none, value => do
            let out ← writeKind own fuel field.kind known value out
            let place ← match field.place with
              | some place => do pure (some (← place.of own.outside known true))
              | none => pure none
            writeMembers own fuel more (known.withField field.name place value) rest out
          | _, .bytes b => writeMembers own fuel more known rest (out.whole b)
          | _, .list values => do
            let out ← writeAll own fuel field.kind known values out
            writeMembers own fuel more (known.withField field.name none value) rest out
          | _, _ => none
      | [] => if field.isOptional then writeMembers own fuel more known all out else none
    | _, _ => none

def writeRounds (own : Language) : (fuel : Nat) → (counter : String) → (step : Option Expression) → List Member → Known → List Value → Writer → Option (Known × Writer)
  | 0, _, _, _, _, _, _ => none
  | _, _, _, _, known, [], out => some (known, out)
  | fuel + 1, counter, step, body, known, .record inside :: more, out => match writeMembers own fuel body known inside out with
    | some ([], known, out) => match step with
      | none => writeRounds own fuel counter step body known more out
      | some next => match next.of own.outside known true with
        | some n => writeRounds own fuel counter step body (known.set counter n) more out
        | none => none
    | _ => none
  | _, _, _, _, _, _, _ => none
end

/-! ## Classes as layouts -/

/-- A value of a class, and the bytes behind it that it says nothing of: whoever does not know them passes over them (ISO/IEC 14496-12, 4.2.2). -/
abbrev Read := Fields × ByteArray

/-- How far the readers go: more than there are bits, members and levels. -/
def fuelFor (bytes : Nat) : Nat := 16 * bytes + 4096

/-- The bytes of a value. -/
def writeClassTo (own : Language) (class_ : Class) (known : Known) (value : Read) : Option ByteArray := do
  let fuel := fuelFor value.2.size + (sizeOfFields value.1)
  let (left, _, out) ← writeClass own fuel class_ known value.1 {}
  guard left.isEmpty
  return out.finished ++ value.2
where
  /-- At least as many as there are values in it. -/
  sizeOfFields (all : Fields) : Nat := (all.map fun (_, value) => sizeOfValue 64 value).sum + 4096
  sizeOfValue : Nat → Value → Nat
    | fuel + 1, .list all => (all.map (sizeOfValue fuel)).sum + all.length + 1
    | fuel + 1, .record all => (all.map fun (_, value) => sizeOfValue fuel value).sum + all.length + 1
    | _, _ => 1

/-- The value of a class in some bytes from their first one on. It is one only where its own bytes are these. -/
def readClassOf (own : Language) (class_ : Class) (known : Known) (data : ByteArray) : Option Read :=
  match readClass own data (8 * data.size) (fuelFor data.size) class_ known 0 with
  | none => none
  | some (all, after) =>
    let value : Read := (all, data.extract ((after.place + 7) / 8) data.size)
    if writeClassTo own class_ known value = some data then some value else none

private theorem readClassOf_some {own : Language} {class_ : Class} {known : Known} {data : ByteArray} {value : Read}
    (h : readClassOf own class_ known data = some value) : writeClassTo own class_ known value = some data := by
  unfold readClassOf at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · next hw => cases h; exact hw
    · cases h

/-- spec 066 FR18: the bytes of a class and its value, both ways, for each class of a text at once: what is written is read again, and what is read is what was there. -/
def Class.layout (own : Language) (class_ : Class) (known : Known := {}) : Layout .rest Read where
  fits x := match writeClassTo own class_ known x with
    | some data => match readClassOf own class_ known data with
      | some y => sameFields y.1 x.1 && y.2 == x.2
      | none => false
    | none => false
  write x := (writeClassTo own class_ known x).getD .empty
  read data i stop := if i ≤ stop then (readClassOf own class_ known (data.extract i stop)).map (·, stop) else none
  read_write {x} h before after stop h1 h2 h3 := by
    have hs := h3 rfl
    subst hs
    split at h
    · next data hd =>
      split at h
      · next y hy =>
        simp only [Bool.and_eq_true, beq_iff_eq, sameFields_iff] at h
        have hxy : y = x := Prod.ext h.1 h.2
        subst hxy
        have he : (before ++ ((writeClassTo own class_ known y).getD .empty) ++ after).extract before.size
            (before.size + ((writeClassTo own class_ known y).getD .empty).size) = data := by
          rw [hd]
          have := ByteArray.extract_append_size_add (a := before) (b := data ++ after) (i := 0) (j := data.size)
          rw [Nat.add_zero] at this
          rw [Option.getD_some, ByteArray.append_assoc, this, ByteArray.extract_append_size_left, ByteArray.extract_zero_size]
        rw [ite_eq_left (Nat.le_add_right ..), he, hy, Option.map_some]
      · cases h
    · cases h
  write_read {data i stop x j} hs h := by
    split at h
    · next hi =>
      obtain ⟨y, hy, hxy⟩ := Option.map_eq_some_iff.1 h
      cases hxy
      have hw := readClassOf_some hy
      refine ⟨?_, hi, Nat.le_refl _, ?_, fun _ => rfl⟩
      · simp only [hw, hy, Bool.and_eq_true, beq_iff_eq, sameFields_iff, and_self]
      · rw [hw, Option.getD_some]
    · cases h

/-- The value of a class in the bytes from one place to another. -/
def Class.read (class_ : Class) (own : Language) (data : ByteArray) (i stop : Nat) (known : Known := {}) : Option Fields :=
  ((class_.layout own known).readAt data i stop).map (·.1.1)

/-- The bytes of a value of a class, if it has some. -/
def Class.write (class_ : Class) (own : Language) (value : Fields) (known : Known := {}) : Option ByteArray :=
  let layout := class_.layout own known
  if layout.fits (value, .empty) then some (layout.write (value, .empty)) else none

end Raster.Sdl
