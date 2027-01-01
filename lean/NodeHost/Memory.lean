import NodeHost.Shape
import Node.Cpp.Library
import Web.Domains
import Web.Values

/-!
# C++'s memory in the algorithms of V8

The operations of the notation that read and write memory of C++ (`spec-data/node-source/26.15.1/v8-data.notation`). A place is a pointer as `ofPtr` writes it, or a Data Block, which is memory of both sides.
Each is a function on the same memory that C++'s functions have, so an algorithm that does nothing else beyond its own steps runs at once.
-/

namespace NodeHost

open Ecma Ecma.Machine
open Node.Cpp (M Ptr Byte Stop State Answer Double load store alloc missing undefined broken limit)

/-- A text with a character for each unit. -/
def strOf (units : List Nat) : Val := .str (Js.strOfUnits units)

/-- A new List of the machine. -/
def newList (vs : List Val) : M Val := do
  let w ← inner
  let (r, σ) := Js.alloc w.store n%"List" []
  modify fun w => { w with store := Js.setElems σ r vs }
  return .list r

/-- A whole number that an algorithm gives. -/
def natOf (v : Val) : M Nat := match v with
  | .math (.int (.ofNat n)) => return n
  | v => notSo v "a count"

/-- The value of a type of C++ at a place. -/
def loadAs (kind : Name) (p : Ptr) : M Val := do
  let n (x : Int) : Val := .math (.int x)
  if kind == n%"uint8" then return n (toInt (← load UInt8 p))
  if kind == n%"uint16" then return n (toInt (← load UInt16 p))
  if kind == n%"uint32" then return n (toInt (← load UInt32 p))
  if kind == n%"uint64" then return n (toInt (← load UInt64 p))
  if kind == n%"int8" then return n (toInt (← load Int8 p))
  if kind == n%"int16" then return n (toInt (← load Int16 p))
  if kind == n%"int32" then return n (toInt (← load Int32 p))
  if kind == n%"int64" then return n (toInt (← load Int64 p))
  if kind == n%"bool" then return .bool (← load Bool p)
  if kind == n%"double" then return .num (← load Double p)
  if kind == n%"pointer" then return ofPtr (← load Ptr p)
  if kind == n%"value" then return ← atLocal p
  broken s!"a value of the kind {Name.toString kind} in memory"
where toInt {α : Type} [Node.Cpp.Whole α] (a : α) : Int := Node.Cpp.toInt a

/-- How many bytes one has. -/
def sizeOfKind (kind : Name) : Nat :=
  if [n%"uint8", n%"int8", n%"bool"].any (· == kind) then 1
  else if [n%"uint16", n%"int16"].any (· == kind) then 2
  else if [n%"uint32", n%"int32"].any (· == kind) then 4 else 8

/-- Writes a value as one of a type of C++. -/
def storeAs (kind : Name) (p : Ptr) (v : Val) : M Unit := do
  if kind == n%"bool" then store p (← truth v)
  else if kind == n%"double" then store p (← real v)
  else if kind == n%"pointer" then store p (← toPtr v)
  else if kind == n%"value" then putLocal p v
  else if [n%"uint8", n%"uint16", n%"uint32", n%"uint64", n%"int8", n%"int16", n%"int32", n%"int64"].any (· == kind) then
    match v with
    | .math (.int n) => Node.Cpp.writeBytes p (Node.Cpp.digits (n % (2 ^ 64 : Nat)).toNat (sizeOfKind kind))
    | v => notSo v "a number for memory"
  else broken s!"a value of the kind {Name.toString kind} in memory"

/-- So many values of a type one behind the other. -/
def loadAll (kind : Name) (p : Ptr) : (n : Nat) → M (List Val)
  | 0 => return []
  | n + 1 => do return (← loadAs kind p) :: (← loadAll kind (p +ₚ sizeOfKind kind) n)

/-- The units of a wide text. -/
def wide : List UInt8 → List Nat
  | a :: b :: rest => (a.toNat + 256 * b.toNat) :: wide rest
  | _ => []

/-- Memory of C++ as a Data Block, which both sides have from then on: an object of its own, from its start. Bytes that nobody has written are zeros there. -/
def dataBlock (p : Ptr) : M Val := do
  match p with
  | .to o 0 => fun σ => match σ.store[o]? with
    | some (.block r) => .ok (.record r) σ
    | some (.bytes b) =>
      let bytes : List Val := b.toList.map fun | .number n => .math (.int n.toNat) | _ => .math (.int 0)
      let (r, σ') := Js.alloc σ.world.inner.store n%"Data Block" []
      let σ' := Js.setElems σ' r bytes
      .ok (.record r) { σ with store := σ.store.setIfInBounds o (.block r), world := { σ.world with inner := { σ.world.inner with store := σ', blocks := (r, o) :: σ.world.inner.blocks } } }
    | _ => .error (.undefined "memory that has ended, as a buffer") σ
  | _ => missing "memory inside of an object as a buffer"

/-! ## What the standards of the web ask of their host (`Web.Ops`)

A byte sequence (Infra §4.5) is a source text whose code points are its bytes, as there. -/

/-- `BytesOf ( sequence )`: the bytes of one as a List. -/
def listOfBytes (v : Val) : M Val := do match Web.bytesOf v with
  | some bs => newList (bs.map fun b => .math (.int (Int.ofNat b)))
  | none => broken "the bytes of what is no byte sequence"

/-- `ByteSequenceOf ( parts )`: the byte sequence with the bytes in a List, and those of the byte sequences in it, one after the other. -/
def byteSequenceOf (v : Val) : M Val := do match v with
  | .list r =>
    let parts ← (Js.elems (← inner).store r).mapM fun
      | .math (.int (.ofNat b)) => if b < 256 then pure [b] else broken "a byte sequence of what is no byte"
      | v => match Web.bytesOf v with | some bs => pure bs | none => broken "a byte sequence of what is no byte"
    return .text (Js.strOfUnits parts.flatten)
  | _ => broken "a byte sequence of what is no List"

/-- What comes of a domain: a String, or ~failure~. -/
def domainOr (domain : Option (List Nat)) : Val := match domain with | some units => strOf units | none => .enum n%"failure"

/-- The operations by their names. -/
def memory (alg : AlgId) (args : List Val) : Option (M Val) :=
  let is (name : Name) : Bool := Nat.beq alg name
  match args with
  | [.str domain, .bool checkHyphens, .bool checkBidi, .bool checkJoiners, .bool useStd3AsciiRules, .bool transitionalProcessing, .bool verifyDnsLength, .bool ignoreInvalidPunycode] =>
    if is n%"UnicodeToASCII" then some (return domainOr (Web.Domains.toAscii
      { checkHyphens, checkBidi, checkJoiners, useStd3AsciiRules, transitionalProcessing, verifyDnsLength, ignoreInvalidPunycode } (Js.strUnits domain)))
    else none
  | [.str domain, .bool checkHyphens, .bool checkBidi, .bool checkJoiners, .bool useStd3AsciiRules, .bool transitionalProcessing, .bool ignoreInvalidPunycode] =>
    if is n%"UnicodeToUnicode" then some (return domainOr (Web.Domains.toUnicode
      { checkHyphens, checkBidi, checkJoiners, useStd3AsciiRules, transitionalProcessing, ignoreInvalidPunycode } (Js.strUnits domain)))
    else none
  | [a] =>
    if is n%"BytesOf" then some (listOfBytes a)
    else if is n%"ByteSequenceOf" then some (byteSequenceOf a)
    else if is n%"cxx::textAt" then some (do return strOf ((← Node.Cpp.Library.bytesAt (← toPtr a)).map (·.toNat)))
    else if is n%"cxx::dataBlock" then some (do dataBlock (← toPtr a))
    else none
  | [a, b] =>
    if is n%"cxx::text" then some (do return strOf ((← Node.Cpp.Library.bytesFrom (← toPtr a) (← natOf b)).map (·.toNat)))
    else if is n%"cxx::wideText" then some (do return strOf (wide (← Node.Cpp.Library.bytesFrom (← toPtr a) (2 * (← natOf b)))))
    else if is n%"cxx::block" then some (do
      let (.enum kind, .list r) := (a, b) | notSo b "the units of a text"
      let all := Js.elems (← inner).store r
      let p ← alloc (all.length * sizeOfKind kind)
      for (v, i) in all.zipIdx do storeAs kind (p +ₚ i * sizeOfKind kind) v
      return ofPtr p)
    else none
  | [a, b, c] =>
    if is n%"cxx::load" then some (do
      let .enum kind := c | notSo c "a type"
      loadAs kind (← Node.Cpp.forward (← toPtr a) (← natOf b) (sizeOfKind kind)))
    else if is n%"cxx::listAt" then some (do
      let .enum kind := c | notSo c "a type"
      newList (← loadAll kind (← toPtr a) (← natOf b)))
    else if is n%"cxx::forward" then some (do
      match b with
      | .math (.int n) => return ofPtr (← Node.Cpp.forward (← toPtr a) n (← natOf c))
      | b => notSo b "a distance")
    else if is n%"cxx::distance" then some (do return .math (.int (← Node.Cpp.distance (← toPtr a) (← toPtr b) (← natOf c))))
    else if is n%"memcpy" then some (do
      Node.Cpp.copy (← natOf c) (← toPtr a) (← toPtr b)
      return a)
    else none
  | [a, b, c, d] =>
    if is n%"cxx::store" then some (do
      let .enum kind := c | notSo c "a type"
      storeAs kind (← Node.Cpp.forward (← toPtr a) (← natOf b) (sizeOfKind kind)) d
      return unused)
    else none
  | _ => none

/-- What an algorithm does by itself on C++'s memory. -/
def small : Small := fun alg args s => match memory alg args with
  | some m => match m s with
    | .ok v s => some (v, s)
    | .error .. => none
  | none => none

end NodeHost
