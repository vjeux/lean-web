import Crypto.Der.Write
import NodeHost.C
import NodeHost.Gen.OpensslErrors
import NodeHost.Gen.OpensslNames

/-!
# OpenSSL: objects, constants, parameters, errors and memory

What all other modules of this directory stand on (`NodeHost.Openssl.Types` says where it comes from), by the pages `OSSL_PARAM(3)`, `OSSL_PARAM_int(3)`, `ERR_get_error(3)`, `ERR_set_mark(3)`, `ERR_new(3)`, `ERR_error_string(3)`,
`ERR_print_errors(3)`, `OPENSSL_malloc(3)`, `OPENSSL_secure_malloc(3)` and `CRYPTO_memcmp(3)`.
-/

namespace NodeHost.Openssl

open Node.Cpp (M Ptr Byte Double load store alloc writeBytes missing undefined unsupported toInt)
open Node.Cpp.Library (bytesFrom bytesAt)
open NodeProgram.Gen (at_ossl_param_st_key at_ossl_param_st_data_type at_ossl_param_st_data at_ossl_param_st_data_size at_ossl_param_st_return_size size_of_ossl_param_st)

/-! ## Bytes -/

def toBytes (all : List UInt8) : ByteArray := ⟨all.toArray⟩
def readBytes (p : Ptr) (n : Nat) : M ByteArray := return toBytes (← bytesFrom p n)
def putBytes (p : Ptr) (own : ByteArray) : M Unit := if own.size = 0 then pure () else writeBytes p (own.data.toList.map .number)

/-! ## Objects of the library: how many have one at 0, its number among the items at 8 -/

def library : M Library := return (← kernel).openssl
def modifyLibrary (f : Library → Library) : M Unit := modifyKernel fun k => { k with openssl := f k.openssl }

/-- A new object that one has. -/
def newItem (own : Item) : M Ptr := do
  let l ← library
  let (n, free) := match l.free with | n :: free => (n, free) | [] => (l.items.size, [])
  modifyLibrary fun l => { l with items := if n < l.items.size then l.items.set! n own else l.items.push own, free }
  let p ← alloc 16
  store p (1 : UInt64)
  store (p +ₚ 8) (UInt64.ofNat n)
  return p

def numberAt (p : Ptr) : M Nat := return (← load UInt64 (p +ₚ 8)).toNat
def itemAt (p : Ptr) : M Item := do return ((← library).items[← numberAt p]?).getD .ended
def setItem (p : Ptr) (own : Item) : M Unit := do
  let n ← numberAt p
  modifyLibrary fun l => { l with items := l.items.set! n own }
/-- One more has it. -/
def shareItem (p : Ptr) : M Int32 := do
  store p ((← load UInt64 p) + 1)
  return 1
/-- One less has it, and the last one ends it. -/
def freeItem (p : Ptr) : M Unit := do
  if p == .null then return
  let n ← load UInt64 p
  if n > 1 then return ← store p (n - 1)
  let number ← numberAt p
  modifyLibrary fun l => { l with items := l.items.set! number .ended, free := number :: l.free }
  Node.Cpp.free p

/-! ## Constants

What the library has once and for ever, and nobody gives back: the algorithms of its tables, the objects, and the provider. Each is an address that nobody reads but this library: a kind, and a number of 32 bits in it. -/

/-- Where the constants of a kind begin. -/
def kindAt (kind : Nat) : Nat := 2 ^ 57 + 2 ^ 32 * 8 * kind
def constant (kind n : Nat) : Ptr := .address (kindAt kind + 8 * n)
def constant? (kind : Nat) : Ptr → Option Nat
  | .address a => if kindAt kind ≤ a && a < kindAt (kind + 1) then some ((a - kindAt kind) / 8) else none
  | _ => none

theorem constant?_constant {kind n : Nat} (h : n < 2 ^ 32) : constant? kind (constant kind n) = some n := by
  have h1 : kindAt kind ≤ kindAt kind + 8 * n := Nat.le_add_right ..
  have h2 : kindAt kind + 8 * n < kindAt (kind + 1) := by simp only [kindAt]; omega
  simp only [constant, constant?, h1, h2, decide_true, Bool.and_self, ite_true, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left n (show 0 < 8 by decide)]

/-- The kinds: 0 has the provider and the kinds of BIO in memory. -/
def olderDigest : Nat := 1
def providedDigest : Nat := 2
def object : Nat := 3

/-- The provider "default", the only one that there is without any configuration. -/
def provider : Ptr := constant 0 0

/-- A text that the library has: nobody gives it back, and each time it is the same one. -/
def textOf (s : String) : M Ptr := do
  if let some p := (← library).texts[s]? then return p
  let p ← C.newText s
  modifyLibrary fun l => { l with texts := l.texts.insert s p }
  return p

/-! ## Names -/

/-- A name as the library compares it: capitals count as small letters. -/
def key (name : String) : String := .ofList (name.toList.map Char.toLower)

/-- Lists that are asked by name, as a map from `key`; the first element with a name stands. -/
def byName {α : Type} (all : List (String × α)) : Std.HashMap String α :=
  all.foldl (fun map (name, own) => map.insertIfNew (key name) own) (Std.HashMap.emptyWithCapacity all.length)


def objectsByNumber : Std.HashMap Nat Gen.Object := .ofList (Gen.objects.map fun own => (own.nid, own))
/-- The short names as they are written: capitals count here. -/
def objectsByShort : Std.HashMap String Gen.Object := Gen.objects.foldl (fun map own => map.insertIfNew own.short own) (Std.HashMap.emptyWithCapacity Gen.objects.length)

/-- An identifier in numbers with points. -/
def dotted (arcs : List Nat) : String := ".".intercalate (arcs.map toString)

/-! ## Parameters (`OSSL_PARAM(3)`): an array of structures up to one without a name -/

/-- The types, by their numbers. -/
def typeOfInteger : UInt32 := 1
def typeOfUnsigned : UInt32 := 2
def typeOfText : UInt32 := 4
def typeOfOctets : UInt32 := 5

/-- What nobody has answered: `OSSL_PARAM_UNMODIFIED`. -/
def unmodified : UInt64 := 0xFFFFFFFFFFFFFFFF

/-- `OSSL_PARAM_construct_TYPE()` -/
def construct (kind : UInt32) (to_ name data : Ptr) (size : UInt64) : M Unit := do
  Node.Cpp.zero size_of_ossl_param_st to_
  store (to_ +ₚ at_ossl_param_st_key) name
  store (to_ +ₚ at_ossl_param_st_data_type) kind
  store (to_ +ₚ at_ossl_param_st_data) data
  store (to_ +ₚ at_ossl_param_st_data_size) size
  store (to_ +ₚ at_ossl_param_st_return_size) unmodified
/-- `OSSL_PARAM_construct_utf8_string()`: a size of 0 stands for the length of the text. -/
def constructText (to_ name data : Ptr) (size : UInt64) : M Unit := do
  let size ← if size == 0 && data != .null then (do return UInt64.ofNat (← bytesAt data).length) else pure size
  construct typeOfText to_ name data size
/-- `OSSL_PARAM_construct_end()` -/
def constructEnd (to_ : Ptr) : M Unit := Node.Cpp.zero size_of_ossl_param_st to_

/-- `OSSL_PARAM_locate_const()`: capitals count. -/
def locate (all name : Ptr) : M Ptr := do
  if all == .null then return .null
  let wanted ← bytesAt name
  go wanted 1000000 all
where
  go (wanted : List UInt8) : Nat → Ptr → M Ptr
    | 0, _ => Node.Cpp.limit "parameters in one array"
    | fuel + 1, p => do
      let own ← load Ptr (p +ₚ at_ossl_param_st_key)
      if own == .null then return .null
      if (← bytesAt own) == wanted then return p
      go wanted fuel (p +ₚ size_of_ossl_param_st)
/-- `OSSL_PARAM_modified()` -/
def isModified (p : Ptr) : M Int32 := do
  if p == .null then return 0
  return if (← load UInt64 (p +ₚ at_ossl_param_st_return_size)) == unmodified then 0 else 1

/-! ## Errors: the queue of a thread, the earliest one first (`ERR_get_error(3)`) -/

/-- The parts of the library that raise errors here. -/
def ofDigests : Nat := 6
def ofObjects : Nat := 8
def ofProvider : Nat := 57

/-- A part and a reason as one number (`ERR_PACK` of `openssl/err.h`); an error of the system has the highest bit, and its number (`ERR_put_error(3)`, `ERR_LIB_SYS`). -/
def packed (part reason : Nat) : UInt64 := UInt64.ofNat (if part = 2 then 2 ^ 31 + reason % 2 ^ 31 else part % 256 * 2 ^ 23 + reason % 2 ^ 23)

/-- How many errors a queue has room for: the release keeps 15, and the earliest one goes when another one comes. -/
def room : Nat := 15

/-- `ERR_new()`: room for one more error, the latest one. -/
def newFault (own : Fault) : M Unit := modify fun w => { w with errors := (if w.errors.length ≥ room then w.errors.drop (w.errors.length + 1 - room) else w.errors) ++ [own] }
def onLatest (f : Fault → Fault) : M Unit := modify fun w => { w with errors := match w.errors.reverse with | own :: before => (f own :: before).reverse | [] => [] }

/-- `ERR_raise(lib, reason)`, and with a text `ERR_raise_data()`. The file and the line of OpenSSL's own code are not said here. -/
def raise (part reason : Nat) (text : String := "") : M Unit := newFault { code := packed part reason, text }

/-- `ERR_set_debug()` -/
def setDebug (file : Ptr) (line : Int32) (function : Ptr) : M Unit := do
  let text (p : Ptr) : M String := if p == .null then pure "" else C.pathAt p
  let (file, function) := (← text file, ← text function)
  onLatest fun own => { own with file, line := toInt line, function }
/-- `ERR_set_error()`: the text is a format with its arguments. -/
def setError (part reason : Int32) (format rest : Ptr) : M Unit := do
  let text ← if format == .null then pure "" else said
  onLatest fun own => { own with code := packed part.toNatClampNeg reason.toNatClampNeg, text }
where
  said : M String := do
    let list ← alloc 24
    Node.Cpp.Library.vaStart list rest
    let all ← Node.Cpp.Library.printed list (← bytesAt format) []
    Node.Cpp.free list
    return .ofList (all.map fun b => Char.ofNat b.toNat)

/-- `ERR_peek_error()`: the earliest one, or 0. -/
def peek : M UInt64 := return ((← inner).errors.head?.map (·.code)).getD 0
/-- `ERR_peek_last_error()` -/
def peekLast : M UInt64 := return ((← inner).errors.getLast?.map (·.code)).getD 0
/-- `ERR_get_error()` takes the earliest one away. -/
def next : M UInt64 := do
  let n ← peek
  modify fun w => { w with errors := w.errors.tail }
  return n
/-- `ERR_clear_error()` -/
def clear : M Unit := modify fun w => { w with errors := [] }
/-- `ERR_set_mark()`: a mark on the latest error; 0 when there is none. -/
def mark : M Int32 := do
  if (← inner).errors.isEmpty then return 0
  onLatest fun own => { own with marks := own.marks + 1 }
  return 1
/-- `ERR_pop_to_mark()`: what came behind the last mark is gone, and so is the mark. -/
def popToMark : M Int32 := do
  match (← inner).errors.reverse.dropWhile (·.marks == 0) with
  | [] => clear; return 0
  | own :: before =>
    modify fun w => { w with errors := ({ own with marks := own.marks - 1 } :: before).reverse }
    return 1

def isOfSystem (error : UInt64) : Bool := error.toNat / 2 ^ 31 % 2 == 1
/-- `ERR_GET_LIB()` -/
def partOf (error : UInt64) : Nat := if isOfSystem error then 2 else error.toNat / 2 ^ 23 % 256
/-- `ERR_GET_REASON()` -/
def reasonOf (error : UInt64) : Nat := if isOfSystem error then error.toNat % 2 ^ 31 else error.toNat % 2 ^ 23

/-- `ERR_lib_error_string()` -/
def partText (error : UInt64) : Option String := Gen.parts.lookup (partOf error)
/-- `ERR_reason_error_string()`: the part's own reason, or one that all parts have; none for the system. -/
def reasonText (error : UInt64) : Option String :=
  if isOfSystem error then none else
    let (part, reason) := (partOf error, reasonOf error)
    (Gen.reasons.find? fun (p, r, _) => p == part && r == reason).or (Gen.reasons.find? fun (p, r, _) => p == 0 && r == reason) |>.map (·.2.2)

def hexadecimal (n : Nat) (width : Nat := 0) (isLarge : Bool := false) : String :=
  let digits := Nat.toDigits 16 n
  .ofList (List.replicate (width - digits.length) '0' ++ (if isLarge then digits.map Char.toUpper else digits))

/-- What `ERR_error_string(3)` says of an error, with the name of a function between its part and its reason, as `ERR_print_errors(3)` has it, and with room for `size` bytes: when it has to be cut, the release gives the numbers
alone. A reason that has no text is said without the bits that say that it is one of all parts. -/
def whole (error : UInt64) (function : String := "") (size : Nat := 1024) : String :=
  let (part, reason) := (partOf error, reasonOf error)
  let partSays := (partText error).getD s!"lib({part})"
  let reasonSays := if isOfSystem error then C.errors[reason]?.getD s!"reason({reason})" else (reasonText error).getD s!"reason({reason % 2 ^ 18})"
  let text := s!"error:{hexadecimal error.toNat 8 true}:{partSays}:{function}:{reasonSays}"
  if text.utf8ByteSize + 1 < size then text else .ofList ((s!"err:{hexadecimal error.toNat}:{hexadecimal part}:0:{hexadecimal reason}".toList).take (size - 1))

/-- `ERR_error_string_n()` -/
def putWhole (error : UInt64) (to_ : Ptr) (size : UInt64) : M Unit := if size == 0 then pure () else C.putText to_ (whole error (size := size.toNat))

/-- `ERR_print_errors_cb()`: a line for each error, up to one for which the function gives 0. The line begins with the number of the thread. -/
def printAll (call : (f text : Ptr) → UInt64 → Ptr → M Int32) (f data : Ptr) : M Unit := do
  let thread := hexadecimal ((← C.pthread_self).toNat) 16 true
  for _ in (← inner).errors do
    let some own := (← inner).errors.head? | return
    let _ ← next
    let line := s!"{thread}:{whole own.code own.function}:{own.file}:{own.line}:{own.text}\n"
    let text ← C.newText line
    let more ← call f text (UInt64.ofNat line.utf8ByteSize) data
    Node.Cpp.free text
    if more ≤ 0 then return

/-! ## Algorithms by their names (`crypto(7)`, "ALGORITHM FETCHING")

What the manual doesn't say, and the release's answers do: the library knows the names of its older algorithms from the beginning, and each kind of algorithm brings its own names when somebody asks for one of that kind. All names of
one algorithm have one number, by which the library goes from there on: to the algorithm of a kind, in an order for all of a kind, and into the text of an error. -/

/-- The number of a name, or 0 when nobody knows it. -/
def Names.number (own : Names) (name : String) : Nat := (own.numbers[key name]?).getD 0

/-- Names that belong together: they get the number of those among them that are known, or the next one. -/
def Names.add (own : Names) (names : List String) : Names :=
  let (n, own) := match names.findSome? fun name => own.numbers[key name]? with
    | some n => (n, own)
    | none => (own.all.size + 1, { own with all := own.all.push [] })
  names.foldl (init := own) fun own name =>
    if own.numbers.contains (key name) then own else { own with numbers := own.numbers.insert (key name) n, all := own.all.modify (n - 1) (· ++ [name]) }

/-- All names of the algorithms of a kind. -/
def namesOf : Kind → List (List String)
  | .digest => Gen.digests.map (·.names)
  | .cipher => Gen.ciphers.map (·.names)
  | .code => Gen.macs.map (·.names)
  | .derivation => Gen.derivations.map (·.names)
  | .generator => Gen.generators.map (·.names)
  | .key => Gen.keys.map (·.names)
  | .exchange => Gen.exchanges.map (·.names)
  | .signature => Gen.signatures.map (·.names)
  | .encryption => Gen.encryptions.map (·.names)
  | .encapsulation => Gen.encapsulations.map (·.names)
  | .decoder => Gen.decoders.map (·.names)
  | .encoder => Gen.encoders.map (·.names)
  | .store => Gen.stores.map (·.names)

/-- The names that are there when a script begins. Random numbers have brought those of two kinds by then: Node asks for some before it does anything else with the library, and they come from a generator over a cipher. -/
def Names.first : Names := { Gen.known.foldl (fun own (_, names) => own.add names) ({} : Names) with brought := [.generator, .cipher] }

def Names.bring (own : Names) (kind : Kind) : Names :=
  if own.brought.contains kind then own else { (namesOf kind).foldl Names.add own with brought := kind :: own.brought }

def names : M Names := return ((← library).names).getD .first
/-- The names with those of a kind. -/
def bring (kind : Kind) : M Names := do
  let own := (← names).bring kind
  modifyLibrary fun l => { l with names := some own }
  return own

/-- The reason of all parts that there is nothing of the kind (`ERR_R_UNSUPPORTED`). -/
def unsupportedReason : Nat := 524556

/-- `EVP_MD_fetch()` and its like: the place of an algorithm in the list of its kind. With `query` somebody asks for properties that it has to have (`property(7)`). -/
def fetch (kind : Kind) (name : String) (query : Option String) : M (Option Nat) := do
  let names ← bring kind
  let n := names.number name
  if (query.getD "") != "" then missing "a query for properties of an algorithm"
  let found := if n = 0 || (← library).onlyFips then none else (namesOf kind).findIdx? fun all => all.any fun own => names.number own == n
  if found.isNone then raise ofDigests unsupportedReason s!"Global default library context, Algorithm ({name} : {n}), Properties ({query.getD "<null>"})"
  return found

/-- The algorithms of a kind by the numbers of their names, in which order `EVP_MD_do_all_provided()` and its like go over them: each with its place in the list of its kind. -/
def inOrder (kind : Kind) : M (List Nat) := do
  let names ← bring kind
  let all := (namesOf kind).zipIdx.map fun (own, i) => (names.number (own.headD ""), i)
  return (all.mergeSort fun a b => a.1 ≤ b.1).map (·.2)

/-- What one of the older names leads to, in a list of them: `EVP_get_digestbyname()` and its like. First the name itself counts, and when nothing has it, the kind brings its names and all names with the same number count. -/
def olderBy {α : Type} (all : List (Gen.Older α)) (places : Std.HashMap String Nat) (kind : Kind) (name : String) : M (Option Nat) := do
  let direct (name : String) : Option Nat := places[key name]?.bind (follow all.length)
  if let some i := direct name then return some i
  let names ← bring kind
  match names.number name with
  | 0 => return none
  | n + 1 => return ((names.all[n]?).getD []).findSome? direct
where
  /-- From another name to the algorithm. -/
  follow : Nat → Nat → Option Nat
    | 0, _ => none
    | fuel + 1, i => do match (← all[i]?).leads with
      | .own _ => some i
      | .alias to_ _ => follow fuel (← places[key to_]?)

/-- Where each older name is in its list. The last one is an algorithm without a name. -/
def placesOf {α : Type} (all : List (Gen.Older α)) : Std.HashMap String Nat := byName (all.zipIdx.filterMap fun (own, i) => if own.name.isEmpty then none else some (own.name, i))

/-! ## Memory (`OPENSSL_malloc(3)`): none for no bytes, as in the release -/

def newMemory (n : UInt64) : M Ptr := if n == 0 then pure .null else Node.Cpp.Library.malloc n
def newZeros (n : UInt64) : M Ptr := if n == 0 then pure .null else Node.Cpp.Library.calloc 1 n
def newCopy (p : Ptr) (n : UInt64) : M Ptr := do
  if p == .null || n == 0 then return .null
  let to_ ← newMemory n
  if to_ != .null then Node.Cpp.copy n.toNat to_ p
  return to_
/-- `OPENSSL_realloc()`: with 0 the memory is given back. -/
def changeMemory (p : Ptr) (n : UInt64) : M Ptr := do
  if p == .null then return ← newMemory n
  if n == 0 then
    Node.Cpp.free p
    return .null
  Node.Cpp.Library.realloc p n
def clearFree (p : Ptr) (n : UInt64) : M Unit := do
  if p == .null then return
  Node.Cpp.zero n.toNat p
  Node.Cpp.free p
/-- `CRYPTO_memcmp()`: 0 for the same bytes, and here 1 for others; the page says only that it is not 0. -/
def compare (p q : Ptr) (n : UInt64) : M Int32 := return if (← bytesFrom p n.toNat) == (← bytesFrom q n.toNat) then 0 else 1

/-- `CRYPTO_secure_malloc_init()`: a heap of its own for keys, which Node makes for `--secure-heap`. -/
def initSecureHeap (_size _least : UInt64) : M Int32 := missing "a secure heap"
/-- `CRYPTO_secure_malloc_initialized()`: without that heap the functions for it are the plain ones, and nothing is in it. -/
def hasSecureHeap : M Int32 := return 0

end NodeHost.Openssl
