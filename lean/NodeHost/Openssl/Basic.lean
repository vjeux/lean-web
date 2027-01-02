import Crypto.Der.Write
import NodeHost.C
import NodeHost.Gen.OpensslErrors
import NodeHost.Openssl.Names

/-!
# OpenSSL: objects, constants, parameters, errors, and the algorithms of the provider

What all other modules of this directory stand on (`NodeHost.Openssl.Types` says where it comes from), by the pages `OSSL_PARAM(3)`, `OSSL_PARAM_int(3)`, `ERR_get_error(3)`, `ERR_set_mark(3)`, `ERR_new(3)`, `ERR_error_string(3)`,
`ERR_print_errors(3)`, `crypto(7)` and `property(7)`.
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
def olderCipher : Nat := 4
def providedCipher : Nat := 5
def providedCode : Nat := 6
def providedDerivation : Nat := 7
def valueOne : Nat := 8
def providedSignature : Nat := 9
def providedExchange : Nat := 10
def providedEncryption : Nat := 11
def providedEncapsulation : Nat := 12
def providedKey : Nat := 13

/-- An algorithm with the library context that it comes from, as a constant, and back. -/
def ofFetched (kind : Nat) (own : Fetched) : Ptr := constant kind (own.place + 65536 * (own.context.map (· + 1)).getD 0)
def fetched? (kind : Nat) (own : Ptr) : Option Fetched := (constant? kind own).map fun n => { place := n % 65536, context := if n < 65536 then none else some (n / 65536 - 1) }

/-- The provider "default", the only one that there is without any configuration. -/
def provider : Ptr := constant 0 0

/-- The library context that somebody means, by null the one of the process (`OSSL_LIB_CTX(3)`): the number of its item. -/
def contextOf (own : Ptr) : M (Option Nat) := if own == .null then pure none else some <$> numberAt own
/-- What a library context has. -/
def contextAt (own : Option Nat) : M LibraryContext := do
  let l ← library
  let some n := own | return l.main
  match l.items[n]? with
  | some (.context own) => return own
  | _ => undefined "a library context that is none"
def modifyContext (own : Option Nat) (f : LibraryContext → LibraryContext) : M Unit := do
  let now := f (← contextAt own)
  modifyLibrary fun l => match own with
    | none => { l with main := now }
    | some n => { l with items := l.items.set! n (.context now) }

/-- A text that the library has: nobody gives it back, and each time it is the same one. -/
def textOf (s : String) : M Ptr := do
  if let some p := (← library).texts[s]? then return p
  let p ← C.newText s
  modifyLibrary fun l => { l with texts := l.texts.insert s p }
  return p

/-! ## Parameters (`OSSL_PARAM(3)`): an array of structures up to one without a name -/

/-- The types, by their numbers. -/
def typeOfInteger : UInt32 := 1
def typeOfUnsigned : UInt32 := 2
def typeOfReal : UInt32 := 3
def typeOfText : UInt32 := 4
def typeOfOctets : UInt32 := 5

/-- What nobody has answered: `OSSL_PARAM_UNMODIFIED`. -/
def unmodified : UInt64 := 0xFFFFFFFFFFFFFFFF

/-- `OSSL_PARAM_construct_TYPE(3)` -/
def construct (kind : UInt32) (to_ name data : Ptr) (size : UInt64) : M Unit := do
  Node.Cpp.zero size_of_ossl_param_st to_
  store (to_ +ₚ at_ossl_param_st_key) name
  store (to_ +ₚ at_ossl_param_st_data_type) kind
  store (to_ +ₚ at_ossl_param_st_data) data
  store (to_ +ₚ at_ossl_param_st_data_size) size
  store (to_ +ₚ at_ossl_param_st_return_size) unmodified
/-- `OSSL_PARAM_construct_utf8_string(3)`: a size of 0 stands for the length of the text. -/
def constructText (to_ name data : Ptr) (size : UInt64) : M Unit := do
  let size ← if size == 0 && data != .null then (do return UInt64.ofNat (← bytesAt data).length) else pure size
  construct typeOfText to_ name data size
/-- `OSSL_PARAM_construct_end(3)` -/
def constructEnd (to_ : Ptr) : M Unit := Node.Cpp.zero size_of_ossl_param_st to_

/-- `OSSL_PARAM_locate_const(3)`: capitals count. -/
def locate (all name : Ptr) : M Ptr := do
  if all == .null || name == .null then return .null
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
/-- `OSSL_PARAM_modified(3)` -/
def isModified (p : Ptr) : M Int32 := do
  if p == .null then return 0
  return if (← load UInt64 (p +ₚ at_ossl_param_st_return_size)) == unmodified then 0 else 1

/-- A parameter that somebody gives. -/
structure Parameter where
  name : String
  kind : UInt32
  /-- Its bytes, and nothing when there is no place. -/
  data : Option ByteArray
  size : Nat

/-- The parameters of an array, each with its bytes. A text is read up to its zero, whatever size it says to have. -/
def given (all : Ptr) : M (List Parameter) := if all == .null then pure [] else go 1000000 all []
where
  go : Nat → Ptr → List Parameter → M (List Parameter)
    | 0, _, _ => Node.Cpp.limit "parameters in one array"
    | fuel + 1, p, out => do
      let own ← load Ptr (p +ₚ at_ossl_param_st_key)
      if own == .null then return out.reverse
      let (kind, data, size) := (← load UInt32 (p +ₚ at_ossl_param_st_data_type), ← load Ptr (p +ₚ at_ossl_param_st_data), (← load UInt64 (p +ₚ at_ossl_param_st_data_size)).toNat)
      let data ← if data == .null then pure none else if kind == typeOfText then some <$> toBytes <$> bytesAt data else some <$> readBytes data size
      go fuel (p +ₚ size_of_ossl_param_st) ({ name := ← C.pathAt own, kind, data, size } :: out)

/-- The first parameter with a name. -/
def named (all : List Parameter) (name : String) : Option Parameter := all.find? (·.name == name)

/-- A number for a place of 8 bytes, as `OSSL_PARAM_construct_size_t(3)` gives it. -/
def ofNumber (name : String) (n : Nat) : Parameter := ⟨name, typeOfUnsigned, some (Crypto.ofNatLE 8 n), 8⟩
/-- Octets, or only how many, when there is no place. -/
def octets (name : String) (data : Option ByteArray) (size : Nat) : Parameter := ⟨name, typeOfOctets, data, size⟩

/-- An array that describes the parameters that somebody takes (`OSSL_PARAM(3)`, "Request parameter descriptors"). It is the library's, and stays. -/
def describe (key : Nat) (all : List (String × Nat × Nat)) : M Ptr := do
  if let some p := (← library).descriptions[key]? then return p
  let p ← alloc (size_of_ossl_param_st * (all.length + 1))
  for ((name, kind, size), i) in all.zipIdx do construct (UInt32.ofNat kind) (p +ₚ size_of_ossl_param_st * i) (← textOf name) .null (UInt64.ofNat size)
  constructEnd (p +ₚ size_of_ossl_param_st * all.length)
  modifyLibrary fun l => { l with descriptions := l.descriptions.insert key p }
  return p

/-! ## Errors: the queue of a thread, the earliest one first (`ERR_get_error(3)`) -/

/-- The parts of the library that raise errors here, `ERR_LIB_EVP`, `ERR_LIB_OBJ`, `ERR_LIB_CRYPTO`, `ERR_LIB_PROP` and `ERR_LIB_PROV` of `openssl/err.h`. -/
def ofDigests : Nat := 6
def ofObjects : Nat := 8
def ofLibrary : Nat := 15
def ofProperties : Nat := 55
def ofProvider : Nat := 57
/-- The reasons that every part has, `ERR_R_…` of `openssl/err.h`: with the bit `ERR_RFLAG_COMMON`, and those after which nothing goes on with `ERR_RFLAG_FATAL`. -/
def common (n : Nat) : Nat := 2 ^ 19 + n
def fatal (n : Nat) : Nat := 2 ^ 18 + 2 ^ 19 + n

/-- A part and a reason as one number (`ERR_PACK` of `openssl/err.h`); an error of the system has the highest bit, and its number (`ERR_put_error(3)`, `ERR_LIB_SYS`). -/
def packed (part reason : Nat) : UInt64 := UInt64.ofNat (if part = 2 then 2 ^ 31 + reason % 2 ^ 31 else part % 256 * 2 ^ 23 + reason % 2 ^ 23)

/-- How many errors a queue has room for: one less than `ERR_NUM_ERRORS` of `openssl/err.h`. The earliest one goes when another one comes (`err_get_slot` in
[`crypto/err/err_local.h`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/err/err_local.h)). -/
def room : Nat := 15

/-- `ERR_new(3)`: room for one more error, the latest one. -/
def newFault (own : Fault) : M Unit := modify fun w => { w with errors := (if w.errors.length ≥ room then w.errors.drop (w.errors.length + 1 - room) else w.errors) ++ [own] }
def onLatest (f : Fault → Fault) : M Unit := modify fun w => { w with errors := match w.errors.reverse with | own :: before => (f own :: before).reverse | [] => [] }

/-- The text of an error, for which there is room for 1,023 bytes: of a longer one nothing is left (`ERR_vset_error` in
[`crypto/err/err_blocks.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/err/err_blocks.c)). -/
def asText (text : String) : String := if text.length < 1024 then text else ""

/-- `ERR_raise(3)`, and with a text `ERR_raise_data(3)`. In which file, line and function of OpenSSL's own code an error was raised is not said here (`docs/open-points.md`). -/
def raise (part reason : Nat) (text : String := "") : M Unit := newFault { code := packed part reason, text := asText text }

/-- The number that the bits of a `double` are (IEEE 754-2019, 3.4), when it is a whole one and not below zero. -/
def wholeOf (bits : Nat) : Option Nat :=
  let (exponent, fraction) := (bits / 2 ^ 52 % 2 ^ 11, bits % 2 ^ 52)
  let digits := if exponent = 0 then fraction else 2 ^ 52 + fraction
  let places := max exponent 1
  if digits = 0 then some 0
  else if bits ≥ 2 ^ 63 || exponent = 2047 then none
  else if places ≥ 1075 then some (digits * 2 ^ (places - 1075))
  else if digits % 2 ^ (1075 - places) = 0 then some (digits / 2 ^ (1075 - places)) else none

/-- A parameter as a number below `bound`, as `OSSL_PARAM_get_size_t(3)` and `OSSL_PARAM_get_uint(3)` read it ([`crypto/params.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/params.c)). -/
def Parameter.asNumber (own : Parameter) (bound : Nat) : M (Option Nat) := do
  let some bytes := own.data
    | raise ofLibrary (fatal 258)  -- `ERR_R_PASSED_NULL_PARAMETER`
      return none
  if own.kind == typeOfReal then
    if bytes.size ≠ 8 then
      raise ofLibrary 130  -- `CRYPTO_R_PARAM_UNSUPPORTED_FLOATING_POINT_FORMAT`
      return none
    match wholeOf (Crypto.toNatLE bytes) with
    | some n => if n < bound then return some n
    | none => pure ()
    raise ofLibrary 123  -- `CRYPTO_R_PARAM_CANNOT_BE_REPRESENTED_EXACTLY`
    return none
  if own.kind != typeOfInteger && own.kind != typeOfUnsigned then
    raise ofLibrary 129  -- `CRYPTO_R_PARAM_OF_INCOMPATIBLE_TYPE`
    return none
  let n := Crypto.toNatLE bytes
  if own.kind == typeOfInteger && n * 2 ≥ 2 ^ (8 * bytes.size) then
    raise ofLibrary 125  -- `CRYPTO_R_PARAM_UNSIGNED_INTEGER_NEGATIVE_VALUE_UNSUPPORTED`
    return none
  if n ≥ bound then
    raise ofLibrary 126  -- `CRYPTO_R_PARAM_VALUE_TOO_LARGE_FOR_DESTINATION`
    return none
  return some n

/-- A parameter as a number with a sign and 32 bits (`OSSL_PARAM_get_int(3)`). -/
def Parameter.asSigned (own : Parameter) : M (Option Int) := do
  let some bytes := own.data
    | raise ofLibrary (fatal 258)
      return none
  let n := Crypto.toNatLE bytes
  let (half, whole) := (2 ^ (8 * bytes.size - 1), (2 : Int) ^ (8 * bytes.size))
  let number? : Option Int ←
    if own.kind == typeOfReal then
      if bytes.size ≠ 8 then
        raise ofLibrary 130
        return none
      pure (if n ≥ half then (wholeOf (n - half)).map fun n => -(n : Int) else (wholeOf n).map Int.ofNat)
    else if own.kind == typeOfInteger then pure (some (if n ≥ half then (n : Int) - whole else n))
    else if own.kind == typeOfUnsigned then pure (some (n : Int))
    else
      raise ofLibrary 129
      return none
  if let some n := number? then if -2 ^ 31 ≤ n && n < 2 ^ 31 then return some n
  raise ofLibrary 126
  return none

/-- `ERR_set_debug(3)` -/
def setDebug (file : Ptr) (line : Int32) (function : Ptr) : M Unit := do
  let text (p : Ptr) : M String := if p == .null then pure "" else C.pathAt p
  let (file, function) := (← text file, ← text function)
  onLatest fun own => { own with file, line := toInt line, function }
/-- `ERR_set_error(3)`: the text is a format with its arguments, and without one there is none. -/
def setError (part reason : Int32) (format rest : Ptr) : M Unit := do
  let text ← if format == .null then pure "" else asText <$> said
  onLatest fun own => { own with code := packed part.toUInt32.toNat reason.toUInt32.toNat, text }
where
  said : M String := do
    let list ← alloc 24
    Node.Cpp.Library.vaStart list rest
    let all ← Node.Cpp.Library.printed list (← bytesAt format) []
    Node.Cpp.free list
    return .ofList (all.map fun b => Char.ofNat b.toNat)

/-- What was taken back is gone when somebody asks for the errors and it is the earliest or the latest one (`get_error_values` in [`crypto/err/err.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/err/err.c)). -/
def settle : M Unit := modify fun w => { w with errors := ((w.errors.reverse.dropWhile (·.isTakenBack)).reverse).dropWhile (·.isTakenBack) }
/-- `ERR_peek_error(3)`: the earliest one, or 0. -/
def peek : M UInt64 := do
  settle
  return ((← inner).errors.head?.map (·.code)).getD 0
/-- `ERR_peek_last_error(3)` -/
def peekLast : M UInt64 := do
  settle
  return ((← inner).errors.getLast?.map (·.code)).getD 0
/-- `ERR_get_error(3)` takes the earliest one away. -/
def next : M UInt64 := do
  let n ← peek
  modify fun w => { w with errors := w.errors.tail }
  return n
/-- `ERR_clear_error(3)` -/
def clear : M Unit := modify fun w => { w with errors := [] }
/-- `ERR_set_mark(3)`: a mark on the latest error; 0 when there is none. -/
def mark : M Int32 := do
  if (← inner).errors.isEmpty then return 0
  onLatest fun own => { own with marks := own.marks + 1 }
  return 1
/-- `ERR_pop_to_mark(3)`: what came behind the last mark is gone, and so is the mark. -/
def popToMark : M Int32 := do
  match (← inner).errors.reverse.dropWhile (·.marks == 0) with
  | [] => clear; return 0
  | own :: before =>
    modify fun w => { w with errors := ({ own with marks := own.marks - 1 } :: before).reverse }
    return 1

/-- `ERR_count_to_mark(3)`: how many errors stand behind the last mark, or how many there are when there is none. -/
def countToMark : M Nat := return ((← inner).errors.reverse.takeWhile (·.marks == 0)).length
/-- `ERR_clear_last_mark(3)`: the mark goes, and the errors behind it stay. -/
def clearMark : M Unit := modify fun w =>
  let (behind, rest) := w.errors.reverse.span (·.marks == 0)
  { w with errors := match rest with
    | [] => w.errors
    | own :: before => (behind ++ { own with marks := own.marks - 1 } :: before).reverse }

def isOfSystem (error : UInt64) : Bool := error.toNat / 2 ^ 31 % 2 == 1
/-- `ERR_GET_LIB(3)` -/
def partOf (error : UInt64) : Nat := if isOfSystem error then 2 else error.toNat / 2 ^ 23 % 256
/-- `ERR_GET_REASON(3)` -/
def reasonOf (error : UInt64) : Nat := if isOfSystem error then error.toNat % 2 ^ 31 else error.toNat % 2 ^ 23

/-- `ERR_lib_error_string(3)` -/
def partText (error : UInt64) : Option String := Gen.parts.lookup (partOf error)
/-- `ERR_reason_error_string(3)`: the part's own reason, or one that all parts have; none for the system. Parts and reasons stand in one table ([`crypto/err/err.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/err/err.c)),
so that the reason 0 is the name of the part. -/
def reasonText (error : UInt64) : Option String :=
  if isOfSystem error then none else
    let (part, reason) := (partOf error, reasonOf error)
    if reason = 0 then partText error else
    (Gen.reasons.find? fun (p, r, _) => p == part && r == reason).or (Gen.reasons.find? fun (p, r, _) => p == 0 && r == reason) |>.map (·.2.2)

def hexadecimal (n : Nat) (width : Nat := 0) (isLarge : Bool := false) : String :=
  let digits := Nat.toDigits 16 n
  .ofList (List.replicate (width - digits.length) '0' ++ (if isLarge then digits.map Char.toUpper else digits))

/-- What `ERR_error_string(3)` says of an error, with the name of a function between its part and its reason, as `ERR_print_errors(3)` has it, and with room for `size` bytes. What the page leaves open is from `ossl_err_string_int` in
[`crypto/err/err.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/err/err.c): a text that fills the whole room counts as one that has to be cut, and then the numbers stand there alone; and a
reason without a text is said without the bits that say that it is one of all parts. -/
def whole (error : UInt64) (function : String := "") (size : Nat := 1024) : String :=
  let (part, reason) := (partOf error, reasonOf error)
  let partSays := (partText error).getD s!"lib({part})"
  let reasonSays := (if isOfSystem error then C.errorText reason else reasonText error).getD s!"reason({reason / 2 ^ 23 * 2 ^ 23 + reason % 2 ^ 18})"
  let text := s!"error:{hexadecimal error.toNat 8 true}:{partSays}:{function}:{reasonSays}"
  if text.length + 1 < size then text else .ofList ((s!"err:{hexadecimal error.toNat}:{hexadecimal part}:0:{hexadecimal reason}".toList).take (size - 1))

/-- `ERR_error_string_n(3)` -/
def putWhole (error : UInt64) (to_ : Ptr) (size : UInt64) : M Unit := if size == 0 then pure () else C.putText to_ (whole error (size := size.toNat))

/-- `ERR_print_errors_cb(3)`: a line for each error, up to one for which the function gives 0. From [`crypto/err/err_prn.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/err/err_prn.c): the
line begins with the bytes of the thread's number in the order of the memory, has 4,095 bytes at most, and an error with the number 0 ends them. -/
def printAll (call : (f text : Ptr) → UInt64 → Ptr → M Int32) (f data : Ptr) : M Unit := do
  let n := (← C.pthread_self).toNat
  let thread := String.join ((List.range 8).map fun i => hexadecimal (n / 256 ^ i % 256) 2 true)
  for _ in (← inner).errors do
    settle
    let some own := (← inner).errors.head? | return
    let _ ← next
    if own.code == 0 then return
    let head := thread ++ ":"
    let line := String.ofList (s!"{head}{whole own.code own.function (4096 - head.length)}:{own.file}:{own.line}:{own.text}\n".toList.take 4095)
    let text ← C.newText line
    let more ← call f text (UInt64.ofNat line.length) data
    Node.Cpp.free text
    if more ≤ 0 then return

/-! ## Algorithms by their names (`crypto(7)`, "ALGORITHM FETCHING"; `NodeHost.Openssl.Names`) -/

def names (context : Option Nat := none) : M Names := return ((← contextAt context).names).getD (if context.isNone then .first else .stored)
/-- The names with those of a kind. -/
def bring (kind : Kind) (context : Option Nat := none) : M Names := do
  let own := (← names context).bring kind
  modifyContext context fun l => { l with names := some own }
  return own

/-- `EVP_MD_fetch(3)` and its like: the place of an algorithm in the list of its kind. `query` says which properties it has to have, and what was asked before is there already. The order of all this, and that the number in the error's
text is the one from before, is that of `inner_evp_generic_fetch` in [`crypto/evp/evp_fetch.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/evp/evp_fetch.c) and of
`ossl_method_store_fetch` in [`crypto/property/property.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/property/property.c). A query that is refused leaves its error and is none. -/
def fetch (kind : Kind) (name : String) (query : Option String) (context : Option Nat := none) : M (Option Nat) := do
  let n := (← names context).number name
  let asked := query.getD ""
  if let some i := (← contextAt context).fetched[(kind, n, asked)]? then return some i
  let names ← bring kind context
  let known := names.number name
  let all := (algorithmsOf kind).zipIdx.filterMap fun ((own, properties), i) => if known ≠ 0 && names.number (own.headD "") = known then some (i, (definitions[properties]?).getD []) else none
  if !all.isEmpty then
    let (own, faults) := Property.read (Property.query asked.toList)
    for (reason, text) in faults do raise ofProperties reason text
    let defaults := (← contextAt context).defaults
    let whole := (own.map fun own => Property.merge own (defaults.getD [])) <|> defaults
    if let some i := Property.choose whole all then
      modifyContext context fun l => { l with fetched := l.fetched.insert (kind, known, asked) i }
      return some i
  let whose := if context.isNone then "Global default" else "Non-default"
  raise ofDigests (common 268) s!"{whose} library context, Algorithm ({name} : {n}), Properties ({query.getD "<null>"})"  -- `ERR_R_UNSUPPORTED`
  return none
/-- The same by pointers: a constant of a kind, or null. -/
def fetched (constants : Nat) (kind : Kind) (library name query : Ptr) : M Ptr := do
  let context ← contextOf library
  match ← fetch kind (← C.pathAt name) (← if query == .null then pure none else some <$> C.pathAt query) context with
  | some place => return ofFetched constants { place, context }
  | none => return .null

/-- `EVP_default_properties_enable_fips(3)`: `fips=yes` stands behind every query, or nothing that is said of `fips`, and what was fetched before is asked again (`evp_default_properties_merge` in
[`crypto/evp/evp_fetch.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/evp/evp_fetch.c)). -/
def enableFips (context : Ptr) (on : Int32) : M Int32 := do
  let own : Property.Clause := { name := "fips", test := if on != 0 then .equal else .overrides }
  modifyContext (← contextOf context) fun l => { l with defaults := some (Property.merge [own] (l.defaults.getD [])), fetched := {} }
  return 1
/-- `EVP_default_properties_is_fips_enabled(3)` -/
def isFipsEnabled (context : Ptr) : M Int32 := return if Property.asksFor ((← contextAt (← contextOf context)).defaults.getD []) "fips" then 1 else 0

/-- `OSSL_set_max_threads(3)` -/
def setMostThreads (context : Ptr) (threads : UInt64) : M Int32 := do
  modifyContext (← contextOf context) fun l => { l with threads := threads.toNat }
  return 1

/-- The algorithms of a kind in the order of `EVP_MD_do_all_provided(3)` and its like. -/
def inOrder (kind : Kind) (context : Option Nat := none) : M (List Nat) := return (← bring kind context).inOrder kind

/-- `EVP_get_digestbyname(3)` and its like: the place of an older method, for which `EVP_MD_fetch(3)` says what they do. First the name itself counts. When nothing has it, all names with the same number do, and a name that nobody knows
makes the kind bring its names ([`crypto/evp/names.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/evp/names.c)). -/
def olderBy (kind : Kind) (places : Std.HashMap String (Nat ⊕ String)) (name : String) : M (Option Nat) := do
  if let some i := placeBy places name then return some i
  let known ← names
  let known ← if known.number name = 0 then bring kind else pure known
  return (known.named (known.number name)).findSome? (placeBy places)

end NodeHost.Openssl
