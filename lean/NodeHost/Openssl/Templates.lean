import Crypto.Ber.Tree
import NodeHost.Openssl.Basic

/-!
# Why octets are no value of a type, in OpenSSL's words

Whether octets are a value of a type of ASN.1 is the texts' to say (X.690, RFC 5280), and `Crypto.Ber` says it. Which errors a caller finds when they are none is in no text and on no page: it comes from the library's templates, which
name each type and its fields, and from the order in which it goes over them ([`crypto/asn1/tasn_dec.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/asn1/tasn_dec.c),
[`crypto/asn1/asn1_lib.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/asn1/asn1_lib.c), [`crypto/asn1/a_int.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/asn1/a_int.c),
[`crypto/asn1/a_bitstr.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/asn1/a_bitstr.c), [`crypto/asn1/a_object.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/asn1/a_object.c)).
So nothing here decides what is taken.
-/

namespace NodeHost.Openssl.Templates

abbrev Octets := List UInt8

/-- Errors of `ERR_LIB_ASN1`, the earliest first: the reason and what is said besides. -/
abbrev Wrong := List (Nat × String)

/-- `ERR_LIB_ASN1` -/
def ofAsn1 : Nat := 13
/-- `ERR_R_NESTED_ASN1_ERROR` -/
def nested : Nat := common 266

mutual
inductive Item where
  /-- A type of one of the numbers that X.680 gives (its table 1). -/
  | simple (kind : Nat)
  /-- A value of any type. -/
  | any
  /-- One of several kinds of strings, under one name. -/
  | strings (name : String) (kinds : List Nat)
  | sequence (name : String) (fields : List Field)
  /-- Several of one type, in a SEQUENCE or a SET. -/
  | many (isSet : Bool) (of_ : Item)
  /-- One with a look at its octets behind that, whose errors come before one more. -/
  | looked (of_ : Item) (at_ : Octets → Wrong)
  /-- One of several types, by its tag. -/
  | choice (name : String) (fields : List Field)

inductive Field where
  | mk (name : String) (type : Item) (isOptional : Bool) (explicit implicit : Option Nat)
end

/-- What a header says: whether there are parts inside, its class and its number, and how many octets follow, or nothing when it doesn't say. -/
structure Header where
  isConstructed : Bool
  class_ : Nat
  number : Nat
  size : Option Nat
  rest : Octets

/-- `ASN1_get_object`: a length can have any number of zeros in front. -/
def headerOf (own : Octets) : Except Wrong Header :=
  let bad : Except Wrong Header := .error [(123, ""), (102, "")]  -- `ASN1_R_HEADER_TOO_LONG`, `ASN1_R_BAD_OBJECT_HEADER`
  match own with
  | [] => .error [(224, "")]  -- `ASN1_R_TOO_SMALL`
  | first :: more =>
    let number := first.toNat % 32
    let tag : Option (Nat × Octets) :=
      if number ≠ 31 then some (number, more)
      else
        let front := more.takeWhile (· ≥ 128)
        match more.drop front.length with
        | [] => none
        | last :: rest =>
          let n := (front ++ [last]).foldl (fun n b => 128 * n + b.toNat % 128) 0
          if n < 2 ^ 31 then some (n, rest) else none
    match tag with
    | none | some (_, []) => bad
    | some (number, size :: rest) =>
      let isConstructed := first &&& 0x20 != 0
      let found (size : Option Nat) (rest : Octets) : Except Wrong Header := .ok { isConstructed, class_ := first.toNat / 64, number, size, rest }
      if size == 0x80 then if isConstructed then found none rest else bad
      else if size < 0x80 then if size.toNat > rest.length then .error [(155, ""), (102, "")] else found (some size.toNat) rest  -- `ASN1_R_TOO_LONG`
      else
        let count := size.toNat - 128
        if count > rest.length then bad else
          let digits := (rest.take count).dropWhile (· == 0)
          let n := Crypto.Ber.numberOf digits
          if digits.length > 8 || n ≥ 2 ^ 63 then bad
          else if n > rest.length - count then .error [(155, ""), (102, "")] else found (some n) (rest.drop count)

/-- `asn1_check_tlen`: the header, when it has the tag that is asked for; `none` when it has another one and need not be there. -/
def start (own : Octets) (wanted : Option (Nat × Nat)) (isOptional : Bool) : Except Wrong (Option Header) := do
  let header ← headerOf own
  if wanted.any (· != (header.class_, header.number)) then if isOptional then return none else throw [(168, "")]  -- `ASN1_R_WRONG_TAG`
  return some header

def more (own : Wrong) (reason : Nat) (text : String := "") : Wrong := own ++ [(reason, text)]
/-- `ERR_add_error_data`: what is said of the latest error. -/
def told (own : Wrong) (text : String) : Wrong := match own.reverse with
  | (reason, said) :: before => ((reason, said ++ text) :: before).reverse
  | [] => []

/-- Whether the octets begin with the end of contents, `asn1_check_eoc`. -/
def isEnd (own : Octets) : Bool := own.take 2 == [0, 0]

/-- What is wrong with the contents of a simple type (`asn1_ex_c2i`). -/
def wrongContents (kind : Nat) (own : Octets) : Option Nat := match kind with
  | 1 => if own.length = 1 then none else some 106  -- `ASN1_R_BOOLEAN_IS_WRONG_LENGTH`
  | 2 | 10 => match own with
    | [] => some 222  -- `ASN1_R_ILLEGAL_ZERO_CONTENT`
    | [_] => none
    | a :: b :: rest =>
      let isPad := a == 0 || (a == 0xFF && !(b :: rest).all (· == 0))
      if isPad && (a ≥ 128) == (b ≥ 128) then some 221 else none  -- `ASN1_R_ILLEGAL_PADDING`
  | 3 => match own with
    | [] => some 152  -- `ASN1_R_STRING_TOO_SHORT`
    | unused :: _ => if unused > 7 then some 220 else none  -- `ASN1_R_INVALID_BIT_STRING_BITS_LEFT`
  | 5 => if own.isEmpty then none else some 144  -- `ASN1_R_NULL_IS_WRONG_LENGTH`
  | 6 =>
    let begins := (own.zip (0 :: own)).any fun (b, before) => b == 0x80 && before < 128
    if own.getLast?.all (· ≥ 128) || begins then some 216 else none  -- `ASN1_R_INVALID_OBJECT_ENCODING`
  | 23 => if own.length < 13 then some 233 else none  -- `ASN1_R_UTCTIME_IS_TOO_SHORT`
  | 24 => if own.length < 15 then some 232 else none  -- `ASN1_R_GENERALIZEDTIME_IS_TOO_SHORT`
  | 28 => if own.length % 4 = 0 then none else some 215  -- `ASN1_R_UNIVERSALSTRING_IS_WRONG_LENGTH`
  | 30 => if own.length % 2 = 0 then none else some 214  -- `ASN1_R_BMPSTRING_IS_WRONG_LENGTH`
  | _ => none

/-- What is behind a value whose header says no length: up to the end of its contents (`asn1_find_end`). -/
def behindEnd : (fuel open_ : Nat) → Octets → Except Wrong Octets
  | 0, _, _ | _, _, [] => .error [(137, "")]  -- `ASN1_R_MISSING_EOC`
  | fuel + 1, open_, own =>
    if isEnd own then if open_ ≤ 1 then .ok (own.drop 2) else behindEnd fuel (open_ - 1) (own.drop 2)
    else match headerOf own with
      | .error why => .error (more why nested)
      | .ok header => match header.size with
        | none => behindEnd fuel (open_ + 1) header.rest
        | some n => behindEnd fuel open_ (header.rest.drop n)

/-- The octets of a string that stands in pieces, each with the tag of its kind, and what is behind it (`asn1_collect`). -/
def collected : (fuel depth : Nat) → (hasEnd : Bool) → Octets → Except Wrong (Octets × Octets)
  | 0, _, _, _ => .error [(137, "")]
  | _, _, hasEnd, [] => if hasEnd then .error [(137, "")] else .ok ([], [])
  | fuel + 1, depth, hasEnd, own => do
    if isEnd own then if hasEnd then return ([], own.drop 2) else throw [(159, "")]  -- `ASN1_R_UNEXPECTED_EOC`
    let header ← (headerOf own).mapError (more · nested)
    if header.isConstructed then
      if depth ≥ 5 then throw [(197, "")]  -- `ASN1_R_NESTED_ASN1_STRING`
      let (inside, rest) ← match header.size with
        | none => collected fuel (depth + 1) true header.rest
        | some n => do return ((← collected fuel (depth + 1) false (header.rest.take n)).1, header.rest.drop n)
      let (others, rest) ← collected fuel depth hasEnd rest
      return (inside ++ others, rest)
    let n := header.size.getD 0
    let (others, rest) ← collected fuel depth hasEnd (header.rest.drop n)
    return (header.rest.take n ++ others, rest)

/-- `asn1_d2i_ex_primitive` -/
def simple (fuel : Nat) (own : Octets) (kind : Option Nat) (tag : Option (Nat × Nat)) (isOptional : Bool) : Except Wrong (Option Octets) := do
  let nest {α : Type} (own : Except Wrong α) : Except Wrong α := own.mapError (more · nested)
  let (kind, tag) ← match kind with
    | some kind => pure (some kind, tag.getD (0, kind))
    | none => do
      let some header ← nest (start own none false) | throw []
      pure (if header.class_ = 0 then some header.number else none, (header.class_, header.number))
  let some header ← nest (start own (some tag) isOptional) | return none
  let isWhole := kind == some 16 || kind == some 17 || kind.isNone
  if isWhole then
    if kind.isSome && !header.isConstructed then throw [(156, "")]  -- `ASN1_R_TYPE_NOT_CONSTRUCTED`
    match header.size with
    | none => return some (← behindEnd fuel 1 header.rest)
    | some n => return some (header.rest.drop n)
  let kind := kind.getD 0
  let (contents, rest) ← if header.isConstructed then do
      if [5, 1, 6, 2, 10].contains kind then throw [(195, "")]  -- `ASN1_R_TYPE_NOT_PRIMITIVE`
      match header.size with
      | none => collected fuel 0 true header.rest
      | some n => do pure ((← collected fuel 0 false (header.rest.take n)).1, header.rest.drop n)
    else pure (header.rest.take (header.size.getD 0), header.rest.drop (header.size.getD 0))
  match wrongContents kind contents with
  | some why => throw [(why, "")]
  | none => return some rest

mutual
/-- `asn1_item_embed_d2i`: what is behind a value, `none` where it isn't there and need not be, or why there is none. -/
def item : (fuel : Nat) → (own : Octets) → Item → (tag : Option (Nat × Nat)) → (isOptional : Bool) → Except Wrong (Option Octets)
  | 0, _, _, _, _ => .error [(201, "")]  -- `ASN1_R_NESTED_TOO_DEEP`
  | fuel + 1, own, type, tag, isOptional => do
    if own.isEmpty then throw [(224, "")]
    match type with
    | .simple kind => simple fuel own (some kind) tag isOptional
    | .any => simple fuel own none none false
    | .strings name kinds =>
      let some header ← (start own none false).mapError fun why => told (more why nested) s!"Type={name}" | return none
      let refuse (reason : Nat) : Except Wrong (Option Octets) := if isOptional then .ok none else .error [(reason, s!"Type={name}")]
      if header.class_ ≠ 0 then refuse 139  -- `ASN1_R_MSTRING_NOT_UNIVERSAL`
      else if !kinds.contains header.number then refuse 140  -- `ASN1_R_MSTRING_WRONG_TAG`
      else simple fuel own (some header.number) none false
    | .many isSet of_ => several fuel own isSet of_ tag isOptional
    | .choice name fields => oneOf fuel own name fields isOptional
    | .looked of_ at_ => do
      let some rest ← item fuel own of_ tag isOptional | return none
      match at_ (own.take (own.length - rest.length)) with
      | [] => return some rest
      | why => throw (more why nested)
    | .sequence name fields =>
      let fail {α : Type} (own : Wrong) : Except Wrong α := .error (told own s!"Type={name}")
      let some header ← (start own (some (tag.getD (0, 16))) isOptional).mapError fun why => told (more why nested) s!"Type={name}" | return none
      if !header.isConstructed then fail [(149, "")]  -- `ASN1_R_SEQUENCE_NOT_CONSTRUCTED`
      else
        let (inside, behind) := match header.size with
          | some n => (header.rest.take n, some (header.rest.drop n))
          | none => (header.rest, none)
        let (rest, left) ← each fuel name behind.isNone inside fields
        match behind with
        | none => if isEnd rest then return some (rest.drop 2) else if left.isEmpty then fail [(137, "")] else return some rest
        | some behind =>
          if !rest.isEmpty then fail [(148, "")]  -- `ASN1_R_SEQUENCE_LENGTH_MISMATCH`
          else return some behind

/-- The first of several types that is there. -/
def oneOf : (fuel : Nat) → (own : Octets) → (name : String) → List Field → (isOptional : Bool) → Except Wrong (Option Octets)
  | 0, _, _, _, _ => .error [(201, "")]
  | _, _, name, [], isOptional => if isOptional then .ok none else .error [(143, s!"Type={name}")]  -- `ASN1_R_NO_MATCHING_CHOICE_TYPE`
  | fuel + 1, own, name, .mk of_ type _ explicit implicit :: others, isOptional => match field fuel own type true explicit implicit with
    | .ok none => oneOf fuel own name others isOptional
    | .ok rest => .ok rest
    | .error why => .error (told (more why nested) s!"Field={of_}, Type={name}")

/-- The fields of a sequence one after the other, and those that were not looked for any more. -/
def each : (fuel : Nat) → (name : String) → (hasEnd : Bool) → Octets → List Field → Except Wrong (Octets × List Field)
  | 0, _, _, _, _ => .error [(201, "")]
  | _, _, _, own, [] => .ok (own, [])
  | fuel + 1, name, hasEnd, own, .mk of_ type isOptional explicit implicit :: others => do
    let text := s!"Field={of_}, Type={name}"
    if own.isEmpty || isEnd own then
      if isEnd own && !hasEnd then throw [(159, s!"Type={name}")]
      match (Field.mk of_ type isOptional explicit implicit :: others).find? fun | .mk _ _ isOptional _ _ => !isOptional with
      | some (.mk of_ ..) => throw [(121, s!"Field={of_}, Type={name}")]  -- `ASN1_R_FIELD_MISSING`
      | none => return (own, Field.mk of_ type isOptional explicit implicit :: others)
    let isOptional := isOptional && !others.isEmpty
    match field fuel own type isOptional explicit implicit with
    | .error why => throw (told why text)
    | .ok none => each fuel name hasEnd own others
    | .ok (some rest) => each fuel name hasEnd rest others

/-- `asn1_template_ex_d2i` -/
def field : (fuel : Nat) → (own : Octets) → Item → (isOptional : Bool) → (explicit implicit : Option Nat) → Except Wrong (Option Octets)
  | 0, _, _, _, _, _ => .error [(201, "")]
  | fuel + 1, own, type, isOptional, explicit, implicit => do
    let nest (own : Except Wrong (Option Octets)) : Except Wrong (Option Octets) := own.mapError (more · nested)
    let bare (own : Octets) (isOptional : Bool) : Except Wrong (Option Octets) := match type with
      | .many isSet of_ => several fuel own isSet of_ (implicit.map fun n => (2, n)) isOptional
      | _ => nest (item fuel own type (implicit.map fun n => (2, n)) isOptional)
    let some n := explicit | bare own isOptional
    let some header ← (start own (some (2, n)) isOptional).mapError (more · nested) | return none
    if !header.isConstructed then throw [(120, "")]  -- `ASN1_R_EXPLICIT_TAG_NOT_CONSTRUCTED`
    match header.size with
    | some n =>
      let some rest ← nest (bare (header.rest.take n) false) | return none
      if rest.isEmpty then return some (header.rest.drop n) else throw [(119, "")]  -- `ASN1_R_EXPLICIT_LENGTH_MISMATCH`
    | none =>
      let some rest ← nest (bare header.rest false) | return none
      if isEnd rest then return some (rest.drop 2) else throw [(137, "")]

/-- The same of several of one type. -/
def several : (fuel : Nat) → (own : Octets) → (isSet : Bool) → Item → (tag : Option (Nat × Nat)) → (isOptional : Bool) → Except Wrong (Option Octets)
  | 0, _, _, _, _, _ => .error [(201, "")]
  | fuel + 1, own, isSet, of_, tag, isOptional => do
    let some header ← (start own (some (tag.getD (0, if isSet then 17 else 16))) isOptional).mapError (more · nested) | return none
    match header.size with
    | some n =>
      let _ ← all fuel false (header.rest.take n) of_
      return some (header.rest.drop n)
    | none => return some (← all fuel true header.rest of_)

def all : (fuel : Nat) → (hasEnd : Bool) → Octets → Item → Except Wrong Octets
  | 0, _, _, _ => .error [(201, "")]
  | _, hasEnd, [], _ => if hasEnd then .error [(137, "")] else .ok []
  | fuel + 1, hasEnd, own, of_ => do
    if isEnd own then if hasEnd then return own.drop 2 else throw [(159, "")]
    match item fuel own of_ none false with
    | .error why => throw (more why nested)
    | .ok rest => all fuel hasEnd (rest.getD []) of_
end

/-- Why octets that begin with no value of a type don't, and one error more where the library would take them. -/
def whyNot (type : Item) (name : String) (own : Octets) : Wrong := match item (own.length + 40) own type none false with
  | .error why => why
  | .ok _ => [(nested, s!"Type={name}")]

end NodeHost.Openssl.Templates
