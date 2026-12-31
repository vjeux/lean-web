import Crypto.Run.Asn1
import Crypto.Pkix.Modules

/-!
# What the runner takes

A request that asks for what it does not have is refused.
-/

namespace Crypto.Run.RequestTest

open Protocol (Json)

/-- spec 063 FR15: a request counts at most as many bits of a message as it has. An algorithm would take bytes that are not there. -/
theorem lengths_are_in_the_message :
    let bits (request : Json) := (Request.lengthOf request (zeros 2)).toOption
    let first (n : Nat) := Json.obj [("length", .num n)]
    bits (.obj []) = some 16 ∧ bits (first 0) = some 0 ∧ bits (first 9) = some 9 ∧ bits (first 16) = some 16 ∧ bits (first 17) = none := by
  decide +kernel

/-- What is answered to an operation of ASN.1, as it is printed. -/
def said (op : String) (fields : List (String × Json)) : Option String := do
  let (_, run) ← Notation.operations.find? (·.1 == op)
  return String.ofList (← (run (.obj fields)).toOption).print

def modules (body : String) : String × Json := ("modules", .arr [.str s!"M DEFINITIONS AUTOMATIC TAGS ::= BEGIN {body} END"])

/-- spec 063 FR8: who asks by a request gets the clause that a module is against, a value with its octets, what octets say, and what a type is, each with an answer on the other side. -/
def asn1_by_requests : Bool :=
  let two := modules "One ::= SEQUENCE { a INTEGER, ... } Two ::= SEQUENCE { a INTEGER, ..., b BOOLEAN } two Two ::= { a 7, b TRUE }"
  let of (own : (List (String × String))) : List (String × Json) := ("module", .str "M") :: own.map fun (name, text) => (name, .str text)
  let digits := modules "Digits ::= NumericString letters IA5String ::= \"abc\" number IA5String ::= \"123\""
  said "asn1 check" [modules "A ::= INTEGER (1..5) a A ::= 5"] == some "{\"wrong\":[],\"unknown encodings\":[]}" &&
  said "asn1 check" [modules "A ::= INTEGER (1..5) a A ::= 7"] ==
    some "{\"wrong\":[{\"rule\":\"16.2\",\"what\":\"M.a: the value is not one of its type\"}],\"unknown encodings\":[]}" &&
  said "asn1 value" (two :: of [("value", "two"), ("rules", "DER")]) == some "{\"value\":{\"a\":7,\"b\":true},\"belongs\":true,\"octets\":\"30068001078101ff\"}" &&
  -- What a name stands for is asked for as another type: it has to be one of its values, too (X.680, C.6.1).
  said "asn1 value" (digits :: of [("value", "number"), ("type", "Digits"), ("rules", "DER")]) == some "{\"value\":\"123\",\"belongs\":true,\"octets\":\"1203313233\"}" &&
  said "asn1 value" (digits :: of [("value", "letters"), ("type", "Digits"), ("rules", "DER")]) == some "{\"rule\":\"C.6.1\",\"what\":\"`letters` is no value of this type\"}" &&
  said "asn1 read" (two :: of [("type", "Two"), ("rules", "DER"), ("octets", "30068001078101ff")]) == some "{\"value\":{\"a\":7,\"b\":true}}" &&
  said "asn1 read" (two :: of [("type", "Two"), ("rules", "DER"), ("octets", "3006800107810101")]) ==
    some "{\"rule\":\"X.690, 11.1\",\"what\":\"TRUE is not FF\"}" &&
  said "asn1 read" (two :: of [("type", "Two"), ("rules", "BER"), ("octets", "3006800107810101")]) == some "{\"value\":{\"a\":7,\"b\":true}}" &&
  said "asn1 relay" (two :: of [("value", "two"), ("through", "One"), ("rules", "DER")]) == some "{\"value\":{\"a\":7,\"b\":true},\"same\":true,\"extends\":true}" &&
  said "asn1 type" [two, ("reference", .str "@M.Two.b")] == some "{\"notation\":\"BooleanType\",\"tags\":[[\"\",1]],\"extensible\":false}" &&
  said "asn1 type" [two, ("reference", .str "@M.Two.c")] == some "{\"rule\":\"15.8\",\"what\":\"`c` is no component\"}" &&
  said "asn1 xml string" [("text", .str "a<b--"), ("in a module", .bool true)] == some "{\"xml\":\"a&lt;b-&#45;\"}" &&
  said "asn1 xml string" [("text", .str "a<b--")] == some "{\"xml\":\"a&lt;b--\"}"

#guard asn1_by_requests

/-- spec 063 FR8: octets are read by the name of an abstract syntax: as its one type, with what its parameters leave open (X.681, B.2 and B.5; X.683, 10.1 and 10.2). Octets that are no value are
an error, unless it says that invalid encodings are handled: then the answer has them and why, and who asked decides (X.681, B.2, sentence 4). -/
def abstract_syntaxes_by_requests : Bool :=
  let own := modules "Pdu ::= SEQUENCE { a INTEGER } strict ABSTRACT-SYNTAX ::= { Pdu IDENTIFIED BY { 1 2 3 } }
    lax ABSTRACT-SYNTAX ::= { Pdu IDENTIFIED BY { 1 2 4 } HAS PROPERTY { handles-invalid-encodings } }
    Sized { INTEGER : bound } ::= SEQUENCE { a INTEGER (0..bound) } sized { INTEGER : bound } ABSTRACT-SYNTAX ::= { Sized { bound } IDENTIFIED BY { 1 2 5 } } other INTEGER ::= 5"
  let read (name octets : String) := said "asn1 read" [own, ("module", .str "M"), ("abstract syntax", .str name), ("rules", .str "DER"), ("octets", .str octets)]
  let wrong := "{\"rule\":\"X.690, 8.3.2\",\"what\":\"a whole number has more octets than it needs\"}"
  read "strict" "3003800107" == some "{\"value\":{\"a\":7}}" && read "lax" "3003800107" == some "{\"value\":{\"a\":7}}" &&
    read "sized" "300480020400" == some "{\"value\":{\"a\":1024}}" &&
    read "strict" "300480020007" == some wrong && read "lax" "300480020007" == some s!"\{\"invalid\":\"300480020007\",\"why\":{wrong}}" &&
    (read "other" "020107").any (·.contains "\"X.681, B.2\"") && (read "none" "020107").any (·.contains "\"14.4\"")

#guard abstract_syntaxes_by_requests

/-- spec 063 FR8 to FR13: numbers that everybody knows, from the modules of the library and from what a text prints that has none: MD5's (RFC 1321), of Brainpool's curve with 256 bits (RFC 5639), of
secp256k1 (SEC 2) and of BLAKE2b with 64 octets (RFC 7693); and an extension of certificates by RFC 5280's module, which takes its first numbers from another one. -/
def numbers_that_everybody_knows : Bool :=
  let alone (text name : String) : Option (List Nat) := (Crypto.Pkix.ofPieces text).bind (Crypto.Pkix.arcsIn · name)
  let spec := Crypto.Pkix.specOf ["PKIX1Explicit88", "PKIX1Implicit88"]
  let keyUsage := do
    let module ← spec.modules.find? (·.name == "PKIX1Implicit88")
    spec.arcsAt spec.fuel module (← module.assigned? "id-ce-keyUsage").body
  alone "rfc1321" "md5" == some [1, 2, 840, 113549, 2, 5] && alone "rfc5639" "brainpoolP256r1" == some [1, 3, 36, 3, 3, 2, 8, 1, 1, 7] &&
    alone "sec2" "secp256k1" == some [1, 3, 132, 0, 10] && alone "rfc7693" "id-blake2b512" == some [1, 3, 6, 1, 4, 1, 1722, 12, 2, 1, 16] && keyUsage == some [2, 5, 29, 15]

#guard numbers_that_everybody_knows

end Crypto.Run.RequestTest
