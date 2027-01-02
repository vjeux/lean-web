import Crypto.Asn1.Rules
import Crypto.Gen.Modules.All
import Crypto.Gen.Pieces.All

/-!
# The modules of the RFCs

What RFC 5280, RFC 5652, RFC 8017 and the others define in ASN.1, read by its grammar from the modules that they print, with the errata that belong to them, and the
modules of SEC 1, X.501, X.509 and X.520, from which some import. `Crypto.Modules` has each as a string, and nobody writes a type of theirs a second time.

Some texts print assignments and no module: RFC 5639 the names of its curves, SEC 2 those of others, RFC 1321 that of MD5. `ofPieces` makes a module of what one of them prints.
-/

namespace Crypto.Pkix

open Crypto.Asn1

/-- Every module as it is read, with its text. It is read when somebody asks for it, and once. -/
def modules : Thunk (List (String × Module)) := .mk fun _ =>
  Modules.all.filterMap fun (text, _, isOld, written) => (readModule written isOld).toOption.map (text, ·)

/-- `UTF8String`, which the notation of 1988 doesn't know: in the modules of RFC 3281, B and RFC 5035, A a comment has the assignment, for compilers that read that notation. -/
def utf8String : List Assignment := match readModule "M DEFINITIONS ::= BEGIN UTF8String ::= [UNIVERSAL 12] IMPLICIT OCTET STRING END" (isOld := true) with
  | .ok own => own.assignments
  | .error _ => []

/-- Modules by their names, in the notation that each is in; those that nobody has are none. One of 1988 that names `UTF8String` and doesn't say what it is gets it. -/
def readModules (names : List String) : List Module :=
  let needs (own : Module) : Bool := own.assignments.any fun one => one.written.any (·.item == .name "UTF8String")
  let whole (own : Module) : Module := if needs own && (own.assigned? "UTF8String").isNone && (own.importsOf "UTF8String").isEmpty then { own with assignments := utf8String ++ own.assignments } else own
  Modules.all.filterMap fun (_, name, isOld, text) => if names.contains name then (readModule text isOld).toOption.map fun own => if isOld then whole own else own else none

/-- What some modules say together. RFC 5911 and 5912 need types with the same objects in them to be alike. -/
def specOf (names : List String) : Spec := Spec.of (readModules names) (areObjectsAlike := true)

/-- The same where modules name older editions of others by identifiers that the newer ones don't have: here they take from modules by their names, and `called` gives a newer one the name of an older one. -/
def specByNames (names : List String) (called : List (String × String) := []) (more : List Module := []) : Spec :=
  let byName (own : Module) : Module := { own with imports := own.imports.map (·.map ({ · with identifier := [] })) }
  let renamed := called.flatMap fun (name, older) => (readModules [name]).map ({ · with name := older })
  Spec.of ((more ++ renamed ++ readModules names).map byName) (areObjectsAlike := true)

/-- What a text without a module takes from others: both versions of SEC 2 take from SEC 1 the types that they do not define. -/
def importsOf (text : String) : String :=
  if text.startsWith "sec2" then "IMPORTS FieldID, FieldTypes, Curve, ECPoint FROM SEC1-v1-9;\n" else ""

/-- What a text prints beside what it says, as a module with the name `Pieces`. Some old texts write there in the notation of 1988. -/
def readPiece (text written : String) : Except String Module :=
  let whole := s!"Pieces DEFINITIONS ::= BEGIN\n{importsOf text}{written}\nEND"
  match readModule whole, readModule whole (isOld := true) with
  | .error _, .ok own => .ok own
  | own, _ => own

/-- All that a text prints so, as one module. -/
def ofPieces (text : String) : Option Module :=
  let own := Pieces.all.filterMap fun (of, _, written) => if of == text then some written else none
  if own.isEmpty then none else (readPiece text ("\n".intercalate own)).toOption

/-- The numbers of an object identifier by its name in a module that needs no other for them. -/
def arcsIn (own : Module) (name : String) : Option (List Nat) := do
  match (← own.assigned? name).meaning with
  | .value _ value => (Spec.of [own]).arcsAt 64 own value
  | _ => none

end Crypto.Pkix
