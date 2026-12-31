import Crypto.Asn1.Reference
import Crypto.Ber.Decode
import Crypto.Run.Request

/-!
# ASN.1

What the notation (X.680 to X.683) and its encodings (X.690) say, asked by a request: which rules modules break, what a value of theirs is, in the notation, in XML and as octets, and what
octets are. A value goes out as JSON.
-/

namespace Crypto.Run.Notation

open Crypto.Asn1 Crypto.Ber
open Protocol (Json)
open Request

/-- What is wrong, with the clause that is against it. -/
def fault (own : Fault) : Json := .obj [("rule", .str own.rule), ("what", .str own.what)]

/-- The answer, or what is wrong. -/
def result (own : Result Json) : Json := match own with
  | .ok own => own
  | .error why => fault why

/-- A number, by its digits where a reader of JSON may not have it exactly. -/
def number (own : Int) : Json := if own.natAbs < 2 ^ 53 then .num own else .str (toString own)

def arcs (own : List Nat) : Json := .str (".".intercalate (own.map toString))

/-- The arcs of an object identifier from their numbers with points between them. -/
def arcs? (own : Json) : Option (List Nat) := do ((← own.str?).splitOn ".").mapM decimal?

mutual
/-- A value as JSON. What JSON has no form for is an object that says what it is. -/
def json : Val → Json
  | .boolean own => .bool own
  | .integer own => number own
  | .enumerated name => .str name
  | .real own => .str (match own with
      | .plusInfinity => "PLUS-INFINITY"
      | .minusInfinity => "MINUS-INFINITY"
      | .notANumber => "NOT-A-NUMBER"
      | .plusZero => "0"
      | .minusZero => "-0"
      | .binary m e => s!"{m}*2^{e}"
      | .decimal m e => s!"{m}*10^{e}")
  | .bits own => .str (String.ofList (own.map fun bit => if bit then '1' else '0'))
  | .octets own => Json.ofHex own
  | .containing own => .obj [("containing", json own)]
  | .null => .null
  | .components own => .obj (jsonOfParts own)
  | .list own => .arr (jsonOfAll own)
  | .bag own => .obj [("in any order", .arr (jsonOfAll own))]
  | .choice name own => .obj [("chosen", .str name), ("value", json own)]
  | .arcs own => arcs own
  | .labels own => .str ("/".intercalate own)
  | .time own => .str own.write
  -- Characters by their numbers where these are the octets of registered sets, or no characters of Unicode.
  | .string own => if own.all fun code => (Char.ofNat code).toNat = code then .str (String.ofList (own.map Char.ofNat)) else .arr (own.map fun (code : Nat) => .num (code : Int))
  | .open_ _ _ own => json own
  | .encoded own => .obj [("encoded", Json.ofHex own)]
  | .unknown own => .obj [("unknown", json own)]
def jsonOfAll : List Val → List Json
  | [] => []
  | own :: more => json own :: jsonOfAll more
def jsonOfParts : List (String × Val) → List (String × Json)
  | [] => []
  | (name, own) :: more => (name, json own) :: jsonOfParts more
end

/-- The modules that a request has as texts, in the notation of 1988 where it says so. -/
def modulesOf (r : Json) : Except String (Except String Spec) := do
  let texts ← (← r.get "modules" Json.arr?).mapM fun text => (Json.str? text).elim (throw "a module is a text") pure
  return do return Spec.of (← texts.mapM (readModule · (flag r "of 1988"))) (flag r "objects alike")

/-- An answer about the modules of a request; what no module is ends it with what the reader says. -/
def about (r : Json) (answer : Spec → Except String (Result Json)) : Answer := do
  match ← modulesOf r with
  | .error why => return failed why
  | .ok spec => return result (← answer spec)

/-- The encoding rules that a request names. -/
def rulesOf (r : Json) : Except String Rules := do
  match ← string r "rules" with
  | "BER" => return .basic
  | "CER" => return .canonical
  | "DER" => return .distinguished
  | other => throw s!"no encoding rules `{other}`"

/-- What whoever writes BER chooses: its lengths, segments, bases of REAL, and what an EXTERNAL has its data in (X.690, 8). -/
def optionsOf (r : Json) : Options :=
  let options : Options := { external := ((r.field? "external").bind Json.str?).getD "octet-aligned", segment := nat? r "segment" }
  if flag r "indefinite" then { options with constructedLength := fun _ => .indefinite } else options

/-- Where the names of a module are looked up. -/
def scopeOf (spec : Spec) (module : String) : Result Scope := do
  let some own := spec.modules.find? (·.name == module) | throw ⟨"13.10", s!"`{module}` is no module that is here"⟩
  return .mk own []

/-- A value that a module gives a name, with its type: between braces, or in XML with the tag of its type (X.680, 16.1 and 16.2). -/
def assignedValue (spec : Spec) (module name : String) : Result (Form × Val) := do
  let scope ← scopeOf spec module
  let meaning : Option Meaning := (scope.module.assigned? name).map (·.meaning)
  match meaning with
  | some (.value type written) =>
    let type ← form spec spec.fuel scope type
    return (type, ← valueOf spec spec.fuel scope type written)
  | some (.xmlValue text) => xmlAssigned spec spec.fuel scope text
  | _ => throw ⟨"14.4", s!"`{name}` is no value here"⟩

/-- The rules that modules break, and the encodings that they name and that the text does not have. -/
def check (r : Json) : Answer := about r fun spec => return .ok (.obj [("wrong", .arr (spec.wrong.map fault)),
  ("unknown encodings", .arr ((spec.modules.flatMap Module.unknownEncodings).map .str))])

/-- A value of a module: itself, whether it belongs to its type, and its octets where the request names encoding rules. With `type` it is taken as a value of another type (X.680, C.2). -/
def value (r : Json) : Answer := about r fun spec => do
  let (module, name) := (← string r "module", ← string r "value")
  let rules ← if (r.field? "rules").isSome then some <$> rulesOf r else pure none
  return do
    let (own, value) ← assignedValue spec module name
    let type ← match (r.field? "type").bind Json.str? with
      | some type => spec.type? module type
      | none => pure own
    if !(← haveMappings spec spec.fuel own type) then throw ⟨"C.2", s!"`{name}` is of a type whose values are none of this one"⟩
    if !type.kind.takes value then throw ⟨"C.6.1", s!"`{name}` is no value of this type"⟩
    let answer := [("value", json value), ("belongs", .bool (← belongs spec spec.fuel [] type value))]
    match rules with
    | some rules => return .obj (answer ++ [("octets", Json.ofHex (← write spec rules type value (optionsOf r)))])
    | none => return .obj answer

/-- What octets are as a value of a type, or of an abstract syntax by its name (X.681, B.2; X.683, 10.2). Where that says that invalid encodings are handled, octets that are no value are no error:
the answer has them with what is wrong, and who asked decides (X.681, B.2, sentence 4). -/
def read (r : Json) : Answer := about r fun spec => do
  let (module, rules, octets) := (← string r "module", ← rulesOf r, ← bytes r "octets")
  match (r.field? "abstract syntax").bind Json.str? with
  | none => do
    let type ← string r "type"
    return do return .obj [("value", json (← read? spec rules (← spec.type? module type) octets (optionsOf r)))]
  | some name => return do
    let own ← abstractSyntax spec module name
    let (type, isHandled) := (← abstractSyntaxType spec own, ← handlesInvalidEncodings spec own)
    match read? spec rules type octets (optionsOf r) with
    | .ok value => return .obj [("value", json value)]
    | .error why => if isHandled then return .obj [("invalid", Json.ofHex octets), ("why", fault why)] else throw why

/-- A value that goes through a program with another version of its type (X.680, 6 and 7), and whether that is an older one. -/
def relay (r : Json) : Answer := about r fun spec => do
  let (module, name, other, rules) := (← string r "module", ← string r "value", ← string r "through", ← rulesOf r)
  return do
    let (type, value) ← assignedValue spec module name
    let other ← spec.type? module other
    let back ← relayed spec rules type other value
    return .obj [("value", json back), ("same", .bool (back.same value)), ("extends", .bool (← isExtendedBy spec other type))]

/-- What a type is that a request names or refers to from outside (X.680, 15): its notation, its tags from the outside in, whether it can get more, and the value of its exception. -/
def type (r : Json) : Answer := about r fun spec => do
  let of : Result Form ← match (r.field? "reference").bind Json.str? with
    | some text => pure (match readAbsolute text with
      | some reference => spec.absolute? reference
      | none => throw ⟨"15.3", "this is no reference"⟩)
    | none => do let (module, type) := (← string r "module", ← string r "type"); pure (spec.type? module type)
  return do
    let own ← of
    let tag (own : Tag) : Json := .arr [.str (match own.«class» with
      | .universal => "UNIVERSAL" | .application => "APPLICATION" | .context => "" | .private => "PRIVATE"), .num own.number]
    let exception ← own.exception?.mapM fun (scope, written) => return ("exception", json (← exceptionValue spec scope written))
    return .obj ([("notation", .str own.builtin), ("tags", .arr (own.tags.map tag)), ("extensible", .bool own.isExtensible)] ++ exception.toList)

/-- Whether the `identification` of a value can stand there: with the contexts of a connection of OSI that are defined, and those that are proposed, or outside of OSI (X.680, 36.6). -/
def identification (r : Json) : Answer := about r fun spec => do
  let (module, name) := (← string r "module", ← string r "value")
  let contexts (name : String) : Except String (Option (List PresentationContext)) := (r.field? name).mapM fun _ => do
    (← r.get name Json.arr?).mapM fun one => do
      let some syntaxes := (← one.get "syntaxes" Json.arr?).mapM arcs? | throw "a syntax is the numbers of its arcs"
      return ⟨← nat one "number", syntaxes⟩
  let (defined, proposed) := (← contexts "defined", ← contexts "proposed")
  return do
    let (_, value) ← assignedValue spec module name
    let some identification := value.component? "identification" | throw ⟨"36.5", "it has no identification"⟩
    let environment := match defined with
      | some defined => Environment.osi defined proposed
      | none => .other
    return .obj [("allowed", .bool (allowsIdentification environment identification))]

/-- A string of characters as a value of CHARACTER STRING (X.680, 41.3 and 41.5). -/
def characterString (r : Json) : Answer := do
  let (type, text) := (← string r "type", ← string r "text")
  return result (do return .obj [("value", json (← Crypto.Ber.characterString type (text.toList.map Char.toNat)))])

/-- A string of characters as it stands in XML, in a module or in an encoding (X.680, 12.15). -/
def xmlString (r : Json) : Answer := do
  return .obj [("xml", .str (writeXmlcstring (flag r "in a module") none ((← string r "text").toList.map Char.toNat)))]

/-- The characters of one of the smaller types of strings, in their canonical order (X.680, 43). -/
def alphabet (r : Json) : Answer := do
  return .obj [("alphabet", .str (String.ofList ((Crypto.Asn1.alphabet (← string r "type")).map Char.ofNat)))]

/-- The module of all characters, from their names (X.680, 42). -/
def characters (r : Json) : Answer := do
  let named {α : Type} (name : String) (read : Json → Option α) : Except String (List α) := r.get name fun all => do (← all.arr?).mapM read
  let names (own : Json) : Option (List String) := do (← own.arr?).mapM Json.str?
  let characters ← named "characters" fun
    | .arr [name, code] => do return (← name.str?, ← code.nat?)
    | _ => none
  let collections ← named "collections" fun
    | .arr [name, all] => do return (← name.str?, ← names all)
    | _ => none
  let categories ← named "categories" fun
    | .arr [abbreviation, description, all] => do return (← abbreviation.str?, ← description.str?, ← names all)
    | _ => none
  return .obj [("module", .arr ((characterModule { characters, collections, categories }).map .str))]

/-- The object identifiers that X.680 assigns itself, with their labels (X.680, D.1). -/
def assigned (_ : Json) : Answer :=
  return .obj [("values", .arr (assignedValues.map fun (own, names) => .arr [arcs own, .str ("/".intercalate names)]))]

/-- What can be asked of ASN.1. -/
def operations : List (String × (Json → Answer)) := [
  ("asn1 check", check), ("asn1 value", value), ("asn1 read", read), ("asn1 relay", relay), ("asn1 type", type),
  ("asn1 identification", identification), ("asn1 string", characterString), ("asn1 xml string", xmlString), ("asn1 alphabet", alphabet),
  ("asn1 characters", characters), ("asn1 assigned", assigned)]

end Crypto.Run.Notation
