import Crypto.Asn1.Write
import Crypto.Test.Asn1

/-!
# What the texts of ASN.1 write in ASN.1 themselves

The sequences that stand for INSTANCE OF, as they are read from X.681, X.682 and X.690, beside what the library makes of that type.
-/

namespace Crypto.Test.Examples.Asn1

open Crypto.Asn1 Crypto.Test.Asn1

/-- A type that a text writes with names in angle brackets, `<DefinedObjectClass>`, each with what it stands for in its place. -/
def associatedFor (names : List (String × List Item)) : List Item → Option Ty := associated ∘ go
where
  go : List Item → List Item
    | .sign "<" :: .name name :: .sign ">" :: more => (names.lookup name).getD [] ++ go more
    | own :: more => own :: go more
    | [] => []

/-- What a type is for this comparison: its tags, and of each component its name, its tags, its constraints as they are written and the field that it is. -/
def shapeOf (spec : Spec) (own : Form) : Option (List Tag × List (String × List Tag × List (List Item) × List String)) := do
  let .sequence members := own.kind | none
  let parts ← members.all.mapM fun one => do
    let inner ← (componentForm spec spec.fuel one).toOption
    -- `@.type-id` is of the sequence around it, and so is `@type-id` there (X.682, 10.10).
    let written := inner.constraints.map fun (_, own) => (own.items 100).filter fun item => item != .sign "." && item != .sign "{" && item != .sign "}"
    return (one.name, inner.tags, written, (inner.field?.map (·.2.2)).getD [])
  return (own.tags, parts)

/-- spec 063 FR8: INSTANCE OF is the sequence that X.681 has for it (X.681, C.7), with the tag that its encoding has (X.690, 8.16.1); and with a table on it, the sequence that X.682 has for that
(X.682, A.2). The three are read here from the texts, by the notation itself. -/
def instance_of_as_the_texts_write_it : Bool :=
  (specOf [withIn "C ::= CLASS { &Type, &id OBJECT IDENTIFIER } S C ::= { { &Type INTEGER, &id { 1 2 3 } } } A ::= INSTANCE OF C B ::= INSTANCE OF C ({S})"
    "EXPLICIT TAGS"]).any fun spec => (spec.modules.find? (·.name == "M")).any fun module =>
      let shape (own : Option Ty) : Option (List Tag × List (String × List Tag × List (List Item) × List String)) :=
        own.bind fun own => (form spec spec.fuel (.mk module []) own).toOption.bind (shapeOf spec)
      let named (own : List Item) : Option Ty := associatedFor [("DefinedObjectClass", [.name "C"]), ("DefinedObjectSet", [.name "S"])] own
      let (a, b) := (shape (some (.defined ⟨none, "A"⟩ none)), shape (some (.defined ⟨none, "B"⟩ none)))
      a.isSome && a == shape (named Gen.encodedInstanceOf) && b.isSome && b != a && a.map (·.2) == (shape (named Gen.associatedInstanceOf)).map (·.2) &&
        b.map (·.2) == (shape (named Gen.constrainedInstanceOf)).map (·.2)

#guard instance_of_as_the_texts_write_it

end Crypto.Test.Examples.Asn1
