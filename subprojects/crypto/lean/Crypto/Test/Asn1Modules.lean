import Crypto.Asn1.Reference
import Crypto.Ber.Decode

/-! # Modules for the tests of ASN.1 -/

namespace Crypto.Test.Asn1

open Crypto.Asn1 Crypto.Ber

/-- Modules together, or nothing when one can't be read. -/
def specOf (texts : List String) : Option Spec := do
  return Spec.of (← texts.mapM fun text => (readModule text).toOption)

/-- A module of one name around these assignments. -/
def withIn (body : String) (tags : String := "AUTOMATIC TAGS") : String := s!"M DEFINITIONS {tags} ::= BEGIN {body} END"

end Crypto.Test.Asn1
