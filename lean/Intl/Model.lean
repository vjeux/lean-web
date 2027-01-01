import EcmaEngine.Answers
import Intl.Answers.Locale
import Intl.Answers.Segments
import Intl.Answers.Services
import Intl.Zones.Answers

/-!
# The model with ECMA-402

The exact model of ECMA-262 with what an implementation answers to the operations that ECMA-402 leaves to it, in front of what it answers without: about time zones and calendars.
-/

namespace Intl

open Ecma

/-- Every operation that an implementation answers. -/
def Answers.operations {O : Ops} (I : Implementation) : List (Name × Operation O) :=
  ofLocales I ++ ofNumbers I ++ ofDates I ++ ofZones I ++ ofTexts I ++ ofRegions I ++ ofSegments I ++ ofCollators I ++ ofServices I

/-- What an implementation answers to an operation, by its name, or for a slot of a service constructor. -/
def Implementation.answer {O : Ops} (I : Implementation) (alg : Name) (args : List (Val O.toSorts)) (σ : O.Store) :
    Option (Except Name (Val O.toSorts × O.Store)) :=
  match find? alg (Answers.operations I) with
  | some operation => some (operation args σ)
  | none => match readToken alg with
    | some (service, path) => (Answers.slot I service path (args.head?.bind fieldText)).map fun answer => answer σ
    | none => none

/-- The answers of an implementation, with the values of the exact model of a profile. -/
def Implementation.answers (p : EcmaEngine.Profile) (I : Implementation) : EcmaEngine.Answers := I.answer (O := EcmaEngine.ops p)

/-- A program in which this implementation answers which time zones there are: the steps of ECMA-402 ask each name for its own, and it knows them all. -/
def withAnswers (p : Notation.Program) : Notation.Program := p.leave [n%"AvailableNamedTimeZoneIdentifiers"]

/-- The exact model with an implementation of ECMA-402 that has these time zones. -/
def model (p : EcmaEngine.Profile) (I : Implementation) (zones : EcmaEngine.Answers) : Model := EcmaEngine.withAnswers p ((I.answers p).orElse zones)

end Intl
