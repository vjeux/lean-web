import EcmaParse.Es2026.AnnexB.Next.Later.Parser
import Intl.Gen.Next.Later.Program
import Run.Profiles
import Run.Test262

/-!
# The programs of `lean-web-run`

The texts that came after ES2026, such as Temporal, and with locale data Intl. They have a module of their own here, since what is made of them is in no release (spec 003 FR14, spec 007 FR12): only runners and what
is proved about these import it.
-/

namespace Run.Later
open Ecma EcmaEngine

/-- What a profile runs: as `Run.Test262.program?`, but that every profile with Annex B has the texts that came after ES2026, too: all of
these that are here are what every engine ships and test262 asks for (spec 010 FR10). -/
def program? (p : Profile) : Except String Machine.Program :=
  match p.annexB with
  | true => Test262.withHost (Test262.inZones p.timeZones Ecma.Gen.Es2026.AnnexB.Next.Later.program) EcmaParse.Es2026.AnnexB.Next.Later.edition.ops Host.Test.programOfLaterTexts
  | false => Test262.program? p

/-- The same with ECMA-402, for an implementation that answers what it leaves open. ECMA-402 adds nothing to the grammar. -/
def programWithIntl? (p : Profile) : Except String Machine.Program :=
  Test262.withHost (Test262.inZones p.timeZones (Intl.withAnswers Ecma.Gen.Es2026.AnnexB.Next.Later.Intl.program)) EcmaParse.Es2026.AnnexB.Next.Later.edition.ops Host.Test.programOfLaterTexts

/-- The locale data that a run is given with `--locales`, if it is given some. -/
def readLocales : Option String → IO (Except String (Option Intl.Data.Release))
  | none => return .ok none
  | some file => return (← Run.readLocales file).map some

/-- The model and the program of a profile: with the locale data there is Intl, but in the profile without Annex B, which has ES2026 alone. -/
def what (p : Profile) : Option Intl.Data.Release → Except String ((_ : Model) × Machine.Program)
  | none => (program? p).map fun P => ⟨Test262.M p, P⟩
  | some data => match p.annexB with
    | true => match implementation p data with
      | .ok I => (programWithIntl? p).map fun P => ⟨Intl.model p I (Intl.Zones.answers p), P⟩
      | .error why => .error why
    | false => (program? p).map fun P => ⟨Test262.M p, P⟩

end Run.Later
