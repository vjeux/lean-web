import Ecma.Gen.Es2026.AnnexB.Next.Later.Program
import Intl.Gen.Next.Later.Program
import Intl.Gen.Program

/-!
# What the program with Temporal and ECMA-402 has

Temporal's last chapter changes ECMA-402. The kernel asks the data of the program that has both what became of each of them.
-/

namespace Intl.AmendedTest

open Ecma Ecma.Notation

/-- ES2026 with Annex B, Temporal, ECMA-402 and what Temporal changes in it. -/
abbrev P : Program := Ecma.Gen.Es2026.AnnexB.Next.Later.Intl.program
/-- With Temporal alone, and with ECMA-402 alone. -/
abbrev T : Program := Ecma.Gen.Es2026.AnnexB.Next.Later.program
abbrev I : Program := Ecma.Gen.Es2026.AnnexB.Intl.program

/-- spec 017 FR23, spec 010 FR10: every algorithm and every object of the two texts is there, but for four operations that nothing calls any more: a duration
is a `Temporal.Duration` now, Temporal has two others of ECMA-402 under another name, and the proposal Deferred Imports Evaluation has ModuleRequestsEqual under another one. -/
theorem nothing_is_lost :
    (T.algs.toList.all fun p => (P.algs.find? p.1).isSome) = true ∧ (T.intrinsics.toList.all fun p => (P.intrinsics.find? p.1).isSome) = true ∧
    (I.intrinsics.toList.all fun p => (P.intrinsics.find? p.1).isSome) = true ∧
    (I.algs.toList.filter fun p => (P.algs.find? p.1).isNone).map (·.1) =
      [n%"ToDurationRecord", n%"ModuleRequestsEqual", n%"IsTimeZoneOffsetString", n%"ParseTimeZoneOffsetString"] := by decide +kernel

/-- spec 017 FR23, spec 010 FR10 (`sec-temporal-intl`): the operations that the chapter adds, and no others, but for the two of our correction `intl-zone-of-a-formatter` and the one of `intl-hijri-by-moon`. -/
theorem what_is_new : (P.algs.toList.filter fun p => (I.algs.find? p.1).isNone && (T.algs.find? p.1).isNone).map (·.1) =
    [n%"ShownNameOfZone", n%"IsTemporalObject", n%"SameTemporalType", n%"ZoneOfAFormatter", n%"GetDateTimeFormat", n%"HandleDateTimeValue", n%"TakesEveryHijriDate", n%"HandleDateTimeOthers", n%"ToDateTimeFormattable",
      n%"AdjustDateTimeStyleFormat", n%"HandleDateTimeTemporalDate", n%"HandleDateTimeTemporalTime", n%"HandleDateTimeTemporalInstant",
      n%"HandleDateTimeTemporalDateTime", n%"HandleDateTimeTemporalMonthDay", n%"HandleDateTimeTemporalYearMonth"] := by decide +kernel

/-- spec 017 FR22, spec 017 FR23: what Temporal's program has from another clause with ECMA-402: the locale-sensitive functions of ES2026 and of Temporal, the time zones that
there are, and one operation that Temporal had taken over from ECMA-402. -/
theorem defined_anew : (T.algs.toList.filter fun p => (P.algs.find? p.1).any fun a => !Nat.beq a.clause p.2.clause).map (·.1) =
    [n%"CanonicalizeUValue", n%"%Date.prototype.toLocaleString%", n%"%Array.prototype.toLocaleString%", n%"%String.prototype.localeCompare%",
      n%"%BigInt.prototype.toLocaleString%", n%"%Number.prototype.toLocaleString%", n%"AvailableNamedTimeZoneIdentifiers",
      n%"%Date.prototype.toLocaleDateString%", n%"%Date.prototype.toLocaleTimeString%", n%"%String.prototype.toLocaleLowerCase%",
      n%"%String.prototype.toLocaleUpperCase%", n%"%Temporal.Instant.prototype.toLocaleString%", n%"%Temporal.Duration.prototype.toLocaleString%",
      n%"%Temporal.PlainDate.prototype.toLocaleString%", n%"%Temporal.PlainTime.prototype.toLocaleString%",
      n%"%Temporal.PlainDateTime.prototype.toLocaleString%", n%"%Temporal.PlainMonthDay.prototype.toLocaleString%",
      n%"%Temporal.ZonedDateTime.prototype.toLocaleString%", n%"%Temporal.PlainYearMonth.prototype.toLocaleString%"] := by decide +kernel

/-- The steps behind the one that gives something a name. -/
def behindLet (x : Name) : List Step → List Step
  | .let_ _ y _ :: rest => if Nat.beq x y then rest else behindLet x rest
  | _ :: rest => behindLet x rest
  | [] => []

/-- spec 017 FR23, spec 010 FR10 (`sec-createdatetimeformat` of "Intl era and monthCode"): a formatter takes the tabular calendar for one that does not say which Hijri
calendar it is, but not in a profile that has this calendar by the moon (`intl-hijri-by-moon`). The step stands between the one that has found the calendar and the one that keeps it, and the 22 steps of Temporal and ECMA-402 behind it are there. -/
theorem which_hijri_calendar : ((P.algs.find? n%"CreateDateTimeFormat").any fun a => match a.body with
    | .steps steps => match behindLet n%"resolvedCalendar" steps with
      | .if_ _ (.and [.is (.var calendar) (.lit (.string old)), .not (.pred .has [.lit (.enum correction)])]) (.set _ (.var target) (.lit (.string new)) :: _) [] :: .set _ (.field _ slot) (.var kept) :: rest =>
        [calendar, target, kept].all (Nat.beq n%"resolvedCalendar" ·) && Nat.beq correction n%"intl-hijri-by-moon" && old == u%"islamic" && new == u%"islamic-tbla" && Nat.beq slot n%"Calendar" && rest.length == 22
      | _ => false
    | _ => false) = true := by decide +kernel

/-- spec 017 FR2, spec 017 FR23: the Record that the chapter has a table for has its three fields, and that of a duration is gone. -/
theorem records_of_the_chapter : ((P.members.find? n%"Value Format Record").getD []).map (·.name) = [n%"Format", n%"EpochNanoseconds", n%"IsPlain"] ∧
    (P.members.find? n%"Duration Record").isNone = true ∧ (P.members.find? n%"DateTime Format Record").isSome = true := by decide +kernel

end Intl.AmendedTest
