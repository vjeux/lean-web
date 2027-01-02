import Crypto.Pkix.Certificate
import Crypto.Pkix.WriteKeys

/-!
# Writing names, extensions and times

The values of Name and GeneralName (RFC 5280, 4.1.2.4 and 4.2.1.6), of Extension (4.1) and of GeneralizedTime (4.1.2.5.2), which the messages of CMS, OCSP and the Time-Stamp Protocol have.
-/

namespace Crypto.Pkix

open Crypto.Asn1 Crypto.Ber

def nameValue (own : Name) : Val := .choice "rdnSequence" (.list (own.map fun part => .bag (part.map fun one => .components [("type", .arcs one.type), ("value", .encoded one.value)])))

/-- A moment as a GeneralizedTime: "times are YYYYMMDDHHMMSSZ", with the seconds "even where the number of seconds is zero", and "MUST NOT include fractional seconds" (RFC 9919, 3.2.4; RFC 5280, 4.1.2.5.2). -/
def timeValue (own : Moment) : Val := .string ((momentText own).toList.map Char.toNat)
where
  /-- The digits of a moment of the Gregorian calendar, from the days since March 1 of the year 0: every year ends then with the day that leap years have more. -/
  momentText (own : Moment) : String :=
    let days := own / 86400
    let second := (own % 86400).toNat
    let shifted := (days + 719468).toNat
    let (era, day) := (shifted / 146097, shifted % 146097)
    let year := (day - day / 1460 + day / 36524 - day / 146096) / 365
    let ofYear := day - (365 * year + year / 4 - year / 100)
    let month := (5 * ofYear + 2) / 153
    let digits (n count : Nat) : String := String.ofList (('0' :: '0' :: '0' :: '0' :: (toString n).toList).reverse.take count).reverse
    let (ofMonth, month) := (ofYear - (153 * month + 2) / 5 + 1, if month < 10 then month + 3 else month - 9)
    digits (year + 400 * era + if month ≤ 2 then 1 else 0) 4 ++ digits month 2 ++ digits ofMonth 2 ++ digits (second / 3600) 2 ++ digits (second / 60 % 60) 2 ++ digits (second % 60) 2 ++ "Z"

def extensionValue (own : Extension) : Val :=
  -- DER leaves out what is the default (X.690, 11.5).
  .components ([("extnID", .arcs own.id)] ++ (if own.isCritical then [("critical", .boolean true)] else []) ++ [("extnValue", .octets own.value)])

def extensionsPart (name : String) (own : Option (List Extension)) : List (String × Val) := (own.map fun all => (name, Val.list (all.map extensionValue))).toList

def generalNameValue : GeneralName → Val
  | .other type value => .choice "otherName" (.components [("type-id", .arcs type), ("value", .encoded value)])
  | .rfc822 own => .choice "rfc822Name" (.string (own.toList.map Char.toNat))
  | .dns own => .choice "dNSName" (.string (own.toList.map Char.toNat))
  | .x400 own => .choice "x400Address" own
  | .directory own => .choice "directoryName" (nameValue own)
  | .ediParty own => .choice "ediPartyName" own
  | .uri own => .choice "uniformResourceIdentifier" (.string (own.toList.map Char.toNat))
  | .ip own => .choice "iPAddress" (.octets own)
  | .registered own => .choice "registeredID" (.arcs own)

end Crypto.Pkix
