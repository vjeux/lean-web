import IsoC.Library.Basic

/-!
# <ctype.h>

C23 7.4. Which characters a locale has is its own matter, but for the 95 and the few others that every one has (C23 5.3.1p3). In each locale that there is here (C23 J.3.15p1), a byte that is no character of these by itself is none of any
kind.
-/

namespace IsoC.Library.Characters

/-- The argument of these functions is a character as `unsigned char`, or `EOF` (C23 7.4.1p1/2, 7.4.1p1/3, L.2p2/10). -/
def characterOf (c : Int) : Lib (Option Nat) := do
  if 0 ≤ c ∧ c < 256 then return some c.toNat
  if c = -1 then return none
  critical "7.4.1" 1

/-- What a function of this header returns for a character of its kind: a number other than 0, and nobody knows which one (C23 7.4.2.1p1). The locale of the characters says what is of a kind (C23 7.4.1p2/1, 7.4.1p2/2, 7.4.1p3). -/
def tests (kind : String) (c : Int) : Lib Int := do
  match ← characterOf c with
  | some own =>
    let locale ← localeOf .ctype
    if own < 128 && locale.isOf kind own then notZero "7.4.2.1" 1 else return 0
  | none => return 0

/-- C23 7.4.2.2 -/
def isalnum := tests "alnum"
/-- C23 7.4.2.3 -/
def isalpha := tests "alpha"
/-- C23 7.4.2.4 -/
def isblank := tests "blank"
/-- C23 7.4.2.5 -/
def iscntrl := tests "cntrl"
/-- C23 7.4.2.6 -/
def isdigit := tests "digit"
/-- C23 7.4.2.7 -/
def isgraph := tests "graph"
/-- C23 7.4.2.8 -/
def islower := tests "lower"
/-- C23 7.4.2.9 -/
def isprint := tests "print"
/-- C23 7.4.2.10 -/
def ispunct := tests "punct"
/-- C23 7.4.2.11, 7.1.1p5/3 -/
def isspace := tests "space"
/-- C23 7.4.2.12 -/
def isupper := tests "upper"
/-- C23 7.4.2.13 -/
def isxdigit := tests "xdigit"

/-- C23 7.4.3.1, 7.4.3.1p2, 7.4.3.1p3 -/
def tolower (c : Int) : Lib Int := do
  match ← characterOf c with
  | some own => do let locale ← localeOf .ctype; return if own < 128 then locale.toLower own else c
  | none => return c

/-- C23 7.4.3.2, 7.4.3.2p2, 7.4.3.2p3 -/
def toupper (c : Int) : Lib Int := do
  match ← characterOf c with
  | some own => do let locale ← localeOf .ctype; return if own < 128 then locale.toUpper own else c
  | none => return c

/-- C23 7.4.1p1/1 -/
def entries : List Entry :=
  [entry "isalnum" isalnum, entry "isalpha" isalpha, entry "isblank" isblank, entry "iscntrl" iscntrl, entry "isdigit" isdigit, entry "isgraph" isgraph, entry "islower" islower, entry "isprint" isprint,
    entry "ispunct" ispunct, entry "isspace" isspace, entry "isupper" isupper, entry "isxdigit" isxdigit, entry "tolower" tolower, entry "toupper" toupper]

end IsoC.Library.Characters
