import Ecma.Calendar
import Ecma.CharSet

/-!
# How V8 reads a date

"If the String does not conform to that format the function may fall back to any implementation-specific heuristics or
implementation-specific date formats" (§21.4.3.2, Date.parse). This is what V8 does (`src/date/dateparser.h` and the two files
beside it), for the profile that follows it (spec 012 FR8). A text is cut into tokens, and

* it is read in the standard's format as far as it goes, with two extensions: any number of digits after the seconds, and an
  offset without a colon;
* from there on, a number before a `:` is a part of the time, another number is a part of the date, a word that starts as the
  name of a month is that month, and `AM`, `PM` and some time zones are known. Other words before the first number, white space
  and what is between parentheses are skipped.

Converted from V8 14.6.202.34, as Node 26.15.1 has it, from these files:

* <https://github.com/nodejs/node/blob/941629326e97614302fbb7094fc4881da338ca26/deps/v8/src/date/dateparser.h>
* <https://github.com/nodejs/node/blob/941629326e97614302fbb7094fc4881da338ca26/deps/v8/src/date/dateparser-inl.h>
* <https://github.com/nodejs/node/blob/941629326e97614302fbb7094fc4881da338ca26/deps/v8/src/date/dateparser.cc>

Copyright 2011 the V8 project authors. All rights reserved. V8's license is in `spec-data/v8/`.
-/

namespace EcmaEngine.V8

open Ecma (Chars)
open Ecma.Calendar (DateTime timeOf)

/-- What a word means. -/
inductive Word where
  | month (n : Nat)
  /-- `AM` or `PM`, with the hours it adds. -/
  | half (hours : Nat)
  /-- A time zone, with its hours ahead of UTC. -/
  | zone (hours : Int)
  /-- `T` -/
  | separator
  | other
deriving DecidableEq, Repr

/-- A token. The white space is one token for each character. -/
inductive Token where
  /-- A number: the value of its first 9 digits after leading zeros, and how many digits it has. -/
  | number (value length : Nat)
  /-- `:`, `-`, `+`, `.` or `)` -/
  | symbol (c : Nat)
  | word (w : Word) (length : Nat)
  | space
  | unknown
deriving DecidableEq, Repr

/-- The words of three letters or fewer, in lower case. -/
def words : List (List Nat × Word) :=
  let w (a b c : Nat) (x : Word) := ([a, b, c], x)
  [w 0x6A 0x61 0x6E (.month 1), w 0x66 0x65 0x62 (.month 2), w 0x6D 0x61 0x72 (.month 3), w 0x61 0x70 0x72 (.month 4),
   w 0x6D 0x61 0x79 (.month 5), w 0x6A 0x75 0x6E (.month 6), w 0x6A 0x75 0x6C (.month 7), w 0x61 0x75 0x67 (.month 8),
   w 0x73 0x65 0x70 (.month 9), w 0x6F 0x63 0x74 (.month 10), w 0x6E 0x6F 0x76 (.month 11), w 0x64 0x65 0x63 (.month 12),
   w 0x61 0x6D 0 (.half 0), w 0x70 0x6D 0 (.half 12), w 0x75 0x74 0 (.zone 0), w 0x75 0x74 0x63 (.zone 0), w 0x7A 0 0 (.zone 0),
   w 0x67 0x6D 0x74 (.zone 0), w 0x63 0x64 0x74 (.zone (-5)), w 0x63 0x73 0x74 (.zone (-6)), w 0x65 0x64 0x74 (.zone (-4)),
   w 0x65 0x73 0x74 (.zone (-5)), w 0x6D 0x64 0x74 (.zone (-6)), w 0x6D 0x73 0x74 (.zone (-7)), w 0x70 0x64 0x74 (.zone (-7)),
   w 0x70 0x73 0x74 (.zone (-8)), w 0x74 0 0 .separator]

/-- What a word with these first three letters means. "Word longer than keyword is only allowed for month names." -/
def meaning (start : List Nat) (length : Nat) : Word :=
  match words.find? fun e => e.1 == start with
  | some (_, .month n) => .month n
  | some (_, w) => match Nat.ble length 3 with
    | true => w
    | false => .other
  | none => .other

def isDigit (c : Nat) : Bool := Nat.ble 0x30 c && Nat.ble c 0x39

/-- White space that is no line terminator; `spaces` are the code points of the category Space_Separator. -/
def isSpace (spaces : Chars) (c : Nat) : Bool :=
  Nat.beq c 0x09 || Nat.beq c 0x0B || Nat.beq c 0x0C || Nat.beq c 0xFEFF || spaces.contains c

/-- A letter, or any character above `A`. -/
def isLetter (spaces : Chars) (c : Nat) : Bool := Nat.ble 0x41 c && !isSpace spaces c

/-- The digits at the start of a text: the value of the first 9 after leading zeros, how many there are, and what follows. -/
def numeral : (value significant length : Nat) → List Nat → (Nat × Nat) × List Nat
  | v, _, n, [] => ((v, n), [])
  | v, k, n, c :: cs => match isDigit c with
    | false => ((v, n), c :: cs)
    | true => match Nat.beq k 0 && Nat.beq c 0x30, Nat.blt k 9 with
      | true, _ => numeral v 0 (n + 1) cs
      | false, true => numeral (v * 10 + (c - 0x30)) (k + 1) (n + 1) cs
      | false, false => numeral v (k + 1) (n + 1) cs

/-- The letters at the start of a text: how many, and what follows. -/
def letters (spaces : Chars) : (length : Nat) → List Nat → Nat × List Nat
  | n, [] => (n, [])
  | n, c :: cs => match isLetter spaces c with
    | true => letters spaces (n + 1) cs
    | false => (n, c :: cs)

/-- The first three letters in lower case, with 0 where there are fewer. -/
def firstLetters (length : Nat) : List Nat → List Nat := fun cs =>
  let at_ (i : Nat) : Nat := match Nat.blt i length with
    | true => (cs.getD i 0) ||| 0x20
    | false => 0
  [at_ 0, at_ 1, at_ 2]

/-- What follows the text between parentheses: `depth` are open. -/
def afterParentheses : (depth : Nat) → List Nat → List Nat
  | _, [] => []
  | _, 0 :: cs => 0 :: cs
  | depth, c :: cs => match c with
    | 0x28 => afterParentheses (depth + 1) cs
    | 0x29 => match depth with
      | 0 | 1 => cs
      | d + 2 => afterParentheses (d + 1) cs
    | _ => afterParentheses depth cs

/-- The tokens of a text. It ends at a U+0000. `fuel` bounds how many there are. -/
def tokens (spaces : Chars) : (fuel : Nat) → List Nat → List Token
  | 0, _ => []
  | _, [] => []
  | fuel + 1, c :: cs => match c with
    | 0 => []
    | 0x3A | 0x2D | 0x2B | 0x2E | 0x29 => .symbol c :: tokens spaces fuel cs
    | 0x28 => .unknown :: tokens spaces fuel (afterParentheses 0 (c :: cs))
    | _ => match isDigit c, isLetter spaces c with
      | true, _ => match numeral 0 0 0 (c :: cs) with
        | ((v, n), cs) => .number v n :: tokens spaces fuel cs
      | false, true => match letters spaces 0 (c :: cs) with
        | (n, rest) => .word (meaning (firstLetters n (c :: cs)) n) n :: tokens spaces fuel rest
      | false, false => match isSpace spaces c || Nat.beq c 0x0A || Nat.beq c 0x0D with
        | true => .space :: tokens spaces fuel cs
        | false => .unknown :: tokens spaces fuel cs

/-- `tokens` in a loop. -/
def tokensLoop (spaces : Chars) : (done : List Token) → (fuel : Nat) → List Nat → List Token
  | done, 0, _ => done.reverse
  | done, _, [] => done.reverse
  | done, fuel + 1, c :: cs => match c with
    | 0 => done.reverse
    | 0x3A | 0x2D | 0x2B | 0x2E | 0x29 => tokensLoop spaces (.symbol c :: done) fuel cs
    | 0x28 => tokensLoop spaces (.unknown :: done) fuel (afterParentheses 0 (c :: cs))
    | _ => match isDigit c, isLetter spaces c with
      | true, _ => match numeral 0 0 0 (c :: cs) with
        | ((v, n), cs) => tokensLoop spaces (.number v n :: done) fuel cs
      | false, true => match letters spaces 0 (c :: cs) with
        | (n, rest) => tokensLoop spaces (.word (meaning (firstLetters n (c :: cs)) n) n :: done) fuel rest
      | false, false => match isSpace spaces c || Nat.beq c 0x0A || Nat.beq c 0x0D with
        | true => tokensLoop spaces (.space :: done) fuel cs
        | false => tokensLoop spaces (.unknown :: done) fuel cs

theorem tokensLoop_eq (spaces : Chars) : ∀ (fuel : Nat) (done : List Token) (cs : List Nat),
    tokensLoop spaces done fuel cs = done.reverse ++ tokens spaces fuel cs
  | 0, done, _ => by simp [tokensLoop, tokens]
  | _ + 1, done, [] => by simp [tokensLoop, tokens]
  | fuel + 1, done, c :: cs => by
    unfold tokensLoop tokens
    split
    · simp
    all_goals simp only [tokensLoop_eq spaces fuel, List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
    split
    · rfl
    · rfl
    · split <;> rfl

def tokensByLoop (spaces : Chars) (fuel : Nat) (cs : List Nat) : List Token := tokensLoop spaces [] fuel cs

@[csimp] theorem tokens_eq : @tokens = @tokensByLoop := by
  funext spaces fuel cs; rw [tokensByLoop, tokensLoop_eq]; rfl

/-- What is known of the date and the time so far. -/
structure Parts where
  /-- The numbers of the date, at most three. -/
  day : List Int := []
  month : Option Nat := none
  /-- Whether the date is in the standard's format: year, month, day. -/
  isStandard : Bool := false
  /-- The numbers of the time, at most four. -/
  time : List Nat := []
  /-- What `AM` or `PM` adds. -/
  half : Option Nat := none
  /-- The sign, the hours and the minutes of the offset from UTC. -/
  sign : Option Int := none
  hours : Option Nat := none
  minutes : Option Nat := none

namespace Parts

def addDay (p : Parts) (n : Int) : Option Parts :=
  match Nat.blt p.day.length 3 with
  | true => some { p with day := p.day ++ [n] }
  | false => none

def addTime (p : Parts) (n : Nat) : Option Parts :=
  match Nat.blt p.time.length 4 with
  | true => some { p with time := p.time ++ [n] }
  | false => none

/-- The last number of the time: the others are 0. -/
def endTime (p : Parts) (n : Nat) : Parts :=
  match p.addTime n with
  | some p => { p with time := p.time ++ List.replicate (4 - p.time.length) 0 }
  | none => p

/-- Whether a number can be the next one of the time, after the hour. -/
def expectsTime (p : Parts) (n : Nat) : Bool :=
  match p.time.length with
  | 1 | 2 => Nat.ble n 59
  | 3 => Nat.ble n 999
  | _ => false

/-- Whether a number can be the minutes of the offset. -/
def expectsMinutes (p : Parts) (n : Nat) : Bool := p.hours.isSome && p.minutes.isNone && Nat.ble n 59

def isUtc (p : Parts) : Bool := p.hours == some 0 && p.minutes == some 0

def setZone (p : Parts) (hours : Int) : Parts :=
  { p with sign := some (if hours < 0 then -1 else 1), hours := some hours.natAbs, minutes := some 0 }

end Parts

/-- The first three digits after the seconds, from the first 9 digits that are not leading zeros. -/
def milliseconds (value length : Nat) : Nat :=
  match length with
  | 0 => value
  | 1 => value * 100
  | 2 => value * 10
  | n => Nat.div value (10 ^ (Nat.min n 9 - 3))

/-- What comes of a number that is not before a `:`, nor before a `.` in the time; `goOn` reads what follows. -/
@[inline] def takeNumber (goOn : Parts → List Token → Option Parts) (p : Parts) (n : Nat) (ts : List Token) : Option Parts :=
  match p.expectsMinutes n, p.expectsTime n with
  | true, _ => goOn { p with minutes := some n } ts
  | false, true => match ts with
    | [] | .space :: _ | .symbol 0x2B :: _ | .symbol 0x2D :: _ | .word (.zone 0) 1 :: _ => goOn (p.endTime n) ts
    | _ => none
  | false, false => match p.addDay n with
    | some p => goOn p (match ts with
      | .symbol 0x2D :: ts => ts
      | _ => ts)
    | none => none

/-- The rest of a text after what is in the standard's format. `anyNumber` says whether a number was read. -/
def others : (fuel : Nat) → (anyNumber : Bool) → Parts → List Token → Option Parts
  | 0, _, _, _ => none
  | _, _, p, [] => some p
  | fuel + 1, anyNumber, p, t :: ts => match t with
    | .number n _ => match ts with
      | .symbol 0x3A :: .symbol 0x3A :: ts => match p.time with
        | [] => others fuel true { p with time := [n, 0] } ts
        | _ => none
      | .symbol 0x3A :: ts => match p.addTime n with
        | some p => match ts with
          | .symbol 0x2E :: ts => others fuel true p ts
          | _ => others fuel true p ts
        | none => none
      | .symbol 0x2E :: ts => match p.expectsTime n with
        | true => match p.addTime n, ts with
          | some p, .number v length :: ts => others fuel true (p.endTime (milliseconds v length)) ts
          | _, _ => none
        | false => takeNumber (others fuel true) p n ts
      | _ => takeNumber (others fuel true) p n ts
    | .word w _ => match w, p.time.isEmpty, anyNumber with
      | .half h, false, _ => others fuel anyNumber { p with half := some h } ts
      | .month n, _, _ => others fuel anyNumber { p with month := some n } (match ts with
        | .symbol 0x2D :: ts => ts
        | _ => ts)
      | .zone hours, _, true => others fuel anyNumber (p.setZone hours) ts
      | _, _, true => none
      | _, _, false => match ts with
        | .number .. :: _ => none
        | _ => others fuel anyNumber p ts
    | .symbol c => match Nat.beq c 0x2B || Nat.beq c 0x2D, p.isUtc || !p.time.isEmpty with
      | true, true =>
        let p := { p with sign := some (if Nat.beq c 0x2D then -1 else 1) }
        let (n, length, ts) := match ts with
          | .number n length :: ts => (n, length, ts)
          | _ => (0, 0, ts)
        match ts, length with
        | .symbol 0x3A :: _, _ => others fuel true { p with hours := some n, minutes := none } ts
        | _, 1 | _, 2 => others fuel true { p with hours := some n, minutes := some 0 } ts
        | _, 3 | _, 4 => others fuel true { p with hours := some (Nat.div n 100), minutes := some (Nat.mod n 100) } ts
        | _, _ => none
      | isSign, _ => match (isSign || Nat.beq c 0x29) && anyNumber with
        | true => none
        | false => others fuel anyNumber p ts
    | .space | .unknown => others fuel anyNumber p ts

/-- How far a text is in the standard's format. -/
inductive Standard where
  /-- To its end. -/
  | whole (p : Parts)
  /-- Up to these tokens, and the text can still be another date. -/
  | upTo (p : Parts) (ts : List Token)
  /-- It is no date. -/
  | no

/-- The offset after a time in the standard's format, up to the end: `Z`, `+hh:mm` or `+hhmm`. -/
def standardOffset (p : Parts) : List Token → Standard
  | [] => .whole { p with isStandard := true }
  | [.word (.zone 0) 1] => .whole { p.setZone 0 with isStandard := true }
  | .symbol c :: ts => match Nat.beq c 0x2B || Nat.beq c 0x2D with
    | false => .no
    | true =>
      let withOffset (h m : Nat) : Standard := match Nat.ble h 23 && Nat.ble m 59 with
        | true => .whole { p with
            sign := some (if Nat.beq c 0x2D then -1 else 1), hours := some h, minutes := some m, isStandard := true }
        | false => .no
      match ts with
      | [.number n 4] => withOffset (Nat.div n 100) (Nat.mod n 100)
      | [.number h 2, .symbol 0x3A, .number m 2] => withOffset h m
      | _ => .no
  | _ => .no

/-- The time after the `T`. -/
def standardTime (p : Parts) : List Token → Standard
  | .number h 2 :: .symbol 0x3A :: .number m 2 :: ts =>
    match Nat.ble h 24 && Nat.ble m 59 && (Nat.blt h 24 || Nat.beq m 0) with
    | false => .no
    | true => match ts with
      | .symbol 0x3A :: .number s 2 :: ts => match Nat.ble s 59 && (Nat.blt h 24 || Nat.beq s 0) with
        | false => .no
        | true => match ts with
          | .symbol 0x2E :: .number v length :: ts => match Nat.blt h 24 || Nat.beq v 0 with
            | false => .no
            | true => standardOffset { p with time := [h, m, s, milliseconds v length] } ts
          | .symbol 0x2E :: _ => .no
          | _ => standardOffset { p with time := [h, m, s] } ts
      | .symbol 0x3A :: _ => .no
      | _ => standardOffset { p with time := [h, m] } ts
  | _ => .no

/-- What can follow a date in the standard's format: the end, which makes it a UTC time, or `T` and a time. -/
def afterDate (p : Parts) : List Token → Standard
  | [] => .whole { p.setZone 0 with isStandard := true }
  | .word .separator _ :: ts => standardTime p ts
  | ts => .upTo p ts

/-- The month and the day after the year. -/
def afterYear (p : Parts) : List Token → Standard
  | .symbol 0x2D :: ts => match ts with
    | .number m 2 :: rest => match Nat.ble 1 m && Nat.ble m 12, p.addDay m with
      | true, some p => match rest with
        | .symbol 0x2D :: ts => match ts with
          | .number d 2 :: rest => match Nat.ble 1 d && Nat.ble d 31, p.addDay d with
            | true, some p => afterDate p rest
            | _, _ => .upTo p ts
          | _ => .upTo p ts
        | _ => afterDate p rest
      | _, _ => .upTo p ts
    | _ => .upTo p ts
  | ts => afterDate p ts

/-- As much as is in the standard's format. -/
def standard : List Token → Standard
  | .number y 4 :: ts => afterYear { day := [Int.ofNat y] } ts
  | .symbol c :: .number y 6 :: ts => match Nat.beq c 0x2B, Nat.beq c 0x2D with
    | true, _ => afterYear { day := [Int.ofNat y] } ts
    -- The number is gone, but the sign is looked at again.
    | _, true => match y with
      | 0 => .upTo {} (.symbol c :: ts)
      | _ => afterYear { day := [-Int.ofNat y] } ts
    | _, _ => .upTo {} (.symbol c :: .number y 6 :: ts)
  | ts => .upTo {} ts

def isDayOfMonth (n : Int) : Bool := decide (1 ≤ n) && decide (n ≤ 31)

/-- The year, the month from 1 and the day of the numbers and the name that were read: year, month and day in this order when
the first number is no day, and otherwise month, day and year; with a name, the year and the day. -/
def dayOf (p : Parts) : Option (Int × Nat × Nat) :=
  match p.day with
  | [] => none
  | a :: rest =>
    let (b, c) := match rest with
      | b :: c :: _ => (b, c)
      | [b] => (b, 1)
      | [] => (1, 1)
    let (y, m, d) : Int × Int × Int := match p.month, p.isStandard || !isDayOfMonth a with
      | none, true => (a, b, c)
      | none, false => (c, a, b)
      | some m, _ => match isDayOfMonth a with
        | false => (a, m, b)
        | true => (b, m, a)
    let y := match p.isStandard, decide (0 ≤ y) && decide (y ≤ 49), decide (50 ≤ y) && decide (y ≤ 99) with
      | false, true, _ => y + 2000
      | false, _, true => y + 1900
      | _, _, _ => y
    match decide (1 ≤ m) && decide (m ≤ 12) && isDayOfMonth d with
    | true => some (y, m.toNat, d.toNat)
    | false => none

/-- The time of day in milliseconds. Hour 24 is midnight at the end of the day. -/
def timeOfDay (p : Parts) : Option Nat :=
  let at_ (i : Nat) := p.time.getD i 0
  let (h, m, s, ms) := (at_ 0, at_ 1, at_ 2, at_ 3)
  let h? := match p.half with
    | none => some h
    | some more => match Nat.ble h 12 with
      | true => some (Nat.mod h 12 + more)
      | false => none
  match h? with
  | none => none
  | some h => match (Nat.ble h 23 && Nat.ble m 59 && Nat.ble s 59 && Nat.ble ms 999) ||
      (Nat.beq h 24 && Nat.beq m 0 && Nat.beq s 0 && Nat.beq ms 0) with
    | true => some (((h * 60 + m) * 60 + s) * 1000 + ms)
    | false => none

/-- The offset from UTC in milliseconds, if one was read; `none` when it is too large. V8 computes the seconds in 32 bits. -/
def offsetOf (p : Parts) : Option (Option Int) :=
  match p.sign with
  | none => some none
  | some sign =>
    let seconds := Nat.mod (p.hours.getD 0 * 3600 + p.minutes.getD 0 * 60) 4294967296
    match Nat.ble seconds 2147483647 with
    | true => some (some (sign * seconds * 1000))
    | false => none

/-- The date that V8 reads in a text; `none` where Date.parse gives *NaN*. V8 knows no years beyond a million. -/
def dateOf (spaces : Chars) (us : List Nat) : Option DateTime :=
  let ts := tokens spaces us.length us
  let p? := match standard ts with
    | .whole p => some p
    | .upTo p ts => others (ts.length + 1) (!p.day.isEmpty) p ts
    | .no => none
  match p? with
  | none => none
  | some p => match dayOf p, timeOfDay p, offsetOf p with
    | some (y, m, d), some t, some offset => match Nat.ble y.natAbs 1000000 with
      | true => some ⟨timeOf y (m - 1) d 0 0 0 0 + t, offset⟩
      | false => none
    | _, _, _ => none

end EcmaEngine.V8
