/-!
# Which of several implementations of an algorithm somebody wants

An implementation has properties, and who fetches an algorithm can ask for some: property(7) has the syntax of both and how they are held against each other. What the page leaves open, which errors there are and what a name or a
value counts that nobody knows, is from [`crypto/property/property_parse.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/property/property_parse.c). A text has a character for each byte here.
-/

namespace NodeHost.Openssl.Property

/-- A value: a text or a number. -/
inductive Value where
  | text (own : String)
  | number (own : Int)
  /-- What stands in a query and can't be read: nobody's value, and not `no` either (`OSSL_PROPERTY_TYPE_VALUE_UNDEFINED`). -/
  | unreadable
deriving DecidableEq, Repr, Inhabited

/-- What a clause asks: `=`, `!=`, or `-` in front of a name, which takes a clause of the context away. -/
inductive Test where
  | equal | differs | overrides
deriving DecidableEq, Repr, Inhabited

/-- A clause of a query, and a property of a definition, which is one with `=`. A name alone stands for `=yes`. -/
structure Clause where
  /-- In small letters. It is empty for a name of one word that nobody has defined: all such names are one and the same. -/
  name : String
  test : Test := .equal
  value : Value := .text "yes"
  isOptional : Bool := false
deriving DecidableEq, Repr, Inhabited

/-- The names of one word that there are ("PREDEFINED NAMES"); a name of several with points is anybody's. -/
def known : List String := ["provider", "version", "fips", "output", "input", "structure"]

/-! ## Reading -/

/-- An error of this part of the library: its reason `PROP_R_…` ([`include/internal/propertyerr.h`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/include/internal/propertyerr.h)) and its text. -/
abbrev Fault := Nat × String

/-- A reader notes errors, and can end without anything. -/
abbrev P := OptionT (StateM (List Fault))
def note (reason : Nat) (text : String) : P Unit := modify (· ++ [(reason, text)])
def refuse {α : Type} (reason : Nat) (text : String) : P α := do
  note reason text
  failure
def here (text : List Char) : String := "HERE-->" ++ .ofList text

def isSpace (c : Char) : Bool := c == ' ' || (9 ≤ c.toNat && c.toNat ≤ 13)
def isLetter (c : Char) : Bool := ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')
def isDigit (c : Char) : Bool := '0' ≤ c && c ≤ '9'
def small (text : List Char) : String := .ofList (text.map Char.toLower)
def skip (text : List Char) : List Char := text.dropWhile isSpace
/-- What may stand behind a value. -/
def isEnd : List Char → Bool
  | [] => true
  | c :: _ => isSpace c || c == ','
/-- `match_ch`: a character, and the space behind it. -/
def takes (c : Char) : List Char → Option (List Char)
  | d :: rest => if c == d then some (skip rest) else none
  | [] => none

/-- `parse_name`: words of letters, digits and `_` with points between them, each of which begins with a letter; 99 characters at most. -/
def readName (text : List Char) : P (String × List Char) := go text.length [] text
where
  go : Nat → List Char → List Char → P (String × List Char)
    | 0, _, _ => refuse 103 (here text)  -- `PROP_R_NOT_AN_IDENTIFIER`
    | fuel + 1, before, rest => do
      if !(rest.head?.any isLetter) then refuse 103 (here text)
      let isInside (c : Char) : Bool := c == '_' || isLetter c || isDigit c
      let all := before ++ rest.takeWhile isInside
      match rest.dropWhile isInside with
      | '.' :: rest => go fuel (all ++ ['.']) rest
      | rest =>
        if all.length > 99 then refuse 100 (here text)  -- `PROP_R_NAME_TOO_LONG`
        let own := small all
        return (if before.isEmpty && !known.contains own then "" else own, skip rest)

/-- The digits of a number up to an end, of 63 bits at most. -/
def readNumber (base : Nat) (digit : Char → Option Nat) (reason : Nat) (atBegin : String) (text : List Char) : P (Nat × List Char) := do
  let isOne (c : Char) : Bool := (digit c).isSome
  let digits := text.takeWhile isOne
  let rest := text.dropWhile isOne
  if digits.isEmpty then refuse reason atBegin
  let n ← digits.foldlM (init := 0) fun n c => do
    let d := (digit c).getD 0
    if n > (2 ^ 63 - 1 - d) / base then refuse 108 s!"Property {String.ofList text} overflows"  -- `PROP_R_PARSE_FAILED`
    return n * base + d
  if !isEnd rest then refuse reason (here text)
  return (n, skip rest)
/-- `parse_number`, `parse_oct` and `parse_hex`, with `PROP_R_NOT_A_DECIMAL_DIGIT`, `PROP_R_NOT_AN_OCTAL_DIGIT` and `PROP_R_NOT_AN_HEXADECIMAL_DIGIT`. -/
def decimal (text : List Char) : P (Nat × List Char) := readNumber 10 (fun c => if isDigit c then some (c.toNat - 48) else none) 105 (here text) text
def octal (text : List Char) : P (Nat × List Char) := readNumber 8 (fun c => if '0' ≤ c && c ≤ '7' then some (c.toNat - 48) else none) 104 (here text) text
def hexadecimal (text : List Char) : P (Nat × List Char) :=
  readNumber 16 (fun c => if isDigit c then some (c.toNat - 48) else let c := c.toLower; if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 87) else none) 102 (.ofList text) text

/-- `parse_value`: a text between quotation marks is as it is written, and one without them in small letters, of 999 characters at most. Where there is no value, how far it came: to the beginning, but behind a text that is too long. -/
def readValue (text : List Char) : P (Value × List Char) := do
  let signed (sign : Int) (own : P (Nat × List Char)) : P (Value × List Char) := do
    let (n, rest) ← own
    return (.number (sign * n), rest)
  let quoted (mark : Char) (from_ : List Char) : P (Value × List Char) := do
    let own := from_.takeWhile (· != mark)
    match from_.dropWhile (· != mark) with
    | [] => refuse 106 (here (mark :: from_))  -- `PROP_R_NO_MATCHING_STRING_DELIMITER`
    | _ :: rest =>
      if own.length > 999 then refuse 109 (here from_)  -- `PROP_R_STRING_TOO_LONG`
      return (.text (.ofList own), skip rest)
  match text with
  | '"' :: rest => quoted '"' rest
  | '\'' :: rest => quoted '\'' rest
  | '+' :: rest => signed 1 (decimal rest)
  | '-' :: rest => signed (-1) (decimal rest)
  | '0' :: 'x' :: rest => signed 1 (hexadecimal rest)
  | '0' :: c :: rest => if isDigit c then signed 1 (octal (c :: rest)) else signed 1 (decimal text)
  | c :: _ =>
    if isDigit c then signed 1 (decimal text) else if isLetter c then
      let isInside (c : Char) : Bool := 0x20 < c.toNat && c.toNat < 0x7F && c != ','
      let (own, rest) := (text.takeWhile isInside, text.dropWhile isInside)
      if !isEnd rest then refuse 101 (here rest)  -- `PROP_R_NOT_AN_ASCII_CHARACTER`
      if own.length > 999 then
        note 109 (here text)
        return (.unreadable, skip rest)
      return (.text (small own), skip rest)
    else failure
  | [] => failure

/-- What `stack_to_property_list` refuses: a name that stands twice. Of several such names the library says the one that it has known longest, and this the one that comes first. -/
def once (all : List Clause) : P (List Clause) := do
  match (known.insert "").find? (fun own => 1 < all.countP (·.name == own)) <|> (all.find? fun own => 1 < all.countP (·.name == own.name)).map (·.name) with
  | some own => refuse 108 s!"Duplicated name `{if own.isEmpty then "<NULL>" else own}'"
  | none => return all

/-- Clauses with commas between them, up to the end. -/
def readAll (one : List Char → P (Clause × List Char)) (text : List Char) : P (List Clause) := do
  let text := skip text
  if text.isEmpty then return []
  once (← go (text.length + 1) text)
where
  go : Nat → List Char → P (List Clause)
    | 0, text => refuse 110 (here text)
    | fuel + 1, text => do
      let (own, rest) ← one text
      match takes ',' rest with
      | some rest => return own :: (← go fuel rest)
      | none => if rest.isEmpty then return [own] else refuse 110 (here rest)  -- `PROP_R_TRAILING_CHARACTERS`

/-- `ossl_parse_property`: a definition. -/
def definition (text : List Char) : P (List Clause) := readAll (text := text) fun text => do
  let (name, rest) ← readName text
  if name.isEmpty then refuse 108 ("Unknown name " ++ here text)
  match takes '=' rest with
  | none => return ({ name }, rest)
  | some rest =>
    match ← (some <$> readValue rest <|> pure none) with
    | some (value, rest) => if value = .unreadable then refuse 107 (here text) else return ({ name, value }, rest)
    | none => refuse 107 (here text)  -- `PROP_R_NO_VALUE`

/-- `ossl_parse_query`: a value that can't be read is noted, and the query goes on behind it. -/
def query (text : List Char) : P (List Clause) := readAll (text := text) fun text => do
  if let some rest := takes '-' text then
    let (name, rest) ← readName rest
    return ({ name, test := .overrides }, rest)
  let (isOptional, text) := match takes '?' text with
    | some rest => (true, rest)
    | none => (false, text)
  let (name, rest) ← readName text
  let asked : Option (Test × List Char) := match rest with
    | '=' :: rest => some (.equal, skip rest)
    | '!' :: '=' :: rest => some (.differs, skip rest)
    | _ => none
  let some (test, rest) := asked | return ({ name, isOptional }, rest)
  match ← (some <$> readValue rest <|> pure none) with
  | some (value, rest) => return ({ name, test, value, isOptional }, rest)
  | none => return ({ name, test, value := .unreadable, isOptional }, rest)

/-- What a reader gives, and the errors that it has noted. -/
def read (own : P (List Clause)) : Option (List Clause) × List Fault := own.run.run []

/-! ## Choosing ("Lookups") -/

/-- Whether a clause holds of a property with its name. Where there is none, it counts as `no`, and for a number as nothing. -/
def Clause.holds (own : Clause) : Option Clause → Bool
  | some other => (own.value == other.value) == (own.test == .equal)
  | none => match own.value with
    | .unreadable => own.test == .differs
    | .number _ => false
    | .text value => (value == "no") == (own.test == .equal)

/-- `ossl_property_match_count`: how many clauses match, and nothing when one doesn't that has to. -/
def matches_ (query definition : List Clause) : Option Nat := query.foldlM (init := 0) fun n own =>
  if own.test = .overrides then some n
  else if own.holds (definition.find? fun other => other.name == own.name && own.name != "") then some (n + 1)
  else if own.isOptional then some n else none

/-- `ossl_property_merge`: the clauses of the one, and of the other those with other names ("Global and Local"). -/
def merge (own others : List Clause) : List Clause := own ++ others.filter fun other => !own.any (·.name == other.name)

/-- The choice of `ossl_method_store_fetch` in [`crypto/property/property.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/property/property.c): without a query the first one, and with one the first of those with the most matches. -/
def choose (query : Option (List Clause)) (all : List (Nat × List Clause)) : Option Nat := match query with
  | none => all.head?.map (·.1)
  | some query =>
    let found := all.filterMap fun (i, own) => (matches_ query own).map fun n => (n, i)
    if !query.any (·.isOptional) then found.head?.map (·.2)
    else (found.foldl (init := none) fun best own => match best with
      | some (n, _) => if own.1 > n then some own else best
      | none => some own).map (·.2)

/-- `ossl_property_is_enabled`: whether a list asks for a name as `yes`, and not only if there is one. -/
def asksFor (all : List Clause) (name : String) : Bool := match all.find? (·.name == name) with
  | some { test := .equal, value := .text value, isOptional := false, .. } => value == "yes"
  | some { test := .differs, value := .text value, isOptional := false, .. } => value != "yes"
  | _ => false

end NodeHost.Openssl.Property
