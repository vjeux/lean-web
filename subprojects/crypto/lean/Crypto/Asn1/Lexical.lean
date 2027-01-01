import Crypto.Gen.Asn1.Tables

/-!
# The lexical items of ASN.1

X.680, 11 and 12 say which characters the notation has and how they form items, with those that X.681, 7 adds for classes and objects. An
item is here what stands in the text; what it is an instance of, as `typereference` or `modulereference`, often depends on where it stands
(X.680, 12.4, 12.5, 12.9 and others), so that `Item.isA` answers for a name of the grammar.

`scan` takes as many characters for each item as it can have. It loses nothing: `scan_write` says that the items with what stands between
them are the text.

A comment names a sentence of these texts by its place and says in other words what it asks for (spec 003 FR14).
-/

namespace Crypto.Asn1

/-! ## Characters -/

/-- Whether an item can have a character, outside of strings, comments and labels (X.680, 11.1 with Table 2, and 11.2 to 11.4). -/
def isCharacter (c : Char) : Bool :=
  Gen.characters.any fun (first, last) => first ≤ c.toNat && c.toNat ≤ last

/-- White space (X.680, 12.1.6): tabulations, line feed, form feed, carriage return, space and the space that no line breaks at. -/
def isWhite (c : Char) : Bool :=
  [9, 10, 11, 12, 13, 32, 160].contains c.toNat

/-- The characters among them that end a line (X.680, 12.1.6). -/
def isNewline (c : Char) : Bool :=
  [10, 11, 12, 13].contains c.toNat

/-- The hyphen of names, in either of its two forms, which are the same in all names (X.680, 11.8). -/
def isHyphen (c : Char) : Bool :=
  c == '-' || c.toNat == 0x2011

/-- A name with the usual hyphens. -/
def withHyphens (own : List Char) : String :=
  String.ofList (own.map fun c => if isHyphen c then '-' else c)

/-! ## What stands between items -/

/-- How many characters a comment has from here on that began with two hyphens: up to the next two, or to the end of its line (X.680,
12.6.3). What would begin or end the other kind says nothing in it. -/
def lineComment : List Char → Nat
  | '-' :: '-' :: _ => 2
  | c :: rest => if isNewline c then 0 else lineComment rest + 1
  | [] => 0

/-- How many characters a comment has from here on that began with `/*`: up to the `*/` that belongs to it, for comments can stand in it, and
two hyphens say nothing there (X.680, 12.6.4). None when nothing ends it. -/
def blockComment : (depth : Nat) → List Char → Option Nat
  | 0, '*' :: '/' :: _ => some 2
  | depth + 1, '*' :: '/' :: rest => (blockComment depth rest).map (· + 2)
  | depth, '/' :: '*' :: rest => (blockComment (depth + 1) rest).map (· + 2)
  | depth, _ :: rest => (blockComment depth rest).map (· + 1)
  | _, [] => none

/-- How many characters stand before the next item: white space, and comments, which say nothing and can stand between any two items (X.680,
11.7, 12.1.4, 12.6.1 and 12.6.2). `fuel` is as many as there are. None when a comment has no end. -/
def blank : (fuel : Nat) → List Char → Option Nat
  | 0, _ => some 0
  | fuel + 1, text =>
    match text with
    | '-' :: '-' :: rest => let n := lineComment rest + 2; (blank fuel (text.drop n)).map (· + n)
    | '/' :: '*' :: rest => do let n ← blockComment 0 rest; (blank fuel (text.drop (n + 2))).map (· + (n + 2))
    | c :: rest => if isWhite c then (blank fuel rest).map (· + 1) else some 0
    | [] => some 0

/-! ## Items -/

/-- An item, by the characters that it has. -/
inductive Item where
  /-- Letters, digits and hyphens that begin with a letter: a name of something, or a word. -/
  | name (text : String)
  /-- An ampersand and a name: a field (X.681, 7.4 to 7.8). `text` is the name. -/
  | field (text : String)
  /-- Digits (X.680, 12.8). -/
  | number (text : String)
  /-- Digits with a point or an exponent (X.680, 12.9). -/
  | real (text : String)
  /-- What stands between two apostrophes before a `B` (X.680, 12.10). -/
  | bits (text : String)
  /-- What stands between two apostrophes before an `H` (X.680, 12.12). -/
  | hex (text : String)
  /-- What stands between two quotation marks, with each of its own still written as two (X.680, 12.14, 12.16 and 12.17). -/
  | quoted (text : String)
  /-- `::=`, `..`, `...`, `[[`, `]]` or a single character (X.680, 12.20 to 12.24 and 12.37). -/
  | sign (text : String)
  /-- A value in XML, from its first tag to its last one (X.680, 16.2). -/
  | xml (text : String)
deriving Repr, DecidableEq, Inhabited

/-- How many characters a name has that begins here: letters, digits, and hyphens with one of these behind them. So none ends with a hyphen,
and none has two of them side by side (X.680, 12.2.1, sentences 1, 3 and 4; 12.3, sentences 1, 3 and 4). -/
def nameLength : List Char → Nat
  | c :: rest =>
    if c.isAlphanum then nameLength rest + 1
    else if isHyphen c && rest.head?.any Char.isAlphanum then nameLength rest + 1
    else 0
  | [] => 0

/-- How many digits stand here. -/
def digits (text : List Char) : Nat :=
  (text.takeWhile Char.isDigit).length

/-- How many characters a number has that begins here, and whether it has a point or an exponent (X.680, 12.9, sentences 1 to 3). Two points are
no part of it, for they are an item (X.680, 12.21). -/
def numberLength (text : List Char) : Nat × Bool :=
  let whole := digits text
  let rest := text.drop whole
  let (length, isReal) := match rest with
    | '.' :: '.' :: _ => (whole, false)
    | '.' :: more => (whole + 1 + digits more, true)
    | _ => (whole, false)
  let exponent := match text.drop length with
    | e :: more =>
      let sign := if more.head? == some '-' || more.head? == some '+' then 1 else 0
      let count := digits (more.drop sign)
      if (e == 'e' || e == 'E') && count != 0 then 1 + sign + count else 0
    | [] => 0
  (length + exponent, isReal || exponent != 0)

/-- How many characters a string has from behind its first quotation mark on, with the last one: two of them side by side are one of its own
characters (X.680, 12.14.1, sentence 2). None when nothing ends it. -/
def quotedLength : List Char → Option Nat
  | '"' :: '"' :: rest => (quotedLength rest).map (· + 2)
  | '"' :: _ => some 1
  | _ :: rest => (quotedLength rest).map (· + 1)
  | [] => none

/-- How many characters a value in XML has: up to the tag that ends its first one. `depth` is how many are open; none when nothing ends it.
Comments do not stand in it (X.680, 12.1.4, sentence 2). -/
def xmlLength : (fuel depth : Nat) → List Char → Option Nat
  | 0, _, _ => none
  | fuel + 1, depth, text =>
    match text with
    | '<' :: rest =>
      let tag := (rest.takeWhile (· != '>')).length + 2
      let isEnd := rest.head? == some '/'
      let isBoth := (text.drop (tag - 2)).head? == some '/'
      let left := if isEnd then depth - 1 else if isBoth then depth else depth + 1
      if left = 0 then some tag else (xmlLength fuel left (text.drop tag)).map (· + tag)
    | _ :: rest => (xmlLength fuel depth rest).map (· + 1)
    | [] => none

/-- The items that are signs, the longest first: in `...` there is no `..` (X.680, 12.1.5). -/
def signs : List String :=
  ["::=", "...", "..", "[[", "]]"] ++ Gen.singleItems ++ ["*"]

/-- What is wrong with a text, and where: how many characters stand before it. -/
structure Fault where
  /-- The sentence of X.680 to X.683 or X.690 that is against it, as `12.6.4`. -/
  rule : String
  what : String
deriving Repr, DecidableEq, Inhabited

/-- The item that begins here with the number of its characters, which are as many as it can have, so that two items need something between
them where the second one could go on with the first (X.680, 12.1.5). `isValue` says that the item before it is `::=`, where a `<` begins
a value in XML (X.680, 16.2). -/
def item (isValue : Bool) (text : List Char) (afterAt : Bool := false) : Except Fault (Item × Nat) :=
  match text with
  | [] => .error ⟨"12", "the text is over"⟩
  | c :: rest =>
    if c.isAlpha then let n := nameLength text; .ok (.name (withHyphens (text.take n)), n)
    else if c.isDigit then
      let (n, isReal) := numberLength text
      let own := String.ofList (text.take n)
      .ok (if isReal then .real own else .number own, n)
    else if c == '&' then
      let n := if rest.head?.any Char.isAlpha then nameLength rest else 0
      if n = 0 then .error ⟨"X.681, 7.4", "an ampersand without a name"⟩ else .ok (.field (withHyphens (rest.take n)), n + 1)
    else if c == '\'' then
      let own := rest.takeWhile (· != '\'')
      match rest.drop own.length with
      | _ :: 'B' :: _ => .ok (.bits (String.ofList own), own.length + 3)
      | _ :: 'H' :: _ => .ok (.hex (String.ofList own), own.length + 3)
      | _ => .error ⟨"12.10", "a string of bits or half octets without its end"⟩
    else if c == '"' then
      match quotedLength rest with
      | some n => .ok (.quoted (String.ofList (rest.take (n - 1))), n + 1)
      | none => .error ⟨"12.14.1", "a string without its end"⟩
    else if isValue && c == '<' then
      match xmlLength (text.length + 1) 0 text with
      | some n => .ok (.xml (String.ofList (text.take n)), n)
      | none => .error ⟨"16.2", "a value in XML without its end"⟩
    -- Behind `@` each point is an item of its own, for levels (X.682, 10.7).
    else if afterAt && c == '.' then .ok (.sign ".", 1)
    else match signs.find? fun sign => sign.toList.isPrefixOf text with
      | some sign => .ok (.sign sign, sign.length)
      | none => .error ⟨"11.1", s!"`{c}` is no character of the notation"⟩

/-- An item where it stands: what is before it, and its own characters. -/
structure Token where
  /-- White space and comments. -/
  before : String
  text : String
  item : Item
deriving Repr, DecidableEq, Inhabited

/-! ### Items that nobody has scanned: what the texts write in ASN.1 themselves is generated as these -/

/-- How an item is written. -/
def Item.written : Item → String
  | .name text | .number text | .real text | .sign text | .xml text => text
  | .field text => "&" ++ text
  | .bits text => "'" ++ text ++ "'B"
  | .hex text => "'" ++ text ++ "'H"
  | .quoted text => "\"" ++ text ++ "\""

/-- A property with its setting, and a string of such (X.680, 51.10.2). -/
def setting (property value : String) : String := property ++ "=" ++ value
def Item.settings (own : List String) : Item := .quoted (" ".intercalate own)

/-- A label of a resource identifier behind its solidus, and one as a string (X.680, 34.3). -/
def label (text : String) : String := "/" ++ text
def Item.labels (own : List String) : Item := .quoted (own.foldl (· ++ ·) "")

/-- Items as they stand in a text, with a space before each. -/
def tokensOf (own : List Item) : List Token :=
  own.map fun item => ⟨" ", item.written, item⟩

/-- The text of items. -/
def textOf (own : List Item) : String :=
  " ".intercalate (own.map Item.written)

/-- Whether nothing stands before an item, which `&` asks for (X.680, 5.4). -/
def Token.isNear (own : Token) : Bool :=
  own.before.isEmpty

/-- The items of a text in their order, and what stands behind the last one. -/
def scan (text : String) : Except (Fault × Nat) (List Token × String) :=
  go (text.length + 1) false false text.toList 0
where
  /-- `afterAt` says that only `@` and points stand before, since the last other item. -/
  go : (fuel : Nat) → (isValue afterAt : Bool) → List Char → (place : Nat) → Except (Fault × Nat) (List Token × String)
    | 0, _, _, _, place => .error (⟨"12", "the text is too long"⟩, place)
    | fuel + 1, isValue, afterAt, text, place => do
      -- As many characters are left at the most, for each item has one.
      let some n := blank fuel text | throw (⟨"12.6.4", "a comment without its end"⟩, place)
      let rest := text.drop n
      if rest.isEmpty then return ([], String.ofList text)
      match item isValue rest (afterAt && n = 0) with
      | .error why => throw (why, place + n)
      | .ok (own, length) =>
        let isAt := own == .sign "@" || afterAt && n = 0 && own == .sign "."
        let (more, left) ← go fuel (own == .sign "::=") isAt (rest.drop length) (place + n + length)
        return (⟨String.ofList (text.take n), String.ofList (rest.take length), own⟩ :: more, left)

/-- The text of items. -/
def write : List Token → String
  | [] => ""
  | token :: more => token.before ++ token.text ++ write more

/-! ## What an item is an instance of -/

/-- Whether a name begins with a capital letter. -/
def isUpper (text : String) : Bool :=
  text.toList.head?.any Char.isUpper

def isReserved (text : String) : Bool :=
  Gen.reservedWords.contains text

/-- `typereference`: it begins with a capital letter and is no reserved word (X.680, 12.2.1, sentence 2, and 12.2.2). -/
def isTypeReference (text : String) : Bool :=
  isUpper text && !isReserved text

/-- `identifier`: it begins with a small letter (X.680, 12.3, sentence 2). -/
def isIdentifier (text : String) : Bool :=
  text.toList.head?.any Char.isLower

/-- The names without a small letter among those of types: classes and encoding references (X.681, 7.1; X.680, 12.25). -/
def isClassReference (text : String) : Bool :=
  isTypeReference text && !text.toList.any Char.isLower

/-- The number that decimal digits say; none for all else. -/
def decimal? (text : String) : Option Nat :=
  let own := text.toList
  if own.isEmpty || !own.all Char.isDigit then none else some (own.foldl (fun n c => 10 * n + (c.toNat - 48)) 0)

/-- `number`: its first digit is no 0 unless it is the only one (X.680, 12.8, sentences 1 and 2). -/
def isNumber (text : String) : Bool :=
  text.toList.all Char.isDigit && !text.isEmpty && (text.length = 1 || text.toList.head? != some '0')

/-- The digits before the point, those behind it, and the exponent of a `realnumber` (X.680, 12.9). -/
def realParts (text : String) : List Char × List Char × Int :=
  let whole := text.toList.takeWhile Char.isDigit
  let rest := text.toList.drop whole.length
  let (fraction, rest) := match rest with
    | '.' :: more => (more.takeWhile Char.isDigit, more.dropWhile Char.isDigit)
    | _ => ([], rest)
  let number (own : List Char) : Nat := own.foldl (fun n c => 10 * n + (c.toNat - 48)) 0
  let exponent : Int := match rest with
    | _ :: '-' :: more => -(number more : Int)
    | _ :: '+' :: more => number more
    | _ :: more => number more
    | [] => 0
  (whole, fraction, exponent)

/-- `realnumber`: its first digit is no 0 unless that is the only digit, or a point stands behind it and then digits that are not all 0
(X.680, 12.9, sentence 5). -/
def isReal (text : String) : Bool :=
  let (whole, fraction, _) := realParts text
  whole.head? != some '0' || (text.toList.filter Char.isDigit).length = 1 || whole.length = 1 && fraction.any (· != '0')

/-- The characters of a `tstring` (X.680, 12.17). -/
def isTimeCharacter (c : Char) : Bool :=
  c.isDigit || "+-:.,/CDHMRPSTWYZ".toList.contains c

/-- `simplestring`: characters from 32 to 126 without a quotation mark, one at least; ends of lines can stand among them (X.680, 12.16, sentences 1
to 3). -/
def isSimple (text : String) : Bool :=
  !text.isEmpty && text.toList.all fun c => c != '"' && (32 ≤ c.toNat && c.toNat ≤ 126 || isNewline c)

/-- Whether an item is an instance of a lexical item of the grammar, by its name there. An `identifier` and a `valuereference` have the same
characters, and so have others: where they stand says which of them they are (X.680, 12.4, 12.5, 12.9, 12.14 and 12.16; X.681, 7.1 to 7.9). -/
def Item.isA (own : Item) (name : String) : Bool :=
  match own with
  | .name text => match name with
    | "typereference" | "modulereference" | "objectsetreference" => isTypeReference text
    | "identifier" | "valuereference" | "objectreference" => isIdentifier text
    | "objectclassreference" | "encodingreference" => isClassReference text
    -- Capital letters and hyphens, reserved words among them (X.681, 7.9, 10.6 and 10.7).
    | "word" => isUpper text && !text.toList.any fun c => c.isLower || c.isDigit
    -- (X.680, 12.19)
    | "psname" => isUpper text
    | _ => false
  | .field text => match name with
    | "typefieldreference" | "valuesetfieldreference" | "objectsetfieldreference" => isTypeReference text
    | "valuefieldreference" | "objectfieldreference" => isIdentifier text
    | _ => false
  | .number text => (name == "number" || name == "realnumber") && isNumber text
  | .real text => name == "realnumber" && isReal text
  | .bits text => name == "bstring" && text.toList.all fun c => c == '0' || c == '1' || isWhite c
  | .hex text => name == "hstring" && text.toList.all fun c => c.isDigit || 'A' ≤ c && c ≤ 'F' || isWhite c
  | .quoted text => match name with
    | "cstring" => true
    | "simplestring" => isSimple text
    | "tstring" => !text.isEmpty && text.toList.all isTimeCharacter
    | _ => false
  | .sign _ | .xml _ => false

/-! ## What strings say -/

/-- The half octet that a character stands for (X.680, 12.12.2 and 12.13.2). -/
def halfOctet? (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - 48)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 55)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 87)
  else none

/-- The digits of a string of bits or half octets: white space says nothing (X.680, 12.10, sentence 2; 12.11, sentence 2; 12.12.1, sentence 2; 12.13.1,
sentence 2). -/
def digitsOf (text : String) : List Char :=
  text.toList.filter fun c => !isWhite c

/-- The characters of a string over some lines: white space right before the end of a line and right behind it is not among them, and neither
is that end (X.680, 12.14.1, sentences 3 and 4; A.2.1, sentence 5). -/
def joinLines (text : List Char) : List Char :=
  go text []
where
  /-- `before` is the white space that stands before what is left, the last one first. -/
  go : List Char → List Char → List Char
    | [], before => before.reverse
    | c :: rest, before =>
      if isNewline c then go (rest.dropWhile isWhite) []
      else if isWhite c then go rest (c :: before)
      else before.reverse ++ c :: go rest []
  termination_by text => text.length
  decreasing_by all_goals simp_wf; try (have := (List.dropWhile_suffix (p := isWhite) (l := rest)).length_le; omega)

/-- The characters that a `cstring` stands for: two quotation marks are one (X.680, 12.14.1, sentence 2), and lines are joined. -/
def cstring (text : String) : List Char :=
  joinLines (once text.toList)
where
  once : List Char → List Char
    | '"' :: '"' :: rest => '"' :: once rest
    | c :: rest => c :: once rest
    | [] => []

/-- The characters of a `simplestring`: the end of a line is a space (X.680, 12.16, sentence 3). -/
def simplestring (text : String) : List Char :=
  text.toList.map fun c => if isNewline c then ' ' else c

/-! ## Labels of resource identifiers -/

/-- `integerUnicodeLabel`: digits, the first one no 0 unless it is the only one (X.680, 12.26). -/
def isIntegerLabel (text : String) : Bool :=
  isNumber text

/-- The characters of the labels that are no numbers, by their first and last ones (X.660, 7.5.2): letters, digits and four signs of ASCII, and what
ISO/IEC 10646 has behind them but for the places that it uses for something else. -/
def labelCharacters : List (Nat × Nat) :=
  [(0x2D, 0x2E), (0x30, 0x39), (0x41, 0x5A), (0x5F, 0x5F), (0x61, 0x7A), (0x7E, 0x7E), (0xA0, 0xDFFE), (0xF900, 0xFDCF), (0xFDF0, 0xFFEF)] ++
    (List.range 13).map (fun i => (0x10000 * (i + 1), 0x10000 * (i + 1) + 0xFFFD)) ++ [(0xE1000, 0xEFFFD)]

/-- `non-integerUnicodeLabel`: characters of a label that are not one of those above (X.680, 12.27, with sentence 2; 11.4; 12.1.2, sentence 3). Each is one that a
label has (X.660, 7.5.2), and one at least is no digit (X.660, 7.5.1). No hyphen stands at an end, nor two of them at the third and fourth place (X.660,
7.5.4). -/
def isOtherLabel (text : String) : Bool :=
  let own := text.toList
  !own.all Char.isDigit && own.all (fun c => labelCharacters.any fun (first, last) => first ≤ c.toNat && c.toNat ≤ last) &&
    own.head? != some '-' && own.getLast? != some '-' && (own.drop 2).take 2 != ['-', '-']

/-- The items of a resource identifier: strokes and labels. -/
def labels (text : String) : List Token :=
  go (text.length + 1) "" text.toList
where
  go : (fuel : Nat) → (before : String) → List Char → List Token
    | 0, _, _ => []
    | fuel + 1, before, text => match text with
      | [] => []
      | c :: rest =>
        if c == '/' then ⟨before, "/", .sign "/"⟩ :: go fuel "" rest
        else if isWhite c && c.toNat != 160 then go fuel (before.push c) rest
        else
          let own := text.takeWhile fun c => c != '/' && (!isWhite c || c.toNat = 160)
          ⟨before, String.ofList own, .quoted (String.ofList own)⟩ :: go fuel "" (text.drop own.length)

/-! ## Nothing is lost -/

theorem scan_go_write (fuel : Nat) (isValue afterAt : Bool) (text : List Char) (place : Nat) (own : List Token) (left : String)
    (h : scan.go fuel isValue afterAt text place = .ok (own, left)) : write own ++ left = String.ofList text := by
  induction fuel generalizing isValue afterAt text place own left with
  | zero => simp [scan.go] at h
  | succ fuel ih =>
    unfold scan.go at h
    split at h
    · simp only [bind, Except.bind, pure, Except.pure] at h
      split at h
      · simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp [write]
      · split at h
        · simp [throw, throwThe, MonadExceptOf.throw] at h
        · split at h
          · simp at h
          · rename_i result hresult
            obtain ⟨more, rest⟩ := result
            simp only [Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hrest := ih _ _ _ _ _ _ hresult
            simp only [write, String.append_assoc, hrest, ← String.ofList_append]
            simp only [List.append_assoc, List.take_append_drop]
    · simp [throw, throwThe, MonadExceptOf.throw] at h

/-- spec 063 FR8: the items of a text with what stands between them are the text, so that nothing of a module is lost. -/
theorem scan_write (text : String) (own : List Token) (left : String) (h : scan text = .ok (own, left)) : write own ++ left = text := by
  have := scan_go_write _ _ _ _ _ _ _ h
  simpa using this

end Crypto.Asn1
