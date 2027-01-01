/-!
# JSON for traces, observations and runners

A small JSON value with a printer and a total reader. The files the project's tools exchange
(`*.choices`, observations) are JSON, so other tools read them without a special parser, and so is what the
runners of the suites are asked and answer (spec 004 FR18, spec 060 FR3). Numbers are
integers: a fraction or an exponent is refused rather than rounded. Core Lean's `Lean.Json` is part
of the compiler's library, which only tactic and code-generation modules may import
(spec 003 FR4).
-/

namespace Protocol

/-- A JSON value. Object fields keep their order. -/
inductive Json where
  | null
  | bool (b : Bool)
  | num (n : Int)
  | str (s : String)
  | arr (items : List Json)
  | obj (fields : List (String × Json))
deriving Repr, BEq, Inhabited

namespace Json

/-! ## Printing -/

/-- A hexadecimal digit. -/
def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

/-- One character of a string literal: quotes, backslashes and control characters are escaped. -/
def escapeChar (c : Char) : List Char :=
  if c = '"' then ['\\', '"']
  else if c = '\\' then ['\\', '\\']
  else if c.toNat < 32 then
    ['\\', 'u', '0', '0', hexDigit (c.toNat / 16), hexDigit (c.toNat % 16)]
  else [c]

/-- A string literal. -/
def printString (s : String) : List Char :=
  '"' :: s.toList.flatMap escapeChar ++ ['"']

mutual
/-- The JSON text of a value, on one line and without spaces. -/
def print : Json → List Char
  | .null => ['n', 'u', 'l', 'l']
  | .bool true => ['t', 'r', 'u', 'e']
  | .bool false => ['f', 'a', 'l', 's', 'e']
  | .num n => (toString n).toList
  | .str s => printString s
  | .arr items => '[' :: printItems items ++ [']']
  | .obj fields => '{' :: printFields fields ++ ['}']
def printItems : List Json → List Char
  | [] => []
  | [j] => print j
  | j :: js => print j ++ ',' :: printItems js
def printFields : List (String × Json) → List Char
  | [] => []
  | [(k, v)] => printString k ++ ':' :: print v
  | (k, v) :: fs => printString k ++ ':' :: print v ++ ',' :: printFields fs
end

/-- Whether a character stands in a string literal as it is. -/
def standsAsItIs (c : Char) : Bool := c ≠ '"' ∧ c ≠ '\\' ∧ 32 ≤ c.toNat

theorem escapeChar_of_standsAsItIs {c : Char} (h : standsAsItIs c = true) : escapeChar c = [c] := by
  simp only [standsAsItIs, decide_eq_true_eq] at h
  unfold escapeChar
  rw [ite_eq_right h.1, ite_eq_right h.2.1, ite_eq_right (Nat.not_lt.mpr h.2.2)]

theorem flatMap_escapeChar : ∀ {cs : List Char}, cs.all standsAsItIs = true → cs.flatMap escapeChar = cs
  | [], _ => rfl
  | c :: cs, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    rw [List.flatMap_cons, escapeChar_of_standsAsItIs h.1, flatMap_escapeChar h.2]; rfl

/-- A string literal behind a text. One that has nothing to escape goes there as a whole. -/
def literalOnto (done s : String) : String :=
  if s.all standsAsItIs then ((done.push '"') ++ s).push '"' else done ++ String.ofList (printString s)

theorem literalOnto_eq (done s : String) : literalOnto done s = done ++ String.ofList (printString s) := by
  unfold literalOnto
  split
  · next h =>
    rw [String.all_bool_eq] at h
    apply String.toList_inj.mp
    simp [printString, flatMap_escapeChar h]
  · rfl

mutual
/-- `print` in a loop, onto the text before this value. What a program prints is an array in its answer, with an item for each line, and there can be millions (spec 011 FR17); and what a shader
leaves in a buffer is a string with two digits for each byte (spec 067 FR15). -/
def printOnto (done : String) : Json → String
  | .null => done ++ "null"
  | .bool true => done ++ "true"
  | .bool false => done ++ "false"
  | .num n => done ++ toString n
  | .str s => literalOnto done s
  | .arr items => (printItemsOnto (done.push '[') items).push ']'
  | .obj fields => (printFieldsOnto (done.push '{') fields).push '}'
def printItemsOnto (done : String) : List Json → String
  | [] => done
  | [j] => printOnto done j
  | j :: js => printItemsOnto ((printOnto done j).push ',') js
def printFieldsOnto (done : String) : List (String × Json) → String
  | [] => done
  | [(k, v)] => printOnto ((literalOnto done k).push ':') v
  | (k, v) :: fs => printFieldsOnto ((printOnto ((literalOnto done k).push ':') v).push ',') fs
end

mutual
theorem printOnto_eq (done : String) : ∀ j : Json, (printOnto done j).toList = done.toList ++ print j
  | .null | .bool true | .bool false | .num _ => by simp [printOnto, print]
  | .str s => by simp [printOnto, print, literalOnto_eq]
  | .arr items => by simp [printOnto, print, printItemsOnto_eq _ items]
  | .obj fields => by simp [printOnto, print, printFieldsOnto_eq _ fields]
theorem printItemsOnto_eq (done : String) : ∀ js : List Json, (printItemsOnto done js).toList = done.toList ++ printItems js
  | [] => by simp [printItemsOnto, printItems]
  | [j] => by simp only [printItemsOnto, printItems, printOnto_eq done j]
  | j :: i :: js => by simp [printItemsOnto, printItems, printOnto_eq done j, printItemsOnto_eq _ (i :: js)]
theorem printFieldsOnto_eq (done : String) : ∀ fs : List (String × Json), (printFieldsOnto done fs).toList = done.toList ++ printFields fs
  | [] => by simp [printFieldsOnto, printFields]
  | [(k, v)] => by simp [printFieldsOnto, printFields, printOnto_eq _ v, literalOnto_eq]
  | (k, v) :: f :: fs => by simp [printFieldsOnto, printFields, printOnto_eq _ v, printFieldsOnto_eq _ (f :: fs), literalOnto_eq]
end

/-- The text of a value. -/
def text (j : Json) : String := String.ofList j.print

def textByLoop (j : Json) : String := printOnto "" j

/-- spec 011 FR17: the loop prints the same. -/
@[csimp] theorem text_eq : @text = @textByLoop := by
  funext j; apply String.toList_inj.mp; simp [text, textByLoop, printOnto_eq]

instance : ToString Json where
  toString := text

/-! ## Reading -/

/-- Drop leading JSON white space. -/
def skipSpace : List Char → List Char
  | c :: cs => if c = ' ' ∨ c = '\n' ∨ c = '\t' ∨ c = '\r' then skipSpace cs else c :: cs
  | [] => []

/-- The value of a hexadecimal digit. -/
def hexValue? (c : Char) : Option Nat :=
  let n := c.toNat
  if 48 ≤ n ∧ n ≤ 57 then some (n - 48)
  else if 97 ≤ n ∧ n ≤ 102 then some (n - 87)
  else if 65 ≤ n ∧ n ≤ 70 then some (n - 55)
  else none

/-- The number that four hexadecimal digits stand for. -/
def hex4? (a b c d : Char) : Option Nat := do
  return ((((← hexValue? a) * 16 + (← hexValue? b)) * 16 + (← hexValue? c)) * 16 + (← hexValue? d))

/-- The rest of a string literal, after its opening quote; `acc` holds the characters read so far,
newest first. Surrogate pairs become one character; a lone surrogate is refused, since Lean's
strings cannot hold it. It goes along the text itself, so nothing has to count first how much is left. -/
def readString (acc : List Char) : List Char → Except String (String × List Char)
  | [] => .error "unterminated string"
  | '"' :: cs => .ok (String.ofList acc.reverse, cs)
  | '\\' :: c :: cs =>
    match c with
    | '"' => readString ('"' :: acc) cs
    | '\\' => readString ('\\' :: acc) cs
    | '/' => readString ('/' :: acc) cs
    | 'b' => readString (Char.ofNat 8 :: acc) cs
    | 'f' => readString (Char.ofNat 12 :: acc) cs
    | 'n' => readString ('\n' :: acc) cs
    | 'r' => readString ('\r' :: acc) cs
    | 't' => readString ('\t' :: acc) cs
    | 'u' =>
      match cs with
      | a :: b :: c :: d :: cs =>
        match hex4? a b c d with
        | none => .error "bad \\u escape"
        | some n =>
          if n < 0xD800 ∨ 0xDFFF < n then readString (Char.ofNat n :: acc) cs
          else match cs with
            | '\\' :: 'u' :: a :: b :: c :: d :: cs =>
              match hex4? a b c d with
              | none => .error "bad \\u escape"
              | some m =>
                if n < 0xDC00 ∧ 0xDC00 ≤ m ∧ m ≤ 0xDFFF then
                  readString (Char.ofNat (0x10000 + (n - 0xD800) * 0x400 + (m - 0xDC00)) :: acc) cs
                else .error "lone surrogate in a string"
            | '\\' :: 'u' :: _ => .error "bad \\u escape"
            | _ => .error "lone surrogate in a string"
      | _ => .error "bad \\u escape"
    | _ => .error "unknown escape in a string"
  | c :: cs =>
    if c.toNat < 32 then .error "control character in a string" else readString (c :: acc) cs

/-- Digits, and how many were read. -/
def readDigits : List Char → Nat → Nat → Nat × Nat × List Char
  | c :: cs, n, count =>
    if 48 ≤ c.toNat ∧ c.toNat ≤ 57 then readDigits cs (n * 10 + (c.toNat - 48)) (count + 1)
    else (n, count, c :: cs)
  | [], n, count => (n, count, [])

/-- An integer. Leading zeros, fractions and exponents are refused. -/
def readNumber (cs : List Char) : Except String (Int × List Char) :=
  let (negative, digits) := match cs with
    | '-' :: cs => (true, cs)
    | cs => (false, cs)
  match readDigits digits 0 0 with
  | (_, 0, _) => .error "expected a value"
  | (n, count, rest) =>
    if 1 < count ∧ digits.head? = some '0' then .error "leading zero in a number"
    else match rest with
      | '.' :: _ | 'e' :: _ | 'E' :: _ => .error "only integers are allowed"
      | _ => .ok (if negative then -(n : Int) else n, rest)

mutual
/-- A value at the start of the text, and what follows it. `fuel` bounds the work: twice the length
of the text is enough. -/
def readValue : Nat → List Char → Except String (Json × List Char)
  | 0, _ => .error "text too deeply nested"
  | fuel + 1, cs =>
    match skipSpace cs with
    | 'n' :: 'u' :: 'l' :: 'l' :: cs => .ok (.null, cs)
    | 't' :: 'r' :: 'u' :: 'e' :: cs => .ok (.bool true, cs)
    | 'f' :: 'a' :: 'l' :: 's' :: 'e' :: cs => .ok (.bool false, cs)
    | '"' :: cs => do
      let (s, cs) ← readString [] cs
      return (.str s, cs)
    | '[' :: cs =>
      match skipSpace cs with
      | ']' :: cs => .ok (.arr [], cs)
      | cs => do
        let (items, cs) ← readItems fuel cs
        return (.arr items, cs)
    | '{' :: cs =>
      match skipSpace cs with
      | '}' :: cs => .ok (.obj [], cs)
      | cs => do
        let (fields, cs) ← readFields fuel cs
        return (.obj fields, cs)
    | cs => do
      let (n, cs) ← readNumber cs
      return (.num n, cs)
/-- The items of a nonempty array, up to and including its closing bracket. -/
def readItems : Nat → List Char → Except String (List Json × List Char)
  | 0, _ => .error "text too deeply nested"
  | fuel + 1, cs => do
    let (j, cs) ← readValue fuel cs
    match skipSpace cs with
    | ',' :: cs => do
      let (js, cs) ← readItems fuel cs
      return (j :: js, cs)
    | ']' :: cs => return ([j], cs)
    | _ => .error "expected , or ] in an array"
/-- The fields of a nonempty object, up to and including its closing brace. -/
def readFields : Nat → List Char → Except String (List (String × Json) × List Char)
  | 0, _ => .error "text too deeply nested"
  | fuel + 1, cs =>
    match skipSpace cs with
    | '"' :: cs => do
      let (k, cs) ← readString [] cs
      match skipSpace cs with
      | ':' :: cs => do
        let (v, cs) ← readValue fuel cs
        match skipSpace cs with
        | ',' :: cs => do
          let (fs, cs) ← readFields fuel cs
          return ((k, v) :: fs, cs)
        | '}' :: cs => return ([(k, v)], cs)
        | _ => .error "expected , or } in an object"
      | _ => .error "expected : after a field name"
    | _ => .error "expected a field name"
end

/-- Read a whole text as one value; anything but white space after it is an error. -/
def read (s : String) : Except String Json := do
  let cs := s.toList
  let (j, rest) ← readValue (2 * cs.length + 1) cs
  match skipSpace rest with
  | [] => return j
  | _ => .error "text after the value"

/-! ## Access -/

/-- The value of a field. -/
def field? (name : String) : Json → Option Json
  | .obj fields => (fields.find? (·.1 = name)).map (·.2)
  | _ => none

def bool? : Json → Option Bool
  | .bool b => some b
  | _ => none

def nat? : Json → Option Nat
  | .num (.ofNat n) => some n
  | _ => none

def int? : Json → Option Int
  | .num n => some n
  | _ => none

def str? : Json → Option String
  | .str s => some s
  | _ => none

def arr? : Json → Option (List Json)
  | .arr items => some items
  | _ => none

/-- Bytes: text when they are valid UTF-8, a list of numbers otherwise. -/
def ofBytes (b : ByteArray) : Json :=
  match String.fromUTF8? b with
  | some s => .str s
  | none => .arr (b.toList.map fun x => .num x.toNat)

def bytes? : Json → Option ByteArray
  | .str s => some s.toUTF8
  | .arr items => do
    let ns ← items.mapM fun j => do
      let n ← j.nat?
      if n < 256 then return UInt8.ofNat n else none
    return ⟨ns.toArray⟩
  | _ => none

/-! ## Bytes in hexadecimal digits, as test vectors have them -/

/-- Pairs of hexadecimal digits, as bytes. -/
def readHex : List Char → ByteArray → Option ByteArray
  | [], bytes => some bytes
  | [_], _ => none
  | a :: b :: cs, bytes => do
    let a ← hexValue? a
    let b ← hexValue? b
    readHex cs (bytes.push (UInt8.ofNat (a * 16 + b)))

/-- The bytes that a string of hexadecimal digits stands for, if it is one. -/
def bytesOfHex? (s : String) : Option ByteArray := readHex s.toList .empty

/-- What a string's first digits stand for: the whole bytes, and the value of a digit whose other one is still to come. -/
inductive Halfway where
  | bytes (whole : ByteArray)
  | digit (whole : ByteArray) (high : Nat)
  | wrong

def Halfway.and : Halfway → Char → Halfway
  | .bytes whole, c => match hexValue? c with
    | some n => .digit whole n
    | none => .wrong
  | .digit whole high, c => match hexValue? c with
    | some n => .bytes (whole.push (UInt8.ofNat (high * 16 + n)))
    | none => .wrong
  | .wrong, _ => .wrong

def Halfway.end? : Halfway → Option ByteArray
  | .bytes whole => some whole
  | _ => none

/-- What a string stands for from a place in it on, whose characters are no more than `n`. -/
def halfwayFrom (s : String) (p : s.Pos) (so : Halfway) : Nat → Halfway
  | 0 => so
  | n + 1 => if h : p = s.endPos then so else halfwayFrom s (p.next h) (so.and (p.get h)) n

/-- `bytesOfHex?` along the string itself. -/
def bytesOfHexInPlace? (s : String) : Option ByteArray := (halfwayFrom s s.startPos (.bytes .empty) s.length).end?

private theorem halfwayFrom_eq (s : String) : ∀ (n : Nat) (p : s.Pos) (so : Halfway) {before rest : String}, p.Splits before rest → rest.toList.length ≤ n →
    halfwayFrom s p so n = rest.toList.foldl Halfway.and so
  | 0, p, so, _, rest, _, hn => by
    rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp hn)]; rfl
  | n + 1, p, so, _, rest, h, hn => by
    unfold halfwayFrom
    split
    · next he => rw [h.eq_endPos_iff.mp he]; simp
    · next he =>
      obtain ⟨rest', rfl⟩ := h.exists_eq_singleton_append he
      rw [halfwayFrom_eq s n (p.next he) _ h.next (by simp at hn ⊢; omega)]; simp

private theorem wrong_stays : ∀ cs : List Char, cs.foldl Halfway.and .wrong = .wrong
  | [] => rfl
  | _ :: cs => wrong_stays cs

private theorem readHex_eq : ∀ (cs : List Char) (whole : ByteArray), (cs.foldl Halfway.and (.bytes whole)).end? = readHex cs whole
  | [], _ => rfl
  | [a], whole => by
    simp only [List.foldl_cons, List.foldl_nil, Halfway.and, readHex]
    cases hexValue? a <;> rfl
  | a :: b :: cs, whole => by
    simp only [List.foldl_cons, readHex]
    cases ha : hexValue? a with
    | none => simp only [Halfway.and, ha, wrong_stays]; rfl
    | some m => cases hb : hexValue? b with
      | none => simp only [Halfway.and, ha, hb, wrong_stays]; rfl
      | some n => simp only [Halfway.and, ha, hb, readHex_eq cs]; rfl

@[csimp] theorem bytesOfHex?_eq : @bytesOfHex? = @bytesOfHexInPlace? := by
  funext s
  rw [bytesOfHexInPlace?, halfwayFrom_eq s _ _ _ s.splits_startPos (Nat.le_of_eq String.length_toList), readHex_eq]; rfl

def hex? : Json → Option ByteArray
  | .str s => bytesOfHex? s
  | _ => none

/-- Bytes as hexadecimal digits. -/
def hexOf (b : ByteArray) : String := String.ofList (b.data.toList.flatMap fun x => [hexDigit (x.toNat / 16), hexDigit (x.toNat % 16)])

/-- The digits of `n` bytes from one on, behind a text. -/
def hexOnto (b : ByteArray) (i : Nat) : Nat → String → String
  | 0, s => s
  | n + 1, s => if h : i < b.size then hexOnto b (i + 1) n ((s.push (hexDigit (b[i].toNat / 16))).push (hexDigit (b[i].toNat % 16))) else s

def hexByLoop (b : ByteArray) : String := hexOnto b 0 b.size ""

private theorem hexOnto_eq (b : ByteArray) : ∀ (n i : Nat) (s : String), i + n = b.size →
    (hexOnto b i n s).toList = s.toList ++ (b.data.toList.drop i).flatMap fun x => [hexDigit (x.toNat / 16), hexDigit (x.toNat % 16)]
  | 0, i, s, h => by
    have : b.data.toList.length ≤ i := by rw [Array.length_toList]; show b.size ≤ i; omega
    rw [hexOnto, List.drop_eq_nil_of_le this]; simp
  | n + 1, i, s, h => by
    have hi : i < b.size := by omega
    have hl : i < b.data.toList.length := by rw [Array.length_toList]; exact hi
    rw [hexOnto, dite_eq_left hi, hexOnto_eq b n (i + 1) _ (by omega), List.drop_eq_getElem_cons hl, List.flatMap_cons]
    simp only [String.toList_push, List.append_assoc, List.cons_append, List.nil_append]
    rfl

@[csimp] theorem hexOf_eq : @hexOf = @hexByLoop := by
  funext b; apply String.toList_inj.mp
  rw [hexByLoop, hexOnto_eq b b.size 0 "" (by omega), hexOf]; simp

/-- Bytes as a string of hexadecimal digits. -/
def ofHex (b : ByteArray) : Json := .str (hexOf b)

/-! ## Fields -/

/-- The value of a field, by a function such as `str?`; what is wrong names the field. -/
def get {α : Type} (name : String) (as : Json → Option α) (j : Json) : Except String α :=
  match j.field? name with
  | none => .error s!"no `{name}`"
  | some v => match as v with
    | some a => .ok a
    | none => .error s!"`{name}` is not what it should be"

/-- The value of a field that can be left out, which then stands for `other`. One that is there has to be right. -/
def getD {α : Type} (name : String) (as : Json → Option α) (other : α) (j : Json) : Except String α :=
  match j.field? name with
  | none => .ok other
  | some _ => j.get name as

/-- An object that has no other fields than these, and none of them twice: one that nobody reads would say something in vain. -/
def only (names : List String) : Json → Except String Unit
  | .obj fields => match fields.find? fun field => !names.any (· = field.1) with
    | some (name, _) => .error s!"`{name}` is not known"
    | none => match names.find? fun name => 1 < fields.countP (·.1 = name) with
      | some name => .error s!"`{name}` is there twice"
      | none => .ok ()
  | _ => .error "not an object"

end Json
end Protocol
