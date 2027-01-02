import IsoC.Library.Print

/-!
# Formatted input

C23 7.23.6.3 and the functions that are equivalent to it, for bytes and for wide characters (C23 7.31.2.3). An input item is read character by character, as long as what there is can still become something that matches, and no character
is looked at that the item has no room or no use for: so a stream finds its end only where somebody has looked for more.
-/

namespace IsoC.Library

open Floating (Number)

/-- What is read: the character at each place, and whether it is an encoding error or a read error that ends it (C23 7.23.6.3p4/3). -/
structure Source where
  get : Nat → Option Nat
  hasError : Bool := false

/-- Where the directives are. -/
structure Scanned where
  place : Nat := 0
  arguments : List (Value × Ty)
  /-- How many items have been assigned, and whether a conversion has come to its end (C23 7.23.6.3p16). -/
  assigned : Nat := 0
  hasConverted : Bool := false
  isOver : Bool := false
  /-- Whether the last failure was one of the input. -/
  isInputFailure : Bool := false
  /-- Whether somebody has looked for a character where there is none any more. -/
  sawEnd : Bool := false
  /-- Places of the program that were written, by address and length (C23 7.23.6.8p2/3). -/
  writes : List (Nat × Nat) := []
  /-- Whether it is for a function of Annex K, and which of its runtime constraints is broken (C23 K.3.5.4.3p2). -/
  isBounded : Bool := false
  broken : Option String := none
  /-- How many directives there were so far, and behind how many of them a broken constraint is found already (C23 K.3.5.4.3p3/1). -/
  count : Nat := 0
  stopsBehind : Option Nat := none
deriving Inhabited

/-- What reads one piece after the other. -/
abbrev Scan := StateT Scanned Lib

/-! ## What matches

Each conversion has a machine: from what was read so far it goes on with a character, or that one doesn't belong to the item any more (C23 7.23.6.3p9/2). -/

/-- How far an integer is that `strtol` would read (C23 7.24.2.8p3). -/
inductive IntegerState where
  | start
  | signed
  /-- A zero, behind which a prefix can go on. -/
  | zero
  | prefixed (base : Nat)
  | digits (base : Nat)
deriving Repr, Inhabited

/-- Whether the characters up to here are an integer. -/
def IntegerState.isWhole : IntegerState → Bool
  | .zero | .digits _ => true
  | _ => false

/-- The next character of an integer in a base, or in that which its prefix says for the base 0 (C23 7.23.6.3p12/3, 7.23.6.3p12/5, 7.23.6.3p12/7, 7.23.6.3p12/9, 7.23.6.3p12/11, 7.23.6.3p12/13, 7.31.2.3p12/2, 7.31.2.3p12/4, 7.31.2.3p12/6,
7.31.2.3p12/8, 7.31.2.3p12/10, 7.31.2.3p12/12). -/
def IntegerState.next (base : Nat) (state : IntegerState) (c : Nat) : Option IntegerState :=
  let usual := if base = 0 then 10 else base
  let first : Option IntegerState := if c = 48 then some .zero else if isDigitOf usual c then some (.digits usual) else none
  match state with
  | .start => if c = 43 || c = 45 then some .signed else first
  | .signed => first
  | .zero =>
    if lowered c = 120 && (base = 0 || base = 16) then some (.prefixed 16)
    else if lowered c = 98 && (base = 0 || base = 2) then some (.prefixed 2)
    else let own := if base = 0 then 8 else base; if isDigitOf own c then some (.digits own) else none
  | .prefixed own | .digits own => if isDigitOf own c then some (.digits own) else none

/-- How far a number is that `strtod` would read (C23 7.24.2.6p3): `isHexadecimal`, and whether there is a digit already. -/
inductive FloatingState where
  | start
  | signed
  | zero
  | front (isHexadecimal hasDigit : Bool)
  /-- In a decimal-point character that is more than one code, what is left of it. -/
  | point (isHexadecimal hasDigit : Bool) (left : List Nat)
  | fraction (isHexadecimal hasDigit : Bool)
  | exponent
  | exponentSigned
  | exponentDigits
  /-- So many letters of `infinity`, and of `nan`. -/
  | infinity (count : Nat)
  | nan (count : Nat)
  | sequence
  | closed
deriving Repr, Inhabited

/-- Whether the characters up to here are a number. -/
def FloatingState.isWhole : FloatingState → Bool
  | .zero | .front _ true | .fraction _ true | .exponentDigits | .infinity 3 | .infinity 8 | .nan 3 | .closed => true
  | _ => false

/-- Whether nothing can follow any more, so that nobody looks for it. -/
def FloatingState.isFull : FloatingState → Bool
  | .infinity 8 | .closed => true
  | _ => false

/-- The next character of a floating-point number, an infinity or a NaN, with the decimal-point character of the locale (C23 7.23.6.3p12/15, 7.31.2.3p12/14). -/
def FloatingState.next (point : List Nat) (state : FloatingState) (c : Nat) : Option FloatingState :=
  let isLetter (word : String) (count : Nat) : Bool := (codes word)[count]? = some (lowered c)
  let atPoint (isHexadecimal hasDigit : Bool) : Option FloatingState := match point with
    | first :: rest => if c = first then some (if rest.isEmpty then .fraction isHexadecimal hasDigit else .point isHexadecimal hasDigit rest) else none
    | [] => none
  let digit (isHexadecimal : Bool) : Bool := isDigitOf (if isHexadecimal then 16 else 10) c
  let isExponent (isHexadecimal : Bool) : Bool := lowered c = if isHexadecimal then 112 else 101
  let first : Option FloatingState :=
    if c = 48 then some .zero else if digit false then some (.front false true) else if isLetter "infinity" 0 then some (.infinity 1) else if isLetter "nan" 0 then some (.nan 1) else atPoint false false
  match state with
  | .start => if c = 43 || c = 45 then some .signed else first
  | .signed => first
  | .zero => if lowered c = 120 then some (.front true false) else if digit false then some (.front false true) else if isExponent false then some .exponent else atPoint false true
  | .front isHexadecimal hasDigit =>
    if digit isHexadecimal then some (.front isHexadecimal true) else if hasDigit && isExponent isHexadecimal then some .exponent else atPoint isHexadecimal hasDigit
  | .point isHexadecimal hasDigit left => match left with
    | first :: rest => if c = first then some (if rest.isEmpty then .fraction isHexadecimal hasDigit else .point isHexadecimal hasDigit rest) else none
    | [] => none
  | .fraction isHexadecimal hasDigit => if digit isHexadecimal then some (.fraction isHexadecimal true) else if hasDigit && isExponent isHexadecimal then some .exponent else none
  | .exponent => if c = 43 || c = 45 then some .exponentSigned else if digit false then some .exponentDigits else none
  | .exponentSigned | .exponentDigits => if digit false then some .exponentDigits else none
  | .infinity count => if isLetter "infinity" count then some (.infinity (count + 1)) else none
  | .nan 3 => if c = 40 then some .sequence else none
  | .nan count => if isLetter "nan" count then some (.nan (count + 1)) else none
  | .sequence => if c = 41 then some .closed else if Locale.isAlnum c || c = 95 then some .sequence else none
  | .closed => none

/-- What `%p` writes: `(nil)`, or a number in hexadecimal (C23 7.23.6.3p12/39, 7.31.2.3p12/34). -/
inductive PointerState where
  | nil (count : Nat)
  | number (own : IntegerState)
deriving Repr, Inhabited

/-- Whether the characters up to here are a pointer. -/
def PointerState.isWhole : PointerState → Bool
  | .nil count => count = 5
  | .number own => own.isWhole

/-- What these characters are with one more, when it can come next. -/
def PointerState.next (state : PointerState) (c : Nat) : Option PointerState :=
  match state with
  | .nil count => if (codes "(nil)")[count]? = some c then some (.nil (count + 1)) else none
  | .number .start => if c = 40 then some (.nil 1) else (IntegerState.next 16 .start c).map .number
  | .number own => (own.next 16 c).map .number

/-- The characters of an item from a place on, at most so many (`limit`): where its machine has come to, and how long it is. Whether there was something to look for and nothing there, is remembered (C23 7.23.6.3p9/1, 7.23.6.3p9/3,
7.23.6.3p7/1, 7.23.6.3p15/1, 7.31.2.3p7/1, 7.31.2.3p15/1, 7.31.2.3p9/1 to 7.31.2.3p9/4, 7.23.6.3p9/2). -/
def readItem {State : Type} (source : Source) (next : State → Nat → Option State) (isFull : State → Bool) (first : State) (limit : Nat) : Scan (State × List Nat) := do
  let start := (← get).place
  let rec go : Nat → State → Nat → List Nat → State × List Nat × Bool
    | 0, state, _, found => (state, found, false)
    | fuel + 1, state, at_, found =>
      if isFull state then (state, found, false)
      else match source.get at_ with
        | none => (state, found, true)
        | some c => match next state c with
          | some state => go fuel state (at_ + 1) (c :: found)
          | none => (state, found, false)
  let (state, found, sawEnd) := go limit first start []
  modify fun own => { own with place := start + found.length, sawEnd := own.sawEnd || sawEnd }
  return (state, found.reverse)

/-- A conversion specification (C23 7.23.6.3p3/3 to 7.23.6.3p3/8, 7.31.2.3p3, 7.31.2.3p12/31). -/
structure Directive where
  isSuppressed : Bool := false
  width : Option Nat := none
  modifier : String := ""
  letter : Nat := 0
  /-- For `[`: the characters between the brackets, and whether it is for all others (C23 7.23.6.3p12/36). -/
  set : List Nat := []
  isOther : Bool := false
deriving Repr, Inhabited

/-- Whether a character is in the scanlist. What a `-` between two others is for, is up to the implementation: here, as with glibc, all from the one to the other one, where that isn't less, and otherwise itself (C23 7.23.6.3p12/38, 7.31.2.3p12/33). -/
def isInSet (hasRanges : Bool) (c : Nat) : (before : Option Nat) → List Nat → Bool
  | some a, 45 :: b :: rest => (if hasRanges && a ≤ b then a ≤ c && c ≤ b else c = 45 || c = b) || isInSet hasRanges c (some b) rest
  | _, a :: rest => a = c || isInSet hasRanges c (some a) rest
  | _, [] => false

/-- The set behind `[`, and what stands behind it (C23 7.23.6.3p12/35 to 7.23.6.3p12/37, 7.31.2.3p12/30, 7.31.2.3p12/32). -/
def setAt (codes : List Nat) : Option (Bool × List Nat × List Nat) :=
  let (isOther, rest) := match codes with | 94 :: rest => (true, rest) | rest => (false, rest)
  let (front, rest) := match rest with | 93 :: rest => ([93], rest) | rest => ([], rest)
  let own := rest.takeWhile (· ≠ 93)
  match rest.drop own.length with
  | 93 :: rest => some (isOther, front ++ own, rest)
  | _ => none

/-- The conversion specification behind a `%`, and what stands behind it (C23 7.23.6.3p3/4 to 7.23.6.3p3/8). A width is greater than zero (C23 7.31.2.3p3/3 to 7.31.2.3p3/7). -/
def directiveAt (codes : List Nat) : Option (Directive × List Nat) := do
  let (isSuppressed, rest) := match codes with | 42 :: rest => (true, rest) | rest => (false, rest)
  let (width, rest) := numberAt rest
  if width = some 0 then none
  let (modifier, rest) := modifierAt rest
  match rest with
  | 91 :: rest =>
    let (isOther, set, rest) ← setAt rest
    return ({ isSuppressed, width, modifier, letter := 91, set, isOther }, rest)
  | letter :: rest => return ({ isSuppressed, width, modifier, letter }, rest)
  | [] => none

/-! ## What becomes of it -/

/-- A directive ends everything (C23 7.23.6.3p4/2): a failure of the input, or one of what was read (C23 7.23.6.3p4/3). -/
def stopScan (isInput : Bool) : Scan Unit :=
  modify fun own => { own with isOver := true, isInputFailure := isInput }

/-- What a message says when a conversion has no argument. -/
def missingArgument : String := "an argument for input is a null pointer"

/-- The next argument, a pointer to an object of a type (C23 7.23.6.3p10/3, 7.23.6.3p12/1). None where a function of Annex K finds a null pointer (C23 7.23.6.3p2/2, 7.31.2.3p2/2, K.3.5.4.3p2/2, K.3.9.2.2p2/2, K.3.5.4.5p2/2, K.3.5.4.8p2/2,
K.3.9.2.5p2/2, K.3.9.2.14p2/2, K.3.5.4.10p2/2, K.3.5.4.12p2/2, K.3.5.4.15p2/2, K.3.9.2.7p2/2, K.3.9.2.10p2/2, K.3.9.2.12p2/2). -/
def target (here : String) (holds : Tags → Ty → Bool) (paragraph : Nat := 10) : Scan (Option (Pointer × Ty)) := do
  match (← get).arguments with
  | [] => undefined here 2
  | (value, .pointer to) :: rest =>
    -- C23 7.23.6.3p10/4, 7.23.6.3p12/43
    if !holds (← (types : Lib Types)).tags to.unqualified then undefined here paragraph
    modify fun own => { own with arguments := rest }
    let own ← (Argument.of value : Lib Pointer)
    if (← get).isBounded && (← (isNull own : Lib Bool)) then
      -- C23 K.3.5.4.3p2/2
      modify fun own => { own with isOver := true, broken := some missingArgument }
      return none
    return some (own, to)
  | _ => undefined here paragraph

/-- So many bytes of the program's have been written. -/
def wrote (pointer : Pointer) (length : Nat) : Scan Unit :=
  modify fun own => { own with writes := (pointer.address, length) :: own.writes }

/-- One assignment more (C23 7.23.6.3p16). -/
def countAssigned : Scan Unit := modify fun own => { own with assigned := own.assigned + 1 }

/-- The array for characters has room for so many elements, as the argument behind it says; without that it is a matching failure (C23 K.3.5.4.3p4/2 to K.3.5.4.3p4/4, K.3.5.4.3p5, K.3.9.2.2p4/2 to K.3.9.2.2p4/4, K.3.9.2.2p5). -/
def checkRoom (count : Nat) : Scan Unit := do
  if (← get).isBounded then
    match (← get).arguments with
    | (.integer n, _) :: rest =>
      modify fun own => { own with arguments := rest }
      if n < count && !(← get).isOver then stopScan false
    | _ => undefined "K.3.5.4.3" 4

/-- An integer goes to its object. Without a modifier this has the type that the conversion says, and with one it has the type of that or the other one with the same width (C23 7.23.6.3p11, 7.23.6.3p12/4, 7.23.6.3p12/6, 7.23.6.3p12/8,
7.23.6.3p12/10, 7.23.6.3p12/12, 7.23.6.3p12/14). A value that the object can't have is undefined (C23 7.23.6.3p10/4, 7.31.2.3p12/3, 7.31.2.3p12/5, 7.31.2.3p12/7, 7.31.2.3p12/9, 7.31.2.3p12/11, 7.31.2.3p12/13). -/
def assignInteger (here modifier : String) (type : IntegerType) (n : Int) : Scan Unit := do
  let types ← (types : Lib Types)
  let integers := types.profile.integers
  let isOf (tags : Tags) (to : Ty) (type : IntegerType) : Bool := tags.compatibleUnqualified to (.integer type)
  let ofWidth := modifier.startsWith "w" && !modifier.startsWith "wf"
  let wanted := (if ofWidth then (Headers.typesWithNames types.profile true).filter fun own => integers.width own = integers.width type else [type.toSigned]).flatMap fun own => [own, own.toUnsigned]
  let some (to, own) ← target here fun tags to => if modifier = "" then isOf tags to type else wanted.any (isOf tags to) | return
  let some object := types.tags.integer own | unsupported here 10
  if !integers.represents object n then undefined here 10
  (store to own (.integer n) : Lib Unit)
  wrote to (types.size own)
  countAssigned

/-- One conversion (C23 7.23.6.3p7 to 7.23.6.3p12, 7.31.2.3p7 to 7.31.2.3p12, 7.23.6.3p7/2, 7.23.6.3p11/18, 7.23.6.3p12/2, 7.23.6.3p12/25, 7.23.6.3p12/30, 7.23.6.3p12/41, 7.23.6.3p14, 7.31.2.3p7/2, 7.31.2.3p11/19, 7.31.2.3p14, 7.31.2.3p10/1
to 7.31.2.3p10/4, 7.31.2.3p12/1, 7.31.2.3p12/15 to 7.31.2.3p12/29, 7.31.2.3p12/35, 7.31.2.3p12/36, 7.31.2.3p12/44). -/
def scanOne (isWide : Bool) (source : Source) (isSpace : Nat → Bool) (own : Directive) : Scan Unit := do
  let here := if isWide then "7.31.2.3" else "7.23.6.3"
  let types ← (types : Lib Types)
  let profile := types.profile
  let locale ← (localeOf .ctype : Lib Locale)
  -- C23 7.23.6.3p14: these five, and no other ones.
  let letter := Char.ofNat (if "AEFGX".contains (Char.ofNat own.letter) then lowered own.letter else own.letter)
  let limit := own.width.getD (2 ^ 40)
  -- C23 7.23.6.3p8, 7.31.2.3p8
  let skip : Scan Unit := do let _ ← readItem source (fun () c => if isSpace c then some () else none) (fun _ => false) () (2 ^ 40)
  /- What was read of a number (C23 7.23.6.3p9/4, 7.23.6.3p10/1, 7.23.6.3p10/2): nothing, no number, or one. -/
  let finished (text : List Nat) (isWhole : Bool) (assign : Scan Unit) : Scan Unit := do
    if text.isEmpty then stopScan (source.get (← get).place).isNone
    else if !isWhole then stopScan false
    else
      modify fun own => { own with hasConverted := true }
      if !own.isSuppressed then assign
  let integer (base : Nat) (isSigned : Bool) : Scan Unit := do
    match integerOf profile own.modifier isSigned with
    | none => undefined here 11
    -- C23 7.23.6.3p16/2
    | some none => stopScan false
    | some (some type) =>
      skip
      let (state, text) ← readItem source (IntegerState.next base) (fun _ => false) .start limit
      finished text state.isWhole do
        let some (isNegative, n, _) := integerIn base text | unsupported here 12
        -- As `strtoul` says, a minus sign is for the unsigned type (C23 7.24.2.8p5/3).
        let value : Int := if isNegative then -(n : Int) else n
        assignInteger here own.modifier type (if !isSigned && isNegative && profile.integers.represents type n then value % 2 ^ profile.integers.width type else value)
  /- Characters for an array: `isString` where a null character is added (C23 7.23.6.3p12/19 to 7.23.6.3p12/24, 7.23.6.3p12/26 to 7.23.6.3p12/29, 7.23.6.3p12/31 to 7.23.6.3p12/34). -/
  let characters (holds : Nat → Bool) (limit : Nat) (isExact isString : Bool) : Scan Unit := do
    if own.modifier ≠ "" && own.modifier ≠ "l" then undefined here 11
    let ((), text) ← readItem source (fun () c => if holds c then some () else none) (fun _ => false) () limit
    finished text (!isExact || text.length = limit) do
      let more := if isString then 1 else 0
      if own.modifier = "l" then
        let units ← if isWide then pure text
          else match decodeAll locale (text.map UInt8.ofNat) with
            | some units => pure units
            -- C23 7.23.6.3p12/21, 7.23.6.3p12/27, 7.23.6.3p12/32
            | none => undefined here 12
        let some (to, _) ← target here fun tags to => tags.compatibleUnqualified to (.integer profile.integers.wideCharacters) | return
        checkRoom (units.length + more)
        if (← get).isOver then return
        (writeWide to ((units ++ List.replicate more 0).map Int.ofNat) : Lib Unit)
        wrote to ((units.length + more) * types.size (.integer profile.integers.wideCharacters))
      else
        let some bytes := (if isWide then (text.mapM locale.encode).map (·.flatten) else some (text.map UInt8.ofNat)) | do fail "EILSEQ"; return ← stopScan true
        let some (to, _) ← target here fun _ to => to.isCharacter || to.isVoid | return
        checkRoom (bytes.length + more)
        if (← get).isOver then return
        (writeCharacters to (bytes ++ List.replicate more 0) : Lib Unit)
        wrote to (bytes.length + more)
      countAssigned
  match letter with
  | '%' =>
    -- C23 7.23.6.3p12/48, 7.23.6.3p12/49, 7.31.2.3p12/45
    if own.isSuppressed || own.width.isSome || own.modifier ≠ "" then undefined here 12
    skip
    let ((), text) ← readItem source (fun () c => if c = 37 then some () else none) (fun _ => false) () 1
    if text.isEmpty then stopScan (source.get (← get).place).isNone
  | 'd' => integer 10 true
  | 'i' => integer 0 true
  | 'b' => integer 2 false
  | 'o' => integer 8 false
  | 'u' => integer 10 false
  | 'x' => integer 16 false
  | 'a' | 'e' | 'f' | 'g' =>
    -- C23 7.23.6.3p12/16
    let some type := (if own.modifier = "" then some FloatingType.float else floatingTypeOf own.modifier) | undefined here 11
    skip
    let point ← (pointOf isWide : Lib (List Nat))
    let (state, text) ← readItem source (FloatingState.next point) FloatingState.isFull .start limit
    finished text state.isWhole do
      let some (isNegative, resembled, _) := floatingIn text point | unsupported here 12
      let (x, flags) := numberOf (profile.format type) (← (modeFor type.isDecimal : Lib _)) isNegative resembled
      (raise flags : Lib Unit)
      let some (to, own) ← target here fun _ to => to = .floating type | return
      (store to own (.floating x) : Lib Unit)
      wrote to (types.size own)
      countAssigned
  -- C23 7.23.6.3p12/17: exactly so many.
  | 'c' => characters (fun _ => true) (own.width.getD 1) true false
  | 's' => skip; characters (fun c => !isSpace c) limit false true
  | '[' => characters (fun c => isInSet profile.library.hasRanges c none own.set != own.isOther) limit false true
  | 'p' =>
    if own.modifier ≠ "" then undefined here 11
    skip
    let (state, text) ← readItem source PointerState.next (fun _ => false) (.number .start) limit
    finished text state.isWhole do
      let address := match state with | .nil _ => profile.storage.null | .number _ => ((integerIn 16 text).map (·.2.1)).getD 0
      -- C23 7.23.6.3p12/40
      let some (to, own) ← target here (fun _ to => match to with | .pointer to => to.unqualified.isVoid | _ => false) | return
      -- It has to be one that this program has written before (C23 7.23.6.3p12/42, 7.31.2.3p12/37).
      let some pointer := (← (data : Lib Data)).shown.find? (·.address = address) | undefined here 12
      (store to own (if address = profile.storage.null then nullPointer profile else .pointer pointer) : Lib Unit)
      wrote to (types.size own)
      countAssigned
  | 'n' =>
    -- C23 7.23.6.3p12/43 to 7.23.6.3p12/47, 7.31.2.3p12/38 to 7.31.2.3p12/43
    if own.isSuppressed || own.width.isSome then undefined here 12
    match integerOf profile own.modifier true with
    | none => undefined here 11
    | some none => stopScan false
    | some (some type) =>
      let some (to, own) ← target here (fun tags to => tags.compatibleUnqualified to (.integer type)) 12 | return
      let n : Int := (← get).place
      if !profile.integers.represents type n then undefined here 10
      (store to own (.integer n) : Lib Unit)
      wrote to (types.size own)
  -- C23 7.23.6.3p13, 7.31.2.3p13
  | _ => undefined here 13

/-- A whole format, one directive after the other (C23 7.23.6.3p3/2, 7.23.6.3p4/1, 7.31.2.3p3/1, 7.31.2.3p4/1 to 7.31.2.3p4/3, 7.23.6.3p2/3, 7.23.6.3p3/3, 7.23.6.3p5/1, 7.23.6.3p5/2, 7.23.6.3p6/1 to 7.23.6.3p6/3, 7.31.2.3p2/3, 7.31.2.3p3/2,
7.31.2.3p5/1, 7.31.2.3p5/2, 7.31.2.3p6/1 to 7.31.2.3p6/3). -/
def scanAll (isWide : Bool) (source : Source) (isSpace : Nat → Bool) : (fuel : Nat) → List Nat → Scan Unit
  | 0, _ => pure ()
  | _, [] => pure ()
  | fuel + 1, c :: rest => do
    if (← get).isOver then return
    if (← get).stopsBehind = some (← get).count then return ← modify fun own => { own with isOver := true, broken := some missingArgument }
    modify fun own => { own with count := own.count + 1 }
    if c = 37 then
      let some (own, rest) := directiveAt rest | undefined (if isWide then "7.31.2.3" else "7.23.6.3") 13
      scanOne isWide source isSpace own
      scanAll isWide source isSpace fuel rest
    else if isSpace c then
      -- C23 7.23.6.3p5, 7.31.2.3p5
      let _ ← readItem source (fun () c => if isSpace c then some () else none) (fun _ => false) () (2 ^ 40)
      scanAll isWide source isSpace fuel (rest.dropWhile isSpace)
    else
      -- C23 7.31.1p6/2
      if isWide && !(← (isCharacter c : Lib Bool)) then
        if (← ask "7.31.1" 6 2) = 1 then
          (fail "EILSEQ" : Lib Unit)
          return ← stopScan true
      -- C23 7.23.6.3p6, 7.31.2.3p6
      let ((), text) ← readItem source (fun () other => if other = c then some () else none) (fun _ => false) () 1
      if text.isEmpty then stopScan (source.get (← get).place).isNone else scanAll isWide source isSpace fuel rest

/-- What a format does with an input: how many characters it has taken, and the result (C23 7.23.6.5p3/1, 7.23.6.5p3/2, 7.23.6.8p3/1, 7.23.6.8p3/2, 7.31.2.3p16/2, 7.31.2.5p3/1, 7.31.2.5p3/2, K.3.5.4.3p3, K.3.9.2.2p3, K.3.5.4.5p3,
K.3.5.4.8p3, K.3.9.2.5p3, K.3.9.2.14p3, K.3.5.4.10p3, K.3.5.4.12p3, K.3.5.4.15p3, K.3.9.2.7p3, K.3.9.2.10p3, K.3.9.2.12p3). -/
def scanned (isWide : Bool) (source : Source) (format : Pointer) (arguments : List (Value × Ty)) (isBounded : Bool := false) : Lib (Scanned × Int) := do
  let locale ← localeOf .ctype
  let text ← if isWide then do pure ((← wideStringAt format).map codeOf) else formatAt format "7.23.6.3"
  -- C23 7.1.1p5/3, 7.1.1p5/4
  let isSpace (c : Nat) : Bool := (isWide || c < 128) && locale.isOf "space" c
  let before ← get
  let run (stopsBehind : Option Nat) : Lib Scanned := return (← (scanAll isWide source isSpace (text.length + 1) text).run { arguments, isBounded, stopsBehind }).2
  let own ← run none
  let own ← if own.broken.isNone then pure own else do
    -- How much has been read until a broken constraint is found, nobody knows (C23 K.3.5.4.3p3/1, K.3.9.2.2p3/1).
    let some count := (List.range (own.count + 1))[← ask "K.3.5.4.3" 3 (own.count + 1)]? | pure own
    if count = own.count then pure own else do set before; run (some count)
  -- C23 J.2p1/170: more items than `int` can say.
  if 2 ^ 31 ≤ own.assigned then undefined (if isWide then "7.31.2.3" else "7.23.6.3") 16
  -- C23 7.23.6.3p16/1, 7.31.2.3p16/1
  return (own, if own.isOver && own.isInputFailure && !own.hasConverted then -1 else own.assigned)

/-! ## The functions -/

/-- From a stream (C23 7.23.6.3). What was read is gone, and its end is known where something was looked for there. The second result is a runtime constraint that is broken (C23 7.23.6.3p2/1). -/
def scanStream (isBounded : Bool) (stream format : Pointer) (arguments : List (Value × Ty)) : Lib (Int × Option String) := do
  let number ← streamOf stream
  orient number .byte
  let own ← readable number
  let (bytes, isCut) ← toRead own.file
  let pushed := own.pushed
  let source : Source := { hasError := isCut, get := fun at_ => if own.isAtEnd then none else if at_ < pushed.length then pushed[at_]? else (bytes[own.position + (at_ - pushed.length)]?).map (·.toNat) }
  let (result, n) ← scanned false source format arguments isBounded
  let isEnd := result.sawEnd
  modifyStream number fun own =>
    { own with pushed := pushed.drop result.place, position := own.position + (result.place - pushed.length), isAtEnd := own.isAtEnd || (isEnd && !isCut), hasError := own.hasError || (isEnd && isCut), wrote := if isEnd then none else some false }
  return (n, result.broken)

/-- Reads from a stream. -/
def scanFrom (stream format : Pointer) (arguments : List (Value × Ty)) : Lib Int := return (← scanStream false stream format arguments).1

/-- The wide characters that a stream gives from where it is, with the number of bytes that each takes. -/
def wideSource (bytes : Array UInt8) (locale : Locale) (start : Nat) : Array (Nat × Nat) × Bool :=
  let rec go : Nat → Nat → Array (Nat × Nat) → Array (Nat × Nat) × Bool
    | 0, _, found => (found, false)
    | fuel + 1, at_, found =>
      if bytes.size ≤ at_ then (found, false)
      else match locale.decode (bytes.extract at_ (at_ + locale.longest)).toList with
        | .complete wide length => go fuel (at_ + length) (found.push (wide, length))
        | _ => (found, true)
  go (bytes.size + 1) start #[]

/-- C23 7.31.2.3, 7.31.2.3p2/1 -/
def scanWideStream (isBounded : Bool) (stream format : Pointer) (arguments : List (Value × Ty)) : Lib (Int × Option String) := do
  let number ← streamOf stream
  orient number .wide
  let own ← readable number
  let (bytes, isCut) ← toRead own.file
  let (units, isWrong) := wideSource bytes (← encodingOfStream number) own.position
  let hasError := isWrong || isCut
  let pushed := own.pushed
  let source : Source := { get := fun at_ => if own.isAtEnd then none else if at_ < pushed.length then pushed[at_]? else (units[at_ - pushed.length]?).map (·.1), hasError }
  let (result, n) ← scanned true source format arguments isBounded
  let taken := result.place - pushed.length
  let length := (units.extract 0 taken).foldl (fun n (_, length) => n + length) 0
  let isEnd := result.sawEnd
  if isEnd && isWrong then fail "EILSEQ"
  modifyStream number fun own =>
    { own with pushed := pushed.drop result.place, position := own.position + length, isAtEnd := own.isAtEnd || (isEnd && !hasError), hasError := own.hasError || (isEnd && hasError)
               wrote := if isEnd then none else some false }
  return (n, result.broken)

/-- Reads wide characters from a stream. -/
def scanWideFrom (stream format : Pointer) (arguments : List (Value × Ty)) : Lib Int := return (← scanWideStream false stream format arguments).1

/-- C23 7.23.6.8, 7.23.6.8p2/1, 7.23.6.8p2/2 -/
def scanText (isBounded : Bool) (s format : Pointer) (arguments : List (Value × Ty)) : Lib (Int × Option String) := do
  let text := (← stringAt s).toArray
  let (result, n) ← scanned false { get := fun at_ => (text[at_]?).map (·.toNat) } format arguments isBounded
  -- C23 7.23.6.8p2/3
  if result.writes.any fun (start, length) => start < s.address + text.size + 1 && s.address < start + length then undefined "7.23.6.8" 2
  return (n, result.broken)

/-- Reads from a string. -/
def scanString (s format : Pointer) (arguments : List (Value × Ty)) : Lib Int := return (← scanText false s format arguments).1

/-- C23 7.31.2.5, 7.31.2.5p2/1, 7.31.2.5p2/2 -/
def scanWideText (isBounded : Bool) (s format : Pointer) (arguments : List (Value × Ty)) : Lib (Int × Option String) := do
  let text := (← wideStringAt s).toArray
  let size := (← types).size (← wideType)
  let (result, n) ← scanned true { get := fun at_ => (text[at_]?).map codeOf } format arguments isBounded
  -- C23 7.31.1p7
  if result.writes.any fun (start, length) => start < s.address + (text.size + 1) * size && s.address < start + length then undefined "7.31.1" 7
  return (n, result.broken)

/-- Reads from a wide string. -/
def scanWideString (s format : Pointer) (arguments : List (Value × Ty)) : Lib Int := return (← scanWideText false s format arguments).1

/-- C23 7.23.6.3 -/
def fscanf (stream format : Pointer) (rest : Rest) : Lib Int := scanFrom stream format rest.arguments
/-- C23 7.23.6.5, 7.23.6.5p2 -/
def scanf (format : Pointer) (rest : Rest) : Lib Int := do scanFrom (← standard 0) format rest.arguments
/-- C23 7.23.6.8 -/
def sscanf (s format : Pointer) (rest : Rest) : Lib Int := scanString s format rest.arguments
/-- C23 7.23.6.10, 7.23.6.10p2/1, 7.23.6.10p2/2, 7.23.6.10p3/1, 7.23.6.10p3/2 -/
def vfscanf (stream format ap : Pointer) : Lib Int := withList ap (scanFrom stream format)
/-- C23 7.23.6.12, 7.23.6.12p2/1, 7.23.6.12p2/2, 7.23.6.12p3/1, 7.23.6.12p3/2 -/
def vscanf (format ap : Pointer) : Lib Int := do withList ap (scanFrom (← standard 0) format)
/-- C23 7.23.6.15, 7.23.6.15p2/1, 7.23.6.15p2/2, 7.23.6.15p3/1, 7.23.6.15p3/2 -/
def vsscanf (s format ap : Pointer) : Lib Int := withList ap (scanString s format)
/-- C23 7.31.2.3 -/
def fwscanf (stream format : Pointer) (rest : Rest) : Lib Int := scanWideFrom stream format rest.arguments
/-- C23 7.31.2.13, 7.31.2.13p2, 7.31.2.13p3/1, 7.31.2.13p3/2 -/
def wscanf (format : Pointer) (rest : Rest) : Lib Int := do scanWideFrom (← standard 0) format rest.arguments
/-- C23 7.31.2.5 -/
def swscanf (s format : Pointer) (rest : Rest) : Lib Int := scanWideString s format rest.arguments
/-- C23 7.31.2.7, 7.31.2.7p2/1, 7.31.2.7p2/2, 7.31.2.7p3/1, 7.31.2.7p3/2 -/
def vfwscanf (stream format ap : Pointer) : Lib Int := withList ap (scanWideFrom stream format)
/-- C23 7.31.2.11, 7.31.2.11p2/1, 7.31.2.11p2/2, 7.31.2.11p3/1, 7.31.2.11p3/2 -/
def vwscanf (format ap : Pointer) : Lib Int := do withList ap (scanWideFrom (← standard 0) format)
/-- C23 7.31.2.9, 7.31.2.9p2/1, 7.31.2.9p2/2, 7.31.2.9p3/1, 7.31.2.9p3/2 -/
def vswscanf (s format ap : Pointer) : Lib Int := withList ap (scanWideString s format)

/-- The functions that read by a format, by their names (C23 7.23.6, 7.31.2). -/
def scanEntries : List Entry :=
  [entry "fscanf" fscanf, entry "scanf" scanf, entry "sscanf" sscanf, entry "vfscanf" vfscanf, entry "vscanf" vscanf, entry "vsscanf" vsscanf, entry "fwscanf" fwscanf, entry "wscanf" wscanf, entry "swscanf" swscanf,
    entry "vfwscanf" vfwscanf, entry "vwscanf" vwscanf, entry "vswscanf" vswscanf]

end IsoC.Library
