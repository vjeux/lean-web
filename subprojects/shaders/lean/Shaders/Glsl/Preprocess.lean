import Shaders.Glsl.Words

/-!
# The preprocessor

Directives and macros (GLSL ES 3.00 §3.4 and §3.5). Where the text takes them over from C++, it's the clause [cpp] of ISO C++ that says what they do. The units are those of GLSL ES 3.00.
-/

namespace Shaders.Glsl

/-- A macro; one that is called with arguments has parameters, also if there are none between the parentheses. -/
structure Macro where
  parameters : Option (List String)
  body : List Piece
deriving Repr, Inhabited

/-- What a directive asks of an extension [3.5/91, 92]. -/
inductive Behavior where
  | require
  | enable
  | warn
  | disable
deriving DecidableEq, Repr, Inhabited

/-- What the preprocessor knows. -/
structure Setting where
  version : Version
  /-- The extensions that the compiler has, each with the behavior that holds for it: at first none is in force [3.5/108 to 110]. -/
  extensions : List (String × Behavior)
  macros : List (String × Macro) := []
  /-- What `#line` has added to the lines of one string, and to the numbers of strings. -/
  lineShift : Int := 0
  shiftedFile : Int := 0
  fileShift : Int := 0
  /-- The groups of `#if` that are open: whether one of each has been taken, whether this one is, and whether its `#else` was there. -/
  groups : List (Bool × Bool × Bool) := []
  /-- Whether `#pragma STDGL invariant(all)` was there, and where. -/
  allInvariant : Option Place := none
  warnings : List Wrong := []
deriving Repr, Inhabited

namespace Setting

/-- Whether the lines here count. -/
def isTaken (s : Setting) : Bool := s.groups.all (·.2.1)

/-- The line and the string that a place is after all `#line` [3.5/122, 123]. -/
def placeOf (s : Setting) (p : Place) : Place :=
  { line := if p.file = s.shiftedFile then p.line + s.lineShift else p.line, file := p.file + s.fileShift }

/-- The macros that are there by themselves [3.5/18 to 24]. -/
def predefined : List String := ["__LINE__", "__FILE__", "__VERSION__", "GL_ES"]

/-- Whether a name is that of a macro. Each extension that the compiler has is one [3.5/115, 116; 12.38/8]. -/
def isDefined (s : Setting) (name : String) : Bool :=
  predefined.contains name || (s.extensions.lookup name).isSome || (s.macros.lookup name).isSome

end Setting

/-- An integer as tokens. -/
private def ofInt (n : Int) (p : Piece) : List Piece :=
  let number : Piece := { p with kind := .number, text := toString n.natAbs }
  if n < 0 then [{ p with kind := .sign, text := "-" }, { number with isApart := false }] else [number]

/-- The arguments of a macro behind its `(`: each is the tokens up to a comma outside of any parentheses, and the last one ends with the `)`, which comes back with what is behind it. A newline is
white space there (ISO C++, [cpp.replace]). -/
private def argumentsOf (place : Place) : (depth : Nat) → (isApart : Bool) → List Piece → (own : List Piece) → (done : List (List Piece)) → Checked (List (List Piece) × Piece × List Piece)
  -- The end of the text, or a directive, whose effect there is undefined [3.5/124; 12.37/7].
  | _, _, [], _, _ => wrong "the arguments of a macro have no end" place
  | depth, isApart, p :: rest, own, done =>
    let p' := { p with isApart := p.isApart || isApart }
    match p.kind, p.text with
    | .newline, _ => argumentsOf place depth true rest own done
    | .sign, "(" => argumentsOf place (depth + 1) false rest (p' :: own) done
    | .sign, ")" => match depth with
      | 0 => .ok ((own.reverse :: done).reverse, p, rest)
      | depth + 1 => argumentsOf place depth false rest (p' :: own) done
    | .sign, "," => if depth = 0 then argumentsOf place depth false rest [] (own.reverse :: done) else argumentsOf place depth false rest (p' :: own) done
    | _, _ => argumentsOf place depth false rest (p' :: own) done

/-- Put in what macros stand for (ISO C++, [cpp.replace], [cpp.subst], [cpp.rescan]): what comes out of one is looked at again together with what follows, and a name is not put in for a macro that it came
from. `fuel` is how many tokens are looked at, at most. [3.5/56; 12.37/4] -/
def expand (s : Setting) : (fuel : Nat) → List Piece → (done : List Piece) → Checked (List Piece)
  | 0, rest, _ => wrong "limit: tokens of macros" ((rest.head?.map (·.place)).getD default)
  | _, [], done => .ok done.reverse
  | fuel + 1, p :: rest, done =>
    let keep := expand s fuel rest (p :: done)
    if p.kind ≠ .name ∨ p.hidden.contains p.text then keep
    else match p.text with
    -- One more than the newlines in front of it in its string [3.5/20], the number of that string [3.5/21], and the version [3.5/22, 23].
    | "__LINE__" => expand s fuel rest ((ofInt (s.placeOf p.place).line p).reverse ++ done)
    | "__FILE__" => expand s fuel rest ((ofInt (s.placeOf p.place).file p).reverse ++ done)
    | "__VERSION__" => expand s fuel rest ((ofInt (match s.version with | .es100 => 100 | .es300 => 300) p).reverse ++ done)
    -- It is 1 [3.5/24].
    | "GL_ES" => expand s fuel rest ((ofInt 1 p).reverse ++ done)
    | name =>
      if (s.extensions.lookup name).isSome then expand s fuel rest ((ofInt 1 p).reverse ++ done)
      else match s.macros.lookup name with
      | none => keep
      | some m =>
        let put (hidden : List String) (all : List Piece) : List Piece := match all.map fun q => { q with hidden := (hidden ++ q.hidden).eraseDups } with
          | first :: others => { first with isApart := p.isApart } :: others
          | [] => []
        -- The tokens of a macro are where it is used, and if it has arguments, where these end.
        let bodyAt (place : Place) : List Piece := m.body.map fun q => { q with place }
        match m.parameters with
        | none => expand s fuel (put (name :: p.hidden) (bodyAt p.place) ++ rest) done
        | some parameters => match rest.dropWhile (·.kind = .newline) with
          | { kind := .sign, text := "(", .. } :: behind => do
            let (arguments, last, rest) ← argumentsOf p.place 0 false behind [] []
            -- No argument and an empty one look the same.
            let arguments := if parameters.isEmpty ∧ arguments = [[]] then [] else arguments
            if arguments.length ≠ parameters.length then wrong s!"{name} takes {parameters.length} arguments" p.place
            let values ← arguments.mapM fun a => expand s fuel a []
            let body := (bodyAt last.place).flatMap fun q => match q.kind, (parameters.zip values).lookup q.text with
              | .name, some (first :: others) => { first with isApart := q.isApart } :: others
              | .name, some [] => []
              | _, _ => [q]
            expand s fuel (put (name :: p.hidden.filter last.hidden.contains) body ++ rest) done
          | _ => keep

/-! ## Expressions of `#if` -/

/-- A pp-constant-expression [3.5/33, 38]. -/
inductive Condition where
  | number (is : Int) (isUnsigned : Bool)
  /-- A name that no macro has, which is an error where somebody asks for its value [3.5/34, 35, 63; 10.1/7]. -/
  | unknown (name : String) (place : Place)
  | unary (operator : String) (of : Condition)
  | binary (operator : String) (left right : Condition) (place : Place)
deriving Repr, Inhabited

/-- The operators with two operands, those first that bind least [3.5/40 to 53]. All of them go from left to right. -/
def levels : List (List String) :=
  [["||"], ["&&"], ["|"], ["^"], ["&"], ["==", "!="], ["<", ">", "<=", ">="], ["<<", ">>"], ["+", "-"], ["*", "/", "%"]]

mutual
/-- Read an expression of these levels. `place` is that of the directive. [3.5/37] -/
def readCondition (place : Place) : (fuel : Nat) → List (List String) → List Piece → Checked (Condition × List Piece)
  | 0, _, _ => wrong "limit: an expression" place
  | fuel + 1, operators :: higher, all => do
    let (left, rest) ← readCondition place fuel higher all
    readMore place fuel operators higher left rest
  | fuel + 1, [], all => match all with
    | [] => wrong "an expression has no end" place
    | p :: rest => match p.kind, p.text with
      | .sign, "(" => do
        let (inner, rest) ← readCondition place fuel levels rest
        match rest with
        | { kind := .sign, text := ")", .. } :: rest => return (inner, rest)
        | _ => wrong "a parenthesis has no end" p.place
      | .sign, text =>
        if text ∈ ["+", "-", "~", "!"] then do
          let (inner, rest) ← readCondition place fuel [] rest
          return (.unary text inner, rest)
        else wrong s!"{text} in an expression" p.place
      | .name, name => .ok (.unknown name p.place, rest)
      -- Only integers are there, no other numbers [3.5/38] and no characters [3.5/36].
      | .number, text => match integerConstant text with
        | some (n, isUnsigned) => if n ≥ 2 ^ 32 then wrong s!"{text} needs more than 32 bits" p.place else .ok (.number (if isUnsigned ∨ n < 2 ^ 31 then n else n - 2 ^ 32) isUnsigned, rest)
        | none => wrong s!"{text} is no integer" p.place
      | _, text => wrong s!"{text} in an expression" p.place

/-- What goes on behind an operand. -/
def readMore (place : Place) : (fuel : Nat) → List String → List (List String) → Condition → List Piece → Checked (Condition × List Piece)
  | 0, _, _, _, _ => wrong "limit: an expression" place
  | fuel + 1, operators, higher, left, all => match all with
    | p :: rest =>
      if p.kind = .sign ∧ operators.contains p.text then do
        let (right, rest) ← readCondition place fuel higher rest
        readMore place fuel operators higher (.binary p.text left right p.place) rest
      else .ok (left, all)
    | [] => .ok (left, [])
end

/-- An integer as one of 32 bits, which are the least that ISO C++, [cpp.cond], asks for. -/
private def wrapped (n : Int) (isUnsigned : Bool) : Int :=
  let m := n % 2 ^ 32
  if isUnsigned ∨ m < 2 ^ 31 then m else m - 2 ^ 32

/-- The value of an expression, and whether it's unsigned. What is true is 1 and what is false 0 [3.5/60, 61], and any number but 0 is true [3.5/62]. [3.5/57] -/
def Condition.value : Condition → Checked (Int × Bool)
  | number n isUnsigned => .ok (n, isUnsigned)
  | unknown name place => wrong s!"{name} is no macro" place
  | unary operator of => do
    let (n, isUnsigned) ← of.value
    return match operator with
      | "-" => (wrapped (-n) isUnsigned, isUnsigned)
      | "~" => (wrapped (-n - 1) isUnsigned, isUnsigned)
      | "!" => (if n = 0 then 1 else 0, false)
      | _ => (n, isUnsigned)
  | binary operator left right place => do
    let truth (b : Bool) : Int × Bool := (if b then 1 else 0, false)
    let (a, isFirst) ← left.value
    -- The second operand is only asked for where the first one leaves it open [3.5/58, 59], and then any name may stand in it [3.5/63].
    if operator = "&&" ∧ a = 0 then return truth false
    if operator = "||" ∧ a ≠ 0 then return truth true
    let (b, isSecond) ← right.value
    let isUnsigned := isFirst || isSecond
    let (x, y) := (wrapped a isUnsigned, wrapped b isUnsigned)
    let of (n : Int) : Int × Bool := (wrapped n isUnsigned, isUnsigned)
    match operator with
    | "+" => return of (x + y)
    | "-" => return of (x - y)
    | "*" => return of (x * y)
    | "/" => if y = 0 then wrong "a division by zero" place else return of (x.tdiv y)
    | "%" => if y = 0 then wrong "a division by zero" place else return of (x.tmod y)
    | "<<" | ">>" =>
      -- ISO C++, [expr.shift], has no result for others.
      if b < 0 ∨ b ≥ 32 then wrong s!"a shift by {b} bits" place
      else return (wrapped (if operator = "<<" then a * 2 ^ b.toNat else a >>> b.toNat) isFirst, isFirst)
    | "<" => return truth (x < y)
    | ">" => return truth (x > y)
    | "<=" => return truth (x ≤ y)
    | ">=" => return truth (x ≥ y)
    | "==" => return truth (x = y)
    | "!=" => return truth (x ≠ y)
    | "&&" | "||" => return truth (b ≠ 0)
    | _ =>
      let (m, n) := ((x % 2 ^ 32).toNat, (y % 2 ^ 32).toNat)
      return of (match operator with | "&" => (m &&& n : Nat) | "|" => (m ||| n : Nat) | _ => (m ^^^ n : Nat))

/-- `defined name` and `defined ( name )` as 1 or 0 [3.5/9, 54, 55], before macros are put in. -/
private def withoutDefined (s : Setting) : List Piece → Checked (List Piece)
  | [] => .ok []
  | p :: rest => if p.kind = .name ∧ p.text = "defined" then
      let is (name : String) : Piece := { p with kind := .number, text := if s.isDefined name then "1" else "0" }
      match rest with
      | { kind := .name, text := name, .. } :: rest => do return is name :: (← withoutDefined s rest)
      | { kind := .sign, text := "(", .. } :: { kind := .name, text := name, .. } :: { kind := .sign, text := ")", .. } :: rest => do return is name :: (← withoutDefined s rest)
      | _ => wrong "defined without a name" p.place
    else do return p :: (← withoutDefined s rest)

/-- How many tokens a shader can have, with those of its macros. -/
def mostTokens : Nat := 10000000

/-- The expressions behind a directive, one behind the other. -/
private def conditions (s : Setting) (place : Place) (most : Nat) (line : List Piece) : Checked (List Int) := do
  let all ← expand s mostTokens (← withoutDefined s line) []
  let rec go : Nat → List Piece → Checked (List Int)
    | _, [] => .ok []
    | 0, p :: _ => wrong s!"{p.text} is too much" p.place
    | most + 1, all => do
      let (c, rest) ← readCondition place (16 * (all.length + 2)) levels all
      return (← c.value).1 :: (← go most rest)
  let found ← go most all
  if found.isEmpty then wrong "no expression" place else return found

/-! ## Directives -/

/-- Whether a name can be given to a macro or taken from it: none that begins with `GL_` [3.5/28], none that is there by itself [3.5/29], no longer one than 1024 letters [3.5/30, 31; 10.1/8], and not
`defined` (ISO C++, [cpp.predefined]). Two underscores are allowed [3.5/26, 27]. -/
private def checkName (s : Setting) (name : String) (place : Place) : Checked Unit :=
  if Setting.predefined.contains name ∨ (s.extensions.lookup name).isSome then wrong s!"{name} is a macro of the language" place
  else if name.startsWith "GL_" ∨ name = "defined" then wrong s!"{name} is reserved" place
  else if name.length > mostLetters then wrong "the name of a macro is too long" place
  else .ok ()

/-- The names between the parentheses of a macro, and what is behind them. -/
private def parametersOf (place : Place) : List Piece → (done : List String) → Checked (List String × List Piece)
  | { kind := .name, text := name, .. } :: { kind := .sign, text := ",", .. } :: rest, done => if done.contains name then wrong s!"{name} is there twice" place else parametersOf place rest (name :: done)
  | { kind := .name, text := name, .. } :: { kind := .sign, text := ")", .. } :: rest, done => if done.contains name then wrong s!"{name} is there twice" place else .ok ((name :: done).reverse, rest)
  | { kind := .sign, text := ")", .. } :: rest, [] => .ok ([], rest)
  | _, _ => wrong "the parameters of a macro" place

/-- `#define` [3.5/17]. The same macro may be defined once more with the same tokens, and white space between the same ones (ISO C++, [cpp.replace]). -/
private def define (s : Setting) (place : Place) (line : List Piece) : Checked Setting := match line with
  | { kind := .name, text := name, .. } :: rest => do
    checkName s name place
    let (parameters, body) ← match rest with
      -- Only right behind the name does a parenthesis begin parameters.
      | { kind := .sign, text := "(", isApart := false, .. } :: rest => do let (all, rest) ← parametersOf place rest []; pure (some all, rest)
      | rest => pure (none, rest)
    let body := match body with
      | first :: others => { first with isApart := false } :: others
      | [] => []
    let looks (m : Macro) := (m.parameters, m.body.map fun p => (p.kind, p.text, p.isApart))
    let new : Macro := { parameters, body }
    match s.macros.lookup name with
    | some old => if looks old = looks new then return s else wrong s!"{name} is defined otherwise already" place
    | none => return { s with macros := (name, new) :: s.macros }
  | _ => wrong "a macro has no name" place

/-- `#extension` [3.5/86 to 97, 100 to 104, 112, 114; 10.1/3]: `all` stands for each that the compiler has [3.5/90, 107]. One that it has not is an error where it is required, and a warning otherwise. -/
private def extension (s : Setting) (place : Place) (line : List Piece) : Checked Setting := match line with
  | [{ kind := .name, text := name, .. }, { kind := .sign, text := ":", .. }, { kind := .name, text := word, .. }] => do
    let behavior ← match word with
      | "require" => pure Behavior.require
      | "enable" => pure .enable
      | "warn" => pure .warn
      | "disable" => pure .disable
      | _ => wrong s!"{word} is no behavior" place
    if name = "all" then
      if behavior = .require ∨ behavior = .enable then wrong s!"{word} is not for all" place
      else return { s with extensions := s.extensions.map fun (own, _) => (own, behavior) }
    -- A later directive counts [3.5/106].
    else if (s.extensions.lookup name).isSome then return { s with extensions := s.extensions.map fun (own, old) => (own, if own = name then behavior else old) }
    else if behavior = .require then wrong s!"{name} is no extension here" place
    else return { s with warnings := { what := s!"{name} is no extension here", place } :: s.warnings }
  | _ => wrong "#extension has a name, a colon and a behavior" place

/-- A directive, by the tokens behind its `#` [3.5/2 to 10, 16; 10.1/1; 1.1.2/6; 12.17/14]. `hasTokens`: whether something other than directives is in front of it. `next` is the line behind it. [3.5/32, 71] -/
def directive (s : Setting) (hasTokens : Bool) (place : Place) (next : Int) (line : List Piece) : Checked Setting := do
  let at_ := s.placeOf place
  let nothing (rest : List Piece) : Checked Unit := match rest with
    | [] => .ok ()
    | p :: _ => wrong s!"{p.text} is too much" at_
  -- Of `#if` and the like in lines that don't count only their names are looked at (ISO C++, [cpp.cond]).
  let isOuterTaken := (s.groups.drop 1).all (·.2.1)
  let isNamed (rest : List Piece) : Checked Bool := match rest with
    | { kind := .name, text := name, .. } :: rest => do nothing rest; return s.isDefined name
    | _ => wrong "a name has to be there" at_
  let isTrue (rest : List Piece) : Checked Bool := do return (← conditions s at_ 1 rest) ≠ [0]
  let open_ (is : Checked Bool) : Checked Setting := do
    let is ← if s.isTaken then is else pure false
    return { s with groups := (is, is, false) :: s.groups }
  match line with
  -- A `#` by itself [3.5/15].
  | [] => return s
  | { kind := .name, text := name, .. } :: rest => match name, s.groups with
    | "if", _ => open_ (isTrue rest)
    | "ifdef", _ => open_ (isNamed rest)
    | "ifndef", _ => open_ (do return !(← isNamed rest))
    | "elif", (wasTaken, _, hasElse) :: others =>
      if hasElse then wrong "#elif behind #else" at_
      else do
        let is ← if isOuterTaken ∧ !wasTaken then isTrue rest else pure false
        return { s with groups := (wasTaken || is, is, false) :: others }
    | "else", (wasTaken, _, hasElse) :: others =>
      if hasElse then wrong "a second #else" at_
      else do
        if isOuterTaken then nothing rest
        return { s with groups := (true, !wasTaken, true) :: others }
    | "endif", _ :: others => do
      if isOuterTaken then nothing rest
      return { s with groups := others }
    | "elif", [] | "else", [] | "endif", [] => wrong s!"#{name} without #if" at_
    | _, _ =>
      if !s.isTaken then return s
      else match name with
      | "define" => define s at_ rest
      | "undef" => match rest with
        | { kind := .name, text := name, .. } :: rest => do
          nothing rest
          checkName s name at_
          return { s with macros := s.macros.filter (·.1 ≠ name) }
        | _ => wrong "a name has to be there" at_
      -- The shader is refused [3.5/64 to 66; 10.1/2].
      | "error" => wrong s!"#error {" ".intercalate (rest.map (·.text))}" at_
      -- Nothing is put in for macros there [3.5/68], and what nobody knows is passed over [3.5/67, 69]; so are the switches of optimization and debugging [3.5/74 to 83]. What begins with STDGL is
      -- the language's own [3.5/72, 73].
      | "pragma" => match rest.map (·.text) with
        | ["STDGL", "invariant", "(", "all", ")"] => return { s with allInvariant := some at_ }
        -- In all browsers these two are an error with another word than `on` and `off`, or without any (`DIFFERENCES.md`).
        | ["optimize"] | ["debug"] => wrong "this pragma needs on or off" at_
        | [name, "(", value, ")"] =>
          if name ∈ ["optimize", "debug"] ∧ value ∉ ["on", "off"] ∧ rest.all fun p => p.kind ∈ [.name, .sign] then wrong "this pragma needs on or off" at_ else return s
        | _ => return s
      -- In front of everything but directives [3.5/112].
      | "extension" => if hasTokens then wrong "#extension behind the first token" at_ else extension s at_ rest
      | "line" => do
        -- A line, and a string if there is a second number [3.5/119 to 121; 10.1/5]; the line behind the directive has that number [3.5/122].
        let found ← conditions s at_ 2 rest
        let lineShift := found.headD 0 - next
        return match found with
          | [_, file] => { s with lineShift, shiftedFile := place.file, fileShift := file - place.file }
          | _ => { s with lineShift, shiftedFile := place.file }
      -- It is for the first line alone [3.4/11; 3.5/10].
      | "version" => wrong "#version is for the first line" at_
      | _ => wrong s!"#{name} is no directive" at_
  | p :: _ => if s.isTaken then wrong s!"#{p.text} is no directive" at_ else return s

/-! ## The version (§3.4) -/

/-- The version that the first line says, with the tokens behind it. Nothing is in front of the directive, it ends with a newline, and both are in the first line [3.4/2, 9, 11; 12.18/32; 12.44/17,
18]; so no line goes on in it [3.4/12]. A comment can be there, as in all browsers, though by the text only white space can [3.4/10] (`DIFFERENCES.md`). A shader without the directive is one of GLSL
ES 1.00 [3.4/7]. [3.4/1] -/
def versionOf (all : List Piece) : Checked (Version × List Piece) :=
  let (line, rest) := all.span (·.kind ≠ .newline)
  match line with
  | { kind := .sign, text := "#", place, .. } :: { kind := .name, text := "version", .. } :: behind => match rest with
    | [] => wrong "#version ends with a newline" place
    | newline :: rest =>
      if newline.place.line ≠ 1 then wrong "#version is for the first line" place
      -- The number is as `__VERSION__` has it [GLSL ES 3.00: 3.4/3 to 5, 13 to 16; 1/2, 3; 10.1/4, 6; 12.1/4; 12.28/6], and any other one is an error [3.4/6]. In all browsers it can be written in
      -- each way that an integer can (`DIFFERENCES.md`).
      else
        let words := behind.map (·.text)
        match words.head?.bind integerConstant, words.tail with
        | some (300, _), ["es"] => .ok (.es300, rest)
        | some (100, _), [] => .ok (.es100, rest)
        | _, _ => wrong s!"no version {" ".intercalate words}" place
  | _ => .ok (.es100, all)

/-! ## All of it -/

/-- What the preprocessor makes of a shader. -/
structure Prepared where
  version : Version
  words : List Word
  setting : Setting
deriving Repr, Inhabited

/-- Go through the lines. A directive is a line whose first token is `#`, with nothing in front of it but white space [3.5/11 to 13; 3.2/17]; what stands between two of them is taken together, for the
arguments of a macro can go over lines. The newlines stay where they are [3.5/14]. `text` are the tokens that wait, the last one first, and `done` those of the language. -/
def run : (fuel : Nat) → Setting → List Piece → (text : List Piece) → (done : List Word) → Checked (Setting × List Word)
  | 0, s, _, _, done => .ok (s, done.reverse)
  | fuel + 1, s, all, text, done =>
    let flush : Checked (List Word) := do
      let found ← expand s mostTokens text.reverse []
      -- White space and newlines are gone now [3.1/30, 31].
      (found.filter (·.kind ≠ .newline)).foldlM (fun done p => return (← wordOf s.version { p with place := s.placeOf p.place }) :: done) done
    match all with
    | [] => do
      let done ← flush
      if s.groups.isEmpty then return (s, done.reverse) else wrong "an #if has no #endif" default
    | { kind := .sign, text := "#", place, .. } :: rest => do
      let done ← flush
      let (line, rest) := rest.span (·.kind ≠ .newline)
      let s ← directive s (!done.isEmpty) place (((rest.head?.map (·.place.line)).getD place.line) + 1) line
      run fuel s rest.tail [] done
    | all =>
      let (line, rest) := all.span (·.kind ≠ .newline)
      let text := if s.isTaken then rest.head?.toList ++ line.reverse ++ text else text
      run fuel s rest.tail text done

/-- Everything up to the tokens of the language [3.1/3 to 33]. `extensions` are those that the compiler has. [3.3/1; 3.5/1] -/
def prepare (extensions : List String) (strings : List ByteArray) : Checked Prepared := do
  let letters := joinLines (letters strings)
  let (version, all) ← versionOf (← pieces (letters.length + 1) false letters [])
  let (setting, words) ← run (all.length + 1) { version, extensions := extensions.map (·, .disable) } all [] []
  return { version, words, setting }

end Shaders.Glsl
