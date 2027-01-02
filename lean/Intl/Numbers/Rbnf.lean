import Intl.Numbers.Digits
import Intl.Numbers.Format

/-!
# Numbers by rules

Numbers that are no digits one after the other: words, Roman and Hebrew numerals, `1st` (UTS #35 Part 3, `#RBNF_Syntax`). A set of rules says for each range of numbers what is written, and where the
rest of the number goes. V8 writes the days and the years of some calendars so.

A number is a decimal here: digits, how many of them stand behind the point, and whether it is negative.
-/

namespace Intl.Numbers.Rbnf

open Data (Release Element)

/-! ## Rules -/

/-- What a substitution does with the number it is in. [RBNF_Syntax_Rule_Set/requirement-4/1 to 4] -/
inductive Token where
  /-- `<<`: what is above the divisor. -/
  | above
  /-- `>>`: what is left below the divisor. -/
  | below
  /-- `>>>`: the same, with the rule that precedes this one and no other. -/
  | belowByPrevious
  /-- `==`: the number itself. -/
  | same
  /-- `<%set<<`, in a set of fractions: the numerator with the zeros that stand before it behind the point. The locale data have it, and the text does not (docs/spec-issues/uts35-slips.md). -/
  | aboveWithZeros
deriving DecidableEq, Repr, Inhabited

/-- What writes the value of a substitution. [RBNF_Syntax_Rule_Set/table-3] -/
inductive Writer where
  /-- The rule set that the rule is in. -/
  | own
  | named (set : String)
  | pattern (p : Pattern)
deriving DecidableEq, Repr, Inhabited

/-- A part of the text of a rule. [RBNF_Syntax_Rule_Set/requirement-3/1 to 5] -/
inductive Part where
  | text (s : String)
  | substitution (token : Token) (by_ : Writer)
  /-- `$(cardinal,one{…}other{…})$`: a word by the plural category of what is above the divisor. -/
  | plural (isOrdinal : Bool) (forms : List (String × String))
  /-- `[a|b]`: `a` unless the number is a multiple of the divisor, and `b` when it is. -/
  | optional (a b : List Part)
deriving Repr, Inhabited

/-- What a rule is for. -/
inductive Descriptor where
  /-- The numbers from `base` on; the divisor is a power of `radix`. -/
  | base (value : Nat) (divisor : Nat)
  /-- `-x` -/
  | negative
  /-- `x.x`, with the sign that a locale has for the point -/
  | fraction (point : Char)
  /-- `0.x` -/
  | properFraction (point : Char)
  /-- `x.0` -/
  | default_ (point : Char)
  | infinity
  | nan
deriving DecidableEq, Repr, Inhabited

/-- A rule. [RBNF_Syntax_Rule_Set/prose-2/2, 3] -/
structure Rule where
  descriptor : Descriptor
  body : List Part
  /-- Whether the text has no descriptor for it, so that its base value is the one behind that of the rule before, and in a set of fractions the same one. -/
  isImplied : Bool := false
deriving Repr, Inhabited

/-- A set of rules by its name, `%spellout-cardinal`; the names of private ones begin with `%%`. -/
structure RuleSet where
  name : String
  rules : List Rule
deriving Repr, Inhabited

/-! ## Reading -/

/-- The greatest power of a radix that is not greater than a number, made smaller by some steps, and 1 at least. [RBNF_Syntax_Rule_Set/table-1] -/
def divisorOf (radix value steps : Nat) : Nat :=
  if radix ≤ 1 then 1
  else
    let rec go : (fuel power : Nat) → Nat
      | 0, power => power
      | fuel + 1, power => if power * radix ≤ value then go fuel (power * radix) else power
    let greatest := go value.log2.succ 1
    greatest / radix ^ (min steps greatest.log2.succ) |> max 1

/-- What stands in front of the `:` of a rule. A base value can have commas, points and spaces, which mean nothing. [RBNF_Syntax_Rule_Set/table-1] -/
def readDescriptor (s : String) : Option Descriptor :=
  let s := s.trimAscii.toString
  match s.toList with
  | ['-', 'x'] => some .negative
  | ['x', point, 'x'] => some (.fraction point)
  | ['0', point, 'x'] => some (.properFraction point)
  | ['x', point, '0'] => some (.default_ point)
  | ['I', 'n', 'f'] => some .infinity
  | ['N', 'a', 'N'] => some .nan
  | cs =>
    let steps := (cs.reverse.takeWhile (· == '>')).length
    let cs := (cs.take (cs.length - steps)).filter fun c => c != ',' && c != '.' && c != ' '
    match (String.ofList cs).splitOn "/" with
    | [value] => value.toNat?.map fun n => .base n (divisorOf 10 n steps)
    | [value, radix] => do let n ← value.toNat?; some (.base n (divisorOf (← radix.toNat?) n steps))
    | _ => none

/-- What stands between the signs of a substitution. [RBNF_Syntax_Rule_Set/table-3] -/
def readWriter (s : String) : Writer :=
  if s == "" then .own else if s.startsWith "%" then .named s else .pattern (Pattern.read s)

/-- `one{hat}other{hats}` -/
def readForms (s : String) : List (String × String) :=
  (s.splitOn "}").filterMap fun form => match form.splitOn "{" with
    | [category, word] => some (category.trimAscii.toString, word)
    | _ => none

def addText (c : Char) : List Part → List Part
  | .text s :: ps => .text (String.ofList (c :: s.toList)) :: ps
  | ps => .text c.toString :: ps

/-- The parts of a text up to its end, or up to a `|` or a `]` inside of brackets, with what follows these. [RBNF_Syntax_Rule_Set/requirement-3/1 to 5; RBNF_Syntax_Rule_Set/requirement-4/1 to 4; RBNF_Syntax_Rule_Set/prose-15/4] -/
def readParts : (fuel : Nat) → (isInside : Bool) → List Char → List Part × List Char
  | 0, _, cs => ([], cs)
  | _ + 1, _, [] => ([], [])
  | fuel + 1, isInside, c :: cs =>
    let next (p : Part) (rest : List Char) : List Part × List Char := let (ps, rest) := readParts fuel isInside rest; (p :: ps, rest)
    let until_ (sign : Char) (cs : List Char) : Option (String × List Char) :=
      let own := cs.takeWhile (· != sign)
      if own.length < cs.length then some (String.ofList own, cs.drop (own.length + 1)) else none
    if isInside && (c == '|' || c == ']') then ([], c :: cs)
    else match c, cs with
      | '>', '>' :: '>' :: rest => next (.substitution .belowByPrevious .own) rest
      | '>', cs => match until_ '>' cs with
        | some (own, rest) => next (.substitution .below (readWriter own)) rest
        | none => next (.text ">") cs
      | '<', cs => match until_ '<' cs with
        | some (own, '<' :: rest) => if own.startsWith "%" then next (.substitution .aboveWithZeros (readWriter own)) rest else next (.substitution .above (readWriter own)) ('<' :: rest)
        | some (own, rest) => next (.substitution .above (readWriter own)) rest
        | none => next (.text "<") cs
      | '=', cs => match until_ '=' cs with
        | some (own, rest) => next (.substitution .same (readWriter own)) rest
        | none => next (.text "=") cs
      | '$', '(' :: rest =>
        let own := rest.takeWhile (· != '$')
        let text := String.ofList (own.take (own.length - 1))
        match text.splitOn "," with
        | kind :: forms => next (.plural (kind == "ordinal") (readForms (",".intercalate forms))) (rest.drop (own.length + 1))
        | [] => next (.text "$(") rest
      | '[', cs =>
        let (a, rest) := readParts fuel true cs
        match rest with
        | '|' :: rest => let (b, rest) := readParts fuel true rest; next (.optional a b) (rest.drop 1)
        | _ => next (.optional a []) (rest.drop 1)
      | c, cs => let (ps, rest) := readParts fuel isInside cs; (addText c ps, rest)

/-- The text of a rule: a `'` at its beginning only says that spaces behind it count. [RBNF_Syntax_Rule_Set/prose-15/1, 2] -/
def readBody (s : String) : List Part :=
  let cs := s.toList.dropWhile Char.isWhitespace
  (readParts (cs.length + 1) false (if cs.head? == some '\'' then cs.drop 1 else cs)).1

/-- The rules of a set, each ended by a `;`. One without a descriptor is for the number behind the one before it. [RBNF_Syntax_Rule_Set/prose-2/1 to 3; RBNF_Syntax_Rule_Set/prose-15/1, 3] -/
def readRules (s : String) : List Rule :=
  ((s.splitOn ";").filter fun r => r.trimAscii.toString != "").foldl (init := []) fun rules text =>
    let (head, body) := match text.splitOn ":" with
      | head :: rest@(_ :: _) => match readDescriptor head with
        | some d => (some d, ":".intercalate rest)
        | none => (none, text)
      | _ => (none, text)
    let next : Nat := match rules.getLast? with
      | some { descriptor := .base n _, .. } => n + 1
      | _ => 0
    rules ++ [{ descriptor := head.getD (.base next (divisorOf 10 next 0)), body := readBody body, isImplied := head.isNone }]

/-- The sets of rules in a text. A name, which begins with `%`, with a `:` behind it begins one, at the beginning or behind the `;` of a rule; without any there is one set without a name.
[RBNF_Syntax_Rule_Set/requirement-1/1 to 7; RBNF_Syntax_Rule_Set/prose-15/1, 3] -/
def readSets (s : String) : List RuleSet :=
  let sets := (s.splitOn ";").foldl (init := ([] : List (String × List String))) fun sets rule =>
    match sets, if rule.trimAsciiStart.toString.startsWith "%" then rule.trimAsciiStart.toString.splitOn ":" else [] with
    | _, name :: first :: more => (name.trimAscii.toString, [":".intercalate (first :: more)]) :: sets
    | (name, rules) :: rest, _ => (name, rule :: rules) :: rest
    | [], _ => [("", [rule])]
  let all := sets.reverse.map fun (name, rules) => { name, rules := readRules (";".intercalate rules.reverse) : RuleSet }
  all.filter fun s => s.name != "" || !s.rules.isEmpty

/-! ## Writing a number -/

/-- A number: its digits, how many of them are behind the point, and its sign; or what is no number. -/
structure Number where
  digits : Nat
  scale : Nat := 0
  isNegative : Bool := false
  isInfinite : Bool := false
  isNaN : Bool := false
deriving DecidableEq, Repr, Inhabited

def Number.isInteger (n : Number) : Bool := n.digits % tenTo n.scale == 0
def Number.integer (n : Number) : Nat := n.digits / tenTo n.scale

/-- What is asked for beside the rules: the plural category of a number, how a pattern writes one, and which point the locale has. -/
structure World where
  sets : List RuleSet
  category : (isOrdinal : Bool) → Nat → String
  write : Pattern → Number → String
  point : Char
  infinity : String := "∞"
  nan : String := "NaN"

def World.set? (w : World) (name : String) : Option RuleSet := w.sets.find? (·.name == name)

/-- How many substitutions a rule has, those inside of its brackets among them. -/
def substitutionsOf : List Part → List Token
  | [] => []
  | .substitution token _ :: ps => token :: substitutionsOf ps
  | .optional a b :: ps => substitutionsOf a ++ substitutionsOf b ++ substitutionsOf ps
  | _ :: ps => substitutionsOf ps

/-- The rule of a set for an integer, with those before it, the closest one first: the last one whose base value is not greater. When the number is a multiple of its divisor, its base value is none, and it has two substitutions,
the rule before it is taken. [RBNF_Syntax_Rule_Set/prose-9/1 to 3] -/
def RuleSet.ruleFor? (s : RuleSet) (n : Nat) : Option (Rule × List Rule) :=
  let normal := s.rules.filter fun r => match r.descriptor with | .base .. => true | _ => false
  let sorted := normal.mergeSort fun a b => match a.descriptor, b.descriptor with | .base x _, .base y _ => decide (x ≤ y) | _, _ => true
  let own := sorted.filter fun r => match r.descriptor with | .base x _ => decide (x ≤ n) | _ => false
  let substitutions (r : Rule) : Nat := (substitutionsOf r.body).length
  match own.reverse with
  | [] => none
  | [r] => some (r, [])
  | r :: before :: rest => match r.descriptor with
    | .base value divisor => if substitutions r == 2 && value % divisor != 0 && n % divisor == 0 then some (before, rest) else some (r, before :: rest)
    | _ => some (r, before :: rest)

/-- The rule of a set of fractions for a number between 0 and 1: the one whose base value is the denominator that comes closest, and the first of them. The one behind it is taken when it has the same base value and
the numerator is not 1. [RBNF_Syntax_Rule_Set/requirement-2/1, 2; RBNF_Syntax_Rule_Set/prose-11/1; RBNF_Syntax_Rule_Set/prose-12/1, 2; RBNF_Syntax_Rule_Set/prose-13/1 to 6; RBNF_Syntax_Rule_Set/table-1] -/
def RuleSet.ruleForFraction? (s : RuleSet) (n : Number) : Option (Rule × Nat) :=
  let bases := s.rules.foldl (init := ([] : List (Rule × Nat))) fun all r => match r.descriptor with
    | .base value _ => all ++ [(r, if r.isImplied then ((all.getLast?).map (·.2)).getD value else value)]
    | _ => all
  let unit := tenTo n.scale
  -- How far the number times the base value is from an integer, in parts of the scale.
  let off (value : Nat) : Nat := let r := n.digits * value % unit; min r (unit - r)
  let best := bases.foldl (init := (none : Option (Rule × Nat))) fun best (r, value) => match best with
    | none => some (r, value)
    | some (_, b) => if off value < off b then some (r, value) else best
  best.map fun (r, value) =>
    let numerator := (2 * n.digits * value + unit) / (2 * unit)
    match (bases.dropWhile fun (_, v) => v != value).drop 1 with
    | (next, v) :: _ => if v == value && numerator != 1 then (next, value) else (r, value)
    | [] => (r, value)

/-- What a rule is applied to. -/
inductive Applied where
  /-- An integer, by the rule with this base value and this divisor; `hasRest` says whether the rule writes what is left below the divisor. -/
  | integer (n base divisor : Nat) (hasRest : Bool)
  /-- A number that a set has no rule for, negative or with a fraction, by the rule for the integer next to it: `==` takes it as it is. -/
  | whole (n : Number) (base divisor : Nat)
  /-- A number with a fraction; or any number by the rule `x.0`, `isDefault`. -/
  | fraction (n : Number) (isDefault : Bool := false)
  | negative (n : Number)
  /-- A numerator over the denominator of a rule, and how many zeros stand before it behind the point. -/
  | numerator (n zeros : Nat)
  /-- What is no number. -/
  | nothing

/-- The integer next to a number, and the higher one of two. -/
def Number.nearest (n : Number) : Nat := (2 * n.digits + tenTo n.scale) / (2 * tenTo n.scale)

def Rule.hasRest (r : Rule) : Bool := (substitutionsOf r.body).any fun t => t == .below || t == .belowByPrevious

/-- A quotient with so many digits behind its point that a pattern rounds it as it would the whole one: what is cut off makes a last digit of 0 or 5 greater. -/
def quotient (n divisor places : Nat) : Number :=
  let digits := n * tenTo (places + 1) / divisor
  { digits := if n * tenTo (places + 1) % divisor != 0 && digits % 5 == 0 then digits + 1 else digits, scale := places + 1 }

mutual

/-- A number by a set of rules. One that is written with a point goes by the rule `x.0`, if there is one.
[RBNF_Syntax/prose-12/1, 2; RBNF_Syntax/prose-14/1; RBNF_Syntax_Rule_Set/prose-5/1, 2; RBNF_Syntax_Rule_Set/prose-6/1; RBNF_Syntax_Rule_Set/prose-7/1; RBNF_Syntax_Rule_Set/prose-8/1; RBNF_Syntax_Rule_Set/table-1] -/
def World.format (w : World) : (fuel : Nat) → RuleSet → Number → String
  | 0, _, _ => ""
  | fuel + 1, s, n =>
    let special (fits : Descriptor → Bool) : Option Rule := s.rules.find? fun r => fits r.descriptor
    -- The rule with the point of the locale is better than the one with a full stop.
    let withPoint (make : Char → Descriptor) : Option Rule := special (· == make w.point) <|> special (· == make '.') <|> special (· == make ',')
    let byInteger : String := match s.ruleFor? n.nearest with
      | some (r, previous) => match r.descriptor with
        | .base base divisor => w.body fuel s previous (if n.isInteger && !n.isNegative then .integer n.integer base divisor r.hasRest else .whole n base divisor) r.body
        | _ => ""
      | none => toString n.integer
    -- What is no number and has no rule goes where the rule for 0 sends all, if that is another set.
    let passedOn (own : String) : String := match s.ruleFor? 0 with
      | some ({ body := [.substitution .same (.named name)], .. }, _) => match (w.set? name).filter (·.name != s.name) with
        | some other => w.format fuel other n
        | none => own
      | _ => own
    let byDefault : Option Rule := if n.scale == 0 || n.isNaN || n.isInfinite then none else withPoint .default_
    if n.isNaN then match special (· == .nan) with
      | some r => w.body fuel s [] .nothing r.body
      | none => passedOn w.nan
    else if let some r := byDefault then w.body fuel s [] (.fraction { n with isNegative := false } true) r.body
    else if n.isNegative then match special (· == .negative) with
      | some r => w.body fuel s [] (.negative { n with isNegative := false }) r.body
      | none => if n.isInfinite then passedOn ("-" ++ w.infinity) else byInteger
    else if n.isInfinite then match special (· == .infinity) with
      | some r => w.body fuel s [] .nothing r.body
      | none => passedOn w.infinity
    else if n.isInteger then byInteger
    else match (if n.integer == 0 then withPoint .properFraction else none) <|> withPoint .fraction with
      | some r => w.body fuel s [] (.fraction n) r.body
      | none => byInteger

/-- The parts of a rule one after the other. `previous` has the rules before it, the closest one first.
[RBNF_Syntax/prose-12/2; RBNF_Syntax/prose-14/2, 3; RBNF_Syntax_Rule_Set/table-2; RBNF_Syntax_Rule_Set/table-3] -/
def World.body (w : World) : (fuel : Nat) → RuleSet → (previous : List Rule) → Applied → List Part → String
  | 0, _, _, _, _ => ""
  | _ + 1, _, _, _, [] => ""
  | fuel + 1, s, previous, a, p :: ps =>
    let own : String := match p with
      | .text t => t
      | .plural isOrdinal forms =>
        -- By what stands above the divisor. A number below 1 counts as the integer next to it.
        let n : Nat := match a with
          | .integer n _ divisor _ => n / divisor
          | .whole n _ _ | .fraction n _ | .negative n => if n.integer == 0 then n.nearest else n.integer
          | .numerator n _ => n
          | .nothing => 0
        (forms.lookup (w.category isOrdinal n) <|> forms.lookup "other").getD ""
      | .optional rest multiple => match a with
        -- The rule for 0, and one whose base value is no multiple of its divisor, have what is in the brackets for every number (docs/spec-issues/uts35-slips.md).
        | .integer n base divisor _ => w.body fuel s previous a (if base != 0 && base % divisor == 0 && n % divisor == 0 then multiple else rest)
        | .fraction n isDefault => w.body fuel s previous a (if (if isDefault then n.isInteger else n.integer == 0) then multiple else rest)
        | .numerator n _ => w.body fuel s previous a (if n == 1 then multiple else rest)
        | .whole .. | .negative _ | .nothing => w.body fuel s previous a rest
      | .substitution token by_ =>
        let by' (n : Number) : String := match by_ with
          | .own => w.format fuel s n
          | .named name => match w.set? name with
            | some other => w.format fuel other n
            | none => ""
          | .pattern p => w.write p n
        match token, a with
        | _, .nothing => ""
        | .same, .integer n _ _ _ => by' { digits := n }
        | .same, .whole n _ _ | .same, .fraction n _ | .same, .negative n => by' n
        | .above, .integer n _ divisor hasRest => match by_ with
          -- A pattern alone gets the quotient with its fraction, where nothing else says what is left.
          | .pattern p => w.write p (if hasRest then { digits := n / divisor } else quotient n divisor p.positive.digits.mostFraction)
          | _ => by' { digits := n / divisor }
        | .below, .integer n _ divisor _ => by' { digits := n % divisor }
        | .belowByPrevious, .integer n _ divisor _ => match previous with
          -- Only the rule before this one, whatever is left, and the one before that for what it leaves.
          | r :: rest => match r.descriptor with
            | .base base inner => w.body fuel s rest (.integer (n % divisor) base inner r.hasRest) r.body
            | _ => ""
          | [] => by' { digits := n % divisor }
        | .above, .whole n _ divisor => by' { digits := n.integer / divisor }
        | .below, .whole n _ divisor | .belowByPrevious, .whole n _ divisor => by' { digits := n.integer % divisor }
        | .above, .fraction n _ => by' { digits := n.integer }
        | .below, .fraction n _ | .belowByPrevious, .fraction n _ =>
          -- The digits behind the point, one by one, unless another set or a pattern takes them. Three signs leave out the spaces between them.
          let digits := digitsWith n.scale (n.digits % tenTo n.scale)
          let digits := (digits.reverse.dropWhile (· == 0)).reverse
          let oneByOne := (if token == .belowByPrevious then "" else " ").intercalate (digits.map fun d => w.format fuel s { digits := d })
          match by_ with
          | .own => oneByOne
          | .named name =>
            if name == s.name then oneByOne
            else match w.set? name with
              -- A named set is one of fractions: its base values are denominators.
              | some other => match other.ruleForFraction? { digits := n.digits % tenTo n.scale, scale := n.scale } with
                | some (r, value) =>
                  let numerator := (2 * (n.digits % tenTo n.scale) * value + tenTo n.scale) / (2 * tenTo n.scale)
                  let zeros := (Nat.toDigits 10 value).length - 1 - (Nat.toDigits 10 numerator).length
                  w.body fuel other [] (.numerator numerator zeros) r.body
                | none => ""
              | none => ""
          | .pattern p => w.write p { digits := digits.foldl (fun n d => n * 10 + d) 0 }
        | .above, .negative n | .below, .negative n | .belowByPrevious, .negative n => by' n
        -- In a set of fractions `<<` is the numerator, and without a name another set of the locale writes it.
        | .above, .numerator n _ => match by_ with
          | .own => match w.sets.find? fun s => !s.name.startsWith "%%" with
            | some first => w.format fuel first { digits := n }
            | none => ""
          | _ => by' { digits := n }
        | .aboveWithZeros, .numerator n zeros => String.join (List.replicate zeros (by' { digits := 0 } ++ " ")) ++ by' { digits := n }
        | .aboveWithZeros, .integer n _ divisor _ => by' { digits := n / divisor }
        | .aboveWithZeros, .whole n _ _ | .aboveWithZeros, .fraction n _ | .aboveWithZeros, .negative n => by' { digits := n.integer }
        | .same, .numerator n _ => by' { digits := n }
        | .below, .numerator _ _ | .belowByPrevious, .numerator _ _ => ""
    own ++ w.body fuel s previous a ps

end

/-! ## Those of a locale -/

/-- The sets of rules of a kind in a document: `SpelloutRules`, `OrdinalRules` or `NumberingSystemRules`. -/
def setsOf (r : Release) (name kind : String) : List RuleSet :=
  match r.document s!"rbnf/{name}" with
  | none => []
  | some e => ((e.path ["rbnf", "rulesetGrouping"]).filter fun g => g.attribute? "type" == some kind).flatMap fun g => (g.path ["rbnfRules"]).flatMap fun rules => readSets rules.text

/-- What the rules of a kind ask of a locale. The rules are those of the first of its parents that has some. -/
def worldOf (I : Locales) (name kind : String) : World :=
  let sets := ((Data.chain I.source.parents I.source.likely 16 name).findSome? fun name => match setsOf I.data name kind with
    | [] => none
    | sets => some sets).getD []
  let v := I.numbers name
  let symbol (s : String) (or : String) : String := (v.symbol? s).getD or
  { sets, category := fun isOrdinal n => (I.pluralRules isOrdinal name).select { digits := n, scale := 0 }
    point := ((symbol "decimal" ".").toList.head?).getD '.', infinity := symbol "infinity" "∞", nan := symbol "nan" "NaN"
    write := fun p n =>
      let own := (((digitSystems I.data).lookup v.system).map String.toList).getD []
      let digit (d : Nat) : String := (own[d]?.map Char.toString).getD (toString d)
      let signs : DigitSigns := { digit := digit, decimal := symbol "decimal" ".", group := symbol "group" "," }
      let least := ((I.text? name ["numbers", "minimumGroupingDigits"]).bind (·.toNat?)).getD 1
      (if n.isNegative then symbol "minusSign" "-" else "") ++ p.positive.digits.write signs least n.digits n.scale }

/-- How deep rules can refer to each other: far more than any do. -/
def fuel : Nat := 400

/-- A number in a set of rules of a locale; without a name in the first public one. -/
def format (I : Locales) (name kind : String) (set : Option String) (n : Number) : Option String :=
  let w := worldOf I name kind
  let own := match set with
    | some name => w.set? name
    | none => w.sets.find? fun s => !s.name.startsWith "%%"
  own.map fun s => w.format fuel s n

/-- A number in a numbering system whose numbers are made by rules (`numberingSystems.xml`): those of `root`, or those of a locale, `zh/SpelloutRules/spellout-cardinal`. [Numbering_Systems/prose-6/1 to 3] -/
def inSystem? (I : Locales) (system : String) (n : Number) : Option String := do
  let e ← ((I.data.root "supplemental/numberingSystems").path ["numberingSystems", "numberingSystem"]).find? fun e => e.attribute? "id" == some system
  let rules ← e.attribute? "rules"
  match rules.splitOn "/" with
  | [set] => format I "root" "NumberingSystemRules" (some ("%" ++ set)) n
  | [name, kind, set] => format I name kind (some ("%" ++ set)) n
  | _ => none

end Intl.Numbers.Rbnf
