/-!
# Values of CSS, for the runs of `Run.Operations`

What the steps of the web's texts ask CSS for: a value from a text and a grammar, and the values that a property has. No text's steps give them yet, so this stands in for CSS Syntax, CSS Values and
the cascade. It reads what the documents of the runs have, and gives nothing for the rest.
-/

namespace Run.Operations

/-- A value as the steps know it, before it is in a store. -/
inductive CV where
  | n (q : Rat)
  | s (text : String)
  /-- An enum. -/
  | e (name : String)
  | b (b : Bool)
  | null
  | l (items : List CV)
  | r (kind : String) (fields : List (String × CV))
deriving Inhabited, Repr

namespace CV
def pct (q : Rat) : CV := .r "percentage" [("percentage", .n q)]
def dim (q : Rat) (unit : String) : CV := .r "dimension" [("value", .n q), ("unit", .s unit)]
end CV

/-! ## Tokens -/

inductive Tok where
  | ident (s : String)
  | fn (name : String) (args : List Tok)
  | num (q : Rat)
  | pct (q : Rat)
  | dim (q : Rat) (unit : String)
  | str (s : String)
  | url (s : String)
  | hash (s : String)
  | comma
  | slash
  | other (c : Char)
deriving Inhabited, Repr

def isSpace (c : Char) : Bool := c == ' ' || c == '\n' || c == '\t' || c == '\r'
def isNameChar (c : Char) : Bool := c.isAlphanum || c == '-' || c == '_' || c.toNat > 127

/-- A number at the beginning, and what is behind it. -/
def number? (cs : List Char) : Option (Rat × List Char) :=
  let (sign, cs) := match cs with | '-' :: r => ((-1 : Rat), r) | '+' :: r => (1, r) | r => (1, r)
  let whole := cs.takeWhile Char.isDigit
  let cs := cs.dropWhile Char.isDigit
  let (part, cs) := match cs with
    | '.' :: d :: r => if d.isDigit then ((d :: r).takeWhile Char.isDigit, (d :: r).dropWhile Char.isDigit) else ([], cs)
    | r => ([], r)
  if whole.isEmpty && part.isEmpty then none else
  let digits (ds : List Char) : Nat := ds.foldl (fun n d => n * 10 + (d.toNat - 48)) 0
  let m : Rat := (digits whole : Rat) + mkRat (digits part) (10 ^ part.length)
  let (exponent, cs) : Int × List Char := match cs with
    | e :: r => if e == 'e' || e == 'E' then
        let (neg, r') := match r with | '-' :: r => (true, r) | '+' :: r => (false, r) | r => (false, r)
        let ds := r'.takeWhile Char.isDigit
        if ds.isEmpty then (0, cs) else (if neg then -(digits ds : Int) else digits ds, r'.dropWhile Char.isDigit)
      else (0, cs)
    | [] => (0, [])
  some (sign * m * (10 : Rat) ^ exponent, cs)

partial def tokens (cs : List Char) : List Tok × List Char :=
  match cs with
  | [] => ([], [])
  | ')' :: r => ([], r)
  | c :: r =>
    if isSpace c then tokens r else
    if c == ',' then add .comma r else
    if c == '/' then add .slash r else
    if c == '#' then add (.hash (String.ofList (r.takeWhile isNameChar))) (r.dropWhile isNameChar) else
    if c == '"' || c == '\'' then add (.str (String.ofList (r.takeWhile (· != c)))) ((r.dropWhile (· != c)).drop 1) else
    match number? cs with
    | some (q, r) => match r with
      | '%' :: r => add (.pct q) r
      | d :: _ => if d.isAlpha then add (.dim q (String.ofList (r.takeWhile isNameChar))) (r.dropWhile isNameChar) else add (.num q) r
      | [] => add (.num q) []
    | none =>
      if isNameChar c then
        let name := String.ofList (cs.takeWhile isNameChar)
        match cs.dropWhile isNameChar with
        | '(' :: r =>
          if name.toLower == "url" then
            let inside := r.takeWhile (· != ')')
            let inside := inside.filter fun c => c != '"' && c != '\'' && !isSpace c
            add (.url (String.ofList inside)) ((r.dropWhile (· != ')')).drop 1)
          else
            let (args, r) := tokens r
            add (.fn name args) r
        | r => add (.ident name) r
      else add (.other c) r
where
  add (t : Tok) (r : List Char) : List Tok × List Char := let (ts, r) := tokens r; (t :: ts, r)

def tokensOf (s : String) : List Tok := (tokens s.toList).1

/-! ## Grammars of attributes, by the Value Definition Syntax -/

inductive G where
  | key (s : String)
  | type (name : String)
  | seq (gs : List G)
  | alt (gs : List G)
  | some_ (gs : List G)
  | many (g : G) (least : Nat) (comma : Bool)
  | opt (g : G)
  | mark (c : Char)
deriving Inhabited, Repr

/-- The words of a grammar. -/
partial def words (cs : List Char) : List String :=
  match cs with
  | [] => []
  | c :: r =>
    if isSpace c then words r else
    if c == '<' then
      let name := r.takeWhile (· != '>')
      ("<" ++ String.ofList name ++ ">") :: words ((r.dropWhile (· != '>')).drop 1)
    else if c == '|' then match r with | '|' :: r => "||" :: words r | _ => "|" :: words r
    else if "[]?+#*,()/".contains c then String.singleton c :: words r
    else
      let word := cs.takeWhile fun c => !isSpace c && !"[]?+#*,|</".contains c
      if word.isEmpty then words r else String.ofList word :: words (cs.drop word.length)

mutual
partial def alternatives (ws : List String) : G × List String :=
  let (g, ws) := combined ws
  match ws with
  | "|" :: ws => let (more, ws) := alternatives ws
    (match more with | .alt gs => .alt (g :: gs) | m => .alt [g, m], ws)
  | ws => (g, ws)
partial def combined (ws : List String) : G × List String :=
  let (g, ws) := sequence ws []
  match ws with
  | "||" :: ws => let (more, ws) := combined ws
    (match more with | .some_ gs => .some_ (g :: gs) | m => .some_ [g, m], ws)
  | ws => (g, ws)
partial def sequence (ws : List String) (done : List G) : G × List String :=
  let finish (ws : List String) : G × List String := (match done.reverse with | [g] => g | gs => .seq gs, ws)
  match ws with
  | [] | "|" :: _ | "||" :: _ | "]" :: _ => finish ws
  | "[" :: ws => let (g, ws) := alternatives ws; multiplied g (ws.drop 1) done
  | w :: ws =>
    let g := if w.startsWith "<" then G.type ((w.drop 1).dropEnd 1).toString else if w == "," then .mark ',' else if w == "/" then .mark '/' else .key w
    multiplied g ws done
partial def multiplied (g : G) (ws : List String) (done : List G) : G × List String :=
  match ws with
  | "?" :: ws => multiplied (.opt g) ws done
  | "+" :: ws => multiplied (.many g 1 false) ws done
  | "*" :: ws => multiplied (.many g 0 false) ws done
  | "#" :: ws => multiplied (.many g 1 true) ws done
  | ws => sequence ws (g :: done)
end

def grammarOf (s : String) : G := (alternatives (words s.toList)).1

/-- Whether a grammar can have more than one value: then it gives a List. -/
partial def G.several : G → Bool
  | .many .. | .some_ _ => true
  | .seq gs => (gs.filter fun | .mark _ | .opt (.mark _) => false | _ => true).length > 1 || gs.any several
  | .alt gs => gs.any several
  | .opt g => g.several
  | .type t => t == "transform-list"
  | _ => false

def angleUnits : List String := ["deg", "rad", "grad", "turn"]

def transformFunction? : Tok → Option CV
  | .fn name args =>
    let value : Tok → Option CV := fun
      | .num q => some (.n q)
      | .pct q => some (.pct q)
      | .dim q u =>
        let degrees : Rat := if u.toLower == "turn" then q * 360 else if u.toLower == "grad" then q * 9 / 10 else if u.toLower == "rad" then q * 180 * 2 ^ 64 / (0x3243F6A8885A308D3 : Rat) else q
        some (if angleUnits.contains u.toLower then .n degrees else if u.toLower == "px" then .n q else .dim q u)
      | _ => none
    some (.r "transform function" [("name", .e name), ("arguments", .l (args.filterMap value))])
  | _ => none

/-- Whether a function of a transform has a unit or a percentage, which the attribute of SVG doesn't take (CSS Transforms 1, 8). -/
def hasAUnit : Tok → Bool
  | .fn _ args => args.any fun | .dim .. | .pct _ => true | _ => false
  | _ => false

/-- Whether a function of a transform has a number where a style sheet wants a unit: an angle, or a length that isn't 0. -/
def lacksAUnit : Tok → Bool
  | .fn name args =>
    let name := name.toLower
    let numbers := (args.filterMap fun | .num q => some q | _ => none).filter (· != 0)
    (name.startsWith "rotate" && name != "rotate3d" || name.startsWith "skew" || name.startsWith "translate" || name == "perspective") && !numbers.isEmpty
  | _ => false

def typed (type : String) (t : Tok) : Option CV :=
  match type, t with
  | "number", .num q | "integer", .num q => some (.n q)
  | "min-x", .num q | "min-y", .num q | "width", .num q | "height", .num q => some (.n q)
  | "length", .dim q u | "length-percentage", .dim q u => if angleUnits.contains u.toLower then none else some (.dim q u)
  | "length", .num q | "length-percentage", .num q => if q == 0 then some (.n 0) else none
  | "percentage", .pct q | "length-percentage", .pct q => some (.pct q)
  | "angle", .dim q u => if angleUnits.contains u.toLower then some (.dim q u) else none
  | "string", .str s => some (.s s)
  | "transform-list", t => transformFunction? t
  | _, _ => none

partial def matched (g : G) (ts : List Tok) : List (List CV × List Tok) :=
  match g with
  | .key k => match ts with | .ident s :: r => if s.toLower == k.toLower then [([.s k], r)] else [] | _ => []
  | .mark c => match ts, c with | .comma :: r, ',' | .slash :: r, '/' => [([], r)] | _, _ => []
  | .type "transform-list" => matched (.many (.type "transform function") 1 false) ts
  | .type "transform function" => match ts with
    | t :: r => (transformFunction? t).toList.map fun v => ([v], match r with | .comma :: r => r | r => r)
    | [] => []
  | .type t => match ts with | one :: r => (typed t one).toList.map fun v => ([v], r) | [] => []
  | .seq gs => gs.foldl (fun found g => found.flatMap fun (vs, r) => (matched g r).map fun (ws, r) => (vs ++ ws, r)) [([], ts)]
  | .alt gs => gs.flatMap fun g => matched g ts
  | .opt g => matched g ts ++ [([], ts)]
  | .some_ gs => match gs with
    | [] => []
    | _ => gs.zipIdx.flatMap fun (g, i) => (matched g ts).flatMap fun (vs, r) =>
        let more := gs.eraseIdx i
        (if more.isEmpty then [] else (matched (.some_ more) r).map fun (ws, r) => (vs ++ ws, r)) ++ [(vs, r)]
  | .many g least comma =>
    let rec go (done : List CV) (count : Nat) (ts : List Tok) : List (List CV × List Tok) :=
      let next := if comma && count > 0 then match ts with | .comma :: r => some r | _ => none else some ts
      let longer := match next with
        | some r => (matched g r).take 1 |>.flatMap fun (vs, r) => if r.length < ts.length then go (done ++ vs) (count + 1) r else []
        | none => []
      longer ++ (if count ≥ least then [(done, ts)] else [])
    go [] 0 ts

/-- What a grammar gives for a text: the values in the order of the text, in one List where the grammar can have several, and the value itself where it can have only one. -/
def parsedBy (text grammar : String) : Option CV :=
  if grammar == "<any-value>" || grammar == "<anything>" || grammar == "<XML-Name>" then some (.s text) else
  let g := grammarOf grammar
  match (matched g (tokensOf text)).find? (·.2.isEmpty) with
  | some (vs, _) => if g.several then some (.l vs) else vs.head?
  | none => none

/-! ## The values of properties -/

def colorFunctions : List String := ["rgb", "rgba", "hsl", "hsla", "hwb", "lab", "lch", "oklab", "oklch", "color"]

/-- What CSS Color's steps take for a color. -/
def color? : Tok → Option CV
  | .ident s => some (.s s)
  | .hash s => some (.r "hex" [("digits", .s s)])
  | .fn name args =>
    if !colorFunctions.contains name.toLower then none else
    let hasCommas := args.any fun | .comma => true | _ => false
    let front := args.takeWhile fun | .slash => false | _ => true
    let behind := (args.dropWhile fun | .slash => false | _ => true).drop 1
    let value : Tok → Option CV := fun
      | .num q => some (.n q) | .pct q => some (.pct q) | .dim q u => some (.dim q u)
      | .ident s => some (if s.toLower == "none" then .e "none" else .s s) | _ => none
    let given := front.filterMap value
    let (given, alpha) := if hasCommas && given.length == 4 then (given.take 3, given.drop 3) else (given, behind.filterMap value)
    some (.r "color function" [("name", .s name.toLower), ("arguments", .l given), ("alpha", alpha.head?.getD (.e "omitted")), ("has commas", .b hasCommas)])
  | _ => none

def rawColor (t : Tok) : Option CV := match t with
  | .hash s => if [3, 4, 6, 8].contains s.length && s.toList.all (fun c => c.isDigit || ('a' ≤ c.toLower && c.toLower ≤ 'f')) then (color? t).map fun v => .r "raw color" [("raw", v)] else none
  | _ => (color? t).map fun v => .r "raw color" [("raw", v)]

/-- A color as text, or one of the two of a `color-mix()`, `red 25%`: what stands for it, and its percentage. -/
def colorOfText (text : String) : Option (CV × Option Rat) := match tokensOf text with
  | [t] => (color? t).map (·, none)
  | [t, .pct q] => (color? t).map (·, some q)
  | _ => none

/-- What `color-mix(how, first, second)` asks for (CSS Color 5 §2.1): the two colors, how far the result is from the first one, what its alpha is multiplied with, the space, and the way around the hues. -/
def mixture (how first second : String) : Option CV := do
  let (a, p) ← colorOfText first
  let (b, q) ← colorOfText second
  let (p, q) := match p, q with | none, none => (50, 50) | some p, none => (p, 100 - p) | none, some q => (100 - q, q) | some p, some q => (p, q)
  let words := (how.splitOn " ").filter (· != "in")
  let space ← words.head?
  let way := (words.drop 1).head?.getD "shorter"
  return .r "Record" [("first", a), ("second", b), ("progress", .n (q / (p + q))), ("alpha multiplier", .n (min 1 ((p + q) / 100))), ("space", .s (if space == "xyz" then "xyz-d65" else space)), ("way", .e way)]

def filterFunction? : Tok → Option CV
  | .url u => some (.r "filter function" [("name", .s "url"), ("arguments", .l [.s u])])
  | .fn name args =>
    let value : Tok → Option CV := fun | .num q => some (.n q) | .pct q => some (.pct q) | .dim q u => some (.dim q u) | _ => none
    let name := name.toLower
    if !["blur", "brightness", "contrast", "drop-shadow", "grayscale", "hue-rotate", "invert", "opacity", "saturate", "sepia"].contains name then none else
    if name == "drop-shadow" then
      let lengths := args.filterMap value
      let color := (args.filterMap fun t => match t with | .num _ | .pct _ | .dim .. => none | t => rawColor t).head?.getD (.e "left out")
      match lengths with
      | x :: y :: more => some (.r "filter function" [("name", .s name), ("arguments", .l [.r "Record" [("color", color), ("offset-x", x), ("offset-y", y), ("blur", more.head?.getD (.n 0))]])])
      | _ => none
    else some (.r "filter function" [("name", .s name), ("arguments", .l [(args.filterMap value).head?.getD (.e "left out")])])
  | _ => none

/-- Each property that the steps ask for: its initial value as CSS writes it, whether it is inherited, and which kind of value it has. -/
def properties : List (String × String × Bool × String) := [
  ("color", "black", true, "color"), ("fill", "black", true, "paint"), ("stroke", "none", true, "paint"), ("stop-color", "black", false, "color"),
  ("flood-color", "black", false, "color"), ("lighting-color", "white", false, "color"),
  ("fill-rule", "nonzero", true, "word"), ("clip-rule", "nonzero", true, "word"), ("fill-opacity", "1", true, "opacity"), ("stroke-opacity", "1", true, "opacity"),
  ("opacity", "1", false, "opacity"), ("stop-opacity", "1", false, "opacity"), ("flood-opacity", "1", false, "opacity"),
  ("stroke-width", "1px", true, "length"), ("stroke-linecap", "butt", true, "word"), ("stroke-linejoin", "miter", true, "word"), ("stroke-miterlimit", "4", true, "number"),
  ("stroke-dasharray", "none", true, "lengths"), ("stroke-dashoffset", "0", true, "length"),
  ("marker-start", "none", true, "url"), ("marker-mid", "none", true, "url"), ("marker-end", "none", true, "url"), ("clip-path", "none", false, "clip-path"), ("mask-image", "none", false, "images"),
  ("mask-mode", "match-source", false, "words"), ("mask-repeat", "repeat", false, "words"), ("mask-position", "0% 0%", false, "position"), ("mask-clip", "border-box", false, "words"),
  ("mask-origin", "border-box", false, "words"), ("mask-size", "auto", false, "words"), ("mask-composite", "add", false, "words"), ("mask-type", "luminance", false, "word"),
  ("mask-border-source", "none", false, "url"), ("mask-border-slice", "0", false, "number"), ("mask-border-width", "auto", false, "word"), ("mask-border-outset", "0", false, "number"),
  ("mask-border-repeat", "stretch", false, "word"), ("filter", "none", false, "filter"), ("backdrop-filter", "none", false, "filter"), ("clip", "auto", false, "clip"),
  ("mix-blend-mode", "normal", false, "string"), ("isolation", "auto", false, "word"), ("background-blend-mode", "normal", false, "strings"), ("will-change", "auto", false, "names"),
  ("visibility", "visible", true, "word"), ("display", "inline", false, "word"), ("overflow", "visible", false, "word"), ("transform", "none", false, "transform"),
  ("transform-origin", "50% 50%", false, "pair"), ("transform-box", "view-box", false, "word"), ("vector-effect", "none", false, "word"), ("paint-order", "normal", true, "order"),
  ("color-interpolation", "srgb", true, "word"), ("color-interpolation-filters", "linearrgb", true, "word"), ("shape-rendering", "auto", true, "word"), ("text-rendering", "auto", true, "word"),
  ("image-rendering", "auto", true, "word"), ("pointer-events", "auto", true, "word"),
  ("x", "0", false, "length"), ("y", "0", false, "length"), ("cx", "0", false, "length"), ("cy", "0", false, "length"), ("r", "0", false, "length"), ("rx", "auto", false, "length"),
  ("ry", "auto", false, "length"), ("width", "auto", false, "length"), ("height", "auto", false, "length"), ("max-width", "none", false, "length"), ("max-height", "none", false, "length"),
  ("min-width", "auto", false, "length"), ("min-height", "auto", false, "length"), ("d", "none", false, "path"), ("path-length", "none", false, "length"),
  ("object-fit", "fill", false, "word"), ("object-position", "50% 50%", false, "pair"), ("position", "static", false, "word"),
  ("font-size", "16px", true, "font-size"), ("font-weight", "400", true, "number"), ("font-kerning", "auto", true, "word"), ("font-family", "serif", true, "strings"), ("font-style", "normal", true, "word"),
  ("text-anchor", "start", true, "word"), ("text-align", "start", true, "word"), ("text-justify", "auto", true, "word"), ("text-decoration-line", "none", false, "words"),
  ("text-orientation", "mixed", true, "word"), ("writing-mode", "horizontal-tb", true, "word"), ("direction", "ltr", true, "word"), ("unicode-bidi", "normal", false, "word"),
  ("white-space-collapse", "collapse", true, "word"), ("text-wrap-mode", "wrap", true, "word"), ("inline-size", "auto", false, "length"), ("letter-spacing", "normal", true, "length"), ("word-spacing", "normal", true, "length"),
  ("dominant-baseline", "auto", true, "word"), ("alignment-baseline", "baseline", false, "word"), ("baseline-shift", "0", false, "length"), ("glyph-orientation-vertical", "auto", true, "word"),
  ("accent-color", "auto", true, "word"), ("shape-inside", "none", false, "word"), ("shape-subtract", "none", false, "word"), ("line-height", "normal", true, "length"),
  ("z-index", "auto", false, "number or word"), ("translate", "none", false, "none or more"), ("rotate", "none", false, "none or more"), ("scale", "none", false, "none or more"), ("perspective", "none", false, "length"),
  ("offset-path", "none", false, "none or more"), ("transform-style", "flat", false, "word"), ("contain", "none", false, "words"), ("content-visibility", "visible", false, "word"), ("view-transition-name", "none", false, "none or more")]

/-- Whether a function of a transform has the number of arguments that its production asks for (CSS Transforms 1, §8; 2, §12), and angles with a unit in a style sheet. -/
def isATransform (units : Bool) : CV → Bool
  | .r _ [("name", .e name), ("arguments", .l given)] =>
    let counts : List (String × List Nat) := [("matrix", [6]), ("matrix3d", [16]), ("translate", [1, 2]), ("translatex", [1]), ("translatey", [1]), ("translatez", [1]), ("translate3d", [3]),
      ("scale", [1, 2]), ("scalex", [1]), ("scaley", [1]), ("scalez", [1]), ("scale3d", [3]), ("rotate", if units then [1, 3] else [1]), ("rotatex", [1]), ("rotatey", [1]), ("rotatez", [1]), ("rotate3d", [4]),
      ("skew", [1, 2]), ("skewx", [1]), ("skewy", [1]), ("perspective", [0, 1])]
    (counts.find? (·.1 == name.toLower)).any fun (_, counts) => counts.contains given.length
  | _ => false

/-- The properties whose value is one word, with the words that they take, from the text that defines each (SVG 2, CSS Masking 1, Filter Effects 1, Writing Modes 4, Inline 3, Text 3 and 4, Fonts 4, Images 3, Position 3, Display 4, Overflow 3, UI 4, CSS 2 and SVG 1.1 for `tb`, `lr`, … of `writing-mode`). -/
def wordsOfAProperty : List (String × String) := [
  ("fill-rule", "nonzero evenodd"), ("clip-rule", "nonzero evenodd"), ("stroke-linecap", "butt round square"), ("stroke-linejoin", "miter round bevel"), ("mask-type", "luminance alpha"),
  ("isolation", "auto isolate"), ("visibility", "visible hidden force-hidden collapse"), ("overflow", "visible hidden clip scroll auto"), ("transform-box", "content-box border-box fill-box stroke-box view-box"),
  ("display", "inline block inline-block contents none flow flow-root flex grid table list-item run-in ruby inline-flex inline-grid inline-table table-row table-cell table-column table-caption table-row-group table-header-group table-footer-group table-column-group"),
  ("vector-effect", "none non-scaling-stroke non-scaling-size non-rotation fixed-position"), ("color-interpolation", "auto srgb linearrgb"), ("color-interpolation-filters", "auto srgb linearrgb"),
  ("shape-rendering", "auto optimizespeed crispedges geometricprecision"), ("text-rendering", "auto optimizespeed optimizelegibility geometricprecision"), ("image-rendering", "auto smooth high-quality pixelated crisp-edges optimizequality optimizespeed"),
  ("pointer-events", "auto bounding-box visiblepainted visiblefill visiblestroke visible painted fill stroke all none"), ("object-fit", "fill contain cover none scale-down"), ("position", "static relative absolute sticky fixed"),
  ("font-kerning", "auto normal none"), ("font-style", "normal italic left right oblique"), ("text-anchor", "start middle end"), ("text-align", "start end left right center justify match-parent justify-all"), ("text-justify", "auto none inter-word inter-character ruby"),
  ("text-orientation", "mixed upright sideways"), ("direction", "ltr rtl"), ("unicode-bidi", "normal embed isolate bidi-override isolate-override plaintext"), ("writing-mode", "horizontal-tb vertical-rl vertical-lr sideways-rl sideways-lr lr lr-tb rl rl-tb tb tb-rl"),
  ("white-space-collapse", "collapse discard preserve preserve-breaks preserve-spaces break-spaces"), ("text-wrap-mode", "wrap nowrap"),
  ("dominant-baseline", "auto text-bottom alphabetic ideographic middle central mathematical hanging text-top text-before-edge text-after-edge"),
  ("alignment-baseline", "baseline text-bottom alphabetic ideographic middle central mathematical text-top text-before-edge text-after-edge")]

/-- The words that a property with a length or a number takes beside it (the same texts; CSS Sizing 3 for sizes). -/
def wordsBesideALength : List (String × String) :=
  let sizes := "stretch min-content max-content fit-content"
  [("width", "auto " ++ sizes), ("height", "auto " ++ sizes), ("min-width", "auto " ++ sizes), ("min-height", "auto " ++ sizes), ("max-width", "none " ++ sizes), ("max-height", "none " ++ sizes), ("rx", "auto"), ("ry", "auto"), ("path-length", "none"), ("inline-size", "auto"),
    ("letter-spacing", "normal"), ("word-spacing", "normal"), ("baseline-shift", "sub super top center bottom"), ("line-height", "normal"), ("stroke-dasharray", "none")]

/-- Whether a property takes a word. One whose words nobody has written down here takes each. -/
def takesTheWord (name s : String) : Bool :=
  match wordsOfAProperty.lookup name with
  | some all => (all.splitOn " ").contains s.toLower
  | none => match wordsBesideALength.lookup name with
    | some all => (all.splitOn " ").contains s.toLower
    | none => !(["x", "y", "cx", "cy", "r", "stroke-width", "stroke-dashoffset", "stroke-miterlimit"].contains name)

/-- The keywords that every property takes (CSS Cascading 5, §7.3). -/
def wordsOfAll : List String := ["inherit", "initial", "unset", "revert", "revert-layer"]

/-- Properties whose numbers and lengths can't be negative: a declaration of one is invalid (SVG 2, §13.5.3, §13.5.5, §13.5.6; of the geometry properties, §7, a negative one counts as the initial value, which SVG 2's own steps see to). -/
def isNegative : Tok → Bool
  | .num q | .pct q | .dim q _ => q < 0
  | _ => false

/-- The sizes that the words of `font-size` have in all three engines, where `medium` is 16 pixels (CSS Fonts 4, §2.5 says how they are related). -/
def sizeOfAWord (s : String) (above : Rat) : Option Rat := match s.toLower with
  | "xx-small" => some 9 | "x-small" => some 10 | "small" => some 13 | "medium" => some 16 | "large" => some 18 | "x-large" => some 24 | "xx-large" => some 32 | "xxx-large" => some 48
  | "smaller" => some (above * 5 / 6) | "larger" => some (above * 6 / 5)
  | _ => none

/-- The value of a property as its computed value has it, but for colors, which are `raw color { [[raw]] }` until CSS Color's steps have run. `units` says whether a number can stand for pixels, and `above` is the size of the font above. -/
def propertyValue (name text : String) (units : Bool) (above : Rat := 16) : Option CV :=
  let ts := tokensOf text
  if text.trimAscii.isEmpty then none else
  -- SVG 1.1's names for the edges of a text stand for those of CSS (SVG 2, §11.10.2.6).
  let word (s : String) : CV := .e (match s.toLower with | "text-before-edge" => "text-top" | "text-after-edge" => "text-bottom" | s => s)
  let length : Tok → Option CV := fun
    | .num q => if name == "line-height" then some (.pct (100 * q)) else if units || q == 0 then some (.n q) else none
    | .pct q => some (.pct q) | .dim q u => some (if u.toLower == "px" then .n q else .dim q u)
    | .ident s => if takesTheWord name s then some (word s) else none | _ => none
  if ["stroke-width", "stroke-miterlimit", "stroke-dasharray", "font-size", "width", "height", "min-width", "min-height", "max-width", "max-height", "r", "rx", "ry"].contains name && ts.any isNegative then none else
  match (properties.find? (·.1 == name)).map (·.2.2.2) with
  | none => none
  | some kind => match kind, ts with
    | "path", _ => match ts with
      | [.fn "path" (.str s :: _)] => some (.s s)
      | [.ident "none"] => some (.e "none")
      | _ => if units then some (.s text) else none
    | "word", [.ident s] =>
      if !takesTheWord name s then none
      -- The old words of SVG 1.1 compute to the new ones (CSS Writing Modes 4, §3.2.1.1).
      else some (if name == "writing-mode" then (if ["lr", "lr-tb", "rl", "rl-tb"].contains s.toLower then .e "horizontal-tb" else if ["tb", "tb-rl"].contains s.toLower then .e "vertical-rl" else word s) else word s)
    | "words", ts => some (.l (ts.filterMap fun | .ident s => some (word s) | _ => none))
    -- `none`, one word, or several values of which a case asks only whether they are there.
    | "none or more", [.ident s] => some (word s)
    | "none or more", _ => some (.l [])
    | "number or word", [.num q] => some (.n q)
    | "number or word", [.ident s] => some (word s)
    | "string", [.ident s] => some (.s s.toLower)
    | "strings", ts => some (.l (ts.filterMap fun | .ident s | .str s => some (.s s.toLower) | _ => none))
    | "names", [.ident "auto"] => some (.e "auto")
    | "names", ts => some (.l (ts.filterMap fun | .ident s => some (.s s.toLower) | _ => none))
    | "number", [.num q] => if name == "font-weight" && (q < 1 || 1000 < q) then none else some (.n q)
    | "number", [.ident s] => if name != "font-weight" then none else match s.toLower with | "normal" => some (.n 400) | "bold" => some (.n 700) | _ => none
    | "opacity", [.num q] => some (.n (max 0 (min 1 q)))
    | "opacity", [.pct q] => some (.n (max 0 (min 1 (q / 100))))
    | "length", [t] => length t
    | "font-size", [.ident s] => (sizeOfAWord s above).map .n
    | "font-size", [t] => (length t).map fun
      | .r "percentage" [(_, .n q)] => .n (q / 100 * above)
      | .r "dimension" [(_, .n q), (_, .s u)] => if u.toLower == "em" then .n (q * above) else .r "dimension" [("value", .n q), ("unit", .s u)]
      | v => v
    | "lengths", [.ident s] => length (.ident s)
    | "lengths", ts => (ts.filter fun | .comma => false | _ => true).mapM length |>.map .l
    | "pair", [a] => (length a).map fun v => .l [v, .pct 50]
    | "pair", [a, b] => do some (.l [← length a, ← length b])
    | "position", [a, b] => do some (.l [.l [← length a, ← length b]])
    | "color", [t] => rawColor t
    | "paint", [.ident s] => if ["none", "context-fill", "context-stroke"].contains s.toLower then some (word s) else if wordsOfAll.contains s.toLower then none else rawColor (.ident s)
    | "paint", [.url u] => some (.r "Record" [("url function", .s u), ("fallback", .e "none")])
    | "paint", [.url u, .ident "none"] => some (.r "Record" [("url function", .s u), ("fallback", .e "none")])
    | "paint", [.url u, t] => (rawColor t).map fun c => .r "Record" [("url function", .s u), ("fallback", c)]
    | "paint", [t] => rawColor t
    | "url", [.ident s] | "clip-path", [.ident s] | "images", [.ident s] =>
      if s.toLower == "none" then some (if kind == "images" then .l [.e "none"] else .e "none")
      else if kind == "clip-path" && ["border-box", "padding-box", "content-box", "margin-box", "fill-box", "stroke-box", "view-box"].contains s.toLower then some (.l [word s]) else none
    | "url", [.url u] | "clip-path", [.url u] => some (.r "Record" [("url function", .s u)])
    | "clip-path", ts => if !ts.any (fun t => match t with | .fn name _ => ["inset", "xywh", "rect", "circle", "ellipse", "polygon", "path", "shape"].contains name.toLower | _ => false) then none else
      let box := (ts.filterMap fun | .ident s => some (word s) | _ => none).take 1
      (ts.filterMap fun | .fn name args => some (CV.r "basic shape" [("name", .s name.toLower), ("arguments", .l (args.filterMap length)), ("is evenodd", .b (args.any fun | .ident "evenodd" => true | _ => false))]) | _ => none).head?.map
        fun shape => .l (shape :: box)
    | "images", ts => some (.l (ts.filterMap fun | .url u => some (CV.r "Record" [("url function", .s u)]) | .ident s => some (word s) | _ => none))
    | "filter", [.ident s] | "transform", [.ident s] => if s.toLower == "none" then some (word s) else none
    | "filter", ts => (ts.mapM filterFunction?).map .l
    | "transform", ts =>
      if (if units then ts.any hasAUnit else ts.any lacksAUnit) then none else
      ((ts.filter fun | .comma => false | _ => true).mapM transformFunction?).bind fun all => if all.all (isATransform units) then some (.l all) else none
    | "order", [.ident "normal"] => some (.e "normal")
    | "order", ts => (ts.mapM fun (t : Tok) => match t with | .ident s => if ["fill", "stroke", "markers"].contains s.toLower then some (word s) else none | _ => none).map .l
    | "clip", [.ident s] => some (word s)
    | "clip", [.fn "rect" args] => match (args.filter fun | .comma => false | _ => true).mapM length with
      | some [t, r, b, l] => some (.r "function value" [("name", .e "rect"), ("arguments", .l [t, r, b, l])])
      | _ => none
    | _, _ => none

/-- What a text is by a grammar: the value of a property for `<'…'>`, a font as its text, and else what the grammar takes. -/
def valueByGrammar (text grammar : String) : Option CV :=
  let grammar := (grammar.replace "‘" "'").replace "’" "'"
  if grammar == "<filter-value-list>" then propertyValue "filter" text false else
  if grammar == "<paint>" then propertyValue "fill" text true else
  if grammar == "<'font'>" then some (.s text) else
  if grammar == "<color>" then (colorOfText text).bind fun | (v, none) => some v | _ => none else
  if grammar == "<transform-list>" then propertyValue "transform" text true else
  if grammar == "<'transform'>" then propertyValue "transform" text false else
  if grammar == "<'width'>" || grammar == "<'height'>" then parsedBy text "auto | [ <length-percentage> | <number> ] | stretch | min-content | max-content | fit-content" else
  if grammar.startsWith "<'" && grammar.endsWith "'>" then propertyValue ((grammar.drop 2).dropEnd 2).toString text true else
  parsedBy text grammar

/-- What a shorthand sets: `mask: url(#m)`, `marker`, the two of `white-space` that a text here is asked for (CSS Text 4, §3), and `glyph-orientation-vertical` of SVG 1.1, which sets `text-orientation` (CSS Writing Modes 4, §5.1.3). -/
def longhands (name value : String) : List (String × String) := match name with
  | "mask" => [("mask-image", value)]
  | "marker" => [("marker-start", value), ("marker-mid", value), ("marker-end", value)]
  | "white-space" => match value.trimAscii.toString.toLower with
    | "normal" => [("white-space-collapse", "collapse"), ("text-wrap-mode", "wrap")]
    | "pre" => [("white-space-collapse", "preserve"), ("text-wrap-mode", "nowrap")]
    | "pre-wrap" => [("white-space-collapse", "preserve"), ("text-wrap-mode", "wrap")]
    | "pre-line" => [("white-space-collapse", "preserve-breaks"), ("text-wrap-mode", "wrap")]
    | "nowrap" => [("white-space-collapse", "collapse"), ("text-wrap-mode", "nowrap")]
    | word => if wordsOfAll.contains word then [("white-space-collapse", word), ("text-wrap-mode", word)] else []
  | "glyph-orientation-vertical" => match value.trimAscii.toString.toLower with
    | "auto" => [("text-orientation", "mixed")]
    | "0" | "0deg" => [("text-orientation", "upright")]
    | "90" | "90deg" => [("text-orientation", "sideways")]
    | _ => []
  | _ => [(name, value)]

/-- The declarations of a `style` attribute: names, values, and whether `!important` stands behind them. -/
def allDeclarationsOf (style : String) : List (String × String × Bool) :=
  (style.splitOn ";").flatMap fun one => match one.splitOn ":" with
    | name :: more => if more.isEmpty then [] else
      let text := (":".intercalate more).trimAscii.toString
      let parts := text.splitOn "!"
      let isImportant := 1 < parts.length && parts.getLast?.any fun last => last.trimAscii.toString.toLower == "important"
      (longhands name.trimAscii.toString.toLower (if isImportant then ("!".intercalate parts.dropLast).trimAscii.toString else text)).map fun (name, value) => (name, value, isImportant)
    | [] => []

/-- The names and values alone. -/
def declarationsOf (style : String) : List (String × String) := (allDeclarationsOf style).map fun (name, value, _) => (name, value)

/-- The names of those with `!important`. -/
def importantIn (style : String) : List String := (allDeclarationsOf style).filterMap fun (name, _, isImportant) => if isImportant then some name else none

end Run.Operations
