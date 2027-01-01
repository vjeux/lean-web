import Pdf.Interchange.Language
import Pdf.Interchange.Tables
import Unicode.Casing.Mappings
/-!
# The text of a document (ISO 32000-2, 14.8.2 and 14.9)

What a document says, in the order in which it says it: by the elements of its tree and not by where the letters stand. The content of a
page is all that its streams paint, whether somebody can see it or not (14.8.2.4, 0x21330eb3).

Told to whoever writes files: 14.8.2.2.1: 0x9511402d, 0x2ffe39f8; 14.8.2.2.2, 0xdc553a74; 14.8.2.3, 0xc06a79f5; 14.8.2.5.1: 0x9985cd25,
0x8a7f48ee; 14.8.2.5.3, 0x96796dff; 14.8.2.6.1: 0x23950b73, 0x505a4b66, 0x41807bfd; 14.8.2.6.2: 0x5a69ee99, 0xf4b4c6f7; 14.9.2.2:
0xcf417eaf, 0xf63bd2f6; 14.9.2.4: 0x9eea12dd, 0xc5ef8fb8, 0x010a6bb4; 14.9.3, 0x5319a5ad; table 355, 0x3dcd185a.
-/

namespace Pdf

open Raster (Point)

/-! ## Texts in several languages (14.9.2.4) -/

/-- The text for a language (0xd07902ba, 0x916ca104, 0xd8331004): the one with exactly its tag, then the first whose tag goes on behind it
with a hyphen, and then the one without a tag. Large and small letters are the same (14.9.2.2, 0xe3c617cd). -/
def textFor (all : List (String × String)) (language : String) : Option String :=
  let small := all.map fun (tag, text) => (tag.toLower, text)
  let wanted := language.toLower
  (small.lookup wanted) <|> ((small.find? fun (tag, _) => tag.startsWith (wanted ++ "-")).map (·.2)) <|> small.lookup ""

/-- spec 070 FR25: of texts in several languages the one is taken whose language begins with the one asked for, and else the one that says
none. -/
def languages_as_printed : Bool :=
  let all := [("en-US", "a"), ("de", "b"), ("", "c")]
  textFor all "EN" == some "a" && textFor all "de" == some "b" && textFor all "de-CH" == some "c" && textFor (all.dropLast) "en-GB" == none

#guard languages_as_printed

def Place.languageTexts (place : Place) (object : Object) : List (String × String) := match place.follow object with
  | .array items =>
    let rec go : List Object → List (String × String)
      | tag :: text :: rest => match textOf? (some (place.follow tag)), textOf? (some (place.follow text)) with
        | some tag, some text => (tag, text) :: go rest
        | _, _ => go rest
      | _ => []
    go items
  | _ => []

namespace Structure

/-! ## What the content of a page says -/

/-- A run of text with all that is said of it. -/
structure Run where
  text : String
  /-- A tag of BCP 47 (14.9.2.1: 0x2bda76fa, 0x941ba784), empty for one that nobody knows. -/
  language : String := ""
  /-- Between this and the text before it a word ends: for a description and for a word that stands for a short one (14.9.3, 0xaa41ede8;
  14.9.5, 0x63286501), and not for text that takes the place of what is painted (14.9.4: 0x747d195c, 0xa1b9ae61). -/
  isApart : Bool := false
deriving Repr, DecidableEq, Inhabited

/-- Something in the stream of a page, a form or a glyph that a tree can ask for. -/
inductive Content where
  | text (isVertical : Bool) (glyphs : List ShownText)
  | sequence (tag : String) (properties : Dictionary) (contents : List Content)
  | xobject (identifier : Option (Nat × Nat)) (entries : Dictionary) (contents : List Content)

/-- Whether a tag means something by this text (table 352a). All others are those of whoever wrote the file (14.6.1). -/
def isTag (tag : String) : Bool := Gen.markedContentTags.any (·.name == tag)

/-- What a mark is in its stream, without how it looks. -/
def ofMark : Mark → List Content
  | .object .. => []
  | .group _ _ _ marks _ => marks.flatMap ofMark
  | .part (.text _ isVertical glyphs) _ _ => [.text isVertical glyphs]
  | .part (.content tag properties) _ marks => [.sequence tag ((properties.map (·.2)).getD []) (marks.flatMap ofMark)]
  | .part (.xobject identifier entries) _ marks => [.xobject identifier entries (marks.flatMap ofMark)]
  | .part (.point ..) _ _ => []

/-- What marks are together in the stream. -/
def contentsOf (marks : List Mark) : List Content := marks.flatMap ofMark

/-- The characters of a string whose letters stand in the opposite order (14.8.2.5.3: 0x54dae2c1, 0x3d47cada): each string by itself. -/
def said (isReversed : Bool) (glyphs : List ShownText) : String :=
  let all := glyphs.map fun one => one.text.getD "\uFFFD"
  String.join (if isReversed then all.reverse else all)

/-- What some properties say instead of the content they are at (14.9.3 to 14.9.5; table 355), in this order: the text itself, what it is,
and the whole word for a short one. The language of a text that says its own is that one (14.9.4, 0x35d1fdf3; 14.9.5, 0x34bcbaa3). -/
def instead? (place : Place) (entries : Dictionary) (language : String) : Option (List Run) :=
  let find (key : String) (isApart : Bool) : Option (List Run) := match (place.find? entries key).map place.follow with
    | some (.string bytes) => some ((written (characters bytes) none []).mapIdx fun i part =>
      { text := part.text, isApart := isApart && i = 0
        language := match part.language with
          | some (language, some country) => s!"{language}-{country}"
          | some (language, none) => language
          | none => language })
    | _ => none
  find "ActualText" false <|> find "Alt" true <|> find "E" true

/-- The language of some properties, or that of what they are in. Table 29, 0x0754c1a7. One that is there and is no language is unknown, and
not that of what is around (`languageIn`). -/
def languageOf (place : Place) (entries : Dictionary) (around : String) : String :=
  (((place.find? entries "Lang").bind fun object => textOf? (some (place.follow object))).map languageIn).getD around

/-- The language that holds for an element: the one that is said nearest, by itself or by what it is in, and at last that of the document (14.9.2.3: 0x28558143,
0xe0e09b98). -/
def Tree.languageAt (tree : Tree) (ofDocument : String) (above : List Element) (element : Element) : String :=
  (element :: above).reverse.foldl (init := ofDocument) fun around one => languageOf tree.place one.entries around

/-- The text of content in the order of its stream (14.8.2.5.1, 0x44089262; 14.8.2.6.2: 0x39ee6c96, 0xaf6b7705), without what is no content
(14.8.2.2) and without what a tree has by itself, which `isOwned` knows by its number. `Span` can say a language and other text (14.9.2.3,
0x6bd67b86), and nothing else does. -/
def runsIn (place : Place) (isOwned : Nat → Bool) (keepsArtifacts : Bool) (language : String) (isReversed : Bool) : Content → List Run
  | .text _ glyphs => [{ text := said isReversed glyphs, language }]
  | .xobject _ _ contents => contents.flatMap fun content => runsIn place isOwned keepsArtifacts language isReversed content
  | .sequence tag properties contents =>
    let number := ((place.find? properties "MCID").map place.follow).bind Object.natural?
    if (tag == "Artifact" && !keepsArtifacts) || number.any isOwned then []
    else
      let isSpan := tag == "Span" || tag == "Artifact"
      let language := if isSpan then languageOf place properties language else language
      match if isSpan then instead? place properties language else none with
      | some runs => runs
      | none => contents.flatMap fun content =>
        runsIn place isOwned keepsArtifacts language (isReversed || tag == "ReversedChars") content

/-- The text of all of some content. -/
def runsOf (place : Place) (isOwned : Nat → Bool) (keepsArtifacts : Bool) (language : String) (isReversed : Bool) (contents : List Content)
    : List Run := contents.flatMap (runsIn place isOwned keepsArtifacts language isReversed)

/-- The sequence with a number, in the stream of the page or of a form in it. A form has numbers of its own, so the search does not go into
one unless it is the one that is meant. -/
def sequence? (place : Place) (stream : Option (Nat × Nat)) (number : Nat) (current : Option (Nat × Nat))
    : List Content → Option (String × Dictionary × List Content)
  | [] => none
  | .text .. :: rest => sequence? place stream number current rest
  | .xobject identifier _ contents :: rest =>
    match if stream.isSome then sequence? place stream number identifier contents else none with
    | some found => some found
    | none => sequence? place stream number current rest
  | .sequence tag properties contents :: rest =>
    if current = stream && (place.find? properties "MCID").map place.follow == some (.integer number) then some (tag, properties, contents)
    else match sequence? place stream number current contents with
      | some found => some found
      | none => sequence? place stream number current rest

/-! ## What the tree says -/

/-- What a tree is read with: the content of each page, and how the content of an annotation is read. -/
structure Pages where
  content : Nat × Nat → List Content
  /-- What the appearance of an annotation says, such as the text of a field. -/
  annotation : Nat × Nat → List Content := fun _ => []

/-- The text of an item of content that an element has: a sequence of a page or of an annotation, or a whole object. -/
def Tree.runsOfItem (tree : Tree) (pages : Pages) (keepsArtifacts : Bool) (language : String) (item : ContentItem) : List Run :=
  let place := tree.place
  match item with
  | .sequence page stream number owner =>
    -- The stream of an appearance is none of the page's, and is found by the annotation that has it (table 357, 0xc0a7724b).
    let onPage := page.bind fun page => sequence? place stream number none (pages.content page)
    match onPage <|> owner.bind fun owner => sequence? place stream number stream (pages.annotation owner) with
    | some (tag, properties, contents) =>
      runsOf place (fun other => other != number) keepsArtifacts language (tag == "ReversedChars")
      [.sequence (if tag == "Artifact" || tag == "AF" then "Span" else tag) properties contents]
    | none => []
  | .object page identifier =>
    let entries := (place.objects[identifier]?.map Object.entries).getD []
    -- 14.9.3, 0xa983abea; 14.9.2.3, 0x6bd67b86
    match page.map pages.content with
    | some contents => match contents.findSome? fun
      | .xobject own _ inner => if own = some identifier then some inner else none
      | _ => none with
      | some inner => runsOf place (fun _ => false) keepsArtifacts language false inner
      | none => match textOf? ((place.find? entries "Contents").map place.follow) with
        | some text => [{ text, language, isApart := true }]
        | none => runsOf place (fun _ => false) keepsArtifacts language false (pages.annotation identifier)
    | none => []

mutual

/-- The text of an element with all that is in it (14.8.2.5.1, 0x9168f5be): what it says itself instead of its content, or its kids in their
order. The language is the one that is said nearest (14.9.2.3: 0x28558143, 0xe0e09b98). What is in an element for what is no content is left
out (table 375, 0xa3b7f0fa). -/
def Tree.runs (tree : Tree) (pages : Pages) (keepsArtifacts : Bool) (language : String) : Element → List Run
  | .mk identifier type space entries kids =>
    let language := languageOf tree.place entries language
    if (tree.role (.mk identifier type space entries kids)).1 == "Artifact" && !keepsArtifacts then []
    else match instead? tree.place entries language with
      | some runs => runs
      | none => tree.runsOfKids pages keepsArtifacts language kids

def Tree.runsOfKids (tree : Tree) (pages : Pages) (keepsArtifacts : Bool) (language : String) : List (Element ⊕ ContentItem) → List Run
  | [] => []
  | .inl kid :: rest => tree.runs pages keepsArtifacts language kid ++ tree.runsOfKids pages keepsArtifacts language rest
  | .inr item :: rest => tree.runsOfItem pages keepsArtifacts language item ++ tree.runsOfKids pages keepsArtifacts language rest

end

/-- What a field is called for a user (14.9.3: 0x8ad964ee): by its other name, if it has one. -/
def fieldLabel (place : Place) (field : Dictionary) (name : String) : String :=
  (textOf? ((place.find? field "TU").map place.follow)).getD name

/-- One text of several runs. A soft hyphen only says that a word can be cut there (14.8.2.3), so a hyphen at the end of a line that is one
is not in it. -/
def joined (runs : List Run) : String :=
  let all := runs.foldl (init := "") fun text run =>
    let isBreak := run.isApart && !text.isEmpty && !(text.toList.getLast?.any Char.isWhitespace)
        && !(run.text.toList.head?.any Char.isWhitespace)
    text ++ (if isBreak then " " else "") ++ run.text
  String.ofList (all.toList.filter (· != '\u00AD'))

/-- A letter of a page, or a text that stands in the place of some: with the glyphs that it has, for whoever is to mark it. -/
structure Letter where
  text : String
  glyphs : List ShownText := []
  isVertical : Bool := false
  /-- The first one of a string that is shown, or of what stands in the place of something. -/
  isFirst : Bool := false

/-- What a page says, letter by letter: strings of the page itself, those of its forms, and what the properties of a sequence say in place
of it (14.8.2.6.2: 0xf9e0470f, 0x39ee6c96). -/
def lettersIn (place : Place) (isReversed : Bool) : Content → List Letter
  | .text isVertical glyphs => (if isReversed then glyphs.reverse else glyphs).mapIdx fun i one =>
    { text := one.text.getD "\uFFFD", glyphs := [one], isVertical, isFirst := i = 0 }
  | .xobject _ _ contents => contents.flatMap fun content => lettersIn place isReversed content
  | .sequence tag properties contents =>
    let inner := contents.flatMap fun content => lettersIn place (isReversed || tag == "ReversedChars") content
    if tag == "Artifact" then []
    else match if tag == "Span" then instead? place properties "" else none with
      | some runs => [{ text := String.join (runs.map (·.text)), glyphs := inner.flatMap (·.glyphs)
                        isVertical := inner.any (·.isVertical), isFirst := true }]
      | none => inner

/-- The letters of all of some content. -/
def lettersOf (place : Place) (isReversed : Bool) (contents : List Content) : List Letter := contents.flatMap (lettersIn place isReversed)

/-- Whether a letter goes on where another one ends, so that both can be in one word (`docs/open-points.md`): on the same line, and no
farther behind it than a fifth of the size of the font. Letters of one string are together, however far apart they are set. -/
def goesOn (before one : Letter) : Bool :=
  !one.isFirst || match before.glyphs.getLast?, one.glyphs.head? with
    | some last, some first => match Matrix.inverse? last.matrix with
      | some back =>
        let p := back.apply (first.matrix.apply ⟨0, 0⟩)
        let (along, across) := if before.isVertical then (last.advance - p.y, p.x) else (p.x - last.advance, p.y)
        along ≤ 1 / 5 && 0 ≤ along + 1 / 2 && across ≤ 1 / 2 && 0 ≤ across + 1 / 2
      | none => false
    -- What is not painted has no place.
    | _, _ => true

/-- Where letters stand on their page: from where the first one begins to where the last one ends, as high as their font is, one rectangle
for each line. A script that is written down has them below each other. -/
def areasOf (letters : List Letter) : List Rectangle :=
  let boxOf (isVertical : Bool) (one : ShownText) : Option Rectangle :=
    let corners : List Point := if isVertical then [⟨-1 / 2, 0⟩, ⟨1 / 2, 0⟩, ⟨1 / 2, one.advance⟩, ⟨-1 / 2, one.advance⟩]
      else [⟨0, 0⟩, ⟨one.advance, 0⟩, ⟨one.advance, 1⟩, ⟨0, 1⟩]
    Rectangle.around (corners.map one.matrix.apply)
  let rec go : (before : Option Letter) → List Letter → List Rectangle → List Rectangle
    | _, [], done => done.reverse
    | before, one :: rest, done =>
      match one.glyphs.filterMap (boxOf one.isVertical), done with
      | [], _ => go before rest done
      | first :: more, [] => go (some one) rest [more.foldl Rectangle.join first]
      | first :: more, area :: others =>
        let own := more.foldl Rectangle.join first
        go (some one) rest (if before.any (goesOn · one) then area.join own :: others else own :: area :: others)
  go none letters []

/-- Whether a character belongs to a word: a letter, a digit, a mark on one of them, or a line below that connects them. -/
def isOfWord (db : Unicode.Database) (c : Char) : Bool := match db.generalCategory c.toNat with
  | .Lu | .Ll | .Lt | .Lm | .Lo | .Mn | .Mc | .Me | .Nd | .Nl | .No | .Pc => true
  | _ => false

/-- The first place where one of some words stands in the letters of a page, as a whole word (`docs/open-points.md`): neither before it nor
behind it another character of a word. Large and small letters are the same. The answer has the letters of the word. -/
def firstMatch? (db : Unicode.Database) (words : List String) (letters : List Letter) : Option (List Letter) :=
  let folded (text : String) : List Nat := db.toCasefold (text.toList.map Char.toNat)
  -- Each character with the letter that it is of, and a space where a word ends without one.
  let all := ((letters.zip (none :: letters.map some)).zipIdx.flatMap fun ((one, before), i) =>
    (if before.any (!goesOn · one) then [(' ', i)] else []) ++ one.text.toList.map (·, i)).filter fun (c, _) => c != '\u00AD'
  let wanted := (words.map folded).filter (!·.isEmpty)
  let isWordAt : Option (Char × Nat) → Bool := fun one => one.any fun (c, _) => isOfWord db c
  -- What is folded has one or more numbers for each character.
  let rec take : List Nat → List (Char × Nat) → List Nat → Option (List Nat × List (Char × Nat))
    | [], left, pieces => some (pieces, left)
    | _, [], _ => none
    | word, (c, i) :: left, pieces =>
      let own := folded (.singleton c)
      if own.isPrefixOf word then take (word.drop own.length) left (i :: pieces) else none
  let rec go : (before : Option (Char × Nat)) → List (Char × Nat) → Option (List Nat)
    | _, [] => none
    | before, one :: rest =>
      let found := if isWordAt before then none else wanted.findSome? fun word => match take word (one :: rest) [] with
        | some (pieces, left) => if isWordAt left.head? then none else some pieces.reverse
        | none => none
      found <|> go (some one) rest
  (go none all).map fun pieces => pieces.eraseDups.filterMap fun i => letters[i]?

/-- All words of a document in the order of its tree (14.8.2.6.2), by white space. Where a word ends in a script without spaces is for the
languages. -/
def words (text : String) : List String := (text.split Char.isWhitespace).toStringList.filter (· != "")

/-- What is said of how to speak something (14.9.6, 0x4d7eff84; tables 354 and 355): the alphabet and the sounds, which an element inside
can say again, and the lexicons, where the first one with a word counts (0x5544837d, 0x7a133d0d). -/
structure Pronunciation where
  /-- `ipa`, `x-sampa`, `zh-Latn-pinyin`, `zh-Latn-wadegile` or another one. -/
  alphabet : String
  phoneme : Option String
  lexicons : List FileSpecification

def Tree.pronunciation (tree : Tree) (above : List Element) (element : Element) : Pronunciation :=
  let place := tree.place
  let get (one : Element) := Gen.StructureElement.get place one.entries
  { alphabet := ((element :: above).findSome? fun one => (place.find? one.entries "PhoneticAlphabet").map fun object =>
    nameIn (some (place.follow object))).getD "ipa"
    phoneme := textOf? (get element Gen.StructureElement.Phoneme)
    lexicons := match (place.find? tree.root "PronunciationLexicon").map place.follow with
      | some (.array items) => items.filterMap place.fileSpecification?
      | _ => [] }

/-- The elements that an element points to, such as its footnote (table 355, 0x520f9eb9). -/
def Tree.references (tree : Tree) (element : Element) : List (Nat × Nat) :=
  match (tree.place.find? element.entries "Ref").map tree.place.follow with
  | some (.array items) => items.filterMap tree.place.identifier?
  | _ => []

/-- The annotations and forms of a page in the order of the tree (12.5.1, 0xc2082384 of table 31; 14.8.2.5.1, 0x9168f5be), for whoever goes
from one to the next. -/
def Tree.objectsInOrder (tree : Tree) : List (Nat × Nat) := tree.items.filterMap fun
  | (.object _ identifier, _) => some identifier
  | _ => none

end Structure

/-- The annotations whose own content a tree has somewhere: those that a sequence stands in, and those that it names as a whole. -/
def Structure.Tree.annotationsIn (tree : Structure.Tree) : List (Nat × Nat) := tree.items.filterMap fun
  | (.sequence _ _ _ owner, _) => owner
  | (.object _ identifier, _) => some identifier

/-- The content of each page of a document, for its text, and that of each annotation that its tree names, if it has an appearance: what no
part of the text needs is not read. Colors say nothing here, so a device is not asked for. -/
def File.contents (file : File) (reading : Page.Reading)
    : Except Stop (List ((Nat × Nat) × List Structure.Content) × List ((Nat × Nat) × List Structure.Content)) := do
  let pages ← match file.pages with | .ok pages => pure pages | .error fault => throw (.wrong fault)
  let contentsOf := Structure.contentsOf
  let named := Std.HashSet.ofList (((← file.structure? reading.limits).map Structure.Tree.annotationsIn).getD [])
  let all ← pages.filterMapM fun page => do
    let some box := page.mediaBox? file | return none
    let (machine, context, marks, left) ← page.marks file reading {} box
    let (own, _) ← (page.annotations file).foldlM (init := ([], left)) fun (acc, budget) annotation => do
      match annotation.identifier.filter named.contains, annotation.appearance? context.place .normal with
      | some identifier, some form =>
        let (drawn, left) ← Annotation.marks context machine.state {} form annotation.area budget
        return ((identifier, contentsOf drawn) :: acc, left)
      | _, _ => return (acc, budget)
    return some ((page.identifier, contentsOf marks), own.reverse)
  return (all.map (·.1), all.flatMap (·.2))

/-- The text of a document: by its tree where it has one, and otherwise by the streams of its pages. -/
def File.text (file : File) (reading : Page.Reading) : Except Stop (List Structure.Run) := do
  let (all, annotations) ← file.contents reading
  let language := ((textOf? (Gen.Catalog.get file.place file.catalog Gen.Catalog.Lang)).map languageIn).getD ""
  match ← file.structure? reading.limits with
  | some tree =>
    let pages : Structure.Pages := { content := fun page => (all.lookup page).getD [], annotation := fun one => (annotations.lookup one).getD [] }
    return tree.elements.flatMap (tree.runs pages false language)
  | none =>
    return all.flatMap fun (_, contents) => Structure.runsOf file.place (fun _ => false) false language false contents

end Pdf
