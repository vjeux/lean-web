import Fonts.Link
import Fonts.Tree

/-!
# Structures as the standard writes them

The standard gives each structure as a table of types and names. `record` says one the same way:

```
/-- Where a table is. -/
record TableRecord in "otff" "TableRecord" where
  tableTag : Tag
  checksum : uint32
  offset : Offset32
  length : uint32
```

It makes the structure `TableRecord`, its reader `TableRecord.read`, `TableRecord.tree` for whoever walks over all of a font, and
`TableRecord.layouts`: the rows as they are written here, with the page and the caption they stand under in the standard. Every
layout is compared with the rows of the standard's own table, so a field that is missing, in the wrong place or of the wrong
type is found.

What the standard says in prose is written after the type:

- `glyphIDs : uint16[count]` is an array. The number of elements may use the fields before it, and parameters of the
  record: `record Hmtx (numGlyphs numberOfHMetrics : Nat) in …`. None of it is read before it is asked for.
- `glyphIdArray : uint16[..]` goes as far as whole elements fit, to the end of what the structure is read from.
- `records : DeviceRecord(numGlyphs)[numRecords; sizeDeviceRecord]` is an array whose elements begin so many bytes after each
  other, because the standard says that the size in the font counts.
- `regionAxes : VariationRegion(axisCount)[regionCount]` is an array of records that have a parameter themselves.
- `axisSegmentMaps : each SegmentMaps[axisCount]` is an array whose elements say themselves how long they are. They
  are read one after the other.
- `peakTuple : Tuple(axisCount) if (hasPeak tupleIndex)` is there only when the condition holds.
- `majorVersion : uint16 known 1, 2` refuses any other major version, for who doesn't know it must not read the structure
  (`otff#table-version-numbers/28`). Of a `Version16Dot16` the upper half is the major one.
- `coverageOffset : Offset16 → Coverage` leads to a structure, and counts from the start of this one. `here` is the window that
  begins with this structure.
- `scriptOffset : Offset16 → Script from list` counts from the start of another one, a parameter of the record:
  `record ScriptRecord (list : Bytes) in …`, whose array is `scriptRecords : ScriptRecord(here)[scriptCount]`.
- `lookupOffsets : Offset16[lookupCount] → Lookup` is an array of offsets, and
  `layerRecordsOffset : Offset32 → Layer[numLayerRecords]` an offset to an array.
- `paintOffset : Offset24 → "Paint table"` leads to something that has no type yet, in the standard's words.
- What is behind an offset can depend on fields after it: `indexSubtableListOffset : Offset32 → IndexSubtableList(count) from table`
  comes before `count`.

A string is what the standard has in a place where it writes no name: `reserved₁ "(reserved)" : uint16` for the name,
`offsets : "Offset16 or Offset32" GvarOffset(flags)[n]` for the type.

The standard has some structures on several pages, and gives the versions of others one after the other, the later ones with more
rows. They are written once, `to` the last row that a version has, or `without` some of them:

```
record Gdef in "gdef" "GDEF Header, version 1.0" to markAttachClassDefOffset,
    "gdef" "GDEF Header, version 1.2" to markGlyphSetsDefOffset, "gdef" "GDEF Header, version 1.3" where
```

`variants` makes one type of the formats of a structure, whose first field says which one it is, or a parameter:

```
variants Coverage by uint16 where
  | 1 => format1 : CoverageFormat1
  | 2 => format2 : CoverageFormat2

variants LookupSubtable (lookupType : Nat) by lookupType where
  | 1 => single : SingleSubst
```

`table_of` says one of the standard's tables of masks or of other numbers with a meaning, and gives each its name. What stands for
several numbers gets the first and the last one:

```
table_of LookupFlag in "chapter2" "LookupFlag bit enumeration" where
  RIGHT_TO_LEFT := 0x0001
```

and a table of tags in the same way, `cmap "Character to glyph mapping" := tag "cmap"`.
-/

namespace Fonts

/-- What the standard says a structure is: the page, the caption of the table there, and its rows, each a type and
a name. -/
structure Layout where
  page : String
  caption : String
  rows : List (String × String)
  /-- The name it has here. -/
  name : String := ""
  /-- The names of the structures that it has inside, or leads to. -/
  uses : List String := []
  /-- The structure at the start of a window, unless something else has to say how it is stored. -/
  read? : Option (Bytes → Read Tree) := none

/-- One of the standard's tables of masks or of other numbers with a meaning: the page, the caption, and its rows, each the first and
the last number, which are most often the same, and what the standard calls it. -/
structure Values where
  page : String
  caption : String
  rows : List (Int × Int × String)
deriving Repr, DecidableEq

/-- Whether one of the bits of a mask is set. -/
def has (n mask : Nat) : Bool := n &&& mask ≠ 0

/-! ## Reading fields -/

/-- The elements of an array that say themselves how long they are, and the offset after them. -/
def readEach {α : Type} (read : Bytes → Nat → Read (α × Nat)) (bytes : Bytes) (offset count : Nat) :
    Read (Array α × Nat) :=
  count.foldM (init := (Array.emptyWithCapacity (min count bytes.size), offset)) fun _ _ (all, offset) => do
    let (x, offset) ← read bytes offset
    return (all.push x, offset)

/-- A field that is there only when a condition holds, and the offset after it. -/
def readIf {α : Type} (condition : Prop) [Decidable condition] (read : Bytes → Nat → Read (α × Nat)) (bytes : Bytes)
    (offset : Nat) : Read (Option α × Nat) :=
  if condition then return (fun (x, offset) => (some x, offset)) (← read bytes offset) else return (none, offset)

/-- A value, and the offset after it. -/
def Shape.readThen {α : Type} (shape : Shape α) (bytes : Bytes) (offset : Nat) : Read (α × Nat) :=
  return (← shape.read bytes offset, offset + shape.size)

/-- An array, and the offset after it. -/
def Elems.readThen {α : Type} (shape : Shape α) (count : Nat) (bytes : Bytes) (offset : Nat) :
    Read (Elems α × Nat) :=
  return (← Elems.of shape bytes offset count, offset + count * shape.size)

/-- A field with the major version of a structure, and the offset after it. A structure is not read when its major version is not known
(`otff#table-version-numbers/28`): nobody could say what its bytes mean. A `Version16Dot16` has it in its upper half.
[`otff#table-version-numbers/14,20-22`] -/
def readKnown (name : String) (isPacked : Bool) (known : List Nat) (read : Bytes → Nat → Read (Nat × Nat)) (bytes : Bytes)
    (offset : Nat) : Read (Nat × Nat) := do
  let (version, offset) ← read bytes offset
  if known.contains (if isPacked then version / 0x10000 else version) then return (version, offset)
  else .error (.version name)

/-- An array whose elements begin `size` bytes after each other. -/
def Shape.every {α : Type} (shape : Shape α) (size : Nat) : Shape α := { shape with size }

/-- An array whose records begin as many bytes after each other as the font says, and the offset after it. Records that are longer have
something after the fields that are known. Shorter ones would lie in each other. -/
def Elems.readEvery {α : Type} (name : String) (shape : Shape α) (size count : Nat) (bytes : Bytes) (offset : Nat) :
    Read (Elems α × Nat) :=
  if count ≠ 0 ∧ size < shape.size then throw s!"an array with less room for a record than {name} needs"
  else Elems.readThen (shape.every size) count bytes offset

/-! ## The commands -/

/-- The parameters of a structure that is inside of another one. -/
syntax recordArgs := "(" term,+ ")"

/-- The type of a field: the name of a data type or of a record, its parameters in parentheses, the number of
elements of an array in brackets, `each` before it when the elements have different sizes, where an offset leads, `if` with the condition
under which the field is there, and the major versions that are known. A string before all of it is the standard's text for the type. -/
syntax fieldType := (str)? (&"each ")? ident (noWs recordArgs)? (noWs "[" (".." <|> (term (";" term)?)) "]")?
  (" → " (str <|> (ident (noWs recordArgs)? (noWs "[" term "]")?)) (" from " ident)?)? (" if " "(" term ")")?
  (&" known " num,+)?

/-- One row of a record. A string after the name is the standard's text for the name. -/
syntax recordField := atomic((docComment)? ident (ppSpace str)? " : ") fieldType

/-- A place of the standard that has the structure: the page, the caption, and the last field that it has there, if it is not the
last one, or those that it does not have. -/
syntax recordPlace := str ppSpace str (&" to " ident)? (&" without " ident+)?

/-- A structure of a font, written as the standard's table for it. One without a place is a part of such a table, or described in prose. -/
scoped syntax (name := recordCommand) (docComment)? "record " ident bracketedBinder* (" in " recordPlace,+)? " where"
  (ppIndent(ppLine recordField))* : command

/-- One format of a structure: the number that says it, a name, and the record. -/
syntax recordFormat := "| " num " => " ident " : " ident (noWs recordArgs)?

/-- One type for the formats of a structure. The first field says which one it is, or a parameter. -/
scoped syntax (name := variantsCommand) (docComment)? "variants " ident bracketedBinder* " by " ident " where"
  (ppIndent(ppLine recordFormat))* : command

/-- A number, some by the first and the last one, or a tag: `tag "cmap"`. -/
syntax valueOf := (&"tag " str) <|> (("-" noWs)? num (&" to " num)?)

/-- A number with its name. A string after the name is the standard's text for it. -/
syntax valueRow := atomic((docComment)? ident (ppSpace str)? " := ") valueOf

/-- A table of masks, of other numbers or of tags. The standard can have it on several pages, with some of its rows. -/
scoped syntax (name := valuesCommand) (docComment)? "table_of " ident " in " recordPlace,+ " where"
  (ppIndent(ppLine valueRow))* : command

namespace Record
open Lean

/-- What a value of a type is in Lean, how it is stored, and how it is seen as a tree. -/
structure Meaning where
  value : Term
  shape : Term
  tree : Term

/-- The meaning of a data type or of a record of this name. -/
def meaning (type : Ident) (args : Array Term) : MacroM Meaning := do
  let name := type.getId
  let number (value : Term) : MacroM Meaning := do
    return ⟨value, type, ← `(fun (n : $value) => Tree.number $(quote (toString name)) (Shape.size $type) n)⟩
  match name with
  | `uint8 | `uint16 | `uint24 | `uint32 | `UFWORD | `Offset8 | `Offset16 | `Offset24 | `Offset32 | `Version16Dot16 =>
    number (← `(Nat))
  | `int8 | `int16 | `int32 | `Fixed | `FWORD | `F2DOT14 | `LONGDATETIME => number (← `(Int))
  | `Tag => return ⟨type, ← `(Tag.shape), ← `(Tree.tag)⟩
  | name => return ⟨type, ← `($(mkIdentFrom type (name ++ `shape)) $args*), mkIdentFrom type (name ++ `tree)⟩

/-- A piece of source text, as it was written. -/
def sourceText (s : Syntax) : String :=
  match s.getSubstring? (withLeading := false) (withTrailing := false) with
  | some t => t.toString
  | none => ""

/-- The names a record's parameters bind. -/
def binderNames (binders : Array (TSyntax `Lean.Parser.Term.bracketedBinder)) : MacroM (Array Ident) := do
  let mut names := #[]
  for binder in binders do
    match binder with
    | `(bracketedBinder| ($xs:ident* : $_)) => names := names ++ xs
    | _ => Macro.throwErrorAt binder "a parameter is written (name : Type)"
  return names

/-- Whether a term of this depth uses one of the names. -/
def mentions (names : Array Ident) : (depth : Nat) → Syntax → Bool
  | 0, _ => true
  | depth + 1, s =>
    (s.isIdent && names.any (·.getId = s.getId.getRoot)) || s.getArgs.any (mentions names depth)

/-- The parameters in parentheses. -/
def argsOf (args? : Option (TSyntax ``recordArgs)) : MacroM (Array Term) := do
  let some args := args? | return #[]
  let `(recordArgs| ($all,*)) := args | Macro.throwErrorAt args "parameters are written (a, b)"
  return all.getElems

/-- A name for whoever reads: that of a type, or the standard's words. -/
def lastName (type : Ident) : String := match type.getId with
  | .str _ s => s
  | name => toString name

/-- What a fault calls a structure: its name, with the module's before it where several modules have one of that name. -/
def nameOf (type : Ident) : MacroM String := do
  let inside := (← Macro.getCurrNamespace).replacePrefix `Fonts .anonymous
  return if type.getId = `Header then toString (inside ++ type.getId) else lastName type

/-- The window that begins with the structure. -/
def here : Ident := mkIdent `here

/-- The rows that a place of the standard has: those to a last one, or all, without some. -/
def rowsAt (ids : Array Ident) (rows : Array Term) (last? : Option Ident) (others? : Option (Array Ident)) :
    MacroM (Array Term) := do
  let row (name : Ident) : MacroM Nat := do
    let some k := ids.findIdx? (·.getId = name.getId) | Macro.throwErrorAt name "no row of this name"
    return k
  let last ← last?.elim (pure (rows.size - 1)) row
  let others ← (others?.getD #[]).mapM row
  return (Array.range (last + 1)).filterMap fun k => if others.contains k then none else rows[k]?

macro_rules
  | `($[$doc:docComment]? record $name:ident $params:bracketedBinder* $[in $places:recordPlace,*]? where
      $fields:recordField*) => do
    let mut docs : Array (Option (TSyntax `Lean.Parser.Command.docComment)) := #[]
    let mut ids : Array Ident := #[]
    let mut types : Array Term := #[]
    let mut rows : Array Term := #[]
    let mut trees : Array Term := #[]
    let mut uses : Array String := #[]
    let mut size : Term ← `(0)
    let mut isFixed := true
    let mut needsHere := false
    -- what reads the fields and goes on, from the last to the first
    let mut steps : Array (Term → MacroM Term) := #[]
    -- what the fields are made of in the end: offsets become links when all fields are there
    let mut finals : Array Term := #[]
    for field in fields do
      let `(recordField| $[$fieldDoc:docComment]? $id:ident $[$standard:str]? : $type:fieldType) := field
        | Macro.throwErrorAt field "a field is written name : type"
      -- the parts of the type
      let part (k : Nat) := type.raw[k]
      let standardType? : Option String := (part 0)[0].isStrLit?
      let isEach := (part 1).getNumArgs ≠ 0
      let typeName : Ident := ⟨part 2⟩
      let args ← argsOf (if (part 3).getNumArgs = 0 then none else some ⟨(part 3)[0]⟩)
      let array := part 4
      let isArray := array.getNumArgs ≠ 0
      -- `[`, then `..` or a number of elements with the bytes from one to the next
      let inside := array[1]
      let toTheEnd := isArray && inside.isOfKind `token.«..»
      let count? : Option Term := if isArray && !toTheEnd then some ⟨inside[0]⟩ else none
      let stride? : Option Term := if isArray && !toTheEnd && inside[1].getNumArgs ≠ 0 then some ⟨inside[1][1]⟩ else none
      let arrow := part 5
      let condition? : Option Term := if (part 6).getNumArgs = 0 then none else some ⟨(part 6)[2]⟩
      let m ← meaning typeName args
      let mut shape := m.shape
      let mut tree := m.tree
      -- the Lean type of a value, and what makes a link of an offset
      let mut value := m.value
      let mut made? : Option Term := none
      if arrow.getNumArgs = 0 then
        match typeName.getId with
        | `uint8 | `uint16 | `uint24 | `uint32 | `UFWORD | `Offset8 | `Offset16 | `Offset24 | `Offset32 | `Version16Dot16
        | `int8 | `int16 | `int32 | `Fixed | `FWORD | `F2DOT14 | `LONGDATETIME | `Tag => pure ()
        | _ => uses := uses.push (lastName typeName)
      else
        let base? : Option Term := if arrow[2].getNumArgs = 0 then none else some ⟨arrow[2][1]⟩
        let base : Term := base?.getD here
        if base?.isNone then needsHere := true
        let offset := quote (lastName typeName)
        let target := arrow[1]
        match target.isStrLit? with
        | some words =>
          value ← `(Place)
          made? := some (← `(fun (n : Nat) => ({ offset := n, base := $base } : Place)))
          tree ← `(Tree.ofPlace $offset (Shape.size $typeName) $(quote words))
        | none =>
          let to : Ident := ⟨target[0]⟩
          let toArgs ← argsOf (if target[1].getNumArgs = 0 then none else some ⟨target[1][0]⟩)
          let toArray? : Option Term := if target[2].getNumArgs = 0 then none else some ⟨target[2][1]⟩
          uses := uses.push (lastName to)
          let toTree := mkIdentFrom to (to.getId ++ `tree)
          let (there, read, name, treeThere) ← match toArray? with
            | none => pure ((← `($to)), (← `($(mkIdentFrom to (to.getId ++ `read)) $toArgs* bytes)), lastName to, (← `($toTree)))
            | some n => pure ((← `(Elems $to)), (← `(Elems.of ($(mkIdentFrom to (to.getId ++ `shape)) $toArgs*) bytes 0 $n)),
              s!"{lastName to}[]", (← `(Tree.ofElems $toTree)))
          value ← `(Link $there)
          made? := some (← `(fun (n : Nat) => ({ offset := n, base := $base, target := fun bytes => $read } : Link $there)))
          tree ← `(Tree.ofLink $offset (Shape.size $typeName) $(quote name) $treeThere)
      let whole := shape
      if let some n := stride? then shape ← `(Shape.every $shape $n)
      if mentions #[here] 100 type then needsHere := true
      let nameText := match standard with
        | some s => s.getString
        | none => match count?, toTheEnd with
          | some n, _ => s!"{id.getId}[{sourceText n}]"
          | none, true => s!"{id.getId}[]"
          | none, false => toString id.getId
      rows := rows.push (← `(($(quote (standardType?.getD (toString typeName.getId))), $(quote nameText))))
      if isEach || toTheEnd || [part 3, part 4, part 6].any (mentions ids 100) then isFixed := false
      let mut fieldValue := value
      let mut fieldSize ← `(Shape.size $shape)
      let mut reader ← `(Shape.readThen $shape)
      let mut made := made?
      if isArray then
        if let some f := made? then made := some (← `(Elems.map $f))
        let n : Term ← match count? with
          | some n => pure n
          | none => `((Bytes.size bytes - offset) / Shape.size $shape)
        if isEach then
          fieldValue ← `(Array $value)
          tree ← `(Tree.ofArray $tree)
          reader ← `(fun bytes offset => readEach (fun bytes offset =>
            $(mkIdentFrom typeName (typeName.getId ++ `readThen)) $args* bytes offset) bytes offset $n)
        else
          fieldValue ← `(Elems $value)
          fieldSize ← `($n * Shape.size $shape)
          tree ← `(Tree.ofElems $tree)
          reader ← match stride? with
            | some bytes => `(Elems.readEvery $(quote (lastName typeName)) $whole $bytes $n)
            | none => `(Elems.readThen $shape $n)
      else if isEach then Macro.throwErrorAt type "`each` is for an array"
      if let some c := condition? then
        if let some f := made then made := some (← `(Option.map $f))
        fieldValue ← `(Option $fieldValue)
        fieldSize ← `(if $c then $fieldSize else 0)
        tree ← `(Tree.ofOption $tree)
        let inner := reader
        reader ← `(readIf $c $inner)
      if (part 7).getNumArgs ≠ 0 then
        let known : Array Term := (part 7)[1].getSepArgs.map fun number => ⟨number⟩
        let inner := reader
        let isPacked := typeName.getId = `Version16Dot16
        reader ← `(readKnown $(quote (← nameOf name)) $(if isPacked then mkIdent `true else mkIdent `false) [$known,*] $inner)
      if isFixed then size ← `($size + $fieldSize)
      let read := reader
      steps := steps.push fun body => `(Except.bind ($read bytes offset) fun ($id, offset) => $body)
      types := types.push fieldValue
      docs := docs.push fieldDoc
      ids := ids.push id
      -- the standard's name, unless it has none
      let nameThere := match (nameText.splitOn "[").headD "" with
        | "" => toString id.getId
        | name => name
      trees := trees.push (← `(($(quote nameThere), $tree (x.$id))))
      finals := finals.push (← match made with
        | some f => `($f $id)
        | none => `($id))
    let mut body ← `(Except.ok ({ $[$ids:ident := $finals:term],* }, offset))
    for step in steps.reverse do body ← step body
    if needsHere then
      body ← `(Except.bind (Bytes.drop bytes offset) fun $here => $body)
      size ← `(let $here := Bytes.empty; $size)
    let sub (s : Name) := mkIdentFrom name (name.getId ++ s)
    let args ← binderNames params
    let mut commands := #[]
    commands := commands.push (← `($[$doc:docComment]? structure $name where
      $[$[$docs:docComment]? $ids:ident : $types:term]*
      deriving Inhabited))
    commands := commands.push (← `(
      /-- The record at an offset, and the offset after it. -/
      def $(sub `readThen) $params:bracketedBinder* (bytes : Bytes) (offset : Nat := 0) : Read ($name × Nat) := $body))
    commands := commands.push (← `(
      /-- The record at an offset. -/
      def $(sub `read) $params:bracketedBinder* (bytes : Bytes) (offset : Nat := 0) : Read $name :=
        Except.map Prod.fst ($(sub `readThen) $args* bytes offset)))
    if isFixed then
      commands := commands.push (← `(
        /-- How the record is stored in an array. -/
        def $(sub `shape) $params:bracketedBinder* : Shape $name :=
          ⟨$size, fun bytes offset => $(sub `read) $args* bytes offset⟩))
    commands := commands.push (← `(
      /-- The record with the names of its fields. -/
      def $(sub `tree) (x : $name) : Tree := .fields $(quote (lastName name)) [$trees,*]))
    let mut layouts : Array Term := #[]
    let readThere ← if args.isEmpty then `(some fun bytes => Except.map $(sub `tree) ($(sub `read) bytes)) else `(none)
    -- a part has a layout too, from which the whole one is put together
    let mut there : Array (Term × Term × Array Term) := #[]
    match places with
    | none => there := #[(quote "", quote "", rows)]
    | some places =>
      for place in places.getElems do
        let `(recordPlace| $page:str $caption:str $[to $last?:ident]? $[without $others?:ident*]?) := place
          | Macro.throwErrorAt place "a place is a page and a caption"
        there := there.push (page, caption, ← rowsAt ids rows last? others?)
    for (page, caption, rowsThere) in there do
      layouts := layouts.push (← `(
        { page := $page, caption := $caption, rows := [$rowsThere,*], name := $(quote (lastName name)), uses := $(quote uses.toList),
          read? := $readThere }))
    commands := commands.push (← `(
      /-- The rows as they are written here, for the comparison with the standard's. -/
      def $(sub `layouts) : List Layout := [$layouts,*]))
    return mkNullNode commands

macro_rules
  | `($[$doc:docComment]? variants $name:ident $params:bracketedBinder* by $kind:ident where $formats:recordFormat*) => do
    let sub (s : Name) := mkIdentFrom name (name.getId ++ s)
    -- a parameter says the format, or the first field does
    let isGiven := (← binderNames params).any (·.getId = kind.getId)
    let format : Term ← if isGiven then `(Except.ok $kind) else `(Shape.read $kind bytes offset)
    let what := if isGiven then toString kind.getId else "format"
    let mut cases : Array Ident := #[]
    let mut types : Array Ident := #[]
    -- what the first field says and what is read then, and each case with its tree
    let mut numbers : Array Term := #[]
    let mut readers : Array Term := #[]
    let mut patterns : Array Term := #[]
    let mut trees : Array Term := #[]
    for format in formats do
      let `(recordFormat| | $number:num => $case:ident : $type:ident $[$args?:recordArgs]?) := format
        | Macro.throwErrorAt format "a format is written | number => name : type"
      let constructor := mkIdentFrom case (name.getId ++ case.getId)
      cases := cases.push case
      types := types.push type
      numbers := numbers.push number
      readers := readers.push
        (← `(Except.map $constructor ($(mkIdentFrom type (type.getId ++ `read)) $(← argsOf args?)* bytes offset)))
      patterns := patterns.push (← `($constructor table))
      trees := trees.push (← `($(mkIdentFrom type (type.getId ++ `tree)) table))
    numbers := numbers.push (← `(_))
    readers := readers.push (← `(throw $(quote s!"an unknown {what} of {lastName name}")))
    return mkNullNode #[
      ← `($[$doc:docComment]? inductive $name where
        $[| $cases:ident (table : $types)]*
        deriving Inhabited),
      ← `(/-- The structure at an offset, in the format that says which one it is. -/
        def $(sub `read) $params:bracketedBinder* (bytes : Bytes) (offset : Nat := 0) : Read $name :=
          Except.bind $format fun format => match format with
          $[| $numbers => $readers]*),
      ← `(/-- The structure with the names of its fields. -/
        def $(sub `tree) (x : $name) : Tree := match x with
          $[| $patterns => $trees]*),
      ← `(/-- The structures that it can be. -/
        def $(sub `formats) : List String := $(quote (types.map lastName).toList))]

macro_rules
  | `($[$doc:docComment]? table_of $name:ident in $places:recordPlace,* where $rows:valueRow*) => do
    let mut commands := #[]
    let mut ids : Array Ident := #[]
    let mut all : Array Term := #[]
    for row in rows do
      let `(valueRow| $[$rowDoc:docComment]? $id:ident $[$standard?:str]? := $value:valueOf) := row
        | Macro.throwErrorAt row "a row is written name := number"
      let words := (standard?.map (·.getString)).getD (toString id.getId)
      let id' := mkIdentFrom id (name.getId ++ id.getId)
      ids := ids.push id
      if let `(valueOf| tag $tag:str) := value then
        commands := commands.push (← `($[$rowDoc:docComment]? def $id' : Tag := .of $tag))
        all := all.push (← `((Int.ofNat (Tag.code $id'), Int.ofNat (Tag.code $id'), $(quote words))))
        continue
      let `(valueOf| $[-%$minus?]? $n:num $[to $last?:num]?) := value | Macro.throwErrorAt value "a value is a number or a tag"
      commands := commands.push (← match minus?, last? with
        | none, none => `($[$rowDoc:docComment]? @[match_pattern] def $id' : Nat := $n)
        | none, some last => `($[$rowDoc:docComment]? def $id' : Nat × Nat := ($n, $last))
        | some _, none => `($[$rowDoc:docComment]? def $id' : Int := -$n)
        | some _, some _ => Macro.throwErrorAt row "a number below 0 stands alone")
      all := all.push (← if minus?.isSome then `((-$n, -$n, $(quote words))) else `(($n, $(last?.getD n), $(quote words))))
    let mut tables : Array Term := #[]
    for place in places.getElems do
      let `(recordPlace| $page:str $caption:str $[to $last?:ident]? $[without $others?:ident*]?) := place
        | Macro.throwErrorAt place "a place is a page and a caption"
      let rowsThere ← rowsAt ids all last? others?
      tables := tables.push (← `({ page := $page, caption := $caption, rows := [$rowsThere,*] }))
    commands := commands.push (← `($[$doc:docComment]? def $(mkIdentFrom name (name.getId ++ `tables)) : List Values := [$tables,*]))
    return mkNullNode commands

end Record

end Fonts
