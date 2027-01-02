import Rust.Names.Resolve

/-!
# The built-in derives (attributes.derive)

"The built-in derives include the `automatically_derived` attribute on the implementations they generate." (attributes.derive.built-in-automatically_derived) What each of them writes is what
the library documents of it under "Derivable", and for `Clone` and `PartialEq` the Reference shows it (attributes.derive.intro). Each is a transcriber like that of any macro: the code below is
Rust, and `$` names what the definition of the type gives.
-/

namespace Rust.Names

open Grammar Grammar.Reference Lexer Syntax Macro

/-- A transcriber from its text. -/
def template (bound : List String) (text : String) : List Transcriber :=
  match tokens .e2024 identifiers text.toList with
  | .ok all =>
    let classes := Syntax.classes .e2024
    let words := all.map fun token => classes.word { token with offset := 0 }
    transcribersOf true bound (words.length + 1) words
  | _ => []

/-- What a derive knows of a type: `$name`, `$params` with a bound of the trait on each type parameter, `$args`, `$wheres`, and its variants, or the struct itself, each with its `$path` and its
fields. -/
def namesOfDerive : List String := ["name", "params", "args", "wheres", "constness", "path", "label", "field", "a", "b", "first", "shown"]

def header : String := "#[automatically_derived] $constness impl < $params > "
def target : String := " for $name < $args > where $wheres "

/-- `a_0` and `b_0` are the fields of `self` and of `other`. -/
def templates : List (String × List Transcriber) :=
  [("Clone", header ++ "$crate::clone::Clone" ++ target ++ "{ #[inline] fn clone(&self) -> Self { match self {
      $( $path { $( $field: $a, )* } => $path { $( $field: $crate::clone::Clone::clone($a), )* }, )* } } }"),
   ("CloneByCopy", header ++ "$crate::clone::Clone" ++ target ++ "{ #[inline] fn clone(&self) -> Self { *self } }"),
   ("CloneNothing", header ++ "$crate::clone::Clone" ++ target ++ "{ #[inline] fn clone(&self) -> Self { match *self { } } }"),
   ("Copy", header ++ "$crate::marker::Copy" ++ target ++ "{ }"),
   ("Debug", header ++ "$crate::fmt::Debug" ++ target ++ "{ fn fmt(&self, f: &mut $crate::fmt::Formatter<'_>) -> $crate::fmt::Result { match self { $( $path { $( $field: $a, )* } => $shown, )* } } }"),
   ("DebugNothing", header ++ "$crate::fmt::Debug" ++ target ++ "{ fn fmt(&self, f: &mut $crate::fmt::Formatter<'_>) -> $crate::fmt::Result { match *self { } } }"),
   ("Default", header ++ "$crate::default::Default" ++ target ++ "{ #[inline] fn default() -> Self { $( $path { $( $field: $crate::default::Default::default(), )* } )* } }"),
   ("PartialEq", "#[automatically_derived] impl < $params > $crate::marker::StructuralPartialEq" ++ target ++ "{ } " ++
      header ++ "$crate::cmp::PartialEq" ++ target ++ "{ #[inline] fn eq(&self, other: &Self) -> bool { match (self, other) {
      $( ($path { $( $field: $a, )* }, $path { $( $field: $b, )* }) => true $( && $crate::cmp::PartialEq::eq($a, $b) )*, )* _ => false } } }"),
   ("PartialEqNothing", header ++ "$crate::cmp::PartialEq" ++ target ++ "{ #[inline] fn eq(&self, other: &Self) -> bool { match *self { } } }"),
   ("Eq", header ++ "$crate::cmp::Eq" ++ target ++ "{ }"),
   ("PartialOrd", header ++ "$crate::cmp::PartialOrd" ++ target ++ "{ #[inline] fn partial_cmp(&self, other: &Self) -> $crate::option::Option<$crate::cmp::Ordering> { match (self, other) {
      $( ($path { $( $field: $a, )* }, $path { $( $field: $b, )* }) => {
        $( match $crate::cmp::PartialOrd::partial_cmp($a, $b) { $crate::option::Option::Some($crate::cmp::Ordering::Equal) => { } other => return other } )*
        $crate::option::Option::Some($crate::cmp::Ordering::Equal) } )*
      _ => $crate::cmp::PartialOrd::partial_cmp(&$crate::intrinsics::discriminant_value(self), &$crate::intrinsics::discriminant_value(other)) } } }"),
   ("Ord", header ++ "$crate::cmp::Ord" ++ target ++ "{ #[inline] fn cmp(&self, other: &Self) -> $crate::cmp::Ordering { match (self, other) {
      $( ($path { $( $field: $a, )* }, $path { $( $field: $b, )* }) => {
        $( match $crate::cmp::Ord::cmp($a, $b) { $crate::cmp::Ordering::Equal => { } other => return other } )*
        $crate::cmp::Ordering::Equal } )*
      _ => $crate::cmp::Ord::cmp(&$crate::intrinsics::discriminant_value(self), &$crate::intrinsics::discriminant_value(other)) } } }"),
   ("Hash", header ++ "$crate::hash::Hash" ++ target ++ "{ fn hash<__H: $crate::hash::Hasher>(&self, state: &mut __H) { match self { $( $path { $( $field: $a, )* } => { $first $( $crate::hash::Hash::hash($a, state); )* } )* } } }"),
   ("HashNothing", header ++ "$crate::hash::Hash" ++ target ++ "{ fn hash<__H: $crate::hash::Hasher>(&self, state: &mut __H) { match *self { } } }"),
   ("ConstParamTy", header ++ "$crate::marker::ConstParamTy_" ++ target ++ "{ }")].map fun (name, text) => (name, template namesOfDerive text)

/-- The trait that each of them bounds the type parameters with. -/
def boundOfDerive : List (String × String) :=
  [("Clone", "$crate::clone::Clone"), ("Copy", "$crate::marker::Copy"), ("Debug", "$crate::fmt::Debug"), ("Default", "$crate::default::Default"), ("PartialEq", "$crate::cmp::PartialEq"),
   ("Eq", "$crate::cmp::Eq"), ("PartialOrd", "$crate::cmp::PartialOrd"), ("Ord", "$crate::cmp::Ord"), ("Hash", "$crate::hash::Hash"), ("ConstParamTy", "$crate::marker::ConstParamTy_")]

/-- A field as a derive sees it: its name, which is a number in a tuple struct, and its type. -/
structure Field where
  name : List Word
  type : List Word
  tree : Node

/-- A variant, or the struct itself. -/
structure Variant where
  path : List Word
  name : String
  /-- Whether its fields have names, numbers, or whether it has none. -/
  hasNames : Bool
  isUnit : Bool
  fields : List Field

section
variable (grammar : Ready.Grammar) (options : List Option')

/-- The fields that are compiled. -/
def fieldsOf (tree : Node) : Checked (List Field) := do
  let named := match part? .StructFields tree with
    | some all => partsNamed .StructField all
    | none => []
  let numbered := match part? .TupleFields tree with
    | some all => partsNamed .TupleField all
    | none => []
  let mut out := []
  for field in named do
    if (← active grammar options (attributesOf field)).isSome then
      let name := (partsOf field).findSome? fun part => (wordOf? part).bind fun word => if word.ident?.isSome then some word else none
      out := out ++ [{ name := name.toList, type := ((part? .«Type» field).map (·.leaves)).getD [], tree := field }]
  for field in numbered do
    if (← active grammar options (attributesOf field)).isSome then
      out := out ++ [{ name := [numberWord out.length 0], type := ((part? .«Type» field).map (·.leaves)).getD [], tree := field }]
  return out

end

/-- The word for a name or a sign of ours. -/
def plainWord (text : String) (offset : Nat := 0) : Word :=
  let classes := plainClasses
  classes.word { is := if text.length == 1 && !(text.any Char.isAlphanum) then .PUNCTUATION else .IDENTIFIER_OR_KEYWORD, body := text, offset }
where
  plainClasses : Classes := Syntax.classes .e2024

def stringWord (text : String) : Word := (Syntax.classes .e2024).word { is := .STRING_LITERAL, body := quoted text, offset := 0 }

/-- Words with a comma behind each. -/
def listed' (all : List (List Word)) : List Word := all.flatMap fun own => own ++ [plainWord ","]

mutual
/-- The paths in a type that begin with one of these type parameters and go on from it, as `I::Item`: a derive bounds them too. -/
def projections (params : List String) : Node → List (List Word)
  | .leaf (.fragment _ tree) => projections params tree
  | .leaf _ => []
  | .node .TypePath parts =>
    let names := namesOfPaths parts
    let own := if names.length > 1 && (names.head?.any fun first => params.contains first.name) then [leaves parts] else []
    own ++ projectionsIn params parts
  | .node _ parts => projectionsIn params parts

def projectionsIn (params : List String) : List Node → List (List Word)
  | [] => []
  | part :: parts => projections params part ++ projectionsIn params parts
end

/-- What a built-in derive writes for a type, as words, or the rule that it breaks. `mark` is the expansion's. -/
def derived (name : String) (isConst : Bool) (mark : Nat → Nat) (item : Item) (children : List Item) (fields : Node → Checked (List Field)) : Checked (List Word) := do
  let tree := item.tree
  let offset := item.name.offset
  let bound := template [] ((boundOfDerive.lookup name).getD "")
  let trait' ← ofExcept ("attributes.derive.built-in", offset) (transcribeAll mark [] 0 bound)
  let self := plainWord item.name.name offset
  let self := if item.name.isRaw then .token { is := .RAW_IDENTIFIER, body := "r#" ++ item.name.name, offset } self.cls item.name.mark else self.withMark item.name.mark
  let variantOf (tree : Node) (path : List Word) (name : String) : Checked Variant := do
    let fields ← fields tree
    let hasNames := (part? .StructFields tree).isSome || hasSign "{" tree
    return { path, name, hasNames, isUnit := !hasNames && (part? .TupleFields tree).isNone && !hasSign "(" tree, fields }
  let isEnum := match item.kind with | .enum _ => true | _ => false
  let isUnion := item.kind == .union
  let variants ← if isEnum then children.mapM fun child => do
      let inside := (part? .EnumVariantTuple child.tree).getD ((part? .EnumVariantStruct child.tree).getD (.node .EnumVariant []))
      let own := if child.name.isRaw then Word.token { is := .RAW_IDENTIFIER, body := "r#" ++ child.name.name, offset := child.name.offset } (Syntax.texts.size + 2) 0 else plainWord child.name.name child.name.offset
      variantOf inside [self, plainWord "::" , own] child.name.name
    else if isUnion then pure [] else do pure [← variantOf tree [self] item.name.name]
  let params := ((part? .GenericParams tree).map (partsNamed .GenericParam)).getD []
  let kinds := params.filterMap fun param => (partsOf param).find? fun part => !isA .OuterAttribute part
  let typeNames := kinds.filterMap fun own => if isA .TypeParam own then (ident? own).map (·.name) else none
  let paramWords := kinds.map fun own => match own with
    | .node .TypeParam parts =>
      let bounds := ((part? .Bounds own).map (·.leaves)).getD []
      let name := (parts.head?.map (·.leaves)).getD []
      /- "The `Clone` derive macro does likewise for `Clone`": a bound on each type parameter. -/
      let isBounded := !(isEnum && name' == "Default")
      name ++ [plainWord ":"] ++ (if isBounded then trait' ++ [plainWord "+"] else []) ++ bounds
    | .node .ConstParam parts => leaves (parts.takeWhile fun part => !((wordOf? part).any (·.hasText "=")))
    | own => own.leaves
  let argWords := kinds.map fun own => match own with
    | .node .LifetimeParam parts => ((parts.head?.map (·.leaves)).getD [])
    | own => ((partsOf own).findSome? fun part => (wordOf? part).bind fun word => if word.ident?.isSome && !word.hasText "const" then some [word] else none).getD []
  let wheres := ((part? .WhereClause tree).map fun clause => (partsNamed .WhereClauseItem clause).map (·.leaves)).getD []
  let others := (variants.flatMap (·.fields)).flatMap fun field => projections typeNames field.tree
  let others := if name == "Default" && isEnum then [] else others.map fun path => path ++ [plainWord ":"] ++ trait'
  let isPacked := item.attributes.any fun own => own.is "repr" && match own.input with | .list words => words.any (·.hasText "packed") | _ => false
  let chosen ← if name == "Default" && isEnum then do
      /- "You do this by placing the `#[default]` attribute on the variant." (core::default::Default) -/
      let withMark := (children.zip variants).filter fun (child, _) => hasAttribute' "default" child.attributes
      /- "You need to choose which unit variant will be default": one, with nothing behind the name of the attribute, and of which nobody has to expect more fields. -/
      match withMark with
      | [(child, own)] =>
        let marks := child.attributes.filter (·.is "default")
        let isPlain := match marks with
          | [{ input := .none, .. }] => true
          | _ => false
        if own.isUnit && isPlain && !hasAttribute' "non_exhaustive" child.attributes then .ok [own] else .refuse "attributes.derive.built-in" ⟨0, offset⟩
      | _ => .refuse "attributes.derive.built-in" ⟨0, offset⟩
    else .ok variants
  let which := if name == "Clone" && (isUnion || isPacked) then "CloneByCopy" else if isEnum && variants.isEmpty && name != "Copy" && name != "Eq" then name ++ "Nothing" else name
  let some code := templates.lookup which | .unsupported "attributes.derive.built-in" ⟨0, offset⟩
  let each (f : Variant → Bound) : Bound := .many (chosen.map f)
  let fieldNames (letter : String) (own : Variant) : Bound := .many ((List.range own.fields.length).map fun i => .one [(plainWord s!"__{letter}_{i}").withMark (mark 0)])
  let shown (own : Variant) : List Word :=
    let call (start : String) : List Word := ((transcribeAll mark [] 0 (template [] ("$crate::fmt::Formatter::" ++ start))).toOption).getD []
    let value (i : Nat) : List Word := [plainWord "&", (plainWord s!"__a_{i}").withMark (mark 0)]
    if own.isUnit then call "write_str" ++ [plainWord "("] ++ [(plainWord "f").withMark (mark 0), plainWord ",", stringWord own.name, plainWord ")"]
    else
      let begin' := call (if own.hasNames then "debug_struct" else "debug_tuple") ++ [plainWord "(", (plainWord "f").withMark (mark 0), plainWord ",", stringWord own.name, plainWord ")"]
      let middle := (own.fields.mapIdx fun i field =>
        [plainWord ".", plainWord "field", plainWord "("] ++ (if own.hasNames then [stringWord ((field.name.head?.bind Word.ident? |>.map (·.name)).getD ""), plainWord ","] else []) ++ value i ++ [plainWord ")"]).flatten
      begin' ++ middle ++ [plainWord ".", plainWord "finish", plainWord "(", plainWord ")"]
  /- Of an enum with several variants, the hash takes in which one it is. -/
  let first := if isEnum && variants.length > 1 then
      ((transcribeAll mark [] 0 (template [] "$crate::hash::Hash::hash(&$crate::intrinsics::discriminant_value(self), state);")).toOption).getD []
    else []
  let bindings : Bindings :=
    [("name", .one [self]), ("params", .one (listed' paramWords)), ("args", .one (listed' argWords)), ("wheres", .one (listed' (wheres ++ others))),
     ("constness", .one (if isConst then [plainWord "const"] else [])),
     ("path", each fun own => .one own.path), ("field", each fun own => .many (own.fields.map fun field => .one field.name)), ("a", each (fieldNames "a")), ("b", each (fieldNames "b")),
     ("shown", each fun own => .one (shown own)), ("first", each fun _ => .one first)]
  ofExcept ("attributes.derive.built-in", offset) (transcribeAll mark bindings 0 code)
where
  name' : String := name
  hasAttribute' (name : String) (all : List Attribute) : Bool := all.any (·.is name)
  ofExcept {α : Type} (why : String × Nat) : Except Nat α → Checked α
    | .ok own => .ok own
    | .error _ => .refuse why.1 ⟨0, why.2⟩

end Rust.Names
