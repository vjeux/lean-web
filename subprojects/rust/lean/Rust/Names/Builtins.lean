import Rust.Names.Resolve
import Rust.Syntax.Check
import Rust.Gen.Reference.Features

/-!
# What built-in attributes may have, and where they may stand (attributes)

"Built-in attributes" are those of the language prelude (names.preludes.lang.entities). Each has a rule for its syntax and one for the forms that it "may be applied to", and where that
rule says that `rustc` "ignores use in other positions but lints against it", it can stand anywhere but on a parameter. What `rustc` refuses of such positions all the same is in the table
(`docs/spec-issues/rust-where-attributes-stand.md`).
-/

namespace Rust.Names

open Grammar Grammar.Reference Lexer Syntax

def functions : List Target := [.function, .method, .required, .provided, .implemented]

/-- Where an attribute may be, as `rustc` has it. -/
inductive Positions where
  | on (these : List Target)
  /-- Everywhere else a lint alone says that it does nothing. -/
  | notOn (these : List Target)

/-- What an attribute may have behind its name: "various built-in attributes use different subsets of the meta item syntax to specify their inputs" (attributes.meta.builtin). -/
inductive Form where
  /-- MetaWord, `no_std`. -/
  | word
  /-- MetaNameValueStr, `doc = "example"`. -/
  | value
  /-- The same, where `rustc` takes no macro for the string (`docs/spec-issues/rust-inputs-of-attributes.md`). -/
  | text
  /-- A production for the whole attribute. -/
  | as (production : Name)
  /-- One of these words in parentheses. -/
  | oneOf (these : List String)
  /-- MetaListNameValueStr, `link(name = "c")`, with one of these keys each. -/
  | keys (these : List String)
  /-- Any list, or anything behind `=`, which only a lint refuses. -/
  | list
  | assigned
  | anything

/-- A built-in attribute: its name, what it may have, where it may stand, and the rules that say so. -/
structure Builtin where
  name : String
  forms : List Form
  syntaxRule : String
  positions : Positions := .notOn []
  positionRule : String := "items.fn.param-attributes.intro"
  /-- The rule by which a form can have it only once. -/
  once? : Option String := none

private def codegen (own : String) : String := "attributes.codegen." ++ own

/-- The attributes that the Reference lists (attributes.builtin). -/
def builtins : List Builtin :=
  [/- Testing -/
   { name := "test", forms := [.anything], syntaxRule := "attributes.testing.test.syntax", positions := .on [.function, .macroCall], positionRule := "attributes.testing.test.allowed-positions" },
   { name := "ignore", forms := [.anything], syntaxRule := "attributes.testing.ignore.syntax" },
   { name := "should_panic", forms := [.word, .value, .keys ["expected"]], syntaxRule := "attributes.testing.should_panic.syntax" },
   /- Derive -/
   { name := "derive", forms := [.as .MetaListPaths], syntaxRule := "attributes.derive.syntax", positions := .on [.struct, .enum, .union], positionRule := "attributes.derive.allowed-positions" },
   { name := "automatically_derived", forms := [.word], syntaxRule := "attributes.derive.automatically_derived.syntax", positions := .notOn [.crate],
     positionRule := "attributes.derive.automatically_derived.allowed-positions" },
   /- Macros. "The `macro_export` attribute uses the MetaWord and MetaListIdents syntaxes" (macro.decl.scope.macro_export.syntax), and it "may be applied to `macro_rules` definitions"
   (macro.decl.scope.macro_export.allowed-positions); elsewhere only a lint speaks, but on a crate (`docs/spec-issues/rust-where-attributes-stand.md`). "When used on modules, the `macro_use` attribute uses the
   MetaWord syntax. When used on `extern crate`, it uses the MetaWord and MetaListIdents syntaxes." (macro.decl.scope.macro_use.syntax) "The `macro_use` attribute may be applied to modules or `extern crate`"
   (macro.decl.scope.macro_use.allowed-positions), and elsewhere only a lint speaks. -/
   { name := "macro_export", forms := [.word, .list], syntaxRule := "macro.decl.scope.macro_export.syntax", positions := .notOn [.crate],
     positionRule := "macro.decl.scope.macro_export.allowed-positions" },
   { name := "macro_use", forms := [.word, .as .MetaListIdents], syntaxRule := "macro.decl.scope.macro_use.syntax" },
   { name := "proc_macro", forms := [.word], syntaxRule := "macro.proc.proc_macro.syntax", positions := .on [.crate, .function, .macroCall, .macroStatement], positionRule := "macro.proc.proc_macro.allowed-positions",
     once? := some "macro.proc.proc_macro.duplicates" },
   { name := "proc_macro_derive", forms := [.as .ProcMacroDeriveAttribute], syntaxRule := "macro.proc.derive.syntax", positions := .on [.crate, .function, .macroCall, .macroStatement], positionRule := "macro.proc.derive.allowed-positions",
     once? := some "macro.proc.derive.duplicates" },
   { name := "proc_macro_attribute", forms := [.word], syntaxRule := "macro.proc.attribute.syntax", positions := .on [.crate, .function, .macroCall, .macroStatement], positionRule := "macro.proc.attribute.allowed-positions",
     once? := some "macro.proc.attribute.duplicates" },
   /- Diagnostics -/
   { name := "deprecated", forms := [.word, .value, .keys ["since", "note"]], syntaxRule := "attributes.diagnostics.deprecated.syntax", once? := some "attributes.diagnostics.deprecated.syntax" },
   { name := "must_use", forms := [.word, .value], syntaxRule := "attributes.diagnostics.must_use.syntax" },
   /- ABI, linking, symbols, and FFI -/
   { name := "link", forms := [.keys ["name", "kind", "modifiers", "wasm_import_module", "import_name_type"]], syntaxRule := "items.extern.attributes.link.syntax" },
   { name := "link_name", forms := [.value], syntaxRule := "items.extern.attributes.link_name.syntax" },
   { name := "link_ordinal", forms := [.anything], syntaxRule := "items.extern.attributes.link_ordinal.intro", positions := .on [.foreignFunction, .foreignStatic, .macroCall],
     positionRule := "items.extern.attributes.link_ordinal.intro", once? := some "items.extern.attributes.link_ordinal.intro" },
   { name := "no_link", forms := [.word], syntaxRule := "items.extern-crate.no_link.syntax", positions := .on [.externCrate, .field, .macroRules, .arm],
     positionRule := "items.extern-crate.no_link.allowed-positions" },
   { name := "repr", forms := [.list], syntaxRule := "layout.repr.attribute", positions := .on [.struct, .enum, .union, .macroCall], positionRule := "layout.repr.intro" },
   { name := "crate_type", forms := [.value], syntaxRule := "link.type" },
   { name := "no_main", forms := [.word], syntaxRule := "crate.no_main" },
   { name := "export_name", forms := [.value], syntaxRule := "abi.export_name.syntax",
     positions := .on [.function, .method, .provided, .implemented, .field, .static, .macroRules, .macroCall, .arm], positionRule := "abi.export_name.intro" },
   { name := "link_section", forms := [.value], syntaxRule := "abi.link_section.syntax" },
   { name := "no_mangle", forms := [.word], syntaxRule := "abi.no_mangle.syntax", positions := .notOn [.closure], positionRule := "abi.no_mangle.closures" },
   { name := "used", forms := [.word, .assigned], syntaxRule := "abi.used.syntax", positions := .on [.static, .macroCall], positionRule := "abi.used.allowed-positions" },
   { name := "crate_name", forms := [.text], syntaxRule := "crate.crate_name.general" },
   /- Code generation -/
   { name := "inline", forms := [.as .InlineAttribute, .assigned], syntaxRule := codegen "inline.syntax", positions := .on (functions ++ [.field, .associatedConst, .foreignFunction, .macroCall, .closure, .arm]),
     positionRule := codegen "inline.allowed-positions" },
   { name := "cold", forms := [.word], syntaxRule := codegen "cold.syntax" },
   { name := "naked", forms := [.word], syntaxRule := codegen "naked.syntax", positions := .on [.function, .method, .provided, .implemented, .macroCall], positionRule := codegen "naked.allowed-positions" },
   { name := "optimize", forms := [.oneOf ["size", "speed", "none"]], syntaxRule := "attributes.builtin", positions := .on [.function, .method, .provided, .implemented, .closure],
     positionRule := "attributes.builtin", once? := some "attributes.builtin" },
   { name := "no_builtins", forms := [.word], syntaxRule := codegen "no_builtins.syntax" },
   { name := "target_feature", forms := [.keys ["enable"]], syntaxRule := codegen "target_feature.intro",
     positions := .on [.function, .method, .provided, .implemented, .field, .macroRules, .macroCall, .letStatement, .arm], positionRule := codegen "target_feature.allowed-positions" },
   { name := "track_caller", forms := [.word], syntaxRule := "attributes.fls_6qj249hphj1s", positions := .on (functions ++ [.foreignFunction, .field, .macroRules, .macroCall, .arm]),
     positionRule := codegen "track_caller.allowed-positions" },
   { name := "instruction_set", forms := [.as .MetaListPaths], syntaxRule := codegen "instruction_set.syntax", positions := .on (functions ++ [.closure]),
     positionRule := codegen "instruction_set.allowed-positions", once? := some (codegen "instruction_set.duplicates") },
   /- Documentation -/
   { name := "doc", forms := [.anything], syntaxRule := "attributes.meta.syntax", positions := .notOn [] },
   /- Preludes -/
   { name := "no_std", forms := [.word], syntaxRule := "names.preludes.extern.no_std.syntax" },
   { name := "no_implicit_prelude", forms := [.word], syntaxRule := "names.preludes.no_implicit_prelude.syntax" },
   /- Modules -/
   { name := "path", forms := [.text], syntaxRule := "items.mod.outlined.path.intro", positions := .notOn [.crate], positionRule := "items.mod.outlined.path.intro" },
   /- Limits -/
   { name := "recursion_limit", forms := [.text], syntaxRule := "attributes.limits.recursion_limit.syntax" },
   { name := "type_length_limit", forms := [.text], syntaxRule := "attributes.limits.type_length_limit.syntax" },
   /- Runtime -/
   { name := "panic_handler", forms := [.word], syntaxRule := "panic.panic_handler.intro", positions := .on [.function], positionRule := "panic.panic_handler.allowed-positions" },
   { name := "global_allocator", forms := [.word], syntaxRule := "runtime.global_allocator.syntax", positions := .on [.static], positionRule := "runtime.global_allocator.allowed-positions",
     once? := some "runtime.global_allocator.duplicates" },
   { name := "windows_subsystem", forms := [.value], syntaxRule := "runtime.windows_subsystem.syntax" },
   /- Features -/
   { name := "feature", forms := [.as .MetaListIdents], syntaxRule := "attributes.builtin" },
   /- Type System -/
   { name := "non_exhaustive", forms := [.word], syntaxRule := "attributes.type-system.non_exhaustive.syntax",
     positions := .on [.struct, .enum, .variant, .field, .macroRules, .macroCall, .arm], positionRule := "attributes.type-system.non_exhaustive.allowed-positions" },
   /- Debugger -/
   { name := "debugger_visualizer", forms := [.keys ["natvis_file", "gdb_script_file"]], syntaxRule := "attributes.debugger.debugger_visualizer.syntax", positions := .on [.crate, .module],
     positionRule := "attributes.debugger.debugger_visualizer.allowed-positions" },
   { name := "collapse_debuginfo", forms := [.as .CollapseDebuginfoAttribute], syntaxRule := "attributes.debugger.collapse_debuginfo.syntax", positions := .on [.macroRules],
     positionRule := "attributes.debugger.collapse_debuginfo.allowed-positions", once? := some "attributes.debugger.collapse_debuginfo.duplicates" }]

/-- "The lint attributes `allow`, `expect`, `warn`, `deny`, and `forbid`" (attributes.diagnostics.lint.level). -/
def lintAttributes : List String := ["allow", "expect", "warn", "deny", "forbid"]

/-- "The following attributes are unsafe" (attributes.safety), each with the rule that says so, and whether that is so only "from the 2024 edition" on. -/
def unsafeAttributes : List (String × String × Bool) :=
  [("export_name", "abi.export_name.unsafe", true), ("link_section", "abi.link_section.unsafe", true), ("naked", "attributes.codegen.naked.unsafe", false), ("no_mangle", "abi.no_mangle.unsafe", true)]

section
variable (grammar : Ready.Grammar)

/-- The whole attribute, for a production that reads it. -/
def Attribute.allWords (own : Attribute) : List Word :=
  match own.input with
  | .value tree => own.words grammar ++ (grammar.classes.word { is := .PUNCTUATION, body := "=", offset := own.offset } :: flatten tree)
  | _ => own.words grammar

def Attribute.reads (own : Attribute) (n : Name) : Bool :=
  match read grammar n (own.allWords grammar).toArray with
  | .ok _ => true
  | .error _ => false

/-- "Expressions in meta items must macro-expand to literal expressions, which must not include integer or float type suffixes." (attributes.meta.literal-expr) Here is no macro left. -/
def isLiteralValue (tree : Node) : Bool :=
  match flatten tree with
  | [.token token _ _] => token.suffix.isEmpty && match token.literal? with
    | .ok own => own.isSome || ["true", "false"].contains token.text
    | _ => false
  | _ => false

/-- The pairs of a MetaListNameValueStr, if it's one. -/
def Attribute.pairs? (own : Attribute) : Option (List (String × String)) :=
  match own.input, read grammar .MetaListNameValueStr (own.allWords grammar).toArray with
  | .list _, .ok tree => some ((partsNamed .MetaNameValueStr tree).map fun pair => (((ident? pair).map (·.name)).getD "", ((pair.leaves.getLast?).bind stringOf?).getD ""))
  | _, _ => none

/-- Words as a MetaSeq: "MetaItemInner ( `,` MetaItemInner )* `,`?" (attributes.meta.syntax), where a MetaItemInner is a path, one with a value or a list, or a literal. Gives what is wrong first. -/
def wrongMeta? (grammar : Ready.Grammar) : (most : Nat) → List Word → Option String
  | 0, _ | _, [] => none
  | most + 1, words =>
    /- `a::b`, `::a`, and the keywords that a path can have. No production has `Self` among them, and `rustc` takes it (`docs/spec-issues/rust-inputs-of-attributes.md`). -/
    let isName (word : Word) : Bool := grammar.isOne .IDENTIFIER word || ["crate", "self", "super", "Self", "$crate"].any word.hasText
    let rec path : List Word → Option (List Word)
      | [] => none
      | word :: rest => if !isName word then none else match rest with
        | sign :: more => if sign.hasText "::" then path more else some rest
        | [] => some []
    let literal (word : Word) : Option String :=
      let token := match word with
        | .token own _ _ => some own
        | .fragment _ inside => match flatten inside with
          | [.token own _ _] => some own
          | _ => none
      match token with
      | none => some "attributes.meta.literal-expr"
      | some own => match own.literal? with
        | .ok (some _) => if own.suffix.isEmpty then none else some "attributes.meta.literal-expr"
        /- "Expressions which are not literal expressions will be syntactically accepted …, but will be rejected after parsing" (attributes.meta.literal-expr), and what a macro has matched as one is an expression. -/
        | _ => if ["true", "false"].contains own.text then none else some (if word matches .fragment .. then "attributes.meta.literal-expr" else "attributes.meta.syntax")
    /- What stands behind an item: nothing, or a comma and others. -/
    let next (rest : List Word) : Option String := match rest with
      | [] => none
      | comma :: rest => if comma.hasText "," then wrongMeta? grammar most rest else some "attributes.meta.syntax"
    let whole (word : Word) : Bool := ["true", "false"].any word.hasText
    match if words.head?.any whole then none else path (if words.head?.any (·.hasText "::") then words.drop 1 else words) with
    | some (sign :: rest) =>
      if sign.hasText "=" then match rest with
        | value :: rest => (literal value).or (next rest)
        | [] => some "attributes.meta.literal-expr"
      else if sign.hasText "(" then
        let inside := rest.take (Macro.treeLength 0 (sign :: rest) - 2)
        (wrongMeta? grammar most inside).or (next (rest.drop (inside.length + 1)))
      else next (sign :: rest)
    | some [] => none
    | none => match words with
      | word :: rest => (literal word).or (next rest)
      | [] => none

/-- Whether the input of an attribute has this form. -/
def Form.holds (own : Attribute) (form : Form) : Bool :=
  match form with
  | .word => match own.input with
    | .none => true
    | _ => false
  | .value => own.text?.isSome
  | .text => match own.input with
    | .value _ => own.text?.isSome
    | _ => false
  | .as n => own.reads grammar n || own.withoutComma.reads grammar n
  | .oneOf these => match own.withoutComma.input with
    | .list [own] => these.any own.hasText
    | _ => false
  | .keys these => (own.pairs? grammar).any fun pairs => pairs.all fun (key, _) => these.contains key
  | .list => match own.input with
    | .list _ => true
    | _ => false
  | .assigned => match own.input with
    | .value _ | .expanded _ => true
    | _ => false
  | .anything => true

/-- The rule by which a symbol can't be called so: "the symbol name must not be the empty string or contain any `U+0000` (NUL) bytes" (items.extern.attributes.link_name.invalid-names). -/
def isSymbol (name : String) : Bool := !name.isEmpty && !name.contains '\x00'

/-- "The value in the string must be a non-negative number." (attributes.limits.type_length_limit.syntax) -/
def isLimitText (text : String) : Bool := !text.isEmpty && text.all Char.isDigit && (text.toNat?).any (· < 2 ^ 64)

/-- What is wrong with the pairs of a `link` (items.extern.attributes.link). -/
def wrongLink? (pairs : List (String × String)) : Option String :=
  let link (own : String) : String := "items.extern.attributes.link." ++ own
  let values (key : String) : List String := (pairs.filter (·.1 == key)).map (·.2)
  let kind := (values "kind").head?
  let modifiers := (values "modifiers").flatMap fun text => text.splitOn ","
  let isTwice (all : List String) : Bool := all.eraseDups.length < all.length
  if 1 < (values "modifiers").length || isTwice (modifiers.map fun own => (own.drop 1).toString) then some (link "modifiers-multiple")
  else if isTwice (pairs.map (·.1)) then some (link "syntax")
  /- "The `name` key must be included if `kind` is specified." -/
  else if (values "name").isEmpty && (values "wasm_import_module").isEmpty then some (link "name-requirement")
  else if (values "name").any (!isSymbol ·) then some (link "syntax")
  else match kind with
    /- "This is only valid for macOS targets." "This is only valid for Windows targets." -/
    | some "framework" => some (link "framework")
    | some "raw-dylib" => some (link "raw-dylib")
    | _ =>
      if kind.any fun own => own != "dylib" && own != "static" then some (link "syntax")
      /- "Each modifier prefixed with either a `+` or `-`": `bundle` and `whole-archive` "only compatible with the `static` linking kind", and `verbatim` with all. -/
      else if modifiers.any fun own => !(own.startsWith "+" || own.startsWith "-") || !["bundle", "whole-archive", "verbatim"].contains (own.drop 1).toString then some (link "modifiers-syntax")
      else if kind != some "static" && modifiers.any (fun own => (own.drop 1).toString == "bundle") then some (link "modifiers-bundle.allowed-kinds")
      else if kind != some "static" && modifiers.any (fun own => (own.drop 1).toString == "whole-archive") then some (link "modifiers-whole-archive.allowed-kinds")
      /- "The `import_name_type` key is only supported on x86 Windows." -/
      else if !(values "import_name_type").isEmpty then some (link "import_name_type.platform-specific")
      else none

/-- What a list of lints may have: paths, and "an additional `reason` parameter" behind them (attributes.diagnostics.lint.level, attributes.diagnostics.lint.reason). -/
def wrongLints? (own : Attribute) : Option String :=
  match own.input with
  | .list words =>
    let words := words.flatMap fun word => flatten (.leaf word)
    let words := if (words.getLast?).any (·.hasText ",") then words.dropLast else words
    let words := match words.reverse with
      | text :: sign :: name :: rest => if name.hasText "reason" && sign.hasText "=" && (stringOf? text).isSome then (match rest with
          | comma :: rest => if comma.hasText "," then rest.reverse else words
          | [] => []) else words
      | _ => words
    match read grammar .MetaListPaths ({ own with input := .list words }.words grammar).toArray with
    | .ok tree =>
      /- "If a lint attribute, such as `allow`, references a nonexistent tool lint, the compiler will not warn about the nonexistent lint until you use the tool": the tool has to be one.
      (attributes.diagnostics.lint.tool.activation) -/
      let isLint (path : Path) : Bool := !path.isGlobal && match path.names with
        | [_] => true
        | tool :: _ => (["rustdoc", "rustc"] ++ tools).contains tool.name
        | [] => false
      if ((partsNamed .SimplePath tree).map pathOf).all isLint then none else some "attributes.diagnostics.lint.tool.activation"
    | .error _ => some "attributes.diagnostics.lint.level"
  | _ => some "attributes.diagnostics.lint.level"

/-- What is wrong with the list of a lint attribute as soon as its file is read. `rustc` looks at these before it takes out what isn't compiled, and leaves to later what is no list of meta items
(`docs/spec-issues/rust-what-is-not-compiled.md`). -/
def wrongLintsAsRead? (grammar : Ready.Grammar) (own : Attribute) : Option Wrong :=
  if !lintAttributes.any own.is then none
  else match own.input with
    | .list words => match if own.hasOtherBrackets then some "attributes.meta.syntax" else wrongMeta? grammar (words.length + 1) words with
      | some rule => if rule == "attributes.meta.literal-expr" then some (rule, own.offset) else none
      | none => if own.isUnsafe then some ("attributes.safety", own.offset) else (wrongLints? grammar own).map (·, own.offset)
    | _ => none

/-- The number that a word is, if it's one in any of its forms: `8`, `0x10`, `1_6`. -/
def numberOf? (word : Word) : Option Nat :=
  match word with
  | .token token _ _ => match token.literal? with
    | .ok (some (.integer n _ _)) => if token.suffix.isEmpty then some n else none
    | _ => none
  | .fragment .. => none

/-- One thing that a `repr` says (layout.repr). -/
inductive Repr' where
  | c | rust | transparent
  | primitive (name : String)
  | packed (to : Nat)
  | align (to : Nat)
  deriving BEq

/-- The things that a `repr` says, or the rule that one of them breaks. -/
def reprOf : (most : Nat) → List Word → Except String (List Repr')
  | 0, _ | _, [] => .ok []
  | most + 1, word :: rest => do
    let next (own : Repr') (rest : List Word) : Except String (List Repr') := match rest with
      | [] => .ok [own]
      | comma :: rest => if comma.hasText "," then return own :: (← reprOf most rest) else .error "layout.repr.attribute"
    /- "The alignment value must be a power of two from 1 up to 2^29." (layout.repr.alignment.constraint-alignment) -/
    let aligned (make : Nat → Repr') : Except String (List Repr') := match rest with
      | _ :: number :: _ :: rest => match numberOf? number with
        | some n => if n != 0 && n &&& (n - 1) == 0 && n ≤ 2 ^ 29 then next (make n) rest else .error "layout.repr.alignment.constraint-alignment"
        | none => .error "layout.repr.alignment.constraint-alignment"
      | _ => .error "layout.repr.alignment.constraint-alignment"
    let isOpened := (rest.head?).any (·.hasText "(")
    match word.text with
    | "C" => next .c rest
    | "Rust" => next .rust rest
    | "transparent" => next .transparent rest
    /- "For `packed`, if no value is given, as in `#[repr(packed)]`, then the value is 1." -/
    | "packed" => if isOpened then aligned .packed else next (.packed 1) rest
    | "align" => aligned .align
    | name => if ["u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64", "i128", "isize"].contains name then next (.primitive name) rest else .error "layout.repr.attribute"

/-- What is wrong with all that the `repr`s of a type say together (layout.repr). -/
def wrongRepr? (target : Target) (all : List Repr') : Option String :=
  let has (wanted : Repr' → Bool) : Bool := all.any wanted
  let isPrimitive : Repr' → Bool
    | .primitive _ => true
    | _ => false
  let isPacked : Repr' → Bool
    | .packed _ => true
    | _ => false
  let isAlign : Repr' → Bool
    | .align _ => true
    | _ => false
  /- "Primitive representations can only be applied to enumerations." (layout.repr.primitive.constraint) That two of them are an error only a lint says. -/
  if has isPrimitive && target != .enum then some "layout.repr.primitive.constraint"
  /- "The `align` and `packed` modifiers can be used to respectively raise or lower the alignment of `struct`s and `union`s", and of an `enum` only `align`. -/
  else if has isPacked && target == .enum then some "layout.repr.alignment.intro"
  /- "It cannot be used with any other representation." (layout.repr.transparent.constraint-exclusive) "The `transparent` representation can only be used on a `struct` or an `enum`." -/
  else if has (· == .transparent) && 1 < all.length then some "layout.repr.transparent.constraint-exclusive"
  else if has (· == .transparent) && target == .union then some "layout.repr.transparent.constraint-field"
  /- "The `align` and `packed` modifiers cannot be applied on the same type." Two that say other numbers of `packed` are refused, too. -/
  else if has isPacked && (has isAlign || 1 < ((all.filter isPacked).foldl (fun seen own => if seen.contains own then seen else own :: seen) []).length) then some "layout.repr.alignment.constraint-exclusive"
  /- `Rust` is a representation of its own (`docs/spec-issues/rust-representations.md`). -/
  else if has (· == .rust) && (has (· == .c) || has isPrimitive) then some "layout.repr.rust.intro"
  else none

/-- What is wrong with the input of an attribute that has one of its forms. -/
def wrongValue? (own : Attribute) (name : String) : Option String :=
  match name, own.text?, own.pairs? grammar with
  | "link", _, some pairs => wrongLink? pairs
  | "link_name", some text, _ => if isSymbol text then none else some "items.extern.attributes.link_name.invalid-names"
  /- Of the other two nothing says so (`docs/spec-issues/rust-where-attributes-stand.md`). -/
  | "export_name", some text, _ => if isSymbol text then none else some "abi.export_name.syntax"
  | "link_section", some text, _ => if text.contains '\x00' then some "abi.link_section.syntax" else none
  | "recursion_limit", some text, _ => if isLimitText text then none else some "attributes.limits.recursion_limit.syntax"
  | "type_length_limit", some text, _ => if isLimitText text then none else some "attributes.limits.type_length_limit.syntax"
  | "crate_name", some text, _ =>
    /- "The crate name must not be empty, and must only contain Unicode alphanumeric or `_` (U+005F) characters." These are, as the library says, those with the property Alphabetic and those whose
    General_Category is that of a number (core::char::is_alphanumeric). -/
    let isOne (c : Char) : Bool := c == '_' || identifiers.isAlphabetic c.toNat || [.Nd, .Nl, .No].contains (identifiers.generalCategory c.toNat)
    if !text.isEmpty && text.all isOne then none else some "crate.crate_name.restriction"
  | "windows_subsystem", some text, _ => if ["console", "windows"].contains text then none else some "runtime.windows_subsystem.syntax"
  | "should_panic", _, some pairs => if pairs.length == 1 then none else some "attributes.testing.should_panic.syntax"
  | "deprecated", _, some pairs => if (pairs.map (·.1)).eraseDups.length < pairs.length then some "attributes.diagnostics.deprecated.syntax" else none
  | "debugger_visualizer", _, some pairs => if pairs.length == 1 then none else some "attributes.debugger.debugger_visualizer.syntax"
  | "target_feature", _, some pairs =>
    /- "It is an error to specify a feature for a target architecture that the crate is not being compiled for." (attributes.codegen.target_feature.arch) -/
    if (pairs.flatMap fun (_, text) => text.splitOn ",").all fun feature => ((targetFeatures.lookup "x86").getD []).any (·.1 == feature) then none else some "attributes.codegen.target_feature.arch"
  /- "The `instruction_set` attribute may only be used with a target that supports the given value." -/
  | "instruction_set", _, _ => some "attributes.codegen.instruction_set.target-limits"
  /- "An ordinal is a unique number per symbol", of 16 bits (`docs/spec-issues/rust-inputs-of-attributes.md`). -/
  | "link_ordinal", _, _ => match own.input with
    | .list [word] => if (numberOf? word).any (· < 65536) then none else some "items.extern.attributes.link_ordinal.intro"
    | _ => some "items.extern.attributes.link_ordinal.intro"
  | _, _, _ => none
end

section
variable (world : World) (grammar : Ready.Grammar) (module : ModId) (scope : ScopeId)

def Positions.hold (own : Positions) (target : Target) : Bool :=
  let target := if target == .macroStatement then .macroCall else target
  match own with
  | .on these => these.contains target
  | .notOn these => !these.contains target

/-- Whether the first name of an attribute's path is that of a tool: "each tool resides in its own module in the tool prelude" (attributes.tool.intro). What a module has under this name comes before
that, and no import leads to a tool (`docs/spec-issues/rust-attributes-of-tools.md`). -/
def leadsToTool (first : Ident) : Bool :=
  tools.contains first.name && match world.followHead .type (fun _ => true) world.modules.size module scope first with
    | .yes found => found.use.isNone && match found.res with
      | .tool _ => true
      | _ => false
    | _ => true

/-- Whether the library's macros, an import or a helper attribute give the name of an attribute of the language to another one: "User-defined attributes or derive macros may not shadow built-in non-macro
attributes (e.g. inline)." (names.resolution.expansion.macros.ambiguity.built-in-attr/1) -/
def isShadowed (name : Ident) : Bool :=
  !attributeMacros.contains name.name && match world.followHead .macro world.isAttribute world.modules.size module scope name with
    | .yes { res := .macro _, .. } => true
    | _ => false

/-- Whether the name of a helper attribute is that of one of the language, too, by which it's ambiguous: "This applies regardless of the name the built-in attribute is a candidate for"
(names.resolution.expansion.macros.ambiguity.built-in-attr/4). "Derive macro helpers" are names of the macro namespace as attributes are (names.namespaces.kinds/32). -/
def isAmbiguousHelper (own : Attribute) : Bool := match own.path with
  | [name] => match world.followHead .macro world.isAttribute world.modules.size module scope name with
    | .yes { res := .attribute _, .. } => true
    | _ => false
  | _ => false

/-- What is wrong with the `repr`s of a form, all together (layout.repr). -/
def wrongReprs (target : Target) (all : List Attribute) : List Wrong :=
  if ![.struct, .enum, .union].contains target then [] else
    let parsed := all.filterMap fun own => match own.is "repr", own.input with
      | true, .list words => some (reprOf (words.length + 1) (words.flatMap fun word => flatten (.leaf word)), own.offset)
      | _, _ => none
    let wrong := parsed.findSome? fun (own, offset) => match own with
      | .error rule => some (rule, offset)
      | .ok _ => none
    match wrong with
    | some own => [own]
    | none => ((wrongRepr? target (parsed.flatMap fun (own, _) => own.toOption.getD [])).map fun rule => (rule, ((parsed.head?).map (·.2)).getD 0)).toList

/-- The rule by which a macro of attributes can't be where it stands: it was expanded already where it can. "Attribute macros can only be used on" items, those in `extern` blocks, implementations and the
definitions of traits (macro.proc.attribute.use-positions/1), and "Attribute macros cannot be used as an inner attribute." (macro.proc.attribute.inner/1) -/
def misplacedMacro? (own : Attribute) : Option String :=
  let found := match own.path, own.isGlobal with
    | [name], false => match world.followHead .macro world.isAttribute world.modules.size module scope name with
      | .yes found => some found.res
      | _ => none
    | _, _ => match world.followPath module scope { isGlobal := own.isGlobal, names := own.path } .macro with
      | .yes (found, [], _) => some found.res
      | _ => none
  match found with
  | some (.macro id) => match (world.macros[id]!).body with
    | .procedural .attribute _ _ => some (if own.isInner then "macro.proc.attribute.inner" else "macro.proc.attribute.use-positions")
    | _ => none
  | _ => none

/-- What is wrong with an attribute of a tool where it stands. -/
def wrongTool (target : Target) (allowsTools : Bool) (own : Attribute) : List Wrong :=
  let problem (rule : String) : List Wrong := [(rule, own.offset)]
  if own.isUnsafe then problem "attributes.safety"
  /- `rustc` takes none that stands inside of what it's for. -/
  else if own.isInner then problem "attributes.tool.intro"
  else if !allowsTools && [.expression, .block, .closure, .macroStatement].contains target then problem "expr.attr.restriction"
  else []

/-- What is wrong with an attribute of the language. -/
def wrongBuiltin (target : Target) (form : Builtin) (own : Attribute) : List Wrong :=
  let problem (rule : String) : List Wrong := [(rule, own.offset)]
  let crate := world.crateAt module
  let edition := world.editionOf ((own.path.head?.map (·.mark)).getD 0) module
  let ofUnsafe := match unsafeAttributes.lookup form.name with
    | none => if own.isUnsafe then problem "attributes.safety" else []
    | some (rule, fromEdition) => if own.isUnsafe || (fromEdition && !edition.isFrom .e2024) then [] else problem rule
  let hasList := match own.input with
    | .list _ => true
    | _ => false
  let ofPosition :=
    if !form.positions.hold target then problem form.positionRule
    /- A macro can't stand inside of what it's for, nor in front of an invocation in a body. -/
    else if (own.isInner || target == .macroStatement) && attributeMacros.contains form.name then problem form.positionRule
    /- "When used on modules, the `macro_use` attribute uses the MetaWord syntax." (macro.decl.scope.macro_use.syntax) -/
    else if form.name == "macro_use" && target == .module && hasList then problem "macro.decl.scope.macro_use.syntax"
    /- "Procedural macros must be defined in the root of a crate with the crate type of `proc-macro`." (macro.proc.def/1) "It must be located in the root of the crate." (macro.proc.proc_macro.allowed-positions/4,
    macro.proc.attribute.allowed-positions/4) "Procedural macros shall be defined in a crate subject to attribute `crate_type` where the type is `proc-macro`." (macros.fls_pcce9gmjpxba/1) Each of the three
    attributes "shall apply to public functions in the crate root module of a proc-macro crate" (attributes.fls_u48dtmh97g/1, attributes.fls_huznzmkuhdky/1, attributes.fls_l82yswg0k3px/1). -/
    else if form.name.startsWith "proc_macro" && target == .function && !(crate.isProcMacro && module == crate.root) then problem "macro.proc.def"
    else []
  let ofInput := if form.forms.any (Form.holds grammar own) then (wrongValue? grammar own form.name).toList.map (·, own.offset) else problem form.syntaxRule
  /- "A path relative to the source file" (attributes.debugger.debugger_visualizer.natvis.path, attributes.debugger.debugger_visualizer.gdb.path). -/
  let (file, _) := world.placeOf own.offset
  let directory := (file.splitOn "/").dropLast
  let ofFile := if form.name != "debugger_visualizer" || !ofInput.isEmpty then [] else ((own.pairs? grammar).getD []).filterMap fun (key, path) =>
    if world.files.contains ("/".intercalate (directory ++ [path])) then none
    else some (if key == "natvis_file" then "attributes.debugger.debugger_visualizer.natvis.path" else "attributes.debugger.debugger_visualizer.gdb.path", own.offset)
  ofUnsafe ++ ofPosition ++ ofInput ++ ofFile

/-- What is wrong with the attributes of one form. `helpers` are the attributes that the derive macros around it have (names.scopes.derive). -/
def wrongAttributes (target : Target) (allowsTools : Bool) (helpers : List String) (all : List Attribute) : List Wrong :=
  let one (own : Attribute) : List Wrong :=
    let problem (rule : String) : List Wrong := [(rule, own.offset)]
    /- "Expressions which are not literal expressions will be syntactically accepted …, but will be rejected after parsing." (attributes.meta.literal-expr) -/
    let ofValue := match own.input with
      | .value tree => if isLiteralValue tree then [] else problem "attributes.meta.literal-expr"
      | _ => []
    if !ofValue.isEmpty && target != .variadic && !own.isHelper then ofValue else
    match own.path, own.isGlobal with
    | [name], false =>
      if own.isHelper || helpers.contains name.name then
        /- No helper attribute is among those that are unsafe (attributes.safety). -/
        if own.isUnsafe then problem "attributes.safety"
        else if isAmbiguousHelper world module scope own then problem "names.resolution.expansion.macros.ambiguity.built-in-attr"
        /- "You do this by placing the `#[default]` attribute on the variant." (core::default::Default) -/
        else if name.name == "default" && target != .variant && !own.isHelper then problem "attributes.derive.built-in"
        else []
      /- "Attributes on extern function parameters follow the same rules and restrictions as regular function parameters" (items.extern.attributes.fn-parameters), and of those on `...` `rustc` only asks
      whether there are such (`docs/spec-issues/rust-attributes-of-parameters.md`). -/
      else if target == .variadic && attributeNames.contains name.name && !attributeMacros.contains name.name && !own.isComment then []
      else if target == .variadic then problem "items.extern.attributes.fn-parameters"
      else if target == .param && !isForParams own then problem "items.fn.param-attributes.intro"
      else if name.isWord "Self" then problem "paths.simple.syntax"
      else if !attributeNames.contains name.name then if world.isOfLibrary name.mark then [] else problem ((misplacedMacro? world module scope own).getD "attributes.kind")
      else if isShadowed world module scope name then problem "names.resolution.expansion.macros.ambiguity.built-in-attr"
      /- "Meta items … `(` MetaSeq? `)`" (attributes.meta.syntax): a list of an attribute of the language stands in parentheses. -/
      else if own.hasOtherBrackets then problem "attributes.meta.syntax"
      else if let some rule := wrongList? own then problem rule
      else if lintAttributes.contains name.name then (if own.isUnsafe then problem "attributes.safety" else []) ++ (wrongLints? grammar own).toList.map (·, own.offset)
      else match builtins.find? (·.name == name.name) with
        | some form =>
          /- "The `macro_use` attribute may be used any number of times on a form" (macro.decl.scope.macro_use.duplicates), and `rustc` only asks the first one on a module whether it has a list
          (`docs/spec-issues/rust-inputs-of-attributes.md`). -/
          let isLater := own.is "macro_use" && target == .module && (match own.input with | .list _ => true | _ => false)
            && ((all.find? (·.is "macro_use")).any fun first => first.offset != own.offset && first.input matches .none)
          if isLater then [] else wrongBuiltin world grammar module target form own
        | none => []
    | first :: _ :: _, false =>
      if own.path.any (·.isWord "Self") then problem "paths.simple.syntax" else if leadsToTool world module scope first then wrongTool target allowsTools own else problem ((misplacedMacro? world module scope own).getD "attributes.kind")
    | _, _ => problem ((misplacedMacro? world module scope own).getD "attributes.kind")
  let twice := (List.range all.length).filterMap fun i => do
    let own ← all[i]?
    let name ← own.name?
    let rule ← (builtins.find? (·.name == name)).bind (·.once?)
    if (all.take i).any (·.is name) then some (rule, own.offset) else none
  all.flatMap one ++ twice ++ wrongReprs target all
where
  /-- What is wrong with the list of an attribute before anybody asks what this one may have: "a meta item is the syntax used for the Attr rule by most built-in attributes" (attributes.meta.intro). -/
  wrongList? (own : Attribute) : Option String := match own.input with
    | .list words => wrongMeta? grammar (words.length + 1) (words.flatMap (metaWords false))
    | _ => none
  /-- "The permitted built-in attributes are restricted to `cfg`, `cfg_attr`, `allow`, `warn`, `deny`, and `forbid`." (items.fn.param-attributes.intro) `rustc` takes `expect`, and `doc` with a
  string that no comment has written (`docs/spec-issues/rust-attributes-of-parameters.md`). -/
  isForParams (own : Attribute) : Bool :=
    lintAttributes.any own.is || (own.is "doc" && own.text?.isSome && !own.isComment)
end

/-- The attributes that the derive macros of an item have: "derive macro helper attributes are in scope in the item where their corresponding `derive` attribute is specified" (names.scopes.derive.scope/1).
Of the built-in ones only `Default` has one, and a procedural one has those that it declares (macro.proc.derive.attributes.decl/1): "Derive macros can declare derive macro helper attributes to be used within the scope of
the item to which the derive macro is applied" (macro.proc.derive.attributes.intro/1), and "A derive macro adds all its declared derive helper attributes into the derive helper attribute scope of the abstract data type the
attribute is attached to" (macros.fls_H5ipqqlH3pJh/1). "They can also declare and use derive macro helper attributes" (macro.proc.derive.intro/3), and "Derive helper attributes are valid within an item without being
explicitly imported" (names.implicit.derive-helpers/1). `around` are the attributes of the item. -/
def helpersOf (world : World) (grammar : Ready.Grammar) (module : ModId) (scope : ScopeId) (around : List Attribute) : List String :=
  let of (path : Path) : List String :=
    let found := match path.names, path.isGlobal with
      | [name], false => match world.followHead .macro world.isDerive world.modules.size module scope name with
        | .yes own => some own.res
        | _ => none
      | _, _ => match world.followPath module scope path .macro with
        | .yes (own, [], _) => some own.res
        | _ => none
    match found with
    | some (.macro id) => match (world.macros[id]!).body with
      | .builtin "Default" => ["default"]
      | .procedural .derive _ helpers => helpers
      | _ => []
    | _ => []
  around.flatMap fun own => if !own.is "derive" then [] else match read grammar .MetaListPaths (own.words grammar).toArray with
    | .ok tree => ((partsNamed .SimplePath tree).map pathOf).flatMap of
    | .error _ => []

/-- Keep the attributes of a form until everything is expanded. The library has others, which are not looked at. -/
def checkAttributes (module : ModId) (scope : ScopeId) (target : Target) (around : List Attribute) (these : List Attribute) (allowsTools : Bool := true) : M Unit := do
  if these.isEmpty then return
  if ((← get).crateAt module).isLibrary then return
  modify fun world => { world with attributed := world.attributed.push { module, scope, target, these, around, allowsTools } }

/-- What is wrong with the attributes that were kept from this number on, once their values have no macros any more. -/
def World.wrongInAttributed (world : World) (first : Nat) : List Wrong :=
  let all := world.attributed.toList.drop first
  let ofEach := all.flatMap fun own =>
    let crate := world.crateAt own.module
    match world.grammars.find? fun (edition, isLibrary, _) => edition == crate.edition && isLibrary == crate.isLibrary with
    | some (_, _, grammar) => wrongAttributes world grammar own.module own.scope own.target own.allowsTools (helpersOf world grammar own.module own.scope own.around) own.these
    | none => []
  let having (name : String) (target : Target) : List (Attributed × Nat) := all.filterMap fun own => if own.target != target then none else (own.these.find? (·.is name)).map fun one => (own, one.offset)
  /- "The `global_allocator` attribute may only be used once in the crate graph." (runtime.global_allocator.single) -/
  let allocators := ((having "global_allocator" .static).drop 1).map fun (_, offset) => ("runtime.global_allocator.single", offset)
  /- "There must be a single `panic_handler` function in the dependency graph", and `std` has one (panic.panic_handler.unique). -/
  let handlers := ((having "panic_handler" .function).drop (if all.any fun own => (world.crateAt own.module).hasStd then 0 else 1)).map fun (_, offset) => ("panic.panic_handler.unique", offset)
  ofEach ++ allocators ++ handlers

/-- What an item is for its attributes: by its production and where it stands. -/
def targetOf (world : World) (place : Place') (tree : Node) : Target :=
  let isBodied := (partsOf tree).any fun part => isA .BlockExpression part || match part with
    | .leaf (.fragment n _) => n == .BlockExpression
    | _ => false
  let owner := match place with
    | .associated owner => some (world.items[owner]!)
    | _ => none
  let isForeign := match place with
    | .foreign _ => true
    | _ => false
  match tree with
  | .node .Module _ => .module
  | .node .UseDeclaration _ => .use
  | .node .ExternCrate _ => .externCrate
  | .node .Function _ =>
    if isForeign then .foreignFunction else match owner with
      | none => .function
      | some { kind := .trait _, .. } => if isBodied then .provided else .required
      | some own => if isA .TraitImpl own.tree then .implemented else .method
  | .node .Struct _ => .struct
  | .node .Enumeration _ => .enum
  | .node .Union _ => .union
  | .node .Trait _ | .node .TraitAlias _ => .trait
  | .node .Implementation [own] => if isA .TraitImpl own then .traitImpl else .inherentImpl
  | .node .TypeAlias _ => if owner.isSome then .associatedType else .typeAlias
  | .node .ConstantItem _ => if owner.isSome then .associatedConst else .const
  | .node .StaticItem _ => if isForeign then .foreignStatic else .static
  | .node .ExternBlock _ => .externBlock
  | .node .MacroRulesDefinition _ | .node .MacroDefinition _ => .macroRules
  | _ => .macroCall

end Rust.Names
