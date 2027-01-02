import Rust.Values.Integer

/-!
# Constants (const-eval)

"Constant evaluation is the process of computing the result of expressions during compilation." (const-eval.intro) Only what is written here is computed. Everything else stops as `isOpen`, and nothing is said of that
constant.
-/

namespace Rust.Values

open Names Written Syntax Types

/-- What an evaluation goes by: the bodies with their types, and how large the types of a call are. -/
structure Machine where
  world : World
  known : Known
  shapes : Std.HashMap ItemId (List (String × Typ))
  bodies : Std.HashMap ItemId Typed

/-- A frame: the variables, what the inference of the body has found, and the arguments of its generic parameters. -/
structure Frame where
  locals : Array (Option Value)
  vars : Array (VarKind × Option Typ)
  args : List Typ := []
  deriving Inhabited

abbrev Eval := StateT Frame E

def typeIn (own : Typ) : Eval Typ := do
  let frame ← get
  return (Types.settled frame.vars Types.deep own).with frame.args

/-- Whether an item is this one of the library. -/
def Machine.isLibrary (machine : Machine) (item : ItemId) (names : List String) : Bool :=
  match libraryPath? machine.world .value names with
  | some (.item id, _) => id == item
  | _ => false

/-- The struct `TokenStream` of the crate `proc_macro`, if that crate is there: "`TokenStream` comes from the `proc_macro` crate" (macro.proc.proc_macro.allowed-positions/1). -/
def tokenStream? (world : World) : Option ItemId := do
  let crate ← world.crates.find? (·.name == "proc_macro")
  let found ← ((world.modules[crate.root]!).entries["TokenStream"]?).bind (·.ofType)
  match found.res with
  | .item id => some id
  | _ => none

/-- Whether an item is this function of an implementation of `TokenStream`. -/
def Machine.isOfStreams (machine : Machine) (item : ItemId) (name : String) : Bool :=
  let own := machine.world.items[item]!
  own.name.name == name && (machine.world.crateAt own.parent).name == "proc_macro" && match own.owner.bind (machine.known[·]?), tokenStream? machine.world with
    | some (.impl _ _ _ _ none (.path (.resolved (.item of) _ [])), _), some stream => of == stream
    | _, _ => false

/-- "A union declared with `#[repr(C)]` will have the same size and alignment as an equivalent C union declaration" (layout.repr.c.union.intro): "a size of the maximum size of all of its fields rounded to its alignment,
and an alignment of the maximum alignment of all of its fields" (layout.repr.c.union.size-align). "Each field lives at byte offset 0 from the beginning of the union." Another representation leaves the layout open, and
a struct's isn't written yet. -/
def Machine.ofData (machine : Machine) : (most : Nat) → ItemId → List Typ → Option Layout
  | 0, _, _ => none
  | most + 1, item, args => do
    let own := machine.world.items[item]!
    if !(own.kind matches .union) then none
    if !(own.attributes.any fun one => one.is "repr" && match one.input with
      | .list words => words.any (·.hasText "C")
      | _ => false) then none
    let fields ← machine.shapes[item]?
    let layouts ← fields.mapM fun (_, type) => layout? (machine.ofData most) 100 (type.with args)
    let align := layouts.foldl (fun most one => max most one.align) 1
    let size := layouts.foldl (fun most one => max most one.size) 0
    return ⟨(size + align - 1) / align * align, align⟩

def Machine.layoutOf (machine : Machine) (type : Typ) : Option Layout := layout? (machine.ofData 100) 1000 type

mutual
def eval (machine : Machine) : (most : Nat) → TExpr → Eval Value
  | 0, _ => throw .isOpen
  | most + 1, .mk _ type own => do
    match own with
    | .bool value => return .bool value
    | .int value => match ← typeIn type with
      /- "The `u128` value is converted to the expression's type via a numeric cast" (expr.literal.int.cast), and what doesn't fit is refused by a lint. -/
      | .int kind => return .int (wrapped kind value)
      | _ => throw .isOpen
    | .float => return .isOpen
    | .local id => match (← get).locals[id]? with
      | some (some value) => return value
      | _ => throw .isOpen
    | .const id => constant machine most id
    /- "Static initializers may refer to and read from other statics. When reading from mutable statics, they read the initial value of that static." (items.static.init/2, items.static.init/3) -/
    | .static id => constant machine most id
    /- A value of type `!` doesn't come to be, and the other coercions are between pointers, which no value has yet. -/
    | .coerced _ => throw .isOpen
    | .tuple parts => return .tuple (← evalAll machine most parts)
    | .array items => return .array (← evalAll machine most items)
    | .not of => match ← eval machine most of with
      | .bool value => return .bool (OfBool.not value)
      | .int value => match ← typeIn type with
        | .int kind => return inverted kind value
        | _ => throw .isOpen
      | _ => throw .isOpen
    | .negate isLiteral of => match ← eval machine most of, ← typeIn type with
      | .int value, .int kind => (negated kind isLiteral value : E _)
      | _, _ => throw .isOpen
    | .repeated item length =>
      let value ← eval machine most item
      return .array (List.replicate length value)
    /- "The `||` operator denotes logical 'or', and the `&&` operator denotes logical 'and'." (expr.bool-logic.intro/2) "They differ from `|` and `&` in that the right-hand operand is only evaluated when the left-hand
    operand does not already determine the result of the expression." (expr.bool-logic.conditional-evaluation/1) "`||` only evaluates its right-hand operand when the left-hand operand evaluates to `false`, and `&&` only when it evaluates to `true`." (expr.bool-logic.conditional-evaluation) -/
    | .lazy isAnd left right => match ← eval machine most left with
      | .bool value => if value == isAnd then eval machine most right else return .bool value
      | _ => throw .isOpen
    | .binary op left right => match ← eval machine most left, ← eval machine most right with
      | .bool a, .bool b => match OfBool.binary? op with
        | some table => return .bool (table a b)
        | none => throw .isOpen
      | .int a, .int b => match ← typeIn left.type with
        | .int kind => if op == .shl || op == .shr then (shifted kind (op == .shl) a b : E _) else (onIntegers kind op a b : E _)
        | _ => throw .isOpen
      | _, _ => throw .isOpen
    /- "Behaviors such as out of bounds array indexing or overflow are compiler errors if the value must be evaluated at compile time" (const-eval.const-expr.error), and otherwise the thread panics
    (expr.array.index.const). -/
    | .index of by' => match ← eval machine most of, ← eval machine most by' with
      | .array items, .int i => match if i < 0 then none else items[i.toNat]? with
        | some value => return value
        | none => throw .panic
      | _, _ => throw .isOpen
    | .if condition consequent alternative => match ← eval machine most condition, alternative with
      | .bool true, _ => eval machine most consequent
      | .bool false, some alternative => eval machine most alternative
      | .bool false, none => return .tuple []
      | _, _ => throw .isOpen
    | .block statements result => do
      run machine most statements
      match result with
      | some own => eval machine most own
      | none => return .tuple []
    | .data item fields => do
      match (machine.world.items[item]!).kind, fields with
      | .struct, fields =>
        let values ← evalAll machine most (fields.map (·.2))
        return .data ((fields.map (·.1)).zip values)
      /- "Writes to union fields … just overwrite arbitrary data" (items.union.fields.write-safety): what isn't written isn't initialized. -/
      | .union, [(_, one)] =>
        let some layout := machine.layoutOf (← typeIn type) | throw .isOpen
        let bytes ← (encode (← typeIn one.type) (← eval machine most one) : E _)
        return .union (bytes ++ List.replicate (layout.size - bytes.length) .uninit)
      | _, _ => throw .isOpen
    | .field of i => match ← eval machine most of with
      | .tuple parts => match parts[i]? with
        | some value => return value
        | none => throw .isOpen
      | .data fields => match fields.lookup i with
        | some value => return value
        | none => throw .isOpen
      /- "Reading a union field reads the bits of the union at the field's type." (items.union.fields.read) -/
      | .union bytes =>
        let type ← typeIn type
        match machine.layoutOf type with
        | some own => (decode type (bytes.take own.size) : E _)
        | none => throw .isOpen
      | _ => throw .isOpen
    | .call item args arguments => do
      let values ← evalAll machine most arguments
      let args ← args.mapM typeIn
      /- "`mem::size_of::<u32>() == 4`" (items.fn.generics.explicit-arguments) -/
      if machine.isLibrary item ["mem", "size_of"] then
        match args with
        | [type] => match machine.layoutOf type with
          | some own => return .int own.size
          | none => throw .isOpen
        | _ => throw .isOpen
      else if machine.isLibrary item ["mem", "align_of"] then
        match args with
        | [type] => match machine.layoutOf type with
          | some own => return .int own.align
          | none => throw .isOpen
        | _ => throw .isOpen
      /- "`transmute` is semantically equivalent to a bitwise move of one type into another." (core::intrinsics::transmute) -/
      else if machine.isLibrary item ["intrinsics", "transmute"] then
        match args, values with
        | [source, target], [value] =>
          let bytes ← (encode source value : E _)
          if machine.layoutOf source |>.any fun one => (machine.layoutOf target).any (·.size == one.size) then (decode target bytes : E _) else throw .isOpen
        | _, _ => throw .isOpen
      /- `TokenStream::new` "Returns an empty `TokenStream` containing no token trees." (proc_macro::TokenStream::new) -/
      else if machine.isOfStreams item "new" then return .tokens []
      /- "Rust provides a mechanism to prevent a function from returning normally, and instead "panic"" (panic.intro/1), and what `panic!` calls never returns in another way. -/
      else if (machine.world.crateAt (machine.world.items[item]!).parent).isLibrary && ["panic_fmt", "panic", "panic_default_msg", "panic_display", "begin_panic"].contains (machine.world.items[item]!).name.name
        then throw .panic
      else
        let some body := machine.bodies[item]? | throw .isOpen
        let before ← get
        let mut locals : Array (Option Value) := .replicate body.count none
        for (id, value) in body.params.zip values do
          match id with
          | some id => locals := locals.set! id (some value)
          | none => throw .isOpen
        set ({ locals, vars := body.vars, args } : Frame)
        let value ← eval machine most body.value
        set before
        return value
    | .char _ | .isOpen => throw .isOpen
termination_by structural most => most

def evalAll (machine : Machine) : (most : Nat) → List TExpr → Eval (List Value)
  | most + 1, one :: rest => return (← eval machine most one) :: (← evalAll machine most rest)
  | 0, _ :: _ => throw .isOpen
  | _, [] => return []
termination_by structural most => most

def run (machine : Machine) : (most : Nat) → List TStmt → Eval Unit
  | 0, _ :: _ => throw .isOpen
  | _, [] => return
  | most + 1, one :: rest => do
    match one with
    | .expr own => discard (eval machine most own)
    | .let id (some value) =>
      let value ← eval machine most value
      if let some id := id then modify fun own => { own with locals := own.locals.set! id (some value) }
    | .let _ none => pure ()
    run machine most rest
termination_by structural most => most

/-- The value of a constant: "Constants are essentially inlined wherever they are used" (items.const.behavior). -/
def constant (machine : Machine) : (most : Nat) → ItemId → Eval Value
  | 0, _ => throw .isOpen
  | most + 1, id => do
    let some body := machine.bodies[id]? | throw .isOpen
    let before ← get
    set ({ locals := .replicate body.count none, vars := body.vars } : Frame)
    let value ← eval machine most body.value
    set before
    return value
termination_by structural most => most
end

/-- The rule by which a constant is refused: "Free constants are always evaluated at compile-time to surface panics." (items.const.eval) -/
def wrongConstant? (machine : Machine) (id : ItemId) : Option String :=
  match (constant machine 100000 id).run default with
  | .ok _ | .error .isOpen => none
  | .error .panic => some "const-eval.const-expr.error"
  | .error (.undefined what) => what.rules.head?

end Rust.Values
