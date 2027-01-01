import IsoC.Headers.Generic
import IsoC.Translate.Expressions

/-!
# What no function can do

Macros of the library whose result depends on the types of their operands, or that are constant expressions: our headers write them with names of their own, and here is what these mean in an expression.
-/

namespace IsoC

namespace Translate

/-- How far behind the beginning of a structure the part is that an expression designates, in bytes, and whether it is a bit-field. None where it isn't known at translation time. -/
def offsetOf (profile : Profile) (tags : Tags) : Expr → Option (Int × Bool)
  | .node (.member part _ _ _) [inner] => (offsetOf profile tags inner).map fun (offset, _) => (offset + part.offset / profile.integers.byteBits, part.bits.isSome)
  | .node (.indirect _) [.node (.advance isBack element) [.node (.decay _) [inner], .done (.value (.integer n)) _]] =>
    (offsetOf profile tags inner).bind fun (offset, _) => (extent? profile tags element).map fun own => (offset + (if isBack then -n else n) * own.size, false)
  | .node (.indirect _) _ => some (0, false)
  | _ => none

/-! ## Type-generic functions -/

/-- The function with a name that a header has declared. -/
def declaredFunction (name : String) (clause : String) (paragraph : Nat) : Translate Typed := do
  let some number := (← get).functions.findIdx? fun own => own.name = name && own.linkage = .external | undefined clause paragraph
  let some own := (← get).functions[number]? | undefined clause paragraph
  modify fun state => { state with usedFunctions := state.usedFunctions.insert number }
  return { expr := .node (.function number own.type) [], type := own.type }

/-- The function that a macro of <tgmath.h> stands for, called (C23 7.27p7 to 7.27p12). -/
def typeGenericCall (name : String) (operands : List Typed) : Translate Typed := do
  let profile ← profile
  let operands ← operands.mapM valueOf
  let isArithmetic (own : Typed) : Bool := own.type.isArithmetic
  let isComplex (own : Typed) : Bool := own.type.isComplex || own.type.isImaginary
  /- The corresponding real type that arguments have together (C23 7.27p7/2 to 7.27p7/5). An integer counts as `double`, or as a type that goes with the other arguments (C23 H.13p3). -/
  let typeOfAll (own : List Typed) (isDecimal : Bool) : Translate FloatingType := do
    let reals := own.filterMap fun own => own.type.correspondingReal
    let ofIntegers : FloatingType :=
      if reals.any fun type => match type with | .decimalExtended _ => true | _ => false then .decimalExtended 64
      else if reals.any fun type => match type with | .extended _ => true | _ => false then .extended 32
      else if isDecimal then .decimal64 else .double
    let types := own.map fun own => (own.type.correspondingReal).getD ofIntegers
    let some first := types.head? | undefined "7.27" 3
    (types.drop 1).foldlM (fun (type : FloatingType) other => (type.common profile other : Except Stop FloatingType)) first
  match (Headers.narrowingNames profile.floating.further).lookup name with
  | some result =>
    if operands.any fun own => !isArithmetic own || isComplex own then undefined "7.27" 11
    if (operands.filterMap fun own => own.type.correspondingReal).any fun type => type.isDecimal ≠ result.isDecimal then undefined "7.27" 11
    let own ← typeOfAll operands result.isDecimal
    -- The first one of the types that the function can have for its parameters which has all values (C23 7.27p11, H.13p5/10 to H.13p5/23).
    let isIn (type : FloatingType) : Bool := profile.floating.further.contains type || [.decimal64, .decimal128].contains type
    let (interchange, extended) := (profile.floating.interchange.toArray.qsort (· < ·) |>.toList, profile.floating.extended.toArray.qsort (· < ·) |>.toList)
    let (decimals, decimalsExtended) := ((64 :: 128 :: profile.floating.decimalInterchange).toArray.qsort (· < ·) |>.toList, profile.floating.decimalExtended.toArray.qsort (· < ·) |>.toList)
    let decimal (width : Nat) : FloatingType := if width = 64 then .decimal64 else if width = 128 then .decimal128 else .decimalInterchange width
    let over (widths : List Nat) (least : Nat) (of : Nat → FloatingType) : List FloatingType := (widths.filter (least ≤ ·)).map of
    let all : List FloatingType := match result with
      | .float => [.double, .longDouble]
      | .double => [.longDouble]
      | .decimal32 => over decimals 33 decimal ++ over decimalsExtended 32 .decimalExtended
      | .decimal64 => over decimals 65 decimal ++ over decimalsExtended 64 .decimalExtended
      | .decimalInterchange width => over decimals (width + 1) decimal ++ over decimalsExtended width .decimalExtended
      | .decimalExtended width => over decimalsExtended (width + 1) .decimalExtended ++ over decimals (width + 1) decimal
      | .interchange width => over interchange (width + 1) .interchange ++ over extended width .extended
      | .extended width => over extended (width + 1) .extended ++ over interchange (width + 1) .interchange
      | _ => []
    let all := all.filter fun type => type.isStandard || isIn type
    let some type := (if all.contains own then some own else all.find? fun type => (profile.format own).isWithin (profile.format type)) | undefined "7.27" 11
    call (← declaredFunction (name ++ Headers.suffixOf type) "7.27" 11) operands
  | none =>
    let deciding := (operands.zip (Headers.decides name)).filterMap fun (own, isIn) => if isIn then some own else none
    if deciding.isEmpty || deciding.any (!isArithmetic ·) then undefined "7.27" 3
    let reals := deciding.filterMap fun own => own.type.correspondingReal
    let hasDecimal := reals.any (·.isDecimal)
    -- C23 7.27p6
    if hasDecimal && reals.any (!·.isDecimal) then undefined "7.27" 6
    let type ← typeOfAll deciding hasDecimal
    let hasComplex := deciding.any isComplex
    if Headers.onlyDecimal.contains name then
      -- C23 7.27p12/7
      if !hasDecimal then undefined "7.27" 12
      call (← declaredFunction (name ++ Headers.suffixOf type) "7.27" 12) operands
    else if Headers.onlyComplex.contains name then
      if hasDecimal then undefined "7.27" 10
      call (← declaredFunction (name ++ Headers.suffixOf type) "7.27" 10) operands
    else if hasComplex then
      -- C23 7.27p8/21, 7.27p9/4
      if !Headers.withComplex.contains name then undefined "7.27" 9
      call (← declaredFunction ((if name = "fabs" then "cabs" else "c" ++ name) ++ Headers.suffixOf type) "7.27" 8) operands
    else call (← declaredFunction (name ++ Headers.suffixOf type) "7.27" 7) operands

/-! ## Atomic objects -/

/-- A generic function of <stdatomic.h> (C23 7.17.7): what it does, and its operands behind the object as the types of the parameters that the text gives it, where C is the type of the object without `_Atomic` (C23 7.17.1p6). -/
def atomicCall (name : String) (operands : List Typed) : Translate Typed := do
  let tags ← tags
  let object :: rest ← operands.mapM valueOf | undefined "7.17.1" 6
  let some type := object.type.referenced | undefined "7.17.1" 6
  if !type.isAtomic then undefined "7.17.1" 6
  let plain := type.nonAtomic
  let order (own : Typed) : Translate Expr := return (← converted .int own).expr
  let made (operation : AtomicOperation) (operands : List Expr) (result : Ty) : Typed := { expr := .node (.atomic operation type) (object.expr :: operands), type := result }
  -- C23 7.17.7.2 to 7.17.7.6: the parameters of what changes an object don't point to something `const`.
  let writes : Translate Unit := do if type.qualifiers.isConst then undefined "7.17.1" 6
  let value (own : Typed) : Translate Expr := return (← assigned plain own "7.17.1" 6).expr
  match name, rest with
  | "init", [own] => writes; return made .init [← value own] .void
  | "store", [own, memory] => writes; return made .store [← value own, ← order memory] .void
  | "load", [memory] => return made .load [← order memory] plain
  | "exchange", [own, memory] => writes; return made .exchange [← value own, ← order memory] plain
  | "compare_exchange_strong", [expected, own, success, failure] | "compare_exchange_weak", [expected, own, success, failure] =>
    writes
    let some to := expected.type.referenced | undefined "7.17.1" 6
    if to.isAtomic || to.qualifiers.isConst || !tags.compatibleUnqualified to plain then undefined "7.17.1" 6
    return made (.compareExchange (name = "compare_exchange_weak")) [expected.expr, ← value own, ← order success, ← order failure] (.integer .bool)
  | "is_lock_free", [] =>
    let size := ((extent? (← profile) tags type).map (·.size)).getD 0
    return .integer (if (← profile).storage.lockFree size = 2 then 1 else 0) (.integer .bool)
  | name, [own, memory] =>
    writes
    let some operator := [("fetch_add", Binary.add), ("fetch_sub", .subtract), ("fetch_or", .or), ("fetch_xor", .xor), ("fetch_and", .and)].lookup name | unsupported "7.17.7.1" 1
    match tags.integer type, type.referenced with
    | some integer, _ =>
      -- C23 7.17.7.6p1/2
      if integer = .bool then undefined "7.17.7.6" 1
      return made (.fetch operator none) [← value own, ← order memory] plain
    | none, some element =>
      if operator ≠ .add && operator ≠ .subtract then undefined "7.17.7.6" 1
      return made (.fetch operator (some element)) [(← assigned (.integer (← profile).integers.differences) own "7.17.1" 6).expr, ← order memory] plain
    | none, none => undefined "7.17.7.6" 1
  | _, _ => undefined "7.17.1" 6

/-- The names of ours that are no functions, with what they give for their operands. -/
def generic (name : String) (operands : List Typed) : Translate Typed := do
  let (profile, tags) := (← profile, ← tags)
  let floating (value : Floating.Format → Floating.Number) : Translate Typed := do
    let [own] := operands | unsupported "7.12.1" 9
    match own.type.nonAtomic with
    | .floating type => return .constant (.floating (value (profile.format type))) (.floating type) { isArithmetic := true, isImmediate := true }
    | _ => unsupported "7.12.1" 9
  match name, operands with
  -- C23 7.12.1p9, 5.3.5.3.3p30
  | "__iso_nan", _ => floating fun _ => .nan false false 0
  -- C23 5.3.5.3.3p28, 5.3.5.3.4p3
  | "__iso_snan", _ => floating fun _ => .nan false true 1
  -- C23 7.12.1p7, 5.3.5.3.3p29
  | "__iso_infinity", _ => floating fun _ => .infinity false
  -- C23 7.3.9.3: the two parts as they are, without any arithmetic.
  | "__iso_complex", [re, im] =>
    let (re, im) := (← valueOf re, ← valueOf im)
    let .floating type := re.type.nonAtomic | unsupported "7.3.9.3" 1
    if im.type ≠ re.type then unsupported "7.3.9.3" 1
    operated (.complex type) [re, im] (.complex type) fun values => match values with
      | [.floating a, .floating b] => .ok (.complex a b)
      | _ => unsupported "7.3.9.3" 1
  | "__iso_imaginary", [own] =>
    let .floating type := own.type.nonAtomic | unsupported "7.3.1" 6
    match own.known.value with
    | some (.floating x) => return .constant (.imaginary x) (.imaginary type) { isArithmetic := true, isImmediate := true }
    | _ => unsupported "7.3.1" 6
  -- C23 7.21.1p4/7, 7.21.1p4/11
  | "__iso_offsetof", [own] =>
    match offsetOf profile tags own.expr with
    | some (offset, isField) =>
      if isField then undefined "7.21.1" 4
      return .integer offset (.integer profile.integers.sizes)
    | none => undefined "7.21.1" 4
  -- C23 7.21.2p2, 7.21.2p3
  | "__iso_unreachable", [] => return { expr := .node (.stop (.undefined ⟨"7.21.2", 3⟩)) [], type := .void }
  -- C23 7.17.3.2p3/1: a value.
  | "__iso_kill_dependency", [own] =>
    let own ← valueOf own
    return { expr := .node .kill [own.expr], type := own.type }
  | _, _ =>
    if name.startsWith "__iso_tg_" then typeGenericCall (name.drop 9).toString operands
    else if name.startsWith "__iso_atomic_" then atomicCall (name.drop 13).toString operands
    else unsupported "7.1.4" 1

/-- The names that `generic` knows. -/
def genericNames (profile : Profile) : List String := (Headers.typeGeneric ++ (Headers.narrowingNames profile.floating.further).map (·.1)).map ("__iso_tg_" ++ ·)
  ++ (["init", "store", "load", "exchange", "compare_exchange_strong", "compare_exchange_weak", "is_lock_free", "fetch_add", "fetch_sub", "fetch_or", "fetch_xor", "fetch_and"].map ("__iso_atomic_" ++ ·)) ++ ["__iso_kill_dependency", "__iso_nan", "__iso_snan", "__iso_infinity", "__iso_complex", "__iso_imaginary", "__iso_offsetof", "__iso_unreachable"]

/-- The scope of a file as it is in the beginning. -/
def firstScope (names : List String) : Scope :=
  { kind := .file, names := Std.HashMap.ofList (names.map fun name => (name, { entity := .generic name, type := .void })) }

end Translate

end IsoC
