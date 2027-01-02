import IsoC.Headers.Generic
import IsoC.Translate.Expressions

/-!
# What no function can do

Macros of the library whose result depends on the types of their operands, or that are constant expressions: our headers write them with names of their own, and here is what these mean in an expression.
-/

namespace IsoC

namespace Translate

/-- How far behind the beginning of an object the part is that a member designator of `offsetof` designates, in bytes, and whether it is a bit-field. None where its address is no address constant: where an index isn't known at translation time, and
where a pointer would have to be read (C23 7.21.1p4/10, 6.6p11, 6.6p12). -/
def offsetOf (profile : Profile) (tags : Tags) : Expr → Option (Int × Bool)
  | .node (.member part _ _ _) [inner] => (offsetOf profile tags inner).map fun (offset, _) => (offset + part.offset / profile.integers.byteBits, part.bits.isSome)
  | .node (.indirect _) [.node (.advance isBack element) [.node (.decay _) [inner], .done (.value (.integer n)) _]] =>
    (offsetOf profile tags inner).bind fun (offset, _) => (extent? profile tags element).map fun own => (offset + (if isBack then -n else n) * own.size, false)
  -- The object itself, of which the macro in our header makes one that nobody uses.
  | .node (.indirect _) [.done ..] => some (0, false)
  | _ => none

/-! ## Type-generic functions -/

/-- The function with a name that a header has declared. -/
def declaredFunction (name : String) (place : Place) : Translate Typed := do
  let some number := (← get).functions.findIdx? fun own => own.name = name && own.linkage = .external | throw (Stop.undefined place)
  let some own := (← get).functions[number]? | throw (Stop.undefined place)
  modify fun state => { state with usedFunctions := state.usedFunctions.insert number }
  return { expr := .node (.function number own.type) [], type := own.type }

/-- The function that a macro of <tgmath.h> stands for, called (C23 7.27p7 to 7.27p12, 7.27p3/1, 7.27p3/2, 7.27p7/1, 7.27p7/6, 7.27p10/4, 7.27p10/5, 7.27p11/6 to 7.27p11/13, 7.27p15/1 to 7.27p15/42, G.7p1/1, G.7p1/2, G.7p2/1, G.7p2/2,
H.13p3/1 to H.13p3/6, H.13p4/1, H.13p4/2, H.13p5/1, H.13p5/6 to H.13p5/9, H.13p6/1 to H.13p6/18). -/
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
    let wrong {α : Type} : Translate α := if profile.floating.further.contains result then undefined "H.13" 5 else undefined "7.27" 11
    if operands.any fun own => !isArithmetic own || isComplex own then wrong
    if (operands.filterMap fun own => own.type.correspondingReal).any fun type => type.isDecimal ≠ result.isDecimal then wrong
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
    let some type := (if all.contains own then some own else all.find? fun type => (profile.format own).isWithin (profile.format type)) | wrong
    call (← declaredFunction (name ++ Headers.suffixOf type) ⟨"7.27", 11⟩) operands
  | none =>
    let deciding := (operands.zip (Headers.decides name)).filterMap fun (own, isIn) => if isIn then some own else none
    if deciding.isEmpty || deciding.any (!isArithmetic ·) then undefined "7.27" 3
    let reals := deciding.filterMap fun own => own.type.correspondingReal
    let hasDecimal := reals.any (·.isDecimal)
    -- C23 7.27p6, H.13p2
    if hasDecimal && reals.any (!·.isDecimal) then (if reals.any (·.isStandard) then undefined "7.27" 6 else undefined "H.13" 2)
    let type ← typeOfAll deciding hasDecimal
    let hasComplex := deciding.any isComplex
    let isImaginary := operands.length = 1 && (operands.head?).any (·.type.isImaginary)
    if Headers.onlyDecimal.contains name then
      -- C23 7.27p12/7
      if !hasDecimal then undefined "7.27" 12
      call (← declaredFunction (name ++ Headers.suffixOf type) ⟨"7.27", 12⟩) operands
    else if Headers.onlyComplex.contains name then
      if hasDecimal then undefined "7.27" 10
      call (← declaredFunction (name ++ Headers.suffixOf type) ⟨"7.27", 10⟩) operands
    else if isImaginary && Headers.ofImaginary.any (·.1 = name) then
      -- By the formulas in terms of real functions (C23 G.7p1, G.7p2).
      let some (_, real, isStill) := Headers.ofImaginary.find? (·.1 = name) | unsupported "G.7" 2
      let some operand := operands.head? | unsupported "G.7" 2
      let own ← call (← declaredFunction (real ++ Headers.suffixOf type) ⟨"G.7", 2⟩) [{ expr := .node .unwrap [operand.expr], type := .floating type }]
      if isStill then return { own with expr := .node .rotate [own.expr], type := .imaginary type } else return own
    else if hasComplex then
      -- C23 7.27p8/21, 7.27p9/4
      if !Headers.withComplex.contains name then undefined "7.27" 9
      call (← declaredFunction ((if name = "fabs" then "cabs" else "c" ++ name) ++ Headers.suffixOf type) ⟨"7.27", 8⟩) operands
    else call (← declaredFunction (name ++ Headers.suffixOf type) ⟨"7.27", 7⟩) operands

/-! ## Atomic objects -/

/-- A generic function of <stdatomic.h> (C23 7.17.7): what it does, and its operands behind the object as the types of the parameters that the text gives it, where C is the type of the object without `_Atomic` (C23 7.17.1p6/4, 7.17.1p6/5,
7.17.7.6p1/1, 7.17.7.6p1/3, 7.17.7.6p1/4, 7.17.5.2p2, 7.17.5.2p3/1, 7.17.5.2p3/2). -/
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

/-- A macro of <math.h> that classifies a number or compares two: its arguments have real floating types, and where one is decimal both are (C23 7.12.4.1p2, 7.12.18.1p1/7, 7.12.18.1p1/8, 7.12.4.2p2/3, 7.12.4.3p2/2, 7.12.4.3p2/3,
7.12.4.4p2/2, 7.12.4.4p2/3, 7.12.4.5p2/2, 7.12.4.5p2/3, 7.12.4.6p2/2, 7.12.4.6p2/3, 7.12.4.7p2/2, 7.12.4.7p2/3, 7.12.4.10p2/2, 7.12.4.10p2/3, 7.12.4.11p2/2, 7.12.4.11p2/3, F.10.15.1p1/1 to F.10.15.1p1/3). -/
def realCall (name : String) (operands : List Typed) : Translate Typed := do
  let profile ← profile
  let isComparison := Headers.comparisons.contains name
  let operands ← operands.mapM valueOf
  let wrong {α : Type} : Translate α := if isComparison then undefined "7.12.18.1" 1 else undefined "7.12.4.1" 2
  -- A classification takes its argument in the type that it has (C23 7.12.4.2p2/2), and a comparison as it is held, as the operators do (C23 F.10.15.1p1); without Annex F nobody knows that (C23 7.12.18.1p1).
  let isHeld ← if !isComparison then pure false else if profile.floating.isIec60559 then pure true else (· == 0) <$> ask "7.12.18.1" 1 2
  let types ← operands.mapM fun own => match (if isHeld then own.held else own.type).nonAtomic with
    | .floating type => pure type
    | _ => wrong
  let type ← match types with
    | [type] => if isComparison then wrong else pure type
    | [a, b] =>
      if !isComparison || a.isDecimal ≠ b.isDecimal then wrong
      match a.common profile b with
      | .ok type => pure type
      -- C23 H.11.1p2/2
      | .error _ => undefined "H.11.1" 2
    | _ => wrong
  call (← declaredFunction ("__iso_" ++ name ++ Headers.suffixOf type) ⟨"7.12.4.1", 2⟩) operands

/-- The argument of `assert` has scalar type (C23 7.2.2.1p2/2). -/
def scalarOnly (own : Typed) : Translate Typed := do
  let own ← valueOf own
  if !own.type.isScalar then undefined "7.2.2.1" 2
  return own

/-- A generic function of <stdbit.h>, called. Its value has one of the unsigned standard or extended types, but not `bool`, or a bit-precise one that is as wide as one of these; for another one the text says nothing, in the same words for each
(C23 7.18.3p2/2 to 7.18.3p2/5). The result has the type of the value, or is `bool`, or it is a number for which `unsigned int` is large enough (C23 7.18.3p2/6, 7.18.13p1/7, 7.18.15p1/7, 7.18.16p1/7). -/
def bitsCall (name : String) (operands : List Typed) : Translate Typed := do
  let integers := (← profile).integers
  let [value] := operands | refuse "6.5.3.3" 2
  let value ← valueOf value
  let some paragraph := Headers.genericBits.lookup name | unsupported "7.18" 1
  let some own := Headers.prototypes.find? (·.name = name) | unsupported "7.18" 1
  let place : Place := ⟨own.place.clause, paragraph⟩
  let named := (Headers.typesWithNames (← profile) false).map integers.width
  let width? : Option Nat := match value.type.unqualified with
    | .integer type => match type with
      | .standard false _ | .extended false _ => some (integers.width type)
      | .bitPrecise false width => if named.contains width then some width else none
      | _ => none
    | _ => none
  let some width := width? | return { expr := .node (.stop (.undefined place)) [], type := .unsignedInt }
  let result ← call (← declaredFunction ("__iso_" ++ name) place) [.integer width .unsignedInt, value]
  let type : Ty := match own.type with
    | .function (.name "bool") .. => .bool
    | .function (.name "generic_value_type") .. => value.type.unqualified
    | _ => .unsignedInt
  converted type result

/-- The names of ours that are no functions, with what they give for their operands (C23 7.3.9.3p2/1, 7.3.9.3p2/2, 7.20.2p3/1, 7.20.2p3/2, 7.21.1p4/5, 7.16.2.2p2/5, 7.21.2p2/1, 7.21.2p2/2). -/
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
  | "__iso_scalar", [own] => scalarOnly own
  -- C23 7.16.2.2p2/1: an object of the type that is named. Who has the list as a parameter has it as a pointer, and who names the object, by a pointer to it or not, as an array: only the former leaves nothing behind for the caller (C23 7.16.1p4/5).
  | "__iso_va_arg", [ap, null] =>
    let isPassed := match ap.type.nonAtomic.unqualified with | .pointer _ => true | _ => false
    let (ap, null) := (← valueOf ap, ← valueOf null)
    let own ← call (← declaredFunction "__iso_va_next" ⟨"7.16.2.2", 2⟩) [ap, .integer (if isPassed then 1 else 0) .int, null]
    converted null.type own
  -- C23 7.21.2p2, 7.21.2p3
  | "__iso_unreachable", [] => return { expr := .node (.stop (.undefined ⟨"7.21.2", 3⟩)) [], type := .void }
  -- The operands are any integer types but these, by the types that they have before anything is promoted, and the result goes into a modifiable lvalue of such a type (C23 7.20.2p3/1, 7.20.2p3/2).
  | "__iso_ckd", [operation, result, a, b] =>
    let (result, a, b) := (← valueOf result, ← valueOf a, ← valueOf b)
    let isSuitable (type : Ty) : Bool := match type.unqualified with
      | .integer (.standard ..) | .integer (.extended ..) => true
      | _ => false
    let isResult := result.type.referenced.any fun type => isSuitable type && !type.qualifiers.isConst
    if !isResult || !isSuitable a.type || !isSuitable b.type then undefined "7.20.2" 3
    call (← declaredFunction "__iso_checked" ⟨"7.20.2", 2⟩) [operation, result, a, b]
  -- C23 7.17.3.2p3/1: a value.
  | "__iso_kill_dependency", [own] =>
    let own ← valueOf own
    return { expr := .node .kill [own.expr], type := own.type }
  | _, _ =>
    if name.startsWith "__iso_tg_" then typeGenericCall (name.drop 9).toString operands
    else if name.startsWith "__iso_real_" then realCall (name.drop 11).toString operands
    else if name.startsWith "__iso_bits_" then bitsCall (name.drop 11).toString operands
    else if name.startsWith "__iso_atomic_" then atomicCall (name.drop 13).toString operands
    else unsupported "7.1.4" 1

/-- The names that `generic` knows. -/
def genericNames (profile : Profile) : List String := (Headers.typeGeneric ++ (Headers.narrowingNames profile.floating.further).map (·.1)).map ("__iso_tg_" ++ ·)
  ++ (Headers.classifications ++ Headers.comparisons).map ("__iso_real_" ++ ·)
  ++ Headers.genericBits.map ("__iso_bits_" ++ ·.1) ++ (["init", "store", "load", "exchange", "compare_exchange_strong", "compare_exchange_weak", "is_lock_free", "fetch_add", "fetch_sub", "fetch_or", "fetch_xor", "fetch_and"].map ("__iso_atomic_" ++ ·)) ++ ["__iso_va_arg", "__iso_ckd", "__iso_scalar", "__iso_kill_dependency", "__iso_nan", "__iso_snan", "__iso_infinity", "__iso_complex", "__iso_imaginary", "__iso_offsetof", "__iso_unreachable"]

/-- The scope of a file as it is in the beginning. -/
def firstScope (names : List String) : Scope :=
  { kind := .file, names := Std.HashMap.ofList (names.map fun name => (name, { entity := .generic name, type := .void })) }

end Translate

end IsoC
