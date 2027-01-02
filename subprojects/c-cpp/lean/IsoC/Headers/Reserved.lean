import IsoC.Headers.Own
import IsoC.Tokens

/-!
# Names that a program can't have

C23 6.4.3.1p7 to 6.4.3.1p9 and 7.1.3. Names that begin with two underscores, or with one and an uppercase letter, belong to the implementation, those of the functions of the library have external linkage for nobody else, and what a header brings isn't redefined behind it.
What nobody provides here isn't reserved (C23 7.1.3p1/5): of the names of C23 7.33 there is none.
-/

namespace IsoC

/-- Whether a name is reserved for any use (C23 6.4.3.1p7/2). -/
def isReservedForAll (name : String) : Bool :=
  (match name.toList with
    | '_' :: c :: _ => c = '_' || c.isUpper
    | _ => false) && (keyword? name).isNone

/-- The attributes of the text, by their names (C23 6.7.13.2p2/2). -/
def standardAttributes : List String := ["_Noreturn", "noreturn", "nodiscard", "deprecated", "maybe_unused", "fallthrough", "reproducible", "unsequenced"]

/-- The names that a header declares with file scope, which are reserved behind it (C23 7.1.3p1/8, 7.1.3p1/4, K.3.1.2p3): all but the members of its structures. -/
def namesOfHeader (tokens : List Token) : List String :=
  let rec go : List Token → (isEnumeration : Bool) → (depth : Nat) → List String → List String
    | [], _, _, found => found
    | token :: rest, isEnumeration, depth, found =>
      if token.text = "{" then go rest isEnumeration (depth + 1) found
      else if token.text = "}" then go rest false (depth - 1) found
      else if token.kind ≠ .identifier then go rest isEnumeration depth found
      else if token.text = "enum" then go rest true depth found
      else if (depth = 0 || isEnumeration) && (keyword? token.text).isNone then go rest isEnumeration depth (token.text :: found)
      else go rest isEnumeration depth found
  go tokens false 0 []

namespace Headers

/-- The types that a declaration can have without a header (C23 7.1.4p2): basic ones, by their words. -/
def basicType : String → Option Ty
  | "void" => some .void
  | "bool" | "_Bool" => some .bool
  | "char" => some .char
  | "signed char" => some .signedChar
  | "unsigned char" => some .unsignedChar
  | "short" => some .short
  | "unsigned short" => some .unsignedShort
  | "int" => some .int
  | "unsigned int" | "unsigned" => some .unsignedInt
  | "long int" | "long" => some (.integer .long)
  | "unsigned long int" | "unsigned long" => some (.integer .unsignedLong)
  | "long long int" | "long long" => some (.integer .longLong)
  | "unsigned long long int" | "unsigned long long" => some (.integer .unsignedLongLong)
  | "float" => some (.floating .float)
  | "double" => some (.floating .double)
  | "long double" => some (.floating .longDouble)
  | "_Decimal32" => some (.floating .decimal32)
  | "_Decimal64" => some (.floating .decimal64)
  | "_Decimal128" => some (.floating .decimal128)
  | "float complex" => some (.complex .float)
  | "double complex" => some (.complex .double)
  | "long double complex" => some (.complex .longDouble)
  | _ => none

mutual

/-- The type that a function of the library has where no header has to say a part of it. -/
def Spelled.type? (isResult : Bool) : Spelled → Option Ty
  -- The functions themselves take an array that is `const`, and return a pointer to what isn't (C23 7.26.5.1p2).
  | .name "QChar" => some (if isResult then .char else .qualified { isConst := true } .char)
  | .name words => basicType words
  | .qualified qualifiers of => (of.type? isResult).map fun type => type.qualify { isConst := qualifiers.contains "const", isVolatile := qualifiers.contains "volatile", isRestrict := qualifiers.contains "restrict" }
  | .pointer to => (to.type? isResult).map .pointer
  | .array of => (of.type? isResult).map .pointer
  | .function result parameters isVariadic => do return .function (← result.type? true) (← Spelled.types? parameters) isVariadic

/-- The types of some parameters, when each has one. -/
def Spelled.types? : List Spelled → Option Parameters
  | [] => some .nil
  | first :: rest => do return .cons (← first.type? false).unqualified (← Spelled.types? rest)

end

/-- The functions of the library by their names, but for those that only an annex has. -/
def functions : Std.HashMap String Prototype :=
  Std.HashMap.ofList ((prototypes.filter fun own => !own.place.clause.startsWith "H" && !own.place.clause.startsWith "K").map fun own => (own.name, own))

/-- The functions of Annex K by their names (C23 K.3). -/
def functionsOfAnnexK : Std.HashMap String Prototype := Std.HashMap.ofList ((prototypes.filter fun own => own.place.clause.startsWith "K").map fun own => (own.name, own))

/-- Names of the text that stand for several types, so that no function has them. -/
def ofNoFunction (own : Prototype) : Bool := own.type.names.any fun word => placeholders.contains word && !["QVoid", "QChar", "QWchar_t"].contains word

/-- The macros that are no functions: a program that suppresses one of them, or has an external name like it, has no meaning by this paragraph (C23 7.2.1p2/2, 7.12.1p20/8, 7.13.1p4/2, 7.16.2.1p1/3, 7.17.1p7/2). For <stdbit.h> it is only unspecified
what it does (C23 7.18.1p5/2), and here it stops, too. -/
def macroOnly (name : String) : Option Place :=
  let isGeneric (header : String) : Bool := prototypes.any fun own => own.header = header && ofNoFunction own
    && (own.name = name || (own.name.startsWith "atomic_fetch_key" && fetched.any fun key => name = "atomic_fetch_" ++ key ++ (own.name.drop 16).toString))
  if name = "assert" then some ⟨"7.2.1", 2⟩
  else if name = "math_errhandling" then some ⟨"7.12.1", 20⟩
  else if name = "setjmp" then some ⟨"7.13.1", 4⟩
  else if ["va_arg", "va_copy", "va_end", "va_start"].contains name then some ⟨"7.16.2.1", 1⟩
  else if name.startsWith "atomic_" && isGeneric "stdatomic.h" then some ⟨"7.17.1", 7⟩
  else if name.startsWith "stdc_" && isGeneric "stdbit.h" then some ⟨"7.18.1", 5⟩
  else none

/-- The names of which the text doesn't say whether they are macros or identifiers with external linkage, and where it says so (C23 7.12.1p20/7, 7.13.1p4/1, 7.16.2.1p1/2, 7.17.1p7/1, 7.18.1p5/1). -/
def macroOrIdentifier (name : String) : Option Place := if ["assert", "va_arg", "va_start"].contains name then none else macroOnly name

/-- The type for which a macro of <stdint.h> makes a constant (C23 7.22.5.1p1/2). -/
def ofConstant (profile : Profile) (name : String) : Option IntegerType :=
  let integers := profile.integers
  match name with
  | "INTMAX_C" => some integers.greatest
  | "UINTMAX_C" => some integers.greatest.toUnsigned
  | "INT8_C" => ofWidth profile true 8
  | "INT16_C" => ofWidth profile true 16
  | "INT32_C" => ofWidth profile true 32
  | "INT64_C" => ofWidth profile true 64
  | "UINT8_C" => ofWidth profile false 8
  | "UINT16_C" => ofWidth profile false 16
  | "UINT32_C" => ofWidth profile false 32
  | "UINT64_C" => ofWidth profile false 64
  | _ => none

/-- The function of the library whose name this is, where an implementation has it (C23 7.1.3p1/7). Those of Annex K are only reserved for a program that uses one of them (C23 K.3.1.2p2, 6.4.3.1p10/4 to 6.4.3.1p10/6, 7.1.3p1/2), which their
header has to declare before. -/
def functionNamed (profile : Profile) (name : String) : Option Prototype :=
  (functions[name]?).filter fun own => !ofNoFunction own && (own.condition ≠ "__STDC_IEC_60559_DFP__" || profile.floating.hasDecimal)

/-- The functions that the clause about a header has, which are reserved behind it whether an implementation declares them or not (C23 7.1.3p1/8, 4p8/2). -/
def namesBehind (profile : Profile) (header : String) : List String :=
  prototypes.filterMap fun own => if own.header = header && (functionNamed profile own.name).isSome then some own.name else none

end Headers

end IsoC
