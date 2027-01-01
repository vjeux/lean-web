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

/-- The names that a header declares with file scope, which are reserved behind it (C23 7.1.3p1/8): all but the members of its structures. -/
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

def Spelled.types? : List Spelled → Option Parameters
  | [] => some .nil
  | first :: rest => do return .cons (← first.type? false).unqualified (← Spelled.types? rest)

end

/-- The functions of the library by their names, but for those that only an annex has. -/
def functions : Std.HashMap String Prototype :=
  Std.HashMap.ofList ((prototypes.filter fun own => !own.place.clause.startsWith "H" && !own.place.clause.startsWith "K").map fun own => (own.name, own))

def functionsOfAnnexK : Std.HashMap String Prototype := Std.HashMap.ofList ((prototypes.filter fun own => own.place.clause.startsWith "K").map fun own => (own.name, own))

/-- Names of the text that stand for several types, so that no function has them. -/
def ofNoFunction (own : Prototype) : Bool := own.type.names.any fun word => placeholders.contains word && !["QVoid", "QChar", "QWchar_t"].contains word

/-- The function of the library whose name this is, where an implementation has it (C23 7.1.3p1/7). Those of Annex K are only reserved for a program that uses one of them (C23 K.3.1.2p2), which their header has to declare before. -/
def functionNamed (profile : Profile) (name : String) : Option Prototype :=
  (functions[name]?).filter fun own => !ofNoFunction own && (own.condition ≠ "__STDC_IEC_60559_DFP__" || profile.floating.hasDecimal)

end Headers

end IsoC
