import Ecma.Gen.Es2026.Program
import Ecma.Meta.Literal
import EcmaEngine.Model

/-!
# Parts of ES2026 as literals

The definitions that InitializeHostDefinedRealm (§9.3.1) uses, and those that compare two values (§7.2), lowered, and the proof that they are the
ones of the whole standard. `EcmaEngine.KernelTest` and `EcmaEngine.ComparisonCorrect` run them. They are apart because the kernel checks a module with what it holds in memory
(spec 003 FR4).
-/

namespace EcmaEngine.KernelTest

open Ecma Machine

/-- Creating a realm parses nothing. -/
def parser : ParserOps where
  parse goal _ _ _ := .error (.unsupported goal)

/-- ES2026, for the machine. -/
def es2026 : Machine.Program := lower Ecma.Gen.Es2026.program parser

/-- A host with an ordinary global object and nothing of its own on it. -/
def host : HostOps (model .v8) where
  State := Unit
  Choice := Unit
  op := fun alg _ _ σ s =>
    match Nat.beq alg n%"HostRequiresGlobalObject" || Nat.beq alg n%"HostRequiresGlobalThis" with
    | true => .value (.bool false) σ s
    | false => match Nat.beq alg n%"HostDefineGlobalProperties" with
      | true => .value (.enum n%"unused") σ s
      | false => .stop (.unsupported alg)

/-- The algorithms that create the realm. -/
def used : List AlgId :=
  match start es2026 host n%"InitializeHostDefinedRealm" [] () with
  | .ok c => Meta.calledBy es2026 10000 c 0 []
  | .error _ => []

/-- The operations of §7.2 that compare two values, and those of the types that they call (`EcmaEngine.ComparisonCorrect`). -/
def comparing : List AlgId := [n%"SameType", n%"SameValue", n%"SameValueZero", n%"IsStrictlyEqual", n%"SameValueNonNumber", n%"Number::sameValue",
  n%"Number::sameValueZero", n%"Number::equal", n%"BigInt::equal"]

/-- What finds the name that an identifier is (§13.1.2), with what that calls, and what reads a decimal number (§7.1.4.1.2; `EcmaEngine.NameCorrect`, `EcmaEngine.KeyCorrect`). -/
def naming : List AlgId := [n%"StringValue@Identifier.1", n%"StringValue@IdentifierName.1", n%"IdentifierCodePoints@IdentifierName.1",
  n%"IdentifierCodePoints@IdentifierName.2", n%"IdentifierCodePoint@IdentifierStart.1", n%"IdentifierCodePoint@IdentifierPart.1",
  n%"IdentifierCodePoint@UnicodeEscapeSequence.1", n%"IdentifierCodePoint@UnicodeEscapeSequence.2", n%"CodePointsToString", n%"UTF16EncodeCodePoint",
  n%"MV@HexDigits.2", n%"MV@Hex4Digits.1", n%"StringNumericValue@StringNumericLiteral.2", n%"StringNumericValue@StrUnsignedDecimalLiteral.4", n%"MV@DecimalDigits.2",
  n%"MV@DecimalDigit.1", n%"MV@DecimalDigit.2", n%"MV@DecimalDigit.3", n%"MV@DecimalDigit.4", n%"MV@DecimalDigit.5", n%"MV@DecimalDigit.6", n%"MV@DecimalDigit.7",
  n%"MV@DecimalDigit.8", n%"MV@DecimalDigit.9", n%"MV@DecimalDigit.10"] ++ (List.range' 1 22).flatMap fun i =>
    match (Ecma.Gen.Es2026.program.sdos.find? n%"MV").bind fun o => o.rules.find? ((n%"HexDigit.") * (if i < 10 then 256 else 65536) +
      (if i < 10 then 48 + i else (48 + i / 10) * 256 + 48 + i % 10)) with
    | some cases => cases.map (·.alg.id)
    | none => []

/-- What asks whether a call is in tail position (§15.10.1), but for HasCallInTailPosition, whose rules are read (`EcmaEngine.TailCorrect`). -/
def tailing : List AlgId := [n%"IsInTailPosition", n%"IsStrict"]

/-- What finds a variable, reads it and writes it (`EcmaEngine.VariableCorrect`). -/
def referring : List AlgId := [n%"Evaluation@IdentifierReference.1", n%"ResolveBinding", n%"GetIdentifierReference", n%"GetValue", n%"PutValue", n%"IsUnresolvableReference", n%"IsPropertyReference",
  n%"Declarative Environment Record.HasBinding", n%"Declarative Environment Record.GetBindingValue", n%"Declarative Environment Record.SetMutableBinding"]

/-- What makes a property key of a value, and a Number of the text of a key (`EcmaEngine.KeyCorrect`). -/
def keying : List AlgId := [n%"ToPropertyKey", n%"ToPrimitive", n%"ToString", n%"Number::toString", n%"ToUint32", n%"ToNumber", n%"StringToNumber", n%"ParseText",
  n%"RoundMVResult"]

/-- What goes over the code points of a String (`EcmaEngine.PointsCorrect`). -/
def pointing : List AlgId := [n%"CodePointAt", n%"UTF16SurrogatePairToCodePoint", n%"StringToCodePoints", n%"GetStringIndex"]

/-- What writes a property of an object with the ordinary internal methods, or of an array (`EcmaEngine.PropertyCorrect`), but for what makes the key. -/
def writing : List AlgId := [n%"ToObject", n%"IsPrivateReference", n%"GetThisValue", n%"IsSuperReference", n%"ordinary object.[[Set]]", n%"OrdinarySet", n%"OrdinarySetWithOwnDescriptor",
  n%"ordinary object.[[GetOwnProperty]]", n%"OrdinaryGetOwnProperty", n%"ordinary object.[[GetPrototypeOf]]", n%"OrdinaryGetPrototypeOf", n%"IsDataDescriptor", n%"IsAccessorDescriptor",
  n%"IsGenericDescriptor", n%"CreateDataProperty", n%"Array exotic object.[[DefineOwnProperty]]", n%"ordinary object.[[DefineOwnProperty]]", n%"OrdinaryDefineOwnProperty", n%"IsExtensible",
  n%"ordinary object.[[IsExtensible]]", n%"OrdinaryIsExtensible", n%"ValidateAndApplyPropertyDescriptor"]

/-- What compares two Numbers, and what adds them (`EcmaEngine.NumberCorrect`), but for what makes a Number of a value. -/
def calculating : List AlgId := [n%"IsLessThan", n%"Number::lessThan", n%"ToNumeric", n%"Number::add"]

/-- What makes the variables of the next turn of a loop (`EcmaEngine.TurnCorrect`), but for what is in `referring` and NewDeclarativeEnvironment, which has a line more in the texts after ES2026. -/
def turning : List AlgId := [n%"CreatePerIterationEnvironment", n%"Declarative Environment Record.CreateMutableBinding", n%"Declarative Environment Record.InitializeBinding"]

/-- What makes the arguments object of a function with parameters that are names alone (`EcmaEngine.ArgumentsCorrect`), but for what is in `writing` and `keying`. -/
def mapping : List AlgId := [n%"CreateMappedArgumentsObject", n%"MakeArgGetter", n%"MakeArgSetter", n%"MakeArgGetter#01", n%"MakeArgSetter#01", n%"CreateBuiltinFunction", n%"SetFunctionLength", n%"SetFunctionName", n%"MakeBasicObject",
  n%"OrdinaryObjectCreate", n%"DefinePropertyOrThrow", n%"CreateDataPropertyOrThrow", n%"HasOwnProperty", n%"arguments exotic object.[[DefineOwnProperty]]", n%"arguments exotic object.[[GetOwnProperty]]",
  n%"BoundNames@FormalParameters.1", n%"BoundNames@FormalParameterList.2", n%"BoundNames@SingleNameBinding.1", n%"BoundNames@BindingIdentifier.1"]

/-- What finds the value in a part of a JSON text (`EcmaEngine.JsonCorrect`), and what Contains does for a node without a rule of its own. -/
def reviving : List AlgId := [n%"ShallowestContainedJSONValue", n%"Contains@otherwise"]

/-- What the proof of the invariants of the essential internal methods looks at step by step (`EcmaEngine.Invariants`), but for what is in `writing`: the internal methods of ordinary objects, arrays and
immutable prototype exotic objects, and what they are made of. The shortcuts don't need them, so the texts after ES2026 may have other steps in them. -/
def keeping : List AlgId := [n%"ordinary object.[[SetPrototypeOf]]", n%"OrdinarySetPrototypeOf", n%"ordinary object.[[PreventExtensions]]", n%"OrdinaryPreventExtensions", n%"ordinary object.[[HasProperty]]",
  n%"OrdinaryHasProperty", n%"ordinary object.[[Get]]", n%"OrdinaryGet", n%"ordinary object.[[Delete]]", n%"OrdinaryDelete", n%"ordinary object.[[OwnPropertyKeys]]", n%"OrdinaryOwnPropertyKeys",
  n%"ArraySetLength", n%"SetImmutablePrototype", n%"immutable prototype exotic object.[[SetPrototypeOf]]", n%"CreateIntrinsics", n%"MakeBasicObject", n%"ToPropertyDescriptor",
  n%"CompletePropertyDescriptor"]

/-- The algorithms that proofs speak of. -/
def named : List AlgId := comparing ++ naming ++ tailing ++ referring ++ pointing ++ keying ++ writing ++ calculating ++ turning ++ mapping ++ reviving

literal_program Es2026 := lower Ecma.Gen.Es2026.program parser for (n%"NewDeclarativeEnvironment" :: named ++ keeping ++ used.filter fun a => !(n%"NewDeclarativeEnvironment" :: named ++ keeping).contains a)

end EcmaEngine.KernelTest
