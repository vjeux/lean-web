import Shaders.Wgsl.Overload

/-!
# Why a module is refused

One constructor for each thing that WGSL asks of a module, with the sentence that asks it. What is refused is a shader-creation error (§2.2):
“Statements in this specification that describe something the program must do generally produce a shader-creation error if those assertions are
violated.”
-/

namespace Shaders.Wgsl

/-- What is wrong. -/
inductive Rejection where
  /-- §5: “When an ident token appears as a name denoting an object declared elsewhere, it must be in scope for some declaration.” -/
  | unresolved (name : String)
  /-- §5: “Two declarations in the same WGSL source program must not simultaneously: introduce the same identifier name, and have the same
  end-of-scope.” -/
  | declaredTwice (name : String)
  /-- §5: “It is a shader-creation error if any module scope declaration is recursive. That is, no cycles can exist among the declarations”. -/
  | recursive (name : String)
  /-- §6.1: “No type rules apply to the expression. This results in a type error.” -/
  | noRule
  /-- §6.1.3: “Otherwise, overload resolution fails.” -/
  | ambiguous
  /-- An expression has no value that it can have (§2.2). -/
  | fault (is : Fault)
  /-- §6.2.4: “It is a shader-creation error if the f16 type is used unless the program contains the enable f16; directive to enable the f16
  extension.” -/
  | f16NotEnabled
  /-- §4.1.1: “An enable-extension is an extension whose functionality is available only if” it is enabled. -/
  | extensionNotEnabled (extension : EnableExtension)
  /-- §4.1.2, where something is used that a language extension adds: “A language extension is an extension which is automatically available if the implementation
  supports it. The program does not have to explicitly request it.” -/
  | languageFeature (is : LanguageExtension)
  /-- A name that is no type where a type has to be, or a template list that a type-generator does not take: §8.18, “Each type-generator has its own
  requirements on the template parameters it requires and accepts”. -/
  | notAType (name : String)
  /-- A name of a type, an enumerant or a function where a value has to be. -/
  | notAValue (name : String)
  /-- §8.19: “When an identifier is the first token in a call_phrase, it is one of: The name of a user-defined function or built-in function, as part of a
  function call. The name of a type, type alias, or type-generator, as part of a value constructor expression.” -/
  | notCallable (name : String)
  /-- §8.11: “A function call expression executes a function call where the called function has a return type.” -/
  | noValue (function : String)
  /-- §11.2: “Each argument value must evaluate to the same type as the corresponding formal parameter, by position.” -/
  | arguments (function : String)
  /-- §17.7.2, §17.12.6, §17.13.1: “the component expression must be a const-expression (e.g. 1)”, “The offset expression must be a const-expression (e.g. vec2<i32>(1,
  2))”, “id must be a const-expression”. -/
  | argumentNotConst (function : String)
  /-- §11.4: “An entry point must never be the target of a function call.” -/
  | callsEntryPoint (function : String)
  /-- §9.5: “A shader-creation error results if the called function has the must_use attribute.” -/
  | unusedResult (function : String)
  /-- §6.2.9: “It must be an override-expression.” -/
  | countNotEarly
  /-- §6.2.9: “It must evaluate to a concrete integer scalar.” -/
  | countNotInteger
  /-- §6.2.9: “If N is not greater than zero: It is a shader-creation error if N is a const-expression.” The same is said of buffers (§6.3). -/
  | countNotPositive
  /-- §6.3: “If the f16 extension is enabled and N is not evenly divisible by 2: It is a shader-creation error if N is a const-expression.” “If the f16
  extension is not enabled and N is not evenly divisible by 4: It is a shader-creation error if N is a const-expression.” -/
  | bufferSize
  /-- §6.2.9: “An array element type must be one of: a scalar type; a vector type; a matrix type; an atomic type; an array type having a creation-fixed
  footprint; a structure type having a creation-fixed footprint.” -/
  | elementType
  /-- §6.2.10: “A structure member type must be one of: a scalar type; a vector type; a matrix type; an atomic type; a fixed-size array type with
  creation-fixed footprint; a runtime-sized array type, but only if it is the last member of the structure; a structure type that has a
  creation-fixed footprint”. -/
  | memberType (name : String)
  /-- §6.5.3: “If a pointer type appears in the program source, it must also be valid to declare a variable or return that type from a function call,
  somewhere in the program, with the pointer type’s address space, store type, and access mode.” -/
  | pointerType
  /-- §14.3: “For other address spaces, the access mode must not be written.” -/
  | accessWritten
  /-- §8.14: “It is a shader-creation error if AS is the handle address space.” -/
  | addressOfHandle
  /-- §8.14: “It is a shader-creation error if r is a reference to a vector component.” -/
  | addressOfComponent
  /-- §7.2.1: “The initializer expression must be a const-expression.” -/
  | initializerNotConst
  /-- §7.2.2: “If present, it must be an override-expression”. §7.3: “If present, the initializer for a private variable must be a const-expression or an
  override-expression.” -/
  | initializerNotEarly
  /-- §7: “The type of the expression must be feasibly converted to the effective-value-type.” -/
  | initializerType
  /-- §7.2.1: “Each const-declaration requires an initializer.” §7.2.3: “A let-declaration must have an initializer expression.” -/
  | initializerMissing
  /-- §7.3: “Variables in address spaces other than function or private must not have an initializer.” -/
  | initializerNotAllowed
  /-- §7: “Each such declaration must have an explicitly specified type or an initializer.” -/
  | typeMissing
  /-- §7.2.1: “The type of a const-declaration must be a concrete or abstract constructible type.” §7.2.2: “The effective-value-type of an
  override-declaration must be a concrete scalar type.” §7.2.3: “The effective-value-type of a let-declaration must be either a concrete
  constructible type or a pointer type.” And what the table of §7 says of the store types of variables. -/
  | declaredType
  /-- §7.3: “Variables in the private, storage, uniform, workgroup, and handle address spaces must only be declared in module scope, while variables in
  the function address space must only be declared in function scope. The address space must be specified for all address spaces except handle
  and function. The handle address space must not be specified.” -/
  | addressSpace
  /-- §7.3: a template list of `var` that is not an address space and an access mode: “The address space is specified first, as one of the predeclared
  address space enumerants. The access mode is specified second, if present, as one of the predeclared address mode enumerants.” -/
  | variableTemplate
  /-- §14.4.5: “Violations of an address space constraint results in a shader-creation error.” -/
  | layout
  /-- §6.2.8: “Atomic types may only be instantiated by variables in the workgroup address space or by storage buffer variables with a read_write access
  mode. If the store type is or contains atomic<vec2<u32>> then the variable must be in the storage address space.” -/
  | atomicPlace
  /-- §6.3: “Runtime-sized buffers can only be instantiated by variables in the storage address space.” “In the storage and uniform address spaces, the
  size must be a const-expression.” -/
  | bufferPlace
  /-- An attribute where it must not be (§12), by its name. -/
  | attributePlace (name : AttributeName)
  /-- §12: “Unless explicitly permitted in an attribute’s description, an attribute must not be specified more than once per object or type.” -/
  | attributeTwice (name : AttributeName)
  /-- The parameters of an attribute are not what its table says (§12), as “Must be a const-expression that resolves to an i32 or u32.” -/
  | attributeParameter (name : AttributeName)
  /-- A name behind `@` that is no attribute. -/
  | unknownAttribute (name : String)
  /-- §2.3.2 and §2.3.3: a severity that is none, or a `diagnostic` attribute twice for the same rule: “More than one diagnostic attribute may be
  specified on a syntactic form, but they must specify different triggering rules.” -/
  | diagnosticFilter
  /-- §2.3.3: “Diagnostic filters must not conflict.” -/
  | conflictingFilters
  /-- §13.3.2: “Each resource variable must be declared with both group and binding attributes.” -/
  | bindingMissing (name : String)
  /-- §12.2, of `binding` and `group`: “Must only be applied to a resource variable.” -/
  | bindingNotAllowed (name : String)
  /-- §7.2.2: “two override-declarations must not use the same pipeline constant ID.” -/
  | sameId (id : Nat)
  /-- §7.2.2: the ID “must be a unique integer between 0 and 65535 inclusive.” -/
  | idTooGreat (id : Nat)
  /-- §12.13: “If size(n) is applied to a member with type T, then SizeOf(T) ≤ n.” “The member type must have creation-fixed footprint.” -/
  | memberSize (name : String)
  /-- §12.1: “If align(n) is applied to a member of S with type T, and S can be the store type for a variable in address space AS, where AS is not uniform,
  then n must satisfy: n = k × RequiredAlignOf(T,AS) for some positive integer k.” -/
  | memberAlign (name : String)
  /-- §11.4: “A function parameter must be one the following types: a constructible type; a pointer type; a texture type; a sampler type”. -/
  | parameterType (name : String)
  /-- §11.1: “The return type, if specified, must be constructible.” -/
  | returnType
  /-- §9.4.10: “If the return statement is provided for such a function, it must not supply a value. Otherwise the expression must be present, and is
  called the return value.” “The type of the return value must match the return type of the function.” -/
  | returnValue
  /-- §9.4: “Type rule precondition: The expression in each if and else if clause must be of bool type.” The same is said of `while`, `for`, `break if` and
  `const_assert`. -/
  | conditionNotBool
  /-- §9.4.2: “For a single switch statement, the selector expression and all case selector expressions must be of the same concrete integer scalar
  type.” -/
  | selectorType
  /-- §9.4.2: “The expressions in the case_selectors must be const-expressions.” -/
  | selectorNotConst
  /-- §9.4.2: “Each switch statement must have exactly one default clause.” -/
  | defaultClause
  /-- §9.4.2: “Two different case selector expressions in the same switch statement must not have the same value.” -/
  | sameSelector (value : Int)
  /-- §9.4.6: “A break statement must only be used within loop, for, while, and switch statements.” -/
  | breakPlace
  /-- §9.4.6: “A break statement must not be placed such that it would exit from a loop’s continuing statement.” -/
  | breakFromContinuing
  /-- §9.4.8: “A continue statement must only be used in a loop, for or while statement.” -/
  | continuePlace
  /-- §9.4.8: “A continue statement must not be placed such that it would transfer control to an enclosing continuing statement.” -/
  | continueFromContinuing
  /-- §9.4.8: “A continue statement must not be placed such that it would transfer control past a declaration used in the targeted continuing
  statement.” -/
  | continuePast (name : String)
  /-- §9.4.9: “The compound statement must not contain a return at any compound statement nesting level.” -/
  | returnFromContinuing
  /-- §9.2 and §9.3: “No type rules apply” to an assignment, for its left side is no reference that can be written to, or its right side has another
  type. -/
  | assignment
  /-- §9.2.2: “The indices in IndexList must be all distinct from each other.” -/
  | sameComponent
  /-- §10.1: “The expression must be a const-expression.” -/
  | assertNotConst
  /-- §10.1: “A const assertion statement is an assertion that produces a shader-creation error if the expression evaluates to false.” -/
  | assertFailed
  /-- §6.2.10: “Two members of the same structure type must not have the same name.” -/
  | memberTwice (name : String)
  /-- §4.1.1: “A shader-creation error results if the implementation does not support all the listed enable-extensions.” The same is said of the extensions
  of a requires-directive (§4.1.2). -/
  | unknownExtension (name : String)
  /-- §12.5: “This attribute must not be applied to a user-defined function.” §12.12: “Must only be applied to the declaration of a function with a return
  type.” §12.16: “These attributes must only be applied to function declarations, and at most one may be present on a given function.” §12.14 and
  §12.15: “Must only be applied to a compute shader entry point function.” -/
  | functionAttribute (name : AttributeName)
  /-- §13.2.1, in an example: “Error: workgroup_size must be specified on compute shader”. -/
  | workgroupSizeMissing
  /-- §13.2: “Each parameter must either be a shader stage input, or it must be declared with a structure type where each structure member is a shader stage
  input.” “If present, the return type and its attributes must be a shader stage output, or it must be a structure type where each structure member
  is a shader stage output.” §13.3.1.3: “Each structure member in the entry point IO must be one of either a built-in value (see § 13.3.1.1 Built-in
  Inputs and Outputs), or assigned a location.” -/
  | notInInterface (name : String)
  /-- §13.3.1.1: “the corresponding builtin must be an input for the entry point’s shader stage”, “the corresponding builtin must be an output for the entry
  point’s shader stage”, and its type is the one of the table. -/
  | builtinValue (value : BuiltinValue)
  /-- §13.3.1.1: “An entry point must not have two built-in inputs with the same built-in value name.” “An entry point must not have two built-in outputs with
  the same built-in value name.” -/
  | builtinTwice (value : BuiltinValue)
  /-- §13.3.1.3: “inputs must not contain two entries with the same location value.” “Otherwise, members must not contain two entries with the same location
  value.” -/
  | locationTwice (location : Nat)
  /-- §12.11: “Must only be applied to declarations of objects with numeric scalar or numeric vector type.” §13.3.1.2: “Each user-defined input datum and
  user-defined output datum must: be of numeric scalar type or numeric vector type.” -/
  | locationType
  /-- §13.3.1.2: “A compute shader must not have user-defined inputs or outputs.” -/
  | locationInCompute
  /-- §13.3.1.4: “If interpolation sampling is specified, it must be first or either.” “If interpolation sampling is specified, it must be center, centroid,
  or sample.” -/
  | interpolation
  /-- §13.3.1.4: “User-defined vertex outputs and fragment inputs of scalar or vector integer type must always be specified with interpolation type
  flat.” -/
  | integerNotFlat
  /-- §13.3.1.3: “members must contain exactly 2 entries, one with @location(0) @blend_src(0) and one with @location(0) @blend_src(1). All the members must have
  same data type.” §12.3: “Must not be included in a shader stage input. Must not be included in a shader stage output, except for the fragment
  shader stage.” -/
  | blendSource
  /-- §11.4: “A vertex shader must return the position built-in output value.” -/
  | positionMissing
  /-- §13.3.2: “Two different resource variables in a shader must not have the same group and binding values, when considered as a pair.” -/
  | bindingTwice (group binding : Nat)
  /-- §7.3: “Each entry point must statically access at most one immediate data variable.” -/
  | twoImmediates
  /-- §14.3: “Variables in the workgroup address space must only be statically accessed in a compute shader stage.” “Variables in the storage address space
  (storage buffers) can only be statically accessed by a vertex shader stage if the access mode is read. Variables whose store type is a storage
  texture with a write or read_write access mode cannot be statically accessed by a vertex shader stage.” -/
  | variableInStage (name : String) (stage : Stage)
  /-- §9.4.11: “The discard statement must only be used in a fragment shader stage.” -/
  | discardInStage (stage : Stage)
  /-- What §17 says of some functions, as “Must only be used in a fragment shader stage.” -/
  | builtinInStage (function : String) (stage : Stage)
  /-- §9.7.1: “Its body must be a valid statement by these rules. If the function has a return type, the behavior of its body must be {Return}. Otherwise, the
  behavior of its body must be a subset of {Next, Return}.” “Behavior analysis must be able to determine a non-empty behavior for each statement, and
  function.” -/
  | behavior (function : String)
  /-- §11.4.1.2: “Execution of a WGSL function must not potentially access memory through aliased root identifiers, where one access is a write and the other is
  a read or a write.” -/
  | aliased (function : String)
  /-- §15.2.8 and §2.3.2: something that needs uniform control flow or a uniform value may have none. -/
  | notUniform (rule : Option TriggeringRule)
  /-- What nobody has written yet. -/
  | unsupported (what : String)
deriving DecidableEq, Repr

/-- What is wrong, and where. -/
structure Rejected where
  place : Place
  why : Rejection
  /-- Whether that hangs on a number for which the text allows others, so that another implementation can take the module. -/
  isChoice : Bool := false
deriving DecidableEq, Repr

/-- Which constant one is, for a profile that hides constants behind a `let` (docs/disagreements.md, `wgsl/constants-behind-a-let`): its number, and which ones its parts are. -/
inductive Origin where
  /-- A new one. Its parts are told by their way in it. -/
  | new (number : Nat) (way : List Nat)
  /-- A zero value, or a constant of the module in a function. Who asks for a part of it gets a new one. -/
  | whole (number : Nat)
  /-- One that is made of others, whose parts they are. -/
  | made (number : Nat) (parts : List Origin)
deriving Repr, Inhabited

/-- What tells it from all others. -/
def Origin.key : Origin → Nat × List Nat
  | .new n way => (n, way)
  | .whole n | .made n _ => (n, [])

/-- A part, if it is always the same one. -/
def Origin.part? (i : Nat) : Origin → Option Origin
  | .new n way => some (.new n (way ++ [i]))
  | .whole _ => none
  | .made _ parts => parts[i]?

/-- What is noted while a module is checked. -/
structure Notes where
  /-- The next number of a parameter, a value or a variable of a function. -/
  next : Nat := 0
  /-- Element counts that are not known yet, by what stands for them in a type. -/
  counts : List (String × Term) := []
  unsure : List Place := []
  /-- The names of rules in filters that nobody knows, with their places. -/
  unknownRules : List (Place × String) := []
  /-- How many constants a number has been given to, and which of them are hidden. -/
  origins : Nat := 0
  hidden : List (Nat × List Nat) := []

/-- Checking something. -/
abbrev Check := StateT Notes (Except Rejected)

def reject {α : Type} (place : Place) (why : Rejection) : Check α := throw { place, why }

/-- A value, or the error that there is none. `isChoice`: whether it was made of numbers for which the text allows others. -/
def Evaluated.orReject {α : Type} (place : Place) (isChoice : Bool := false) : Evaluated α → Check α
  | .ok a => pure a
  | .error (.unsupported what) => reject place (.unsupported what)
  | .error f => throw { place, why := .fault f, isChoice := isChoice || f = .formulaOverflow }

end Shaders.Wgsl
