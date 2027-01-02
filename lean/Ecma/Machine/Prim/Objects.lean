import Ecma.Machine.Prim.Quantities
import Ecma.Machine.Prim.Text

/-!
# Objects

The primitives that make objects and ask about them (§6.1.7, §10.1), and those for literals.
-/

namespace Ecma.Machine.Prim

open Notation

variable {M : Model}

/-- The internal slots named by the elements of a List, each with "the value *undefined*", "the initial
value of an internal slot" (§6.1.7.2). -/
def slots : List (Value M) → Option (List (Name × Value M))
  | [] => some []
  | .enum f :: vs => match slots vs with
    | some fs => some ((f, .undefined) :: fs)
    | none => none
  | _ => none

/-- A new object with internal slots and internal methods. "All objects have an internal slot named
[[PrivateElements]] … Initially, it is an empty List" (§6.1.7.2). -/
def createObject (fields : List (Name × Value M)) (σ : M.Store) : Ref × M.Store :=
  match M.alloc σ n%"List" [] with
  | (elements, σ) => M.alloc σ n%"Object" (fields ++ [(n%"PrivateElements", .list elements)])

/-- MakeBasicObject (§7.3.1) names all of the slots itself, and gives [[PrivateElements]] its value. -/
def newObject (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.list r] => match slots (M.elems σ r) with
    | some fs => match M.alloc σ n%"Object" fs with
      | (o, σ) => .ok (.obj o) σ
    | none => badArgs σ
  | _ => badArgs σ

/-- The current Realm Record (§9.4). -/
def realmOf (E : Env M) (σ : M.Store) : Value M :=
  match E.context with
  | c :: _ => M.field σ c n%"Realm"
  | [] => .absent

/-- The intrinsic object of the current realm with a name (§6.1.7.4). -/
def intrinsic (E : Env M) (name : Name) (σ : M.Store) : Option (Value M) :=
  match realmOf E σ with
  | .record realm => match M.field σ realm n%"Intrinsics" with
    | .record is => match M.field σ is name with
      | .absent => none
      | v => some v
    | _ => none
  | _ => none

/-- A new Symbol. Each is "unique", so it is an address. -/
def newSymbol (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [description] => match M.alloc σ n%"Symbol" [(n%"Description", description)] with
    | (r, σ) => .ok (.sym r) σ
  | _ => badArgs σ

/-- "It is shared by all realms": a field of the Agent Record. -/
def symbolRegistry (E : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args, M.field σ E.agent n%"GlobalSymbolRegistry" with
  | [], .list r => pure (.list r) σ
  | _, _ => badArgs σ

/-- What a function is known by: the algorithm of its behaviour when it is a built-in function object (§10.3), and otherwise that of its [[Call]]. -/
def algorithmOf (σ : M.Store) (f : Ref) : Option Name :=
  match M.field σ f n%"Behaviour" with
  | .alg a | .closure a _ => some a
  | _ => match M.field σ f n%"Call" with
    | .alg a => some a
    | _ => none

/-- The name of a getter or setter without the prefix that SetFunctionName puts in front of it (§10.2.9). No other name of a table has a space. -/
def withoutPrefix (name : List Nat) : List Nat :=
  let start := name.take 4
  match start == (u%"get ").units || start == (u%"set ").units with
  | true => name.drop 4
  | false => name

/-- Whether a name can stand in the text of a |NativeFunction|: as its |PropertyName|, with a |NativeFunctionAccessor| in front of it or without one (§20.2.3.5). A parser that does
not have this goal symbol stops the run; those of ECMA-262 have it (`goals_known`). -/
def isNativeName (E : Env M) (name : List Nat) : Except Fault Bool :=
  match E.prog.parser.parse n%"PropertyName" 0 false (withoutPrefix name) with
  | .ok _ => .ok true
  | .error (.syntaxError _) => .ok false
  | .error (.unsupported what) => .error (.unsupported what)
  | .error .limit => .error (.limit n%"parser")

/-- `function map() { [native code] }`: the text of a function that is not written in the program has its [[InitialName]] as the name, and the rest is the
implementation's. "The representation must have the syntax of a |NativeFunction|", and for a model that holds to it (`Ops.hasNativeSyntax`) a name that can not stand
there is left out. -/
def nativeFunctionSource (E : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.obj f] => match algorithmOf σ f with
    | some a =>
      let text (name : List Nat) := newString (M.nativeText a name) σ
      match M.field σ f n%"InitialName", M.hasNativeSyntax with
      | .str s, false => text (M.strUnits s)
      | .str s, true => match isNativeName E (M.strUnits s) with
        | .ok true => text (M.strUnits s)
        | .ok false => text []
        | .error why => .fail why σ
      | _, _ => text []
    | none => badArgs σ
  | _ => badArgs σ

/-- Every engine's is a comma, without a space, whatever the locale. -/
def listSeparator (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [] => pure (.str (M.strLit u%",")) σ
  | _ => badArgs σ

/-! ## Literals -/

/-- The rational number `num / den`. -/
def ratio (num : Int) (den : Nat) : Math :=
  match den with
  | 1 => .int num
  | _ => .ofRat (mkRat num den)

/-- A nonterminal with grammatical parameters, as one name: |FormalParameters[+Yield, ~Await]| is
`FormalParameters@1`. -/
def goalName (nt : Name) (args : Nat) : Name := (nt * 256 + 0x40) * 256 + (0x30 + args)

/-- The nonterminal and the parameters of a goal symbol. -/
def goalOf (goal : Name) : Name × Nat :=
  match Nat.beq (Nat.mod (Nat.div goal 256) 256) 0x40 with
  | true => (Nat.div goal 65536, Nat.mod goal 256 - 0x30)
  | false => (goal, 0)

/-- The value a literal denotes. -/
def literal (E : Env M) (σ : M.Store) : Lit → Except Fault (Value M)
  | .undefined => .ok .undefined
  | .null => .ok .null
  | .bool b => .ok (.bool b)
  | .string s => .ok (.str (M.strLit s))
  | .number .nan => .ok (.num M.numNaN)
  | .number (.infinity false) => .ok (.num (M.numOf .posInf))
  | .number (.infinity true) => .ok (.num (M.numOf .negInf))
  | .number .negativeZero => .ok (.num M.numNegZero)
  | .number (.rational n d) => .ok (.num (M.numOf (ratio n d)))
  | .bigint n => .ok (.big (M.bigOf n))
  | .math n d => .ok (.math (ratio n d))
  | .infinity false => .ok (.math .posInf)
  | .infinity true => .ok (.math .negInf)
  | .enum x => .ok (.enum x)
  | .intrinsic x => match intrinsic E x σ with
    | some v => .ok v
    | none => .error (.unsupported x)
  | .symbol x => match M.field σ E.agent x with
    | .absent => .error (.unsupported x)
    | v => .ok v
  | .codeUnit u => .ok (nat u)
  | .codePoint u => .ok (nat u)
  | .text cps => .ok (.text (M.strOfUnits (encode cps)))
  | .nonterminal x => .ok (.enum x)
  | .goal x args => .ok (.enum (goalName x args))
  | .terminal cps => .ok (.text (M.strOfUnits (encode cps)))
  | .algorithm id => .ok (.alg id)
  | .field x => .ok (.enum x)

/-- The value beside the key in a table that `is` says yes to. -/
@[specialize] def lookUp (E : Env M) (is : Value M → Bool) (σ : M.Store) : List (Lit × Lit) → Res M (Value M)
  | [] => .fail (.stuck n%"not in the table") σ
  | (k, v) :: rows => match literal E σ k with
    | .ok k => match is k with
      | true => match literal E σ v with
        | .ok v => pure v σ
        | .error why => .fail why σ
      | false => lookUp E is σ rows
    | .error why => .fail why σ

/-- Whether `is` says yes to something in the first column of a table. -/
@[specialize] def isInRows (E : Env M) (is : Value M → Bool) (σ : M.Store) : List (Lit × Lit) → Except Fault Bool
  | [] => .ok false
  | (k, _) :: rows => match literal E σ k with
    | .ok k => match is k with
      | true => .ok true
      | false => isInRows E is σ rows
    | .error why => .error why

def tableValue (E : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | .enum table :: key :: more => match E.prog.tables.find? table with
    | some rows => lookUp E (sameIn (!more.isEmpty) key) σ rows
    | none => .fail (.unsupported table) σ
  | _ => badArgs σ

/-- An ordinary object with an [[ErrorData]] internal slot, whose prototype is the current realm's. "The only specified use of [[ErrorData]] is to identify" errors (§20.5.4), so what is in the slot is free: for an error
of the implementation at a limit it is the name of the limit, by which a host knows it again wherever the program has thrown it. -/
def errorWith (E : Env M) (ctor : Name) (data : Value M) (σ : M.Store) : Res M (Value M) :=
  match intrinsic E (ctor * 2 ^ 80 + n%".prototype") σ with
  | some proto => match createObject [(n%"Prototype", proto), (n%"Extensible", .bool true), (n%"ErrorData", data)] σ with
    | (o, σ) => .ok (.obj o) σ
  | none => .fail (.unsupported ctor) σ

/-- "a newly created *TypeError* object" (§5.2.4.2) -/
def newError (E : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.enum ctor] => errorWith E ctor .undefined σ
  | _ => badArgs σ

/-- The algorithm that defines an internal method of a kind of object. -/
def methodOf (E : Env M) (kind m : Name) : Value M :=
  match E.prog.objects.find? kind with
  | some ms => match Ecma.find? m ms with
    | some a => .alg a
    | none => .absent
  | none => .absent

/-- Whether an algorithm is the behaviour of a constructor (§10.3). -/
def isConstructorSteps (E : Env M) : Value M → Bool
  | .alg a | .closure a _ => match E.prog.def? a with
    | some (.proc p) => p.isConstructor
    | _ => false
  | _ => false

/-- A built-in function object has the internal methods of §10.3, its behaviour, and the slots named by
the List. -/
def newBuiltinFunction (E : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [behaviour, .list r] => match slots (M.elems σ r) with
    | some fs =>
      let call := (n%"Call", methodOf E n%"built-in function object" n%"Call")
      let ms := match isConstructorSteps E behaviour with
        | true => [call, (n%"Construct", methodOf E n%"built-in function object" n%"Construct")]
        | false => [call]
      match createObject (fs ++ (n%"Behaviour", behaviour) :: ms) σ with
      | (o, σ) => .ok (.obj o) σ
    | none => badArgs σ
  | _ => badArgs σ

/-- A Boolean, Number, Symbol or BigInt object with its value. Lowering makes a String object with the
standard's own StringCreate. -/
def newWrapper (E : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.enum ctor, .enum slot, v] => match intrinsic E (ctor * 2 ^ 80 + n%".prototype") σ with
    | some proto =>
      match createObject [(n%"Prototype", proto), (n%"Extensible", .bool true), (slot, v)] σ with
      | (o, σ) => .ok (.obj o) σ
    | none => .fail (.unsupported ctor) σ
  | _ => badArgs σ

def slotsOf (E : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.enum kind] => match E.prog.slots.find? kind with
    | some fs => newList (fs.map .enum) σ
    | none => .fail (.unsupported kind) σ
  | _ => badArgs σ

/-- The numbers of the properties that the profile has, from `i` on. -/
def numbersInTable (i : Nat) : List PropertyDef → List (Value M)
  | [] => []
  | p :: ps => match p.under M.has with
    | some _ => .math (.int i) :: numbersInTable (i + 1) ps
    | none => numbersInTable (i + 1) ps

/-- A property of the global object is its number in the table (§19). -/
def globalProperties (E : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [] => newList (numbersInTable 0 E.prog.globals) σ
  | _ => badArgs σ

/-- The key of a table entry. -/
def keyOf (E : Env M) (σ : M.Store) : PropKey → Value M
  | .string s => .str (M.strLit s)
  | .symbol x => M.field σ E.agent x

/-- The key of a property a table defines. -/
def tableKey : PropertyDef → PropKey
  | .data k .. => k
  | .accessor k .. => k
  | .only _ _ p => tableKey p

def propertyName (E : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.math (.int (.ofNat i))] => match E.prog.globals[i]? with
    | some p => pure (keyOf E σ (tableKey p)) σ
    | none => badArgs σ
  | _ => badArgs σ

/-- A new Property Descriptor with all the fields of a data property (§6.2.6). -/
def dataDescriptor (v : Value M) (w e c : Bool) (σ : M.Store) : Res M (Value M) :=
  match M.alloc σ n%"Property Descriptor" [(n%"Value", v), (n%"Writable", .bool w),
      (n%"Enumerable", .bool e), (n%"Configurable", .bool c)] with
  | (r, σ) => .ok (.record r) σ

/-- The value of a global property: an intrinsic of the realm, the global *this* value, or a literal. -/
def globalValue (realm : Ref) (σ : M.Store) : PropValue → Option (Value M)
  | .lit (.intrinsic x) => match M.field σ realm n%"Intrinsics" with
    | .record is => match M.field σ is x with
      | .absent => none
      | v => some v
    | _ => none
  | .lit .undefined => some .undefined
  | .lit (.number .nan) => some (.num M.numNaN)
  | .lit (.number (.infinity false)) => some (.num (M.numOf .posInf))
  | .globalThis => match M.field σ realm n%"GlobalEnv" with
    | .record env => match M.field σ env n%"GlobalThisValue" with
      | .absent => none
      | v => some v
    | _ => none
  | _ => none

def propertyDescriptor (E : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.math (.int (.ofNat i)), .record realm] => match E.prog.globals[i]?.bind (·.under M.has) with
    | some (.data _ v w e c) => match globalValue realm σ v with
      | some v => dataDescriptor v w e c σ
      | none => .fail (.unsupported n%"global property") σ
    | _ => .fail (.unsupported n%"global property") σ
  | _ => badArgs σ

def legacyFunctionsAndLabelled (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.node t n] => newList ((Machine.legacyFunctions false n []).map (.node t)) σ
  | _ => badArgs σ

def ownProperty (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.obj o, k] => pure (.prop o k) σ
  | _ => badArgs σ

/-- The value of an attribute of a property (§6.1.7.1). -/
def attributeOf : Property M.toSorts → Name → Option (Value M)
  | .data v w e c, a =>
    match Nat.beq a n%"Value" with
    | true => some v.val
    | false => match Nat.beq a n%"Writable" with
      | true => some (.bool w)
      | false => match Nat.beq a n%"Enumerable" with
        | true => some (.bool e)
        | false => match Nat.beq a n%"Configurable" with
          | true => some (.bool c)
          | false => none
  | .accessor g s e c, a =>
    match Nat.beq a n%"Get" with
    | true => some g.val
    | false => match Nat.beq a n%"Set" with
      | true => some s.val
      | false => match Nat.beq a n%"Enumerable" with
        | true => some (.bool e)
        | false => match Nat.beq a n%"Configurable" with
          | true => some (.bool c)
          | false => none

/-- The property a `Val.prop` stands for. -/
def propertyOf (σ : M.Store) (o : Ref) (k : Value M) : Option (Property M.toSorts) :=
  match k.key? with
  | some k => M.prop σ o k
  | none => none

def attributeValue (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.prop o k, .enum a] => match propertyOf σ o k with
    | some p => match attributeOf p a with
      | some v => pure v σ
      | none => .fail (.stuck a) σ
    | none => .fail (.stuck n%"no such property") σ
  | _ => badArgs σ

/-- The number a sequence of decimal digits spells after `n`; `none` if there is another unit. -/
def decimal : (n : Nat) → List Nat → Option Nat
  | n, [] => some n
  | n, u :: us => match Nat.ble 0x30 u && Nat.ble u 0x39 with
    | true => decimal (10 * n + (u - 0x30)) us
    | false => none

/-- The number below `bound` that a String is, written in canonical form: as Number::toString writes it. `digits`
are enough for the numbers below `bound`. -/
def indexBelow? (digits bound : Nat) (s : M.Str) : Option Nat :=
  match Nat.ble (M.strLength s) digits with
  | false => none
  | true => match M.strUnits s with
    | [] => none
    | u :: us => match Nat.beq u 0x30, us with
      | true, [] => some 0
      | true, _ :: _ => none
      | false, us => match decimal 0 (u :: us) with
        | some n => match Nat.blt n bound with
          | true => some n
          | false => none
        | none => none

/-- "An integer index is a property name _n_ such that CanonicalNumericIndexString(_n_) returns an integral Number
in the inclusive interval from *+0*𝔽 to 𝔽(2^53 - 1)" (§6.1.7). -/
def integerIndex? (s : M.Str) : Option Nat := indexBelow? 16 9007199254740992 s

/-- "An array index is an integer index _n_ such that CanonicalNumericIndexString(_n_) returns an integral Number in
the inclusive interval from *+0*𝔽 to 𝔽(2^32 - 2)" (§6.1.7). -/
def arrayIndex? (s : M.Str) : Option Nat := indexBelow? 10 4294967295 s

/-- Puts an index in a list that is in decreasing order. -/
def insertIndex (n : Nat) (k : Value M) : List (Nat × Value M) → List (Nat × Value M)
  | [] => [(n, k)]
  | (m, j) :: rest => match Nat.ble m n with
    | true => (n, k) :: (m, j) :: rest
    | false => (m, j) :: insertIndex n k rest

/-- `insertIndex` in a loop. -/
def insertIndexLoop (n : Nat) (k : Value M) : (done ks : List (Nat × Value M)) → List (Nat × Value M)
  | done, [] => ((n, k) :: done).reverse
  | done, (m, j) :: rest => match Nat.ble m n with
    | true => done.reverseAux ((n, k) :: (m, j) :: rest)
    | false => insertIndexLoop n k ((m, j) :: done) rest

theorem insertIndexLoop_eq (n : Nat) (k : Value M) : ∀ done ks : List (Nat × Value M), insertIndexLoop n k done ks = done.reverse ++ insertIndex n k ks
  | done, [] => by simp [insertIndexLoop, insertIndex]
  | done, (m, j) :: rest => by
    rw [insertIndexLoop, insertIndex]
    split
    · simp [List.reverseAux_eq]
    · rw [insertIndexLoop_eq]; simp

def insertIndexByLoop (n : Nat) (k : Value M) (ks : List (Nat × Value M)) : List (Nat × Value M) := insertIndexLoop n k [] ks

@[csimp] theorem insertIndex_eq : @insertIndex = @insertIndexByLoop := by
  funext M n k ks; rw [insertIndexByLoop, insertIndexLoop_eq]; rfl

/-- The array indices among the keys, the largest first, in front of `acc`. -/
def indexKeys : List (Key M.toSorts) → (acc : List (Nat × Value M)) → List (Nat × Value M)
  | [], acc => acc
  | .sym _ :: ks, acc => indexKeys ks acc
  | .str s :: ks, acc => match arrayIndex? s with
    | some n => indexKeys ks (insertIndex n (.str s) acc)
    | none => indexKeys ks acc

/-- The second components, last to first. -/
def reverseKeys : List (Nat × Value M) → (acc : List (Value M)) → List (Value M)
  | [], acc => acc
  | (_, k) :: ks, acc => reverseKeys ks (k :: acc)

def ownArrayIndexKeys (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.obj o] => newList (reverseKeys (indexKeys (M.propKeys σ o) []) []) σ
  | _ => badArgs σ

/-- The keys that are Strings and not array indices. -/
def stringKeys : List (Key M.toSorts) → List (Value M)
  | [] => []
  | .sym _ :: ks => stringKeys ks
  | .str s :: ks => match arrayIndex? s with
    | some _ => stringKeys ks
    | none => .str s :: stringKeys ks

/-- `stringKeys` in a loop. -/
def stringKeysLoop : (done : List (Value M)) → List (Key M.toSorts) → List (Value M)
  | done, [] => done.reverse
  | done, .sym _ :: ks => stringKeysLoop done ks
  | done, .str s :: ks => match arrayIndex? s with
    | some _ => stringKeysLoop done ks
    | none => stringKeysLoop (.str s :: done) ks

theorem stringKeysLoop_eq : ∀ (done : List (Value M)) (ks : List (Key M.toSorts)), stringKeysLoop done ks = done.reverse ++ stringKeys ks
  | done, [] => by simp [stringKeysLoop, stringKeys]
  | done, .sym _ :: ks => by rw [stringKeysLoop, stringKeys, stringKeysLoop_eq]
  | done, .str s :: ks => by
    rw [stringKeysLoop, stringKeys]
    split <;> rw [stringKeysLoop_eq] <;> simp

def stringKeysByLoop (ks : List (Key M.toSorts)) : List (Value M) := stringKeysLoop [] ks

@[csimp] theorem stringKeys_eq : @stringKeys = @stringKeysByLoop := by
  funext M ks; rw [stringKeysByLoop, stringKeysLoop_eq]; rfl

def ownStringKeys (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.obj o] => newList (stringKeys (M.propKeys σ o)) σ
  | _ => badArgs σ

/-- The keys that are Symbols. -/
def symbolKeys : List (Key M.toSorts) → List (Value M)
  | [] => []
  | .sym r :: ks => .sym r :: symbolKeys ks
  | .str _ :: ks => symbolKeys ks

/-- `symbolKeys` in a loop. -/
def symbolKeysLoop : (done : List (Value M)) → List (Key M.toSorts) → List (Value M)
  | done, [] => done.reverse
  | done, .sym r :: ks => symbolKeysLoop (.sym r :: done) ks
  | done, .str _ :: ks => symbolKeysLoop done ks

theorem symbolKeysLoop_eq : ∀ (done : List (Value M)) (ks : List (Key M.toSorts)), symbolKeysLoop done ks = done.reverse ++ symbolKeys ks
  | done, [] => by simp [symbolKeysLoop, symbolKeys]
  | done, .sym r :: ks => by rw [symbolKeysLoop, symbolKeys, symbolKeysLoop_eq]; simp
  | done, .str _ :: ks => by rw [symbolKeysLoop, symbolKeys, symbolKeysLoop_eq]

def symbolKeysByLoop (ks : List (Key M.toSorts)) : List (Value M) := symbolKeysLoop [] ks

@[csimp] theorem symbolKeys_eq : @symbolKeys = @symbolKeysByLoop := by
  funext M ks; rw [symbolKeysByLoop, symbolKeysLoop_eq]; rfl

def ownSymbolKeys (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.obj o] => newList (symbolKeys (M.propKeys σ o)) σ
  | _ => badArgs σ

/-- The name a String such as *"%Array.prototype%"* spells, without its percent signs. -/
def nameOfUnits : (n : Name) → List Nat → Name
  | n, [] => n
  | n, u :: us => match Nat.beq u 0x25 with
    | true => nameOfUnits n us
    | false => nameOfUnits (n * 256 + u) us

def intrinsicNamed (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.record realm, .str s] => match M.field σ realm n%"Intrinsics" with
    | .record is =>
      let name := nameOfUnits 0 (M.strUnits s)
      match M.field σ is name with
      | .absent => .fail (.unsupported name) σ
      | v => pure v σ
    | _ => badArgs σ
  | _ => badArgs σ

end Ecma.Machine.Prim
