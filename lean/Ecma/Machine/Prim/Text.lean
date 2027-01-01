import Ecma.Loops
import Ecma.Machine.Prim.Basic

/-!
# Strings and source text

The primitives on Strings (§6.1.4), on source text (§11.1), and on the digits and octets that are written in them (§19.2).
-/

namespace Ecma.Machine.Prim

open Notation

variable {M : Model}

/-- The name that a text is, if it is ASCII: no other text is a name of a standard or of a database. A name has at least one character, and U+0000 is in
none: with it at the start, a text would have the name of the rest. -/
def nameOfText : List Nat → (n : Name) → Option Name
  | [], n => match n with
    | 0 => none
    | n => some n
  | c :: cs, n => match Nat.blt 0 c && Nat.blt c 128 with
    | true => nameOfText cs (n * 256 + c)
    | false => none

/-- The code units a List holds. -/
def unitsOfVals : List (Value M) → Option (List Nat)
  | [] => some []
  | .math (.int (.ofNat u)) :: vs => match unitsOfVals vs with
    | some us => some (u :: us)
    | none => none
  | _ => none

/-- `unitsOfVals` in a loop (`Ecma.eachOnto`). -/
def unitsOfValsLoop (vs : List (Value M)) : Option (List Nat) := eachOnto (fun | .math (.int (.ofNat u)) => some u | _ => none) [] vs

@[csimp] theorem unitsOfVals_eq : @unitsOfVals = @unitsOfValsLoop := by
  funext M vs
  refine eq_eachOnto _ (unitsOfVals (M := M)) rfl (fun v vs => ?_) vs
  cases v with
  | math a => cases a with
    | int n => cases n with
      | ofNat n => cases h : unitsOfVals vs <;> simp only [unitsOfVals, h]
      | negSucc n => rfl
    | _ => rfl
  | _ => rfl

/-- The String a part of a string-concatenation is: a String, a code unit, or a List of code units. -/
def strOfPart (σ : M.Store) : Value M → Option M.Str
  | .str s => some s
  | .math (.int (.ofNat u)) => some (M.strOfUnits [u])
  | .list r => match unitsOfVals (M.elems σ r) with
    | some us => some (M.strOfUnits us)
    | none => none
  | _ => none

/-- How many code units it has. That is known before it is made. -/
def partLength (σ : M.Store) : Value M → Nat
  | .str s => M.strLength s
  | .list r => M.length σ r
  | _ => 1

def stringLength (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.str s] => pure (nat (M.strLength s)) σ
  | _ => badArgs σ

/-- The Strings that some parts are. -/
def strsOfParts (σ : M.Store) : List (Value M) → Option (List M.Str)
  | [] => some []
  | v :: vs => match strOfPart σ v, strsOfParts σ vs with
    | some s, some ss => some (s :: ss)
    | _, _ => none

/-- `strsOfParts` in a loop. -/
def strsOfPartsLoop (σ : M.Store) (vs : List (Value M)) : Option (List M.Str) := eachOnto (strOfPart σ) [] vs

@[csimp] theorem strsOfParts_eq : @strsOfParts = @strsOfPartsLoop := by
  funext M σ vs
  refine eq_eachOnto _ (strsOfParts σ) rfl (fun v vs => ?_) vs
  rw [strsOfParts]
  cases strOfPart σ v <;> cases strsOfParts σ vs <;> rfl

/-- How many code units some parts have. -/
def partsLength (σ : M.Store) : List (Value M) → Nat
  | [] => 0
  | v :: vs => Nat.add (partLength σ v) (partsLength σ vs)

/-- `partsLength` in a loop. -/
def partsLengthLoop (σ : M.Store) (vs : List (Value M)) : Nat := vs.foldl (fun n v => Nat.add n (partLength σ v)) 0

@[csimp] theorem partsLength_eq : @partsLength = @partsLengthLoop := by
  funext M σ vs
  suffices h : ∀ n, vs.foldl (fun n v => Nat.add n (partLength σ v)) n = n + partsLength σ vs by
    rw [partsLengthLoop, h 0, Nat.zero_add]
  induction vs with
  | nil => intro n; rfl
  | cons v vs ih => intro n; rw [List.foldl_cons, ih]; exact Nat.add_assoc ..

/-- Every String with the one after it. -/
def inPairs : List M.Str → List M.Str
  | s :: t :: ss => M.strConcat s t :: inPairs ss
  | ss => ss

/-- `inPairs` in a loop. -/
def inPairsLoop : (done : List M.Str) → List M.Str → List M.Str
  | done, s :: t :: ss => inPairsLoop (M.strConcat s t :: done) ss
  | done, ss => done.reverseAux ss

theorem inPairsLoop_eq : ∀ (done ss : List M.Str), inPairsLoop done ss = done.reverse ++ inPairs ss
  | done, [] => by simp [inPairsLoop, inPairs, List.reverseAux_eq]
  | done, [s] => by simp [inPairsLoop, inPairs, List.reverseAux_eq]
  | done, s :: t :: ss => by rw [inPairsLoop, inPairs, inPairsLoop_eq]; simp

def inPairsByLoop (ss : List M.Str) : List M.Str := inPairsLoop [] ss

@[csimp] theorem inPairs_eq : @inPairs = @inPairsByLoop := by
  funext M ss; rw [inPairsByLoop, inPairsLoop_eq]; rfl

/-- The Strings one after the other. They are put together in pairs, and those again: so a long one isn't copied for each that follows.
`rounds` bounds how often. -/
def concatAll : (rounds : Nat) → List M.Str → M.Str
  | _, [] => M.strOfUnits []
  | _, [s] => s
  | 0, ss => ss.foldr M.strConcat (M.strOfUnits [])
  | rounds + 1, ss => concatAll rounds (inPairs ss)

def stringConcat (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match tooLong M (partsLength σ args) with
  | none => match strsOfParts σ args with
    | some ss => pure (.str (concatAll 64 ss)) σ
    | none => badArgs σ
  | some why => .fail why σ

/-- Whether `xs` comes before `ys` in lexicographic order, or is the same. -/
def lexLe : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => match Nat.beq x y with
    | true => lexLe xs ys
    | false => Nat.blt x y

/-- The values with `v`, whose key is `k`, in its place among them, behind those with the same key. -/
def insertByKey (k : List Nat) (v : Value M) :
    List (List Nat × Value M) → List (List Nat × Value M)
  | [] => [(k, v)]
  | (j, w) :: ws => match lexLe j k with
    | true => (j, w) :: insertByKey k v ws
    | false => (k, v) :: (j, w) :: ws

/-- `insertByKey` in a loop. -/
def insertByKeyLoop (k : List Nat) (v : Value M) : (done ws : List (List Nat × Value M)) → List (List Nat × Value M)
  | done, [] => ((k, v) :: done).reverse
  | done, (j, w) :: ws => match lexLe j k with
    | true => insertByKeyLoop k v ((j, w) :: done) ws
    | false => done.reverseAux ((k, v) :: (j, w) :: ws)

theorem insertByKeyLoop_eq (k : List Nat) (v : Value M) : ∀ done ws : List (List Nat × Value M),
    insertByKeyLoop k v done ws = done.reverse ++ insertByKey k v ws
  | done, [] => by simp [insertByKeyLoop, insertByKey]
  | done, (j, w) :: ws => by
    rw [insertByKeyLoop, insertByKey]
    split
    · rw [insertByKeyLoop_eq]; simp
    · simp [List.reverseAux_eq]

def insertByKeyByLoop (k : List Nat) (v : Value M) (ws : List (List Nat × Value M)) : List (List Nat × Value M) := insertByKeyLoop k v [] ws

@[csimp] theorem insertByKey_eq : @insertByKey = @insertByKeyByLoop := by
  funext M k v ws; rw [insertByKeyByLoop, insertByKeyLoop_eq]; rfl

/-- The Strings in lexicographic order of their code units (§7.2.12), and no other values. -/
def sortStrings : List (Value M) → (sorted : List (List Nat × Value M)) → Option (List (Value M))
  | [], sorted => some (sorted.map (·.2))
  | v :: vs, sorted => match v with
    | .str s => sortStrings vs (insertByKey (M.strUnits s) v sorted)
    | _ => none

def sortedStrings (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.list r] => match sortStrings (M.elems σ r) [] with
    | some vs => newList vs σ
    | none => badArgs σ
  | _ => badArgs σ

/-- The Strings that some values are. -/
def strings? : List (Value M) → Option (List M.Str)
  | [] => some []
  | .str s :: vs => match strings? vs with
    | some ss => some (s :: ss)
    | none => none
  | _ => none

/-- `strings?` in a loop (`Ecma.eachOnto`). -/
def stringsLoop (vs : List (Value M)) : Option (List M.Str) := eachOnto (fun | .str s => some s | _ => none) [] vs

@[csimp] theorem strings_eq : @strings? = @stringsLoop := by
  funext M vs
  refine eq_eachOnto _ (strings? (M := M)) rfl (fun v vs => ?_) vs
  cases v with
  | str s => cases h : strings? vs <;> simp only [strings?, h]
  | _ => rfl

/-- The Strings with `separator` between them. -/
def separated (separator : M.Str) : List M.Str → List M.Str
  | s :: t :: ss => s :: separator :: separated separator (t :: ss)
  | ss => ss

/-- `separated` in a loop. -/
def separatedLoop (separator : M.Str) : (done : List M.Str) → List M.Str → List M.Str
  | done, [] => done.reverse
  | done, s :: ss => match ss with
    | [] => (s :: done).reverse
    | t :: ss => separatedLoop separator (separator :: s :: done) (t :: ss)

theorem separatedLoop_eq (separator : M.Str) : ∀ (done ss : List M.Str), separatedLoop separator done ss = done.reverse ++ separated separator ss
  | done, [] => by simp [separatedLoop, separated]
  | done, [s] => by simp [separatedLoop, separated]
  | done, s :: t :: ss => by rw [separatedLoop, separated, separatedLoop_eq]; simp

def separatedByLoop (separator : M.Str) (ss : List M.Str) : List M.Str := separatedLoop separator [] ss

@[csimp] theorem separated_eq : @separated = @separatedByLoop := by
  funext M separator ss; rw [separatedByLoop, separatedLoop_eq]; rfl

/-- How many code units some Strings have. -/
def lengthOfAll : List M.Str → Nat
  | [] => 0
  | s :: ss => Nat.add (M.strLength s) (lengthOfAll ss)

/-- `lengthOfAll` in a loop. -/
def lengthOfAllLoop (ss : List M.Str) : Nat := ss.foldl (fun n s => Nat.add n (M.strLength s)) 0

@[csimp] theorem lengthOfAll_eq : @lengthOfAll = @lengthOfAllLoop := by
  funext M ss
  suffices h : ∀ n, ss.foldl (fun n s => Nat.add n (M.strLength s)) n = n + lengthOfAll ss by
    rw [lengthOfAllLoop, h 0, Nat.zero_add]
  induction ss with
  | nil => intro n; rfl
  | cons s ss ih => intro n; rw [List.foldl_cons, ih]; exact Nat.add_assoc ..

/-- Strings one after the other. -/
def joined (ss : List M.Str) (σ : M.Store) : Res M (Value M) :=
  match tooLong M (lengthOfAll ss) with
  | none => pure (.str (concatAll 64 ss)) σ
  | some why => .fail why σ

def join (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.list r, .str separator] => match strings? (M.elems σ r) with
    | some ss => joined (separated separator ss) σ
    | none => badArgs σ
  | [.list r, .math (.int (.ofNat u))] => match strings? (M.elems σ r) with
    | some ss => joined (separated (M.strOfUnits [u]) ss) σ
    | none => badArgs σ
  | _ => badArgs σ

def substring (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.str s, .math (.int (.ofNat a)), .math (.int (.ofNat b))] =>
    match Nat.ble a b && Nat.ble b (M.strLength s) with
    | true => pure (.str (M.strSub s a b)) σ
    | false => .fail (.stuck n%"substring bounds") σ
  | _ => badArgs σ

def substringFrom (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.str s, .math (.int (.ofNat a))] =>
    match Nat.ble a (M.strLength s) with
    | true => pure (.str (M.strSub s a (M.strLength s))) σ
    | false => .fail (.stuck n%"substring bounds") σ
  | _ => badArgs σ

def codeUnitAt (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.str s, .math (.int (.ofNat i))] => match M.strUnit s i with
    | some u => pure (nat u) σ
    | none => .fail (.stuck n%"code unit index") σ
  | _ => badArgs σ

/-- A code unit or code point is its numeric value. -/
def numericValue (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.math (.int (.ofNat u))] => pure (nat u) σ
  | _ => badArgs σ

def toString (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  -- "the string in the “ControlEscape” column" of a table (§22.2.5.1.1)
  | [.text s] => pure (.str s) σ
  | [v] => match tooLong M (partLength σ v), strOfPart σ v with
    | none, some s => pure (.str s) σ
    | some why, _ => .fail why σ
    | none, none => badArgs σ
  | _ => badArgs σ

/-- The code points a sequence of code units encodes: a leading surrogate followed by a trailing one is
one code point, any other code unit is itself (§11.1.3, §11.1.4). -/
def codePointsOf : List Nat → List Nat
  | [] => []
  | u :: us => match us with
    | [] => [u]
    | v :: vs =>
      match Nat.beq (Nat.div u 1024) 54 && Nat.beq (Nat.div v 1024) 55 with
      | true => ((u - 0xD800) * 0x400 + (v - 0xDC00) + 0x10000) :: codePointsOf vs
      | false => u :: codePointsOf (v :: vs)

/-- `codePointsOf` in a loop. -/
def codePointsLoop : (done : List Nat) → List Nat → List Nat
  | done, [] => done.reverse
  | done, u :: us => match us with
    | [] => (u :: done).reverse
    | v :: vs => match Nat.beq (Nat.div u 1024) 54 && Nat.beq (Nat.div v 1024) 55 with
      | true => codePointsLoop (((u - 0xD800) * 0x400 + (v - 0xDC00) + 0x10000) :: done) vs
      | false => codePointsLoop (u :: done) (v :: vs)

theorem codePointsLoop_eq : ∀ (done us : List Nat), codePointsLoop done us = done.reverse ++ codePointsOf us
  | done, [] => by simp [codePointsLoop, codePointsOf]
  | done, [u] => by simp [codePointsLoop, codePointsOf]
  | done, u :: v :: vs => by
    rw [codePointsLoop, codePointsOf]
    split
    · rw [codePointsLoop_eq]; simp
    · rw [codePointsLoop_eq]; simp

def codePointsByLoop (us : List Nat) : List Nat := codePointsLoop [] us

@[csimp] theorem codePointsOf_eq : @codePointsOf = @codePointsByLoop := by
  funext us; rw [codePointsByLoop, codePointsLoop_eq]; rfl

/-- The UTF-16 encoding of code points (§11.1.1). -/
def encode : List Nat → List Nat
  | [] => []
  | cp :: cps => match Nat.ble cp 0xFFFF with
    | true => cp :: encode cps
    | false => (Nat.div (cp - 0x10000) 0x400 + 0xD800) ::
        (Nat.mod (cp - 0x10000) 0x400 + 0xDC00) :: encode cps

/-- `encode` in a loop. -/
def encodeLoop : (done : List Nat) → List Nat → List Nat
  | done, [] => done.reverse
  | done, cp :: cps => match Nat.ble cp 0xFFFF with
    | true => encodeLoop (cp :: done) cps
    | false => encodeLoop ((Nat.mod (cp - 0x10000) 0x400 + 0xDC00) :: (Nat.div (cp - 0x10000) 0x400 + 0xD800) :: done) cps

theorem encodeLoop_eq : ∀ (done cps : List Nat), encodeLoop done cps = done.reverse ++ encode cps
  | done, [] => by simp [encodeLoop, encode]
  | done, cp :: cps => by
    rw [encodeLoop, encode]
    split <;> rw [encodeLoop_eq] <;> simp

def encodeByLoop (cps : List Nat) : List Nat := encodeLoop [] cps

@[csimp] theorem encode_eq : @encode = @encodeByLoop := by
  funext cps; rw [encodeByLoop, encodeLoop_eq]; rfl

/-- The source text a Parse Node matches, in UTF-16. `tree` is the record of the text it was parsed
from. -/
def textOf (σ : M.Store) (tree : Ref) (n : ParseNode) : Option M.Str :=
  match M.field σ tree n%"Text" with
  | .text s => some (M.strSub s n.start n.stop)
  | _ => none

def sourceText (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.node t n] => match textOf σ t n with
    | some s => pure (.text s) σ
    | none => badArgs σ
  | _ => badArgs σ

/-- The code points of a sequence of code points or of the text of a Parse Node. -/
def codePointsVal (σ : M.Store) : Value M → Option (List Nat)
  | .text s => some (codePointsOf (M.strUnits s))
  | .list r => unitsOfVals (M.elems σ r)
  | .node t n => match textOf σ t n with
    | some s => some (codePointsOf (M.strUnits s))
    | none => none
  | _ => none

/-- What a sequence of characters consists of: the code units of a String, or the code points of a source text. -/
def characterNumbers (σ : M.Store) : Value M → Option (List Nat)
  | .str s => some (M.strUnits s)
  | v => codePointsVal σ v

/-- The code points as a List: as a text, a leading surrogate followed by a trailing one would be read as one
code point again. -/
def codeUnitsAsCodePoints (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.str s] => newList (nats (M.strUnits s)) σ
  | _ => badArgs σ

def codePointCount (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [v] => match codePointsVal σ v with
    | some cps => pure (nat cps.length) σ
    | none => badArgs σ
  | _ => badArgs σ

/-- How many code units the instances of `nt` in a list of trees match. -/
def excluded : List ParseNode → Nat
  | [] => 0
  | n :: ns => (n.stop - n.start) + excluded ns

/-- `excluded` in a loop. -/
def excludedLoop (ns : List ParseNode) : Nat := ns.foldl (fun k n => k + (n.stop - n.start)) 0

@[csimp] theorem excluded_eq : @excluded = @excludedLoop := by
  funext ns
  suffices h : ∀ k, ns.foldl (fun k n => k + (n.stop - n.start)) k = k + excluded ns by rw [excludedLoop, h 0, Nat.zero_add]
  induction ns with
  | nil => intro k; rfl
  | cons n ns ih => intro k; rw [List.foldl_cons, ih, excluded, Nat.add_assoc]

def codePointCountExcluding (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.node t n, .enum nt] => match codePointsVal σ (.node t n) with
    | some cps => pure (nat (cps.length - excluded (n.items nt []))) σ
    | none => badArgs σ
  | _ => badArgs σ

def codePoint (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.node t n] => match codePointsVal σ (.node t n) with
    | some [cp] => pure (nat cp) σ
    | _ => .fail (.stuck n%"not one code point") σ
  | _ => badArgs σ

def codePoints (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [v] => match codePointsVal σ v with
    | some cps => newList (nats cps) σ
    | none => badArgs σ
  | _ => badArgs σ

/-! ### Digits and octets (§19.2) -/

/-- The value of a digit, a letter included; 36 for any other code unit. -/
def digitOf (u : Nat) : Nat :=
  match Nat.ble 0x30 u && Nat.ble u 0x39 with
  | true => u - 0x30
  | false => match Nat.ble 0x41 u && Nat.ble u 0x5A with
    | true => u - 0x41 + 10
    | false => match Nat.ble 0x61 u && Nat.ble u 0x7A with
      | true => u - 0x61 + 10
      | false => 36

/-- How many of the first code units are digits of the radix. -/
def digitsAtStart (radix : Nat) : List Nat → Nat
  | [] => 0
  | u :: us => match Nat.blt (digitOf u) radix with
    | true => digitsAtStart radix us + 1
    | false => 0

/-- `digitsAtStart` in a loop. -/
def digitsAtStartLoop (radix : Nat) : (n : Nat) → List Nat → Nat
  | n, [] => n
  | n, u :: us => match Nat.blt (digitOf u) radix with
    | true => digitsAtStartLoop radix (n + 1) us
    | false => n

theorem digitsAtStartLoop_eq (radix : Nat) : ∀ (us : List Nat) (n : Nat), digitsAtStartLoop radix n us = n + digitsAtStart radix us
  | [], _ => rfl
  | u :: us, n => by
    rw [digitsAtStartLoop, digitsAtStart]
    split
    · rw [digitsAtStartLoop_eq radix us]; omega
    · rfl

def digitsAtStartByLoop (radix : Nat) (us : List Nat) : Nat := digitsAtStartLoop radix 0 us

@[csimp] theorem digitsAtStart_eq : @digitsAtStart = @digitsAtStartByLoop := by
  funext radix us; rw [digitsAtStartByLoop, digitsAtStartLoop_eq, Nat.zero_add]

def radixDigitsEnd (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.str s, .math (.int (.ofNat radix))] => pure (nat (digitsAtStart radix (M.strUnits s))) σ
  | _ => badArgs σ

/-- The number that digits stand for, after a number `n` in front of them. -/
def ofDigits (radix : Nat) : (n : Nat) → List Nat → Nat
  | n, [] => n
  | n, u :: us => ofDigits radix (n * radix + digitOf u) us

/-- The exact integer. Where the text allows an approximation, for a large number in a radix that is not 2, 4,
8, 10, 16 or 32, engines differ: there is no answer then. "Every digit after the 20th may be replaced by a 0
digit" in radix 10, which no engine does. -/
def integerInRadix (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.str s, .math (.int (.ofNat radix))] =>
    let n := ofDigits radix 0 (M.strUnits s)
    match Nat.ble n (2 ^ 53) || [2, 4, 8, 10, 16, 32].any (Nat.beq radix) with
    | true => pure (nat n) σ
    | false => .fail (.unsupported n%"approximate integer") σ
  | _ => badArgs σ

/-- The UTF-8 encoding of a code point (RFC 3629, §3). -/
def octetsOf (cp : Nat) : List Nat :=
  let low := fun shift => 0x80 + Nat.mod (Nat.div cp shift) 64
  match Nat.blt cp 0x80 with
  | true => [cp]
  | false => match Nat.blt cp 0x800 with
    | true => [0xC0 + Nat.div cp 64, low 1]
    | false => match Nat.blt cp 0x10000 with
      | true => [0xE0 + Nat.div cp 4096, low 64, low 1]
      | false => [0xF0 + Nat.div cp 262144, low 4096, low 64, low 1]

def utf8Encode (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.math (.int (.ofNat cp))] => newList ((octetsOf cp).map nat) σ
  | _ => badArgs σ

/-- How many of the highest bits of an octet are 1, among its `n` lowest bits. -/
def onesFrom : (n : Nat) → (octet : Nat) → Nat
  | 0, _ => 0
  | n + 1, b => match Nat.beq (Nat.mod (Nat.div b (2 ^ n)) 2) 1 with
    | true => onesFrom n b + 1
    | false => 0

def leadingOnes (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.math (.int (.ofNat b))] => pure (nat (onesFrom 8 b)) σ
  | _ => badArgs σ

/-- The code point that octets encode: the only one whose UTF-8 encoding they are, if there is one. "The code
points U+D800 through U+DFFF" have none (RFC 3629, §3). -/
def decodeOctets (octets : List Nat) : Option Nat :=
  let cp := match octets with
    | [] => 0
    | b :: bs => bs.foldl (fun n b => n * 64 + Nat.mod b 64) (Nat.mod b (match bs.length with
      | 0 => 128
      | n => 2 ^ (6 - n)))
  match octetsOf cp == octets && Nat.ble cp 0x10FFFF && !(Nat.ble 0xD800 cp && Nat.ble cp 0xDFFF) with
  | true => some cp
  | false => none

def utf8Decode (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.list r] => match unitsOfVals (M.elems σ r) with
    | some octets => match decodeOctets octets with
      | some cp => pure (nat cp) σ
      | none => .fail (.stuck n%"not a code point") σ
    | none => badArgs σ
  | _ => badArgs σ

/-- The hexadecimal digits of a number, in front of `rest`; `a` is the letter with the value 10. `fuel` bounds how many
there are. -/
def hexDigits (a : Nat) : (fuel n : Nat) → (rest : List Nat) → List Nat
  | 0, _, rest => rest
  | fuel + 1, n, rest =>
    let d := Nat.mod n 16
    let u := match Nat.blt d 10 with
      | true => 0x30 + d
      | false => a + (d - 10)
    match Nat.div n 16 with
    | 0 => u :: rest
    | n => hexDigits a fuel n (u :: rest)

/-- A number in hexadecimal, as a String. -/
def hexOf (a : Nat) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.math (.int (.ofNat n))] => newString (hexDigits a (log2 n + 1) n []) σ
  | _ => badArgs σ

def uppercaseHex (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) := hexOf 0x41 args σ

def lowercaseHex (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) := hexOf 0x61 args σ

/-- The longest prefix of `cps` with at most `n` code points that the parser accepts for the nonterminal. -/
def prefixOf (P : ParserOps) (nt : Name) (cps : List Nat) : (n : Nat) → Except Fault (Option (List Nat))
  | 0 => match P.parse nt 0 false [] with
    | .ok _ => .ok (some [])
    | .error (.syntaxError _) => .ok none
    | .error (.unsupported what) => .error (.unsupported what)
    | .error .limit => .error (.limit n%"parser")
  | n + 1 => match P.parse nt 0 false (encode (cps.take (n + 1))) with
    | .ok _ => .ok (some (cps.take (n + 1)))
    | .error (.syntaxError _) => prefixOf P nt cps n
    | .error (.unsupported what) => .error (.unsupported what)
    | .error .limit => .error (.limit n%"parser")

def longestPrefix (E : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [v, .enum nt] => match codePointsVal σ v with
    | some cps => match prefixOf E.prog.parser nt cps cps.length with
      | .ok (some cps) => pure (.text (M.strOfUnits (encode cps))) σ
      | .ok none => pure empty σ
      | .error why => .fail why σ
    | none => badArgs σ
  | _ => badArgs σ

/-! ### Repeating, replacing and comparing (§22.1.3) -/

/-- `s`, which has at most `n` code units, and itself again until there are `n`. `rounds` bounds how often. -/
def repeated (n : Nat) : (rounds : Nat) → (s : M.Str) → M.Str
  | 0, s => s
  | rounds + 1, s => match Nat.blt (M.strLength s) n with
    | true => repeated n rounds (M.strConcat s (M.strSub s 0 (n - M.strLength s)))
    | false => s

/-- "the String value consisting of repeated concatenations of" a String "truncated to length" `n` (§22.1.3.17.2). The empty one never
gets that long. It is a part of a String with `total` code units, and the limits are about that one. -/
def cycleWithin (s : M.Str) (n total : Nat) (σ : M.Store) : Res M (Value M) :=
  match tooLong M total, Nat.beq (M.strLength s) 0 && Nat.blt 0 n with
  | none, false => pure (.str (repeated n (log2 n + 1) (M.strSub s 0 n))) σ
  | none, true => badArgs σ
  | some why, _ => .fail why σ

def cycle (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.str s, .math (.int (.ofNat n))] => cycleWithin s n n σ
  | [.str s, .math (.int (.ofNat n)), .math (.int (.ofNat total))] => cycleWithin s n (Nat.max n total) σ
  | _ => badArgs σ

def replaceAll (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.str s, .math (.int (.ofNat u)), .str t] =>
    let by_ := M.strUnits t
    newString ((M.strUnits s).flatMap fun v => match Nat.beq u v with
      | true => by_
      | false => [v]) σ
  | _ => badArgs σ

def codeUnits (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.str s] => newList (nats (M.strUnits s)) σ
  | _ => badArgs σ

/-- Whether a String starts with another one. -/
def startsWith (s t : M.Str) : Bool :=
  Nat.ble (M.strLength t) (M.strLength s) && M.strIs (M.strSub s 0 (M.strLength t)) t

/-- Whether the `n` code units of a String from index `i` on are decimal digits. -/
def digitsFrom (s : M.Str) : (n i : Nat) → Bool
  | 0, _ => true
  | n + 1, i => match M.strUnit s i with
    | some u => Nat.ble 0x30 u && Nat.ble u 0x39 && digitsFrom s n (i + 1)
    | none => false

/-! ### White space, case and normalization (§22.1.3) -/

/-- "The definition of white space is the union of |WhiteSpace| and |LineTerminator|" (§22.1.3.32.1): <TAB>, <VT>, <FF>,
<ZWNBSP> and the general category Space_Separator (§12.2), and <LF>, <CR>, <LS> and <PS> (§12.3). `spaces` are the code
points of that category. -/
def isWhiteSpace (spaces : Chars) (c : Nat) : Bool :=
  match Nat.blt c 0x80 with
  | true => Nat.beq c 0x20 || (Nat.ble 0x09 c && Nat.ble c 0x0D)
  | false => Nat.beq c 0xFEFF || Nat.beq c 0x2028 || Nat.beq c 0x2029 || spaces.contains c

/-- Code points without the white space they start with. -/
def trimStart (spaces : Chars) : List Nat → List Nat
  | [] => []
  | c :: cs => match isWhiteSpace spaces c with
    | true => trimStart spaces cs
    | false => c :: cs

/-- "code unit sequences are interpreted as UTF-16 encoded code point sequences" (§22.1.3.32.1). -/
def trim (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.str s, .enum w] =>
    let spaces := M.unicode.spaceSeparators
    let cs := codePointsOf (M.strUnits s)
    let cs := match Nat.beq w n%"end" with
      | true => cs
      | false => trimStart spaces cs
    let cs := match Nat.beq w n%"start" with
      | true => cs
      | false => (trimStart spaces cs.reverse).reverse
    newString (encode cs) σ
  | _ => badArgs σ

/-- A sequence of code points from another one. -/
def mapCodePoints (f : List Nat → List Nat) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [v] => match codePointsVal σ v with
    | some cps => newList (nats (f cps)) σ
    | none => badArgs σ
  | _ => badArgs σ

def toLowercase (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  mapCodePoints M.unicode.toLowercase args σ

def toUppercase (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  mapCodePoints M.unicode.toUppercase args σ

/-- The String with a small letter for each of A to Z. -/
def asciiLowercase (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.str s] => pure (.str (M.strOfUnits ((M.strUnits s).map fun c => match Nat.ble 0x41 c, Nat.ble c 0x5A with
    | true, true => c + 0x20
    | _, _ => c))) σ
  | _ => badArgs σ

/-- The normalization form with a name: whether it has compatibility mappings, and whether it is composed. -/
def normalizationForm (f : M.Str) : Option (Bool × Bool) :=
  match M.strIs f (M.strLit u%"NFC"), M.strIs f (M.strLit u%"NFD"), M.strIs f (M.strLit u%"NFKC"),
      M.strIs f (M.strLit u%"NFKD") with
  | true, _, _, _ => some (false, true)
  | _, true, _, _ => some (false, false)
  | _, _, true, _ => some (true, true)
  | _, _, _, true => some (true, false)
  | _, _, _, _ => none

def normalize (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.str s, .str f] => match normalizationForm f with
    | some (compatibility, composed) =>
      let text := M.unicode.normalize compatibility composed (codePointsOf (M.strUnits s))
      newString (encode text) σ
    | none => badArgs σ
  | _ => badArgs σ

/-- *+0*𝔽 for canonically equivalent Strings, and otherwise what the implementation answers for its default locale. Lowering adds
the parameters that name another locale and how to compare: what they mean is ECMA-402's. -/
def localeCompare (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.str s, .str t, .undefined, .undefined] =>
    let canonical := fun s => M.unicode.normalize false false (codePointsOf (M.strUnits s))
    match decide (canonical s = canonical t) with
    | true => pure (.num (M.numOf (.int 0))) σ
    | false => match M.localeCompare s t with
      | some n => pure (.num (M.numOf (.int n))) σ
      | none => .fail (.unsupported n%"localeCompare") σ
  | [.str _, .str _, _, _] => .fail (.unsupported n%"locales") σ
  | _ => badArgs σ

def simpleCaseFolding (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.math (.int (.ofNat c))] => pure (nat (M.unicode.fold c)) σ
  | _ => badArgs σ

end Ecma.Machine.Prim
