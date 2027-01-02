import Ecma.Meta.Literal
import EcmaEngine.Model
import Host.Interface

/-!
# Configurations as literals

Writes the configurations of a run of the exact model as terms (spec 050 FR10), so that a theorem can say where a
piece of the run starts and where it ends. A configuration has thousands of cells, and a piece of a run changes a few
of them: every cell, every larger part of the store and of a parse tree is a constant of its own, which later
configurations use again. The kernel checks each constant once, and what did not change it compares by name.
-/

namespace Check.Literal

open Lean Meta Ecma Ecma.Machine EcmaEngine

/-- The store written last: its tree, with the term for each part, the number of cells in it, and the term for the
cell at its root. -/
inductive Written where
  | leaf
  | node (term : Expr) (size : Nat) (cell : Cell × Expr) (left right : Written)
deriving Inhabited

private unsafe def isTheSameUnsafe {α : Type} (a b : α) : Bool := ptrAddrUnsafe a == ptrAddrUnsafe b

/-- Whether two values are one in memory. `false` says nothing. -/
@[implemented_by isTheSameUnsafe]
def isTheSame {α : Type} (_ _ : α) : Bool := false

/-- A String with its pieces as numerals, and the proof that the kernel evaluates. -/
instance : ToExpr Text where
  toTypeExpr := mkConst ``Text
  toExpr s := mkApp3 (mkConst ``Text.mk) (mkRawNatLit s.length)
    (mkApp2 (mkConst ``Array.mk [0]) (mkConst ``Nat) (s.pieces.toList.foldr
      (fun p e => mkApp3 (mkConst ``List.cons [0]) (mkConst ``Nat) (mkRawNatLit p) e) (mkApp (mkConst ``List.nil [0]) (mkConst ``Nat))))
    (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true))

instance : ToExpr sorts.Str := inferInstanceAs (ToExpr Text)

/-- A number for a Parse Node, the same for equal ones. -/
def nodeHash : ParseNode → UInt64
  | .node id alt _ _ start stop _ _ => mixHash (hash (id, alt)) (hash (start, stop))
  | _ => 0

structure State where
  /-- how many constants there are -/
  count : Nat := 0
  cells : Written := .leaf
  /-- the terms of parse trees, by `nodeHash` -/
  nodes : Std.HashMap UInt64 (List (ParseNode × Expr)) := {}
  /-- the constants, by their values -/
  constants : Std.HashMap Expr Expr := {}

/-- What writes literals. The environment is the namespace of the constants. -/
abbrev LitM := ReaderT Lean.Name <| StateRefT State MetaM

/-- A value as a term, with parts of it as constants. -/
class Literal (α : Type) where
  type : Expr
  term : α → LitM Expr

/-- A constant with this value, which only the kernel evaluates; the one from before, when there is one. -/
def constant (type value : Expr) : LitM Expr := do
  let s ← get
  if let some e := s.constants[value]? then return e
  let e ← Ecma.Meta.addLiteral (.num (← read) s.count) type value
  modify fun s => { s with count := s.count + 1, constants := s.constants.insert value e }
  return e

/-! ## Data -/

def const (n : Lean.Name) : Expr := mkConst n

def nat (n : Nat) : Expr := mkRawNatLit n

def bool (b : Bool) : Expr := const (if b then ``true else ``false)

/-- `b = true` by computation. -/
def isTrue : Expr := mkApp2 (mkConst ``Eq.refl [1]) (const ``Bool) (const ``true)

def listOf (type : Expr) (es : List Expr) : Expr :=
  es.foldr (mkApp3 (mkConst ``List.cons [0]) type) (mkApp (mkConst ``List.nil [0]) type)

def arrayOf (type : Expr) (es : List Expr) : Expr := mkApp2 (mkConst ``Array.mk [0]) type (listOf type es)

def optionOf (type : Expr) : Option Expr → Expr
  | none => mkApp (mkConst ``Option.none [0]) type
  | some e => mkApp2 (mkConst ``Option.some [0]) type e

def pairType (a b : Expr) : Expr := mkApp2 (mkConst ``Prod [0, 0]) a b

def pair (α β a b : Expr) : Expr := mkApp4 (mkConst ``Prod.mk [0, 0]) α β a b

instance {α : Type} [ToExpr α] : Literal α where
  type := toTypeExpr α
  term a := return toExpr a

instance {α : Type} [Literal α] : Literal (List α) where
  type := mkApp (mkConst ``List [0]) (Literal.type α)
  term l := return listOf (Literal.type α) (← l.mapM Literal.term)

instance {α : Type} [Literal α] : Literal (Option α) where
  type := mkApp (mkConst ``Option [0]) (Literal.type α)
  term o := return optionOf (Literal.type α) (← o.mapM Literal.term)

/-! ## Parse trees -/

/-- A Parse Node as a term, with the number of nodes that are written out in it. One with several is a constant, because
an activation holds the node it evaluates and the ones above hold what is around it. -/
partial def parseNode (n : ParseNode) : LitM Expr := do
  match n with
  | .absent => return const ``ParseNode.absent
  | .term a b => return mkApp2 (const ``ParseNode.term) (nat a) (nat b)
  | .node id alt args strict start stop kids covers => do
    -- what an activation holds is most often the node that others hold
    let known := (← get).nodes.getD (nodeHash n) []
    if let some (_, e) := known.find? fun (m, _) => isTheSame m n || m == n then return e
    let nodes (ns : List ParseNode) : LitM Expr := return listOf (const ``ParseNode) (← ns.mapM parseNode)
    let e := mkAppN (const ``ParseNode.node)
      #[nat id, nat alt, nat args, bool strict, nat start, nat stop, ← nodes kids, ← nodes covers]
    let e ← if kids.length + covers.length > 1 then constant (const ``ParseNode) e else pure e
    modify fun s => { s with nodes := s.nodes.insert (nodeHash n) ((n, e) :: known) }
    return e

/-! ## Values -/

def sorts : Expr := const ``EcmaEngine.sorts

def valueType : Expr := mkApp (const ``Ecma.Val) sorts

/-- `m ≠ n` for two numbers, by computation. -/
def differs (m n : Nat) : Expr :=
  mkApp3 (const ``Nat.ne_of_beq_eq_false) (nat m) (nat n) (mkApp2 (mkConst ``Eq.refl [1]) (const ``Bool) (const ``false))

/-- A rational number; the proofs in it hold by computation. -/
def rational (q : Rat) : Expr :=
  mkApp4 (const ``Rat.mk') (toExpr q.num) (nat q.den) (differs q.den 0) (mkApp2 (mkConst ``Eq.refl [1]) (const ``Nat) (nat 1))

def math : Ecma.Math → Expr
  | .int n => mkApp (const ``Ecma.Math.int) <| match n with
    | .ofNat n => mkApp (const ``Int.ofNat) (nat n)
    | .negSucc n => mkApp (const ``Int.negSucc) (nat n)
  | .frac q _ => mkApp2 (const ``Ecma.Math.frac) (rational q) (differs q.den 1)
  | .posInf => const ``Ecma.Math.posInf
  | .negInf => const ``Ecma.Math.negInf

/-- A real number that is not computed. -/
def real : RealTerm → Expr
  | .rational q => mkApp (const ``RealTerm.rational) (rational q)
  | .pi => const ``RealTerm.pi
  | .apply f x => mkApp2 (const ``RealTerm.apply) (nat f) (real x)
  | .sumOfSquares xs => mkApp (const ``RealTerm.sumOfSquares) (listOf (const ``Rat) (xs.map rational))
  | .neg x => mkApp (const ``RealTerm.neg) (real x)
  | .add x y => mkApp2 (const ``RealTerm.add) (real x) (real y)
  | .sub x y => mkApp2 (const ``RealTerm.sub) (real x) (real y)
  | .mul x y => mkApp2 (const ``RealTerm.mul) (real x) (real y)
  | .div x y => mkApp2 (const ``RealTerm.div) (real x) (real y)
  | .nearPower bits offset => mkApp2 (const ``RealTerm.nearPower) (nat bits) (toExpr offset)
  | .decimal q e => mkApp2 (const ``RealTerm.decimal) (rational q) (toExpr e)

def number : Binary64 → Expr
  | .nan => const ``Binary64.nan
  | .inf neg => mkApp (const ``Binary64.inf) (bool neg)
  | .finite neg m e _ => mkApp4 (const ``Binary64.finite) (bool neg) (nat m) (nat e) isTrue

partial def value (v : Val EcmaEngine.sorts) : LitM Expr := do
  let of (c : Lean.Name) (args : Array Expr) : LitM Expr := return mkAppN (const c) (#[sorts] ++ args)
  match v with
  | .undefined => of ``Val.undefined #[]
  | .null => of ``Val.null #[]
  | .bool b => of ``Val.bool #[bool b]
  | .str s => of ``Val.str #[toExpr s]
  | .sym r => of ``Val.sym #[nat r]
  | .num n => of ``Val.num #[number n]
  | .big n => of ``Val.big #[match n with
      | .ofNat n => mkApp (const ``Int.ofNat) (nat n)
      | .negSucc n => mkApp (const ``Int.negSucc) (nat n)]
  | .obj r => of ``Val.obj #[nat r]
  | .math x => of ``Val.math #[math x]
  | .enum e => of ``Val.enum #[nat e]
  | .list r => of ``Val.list #[nat r]
  | .record r => of ``Val.record #[nat r]
  | .completion t v w => of ``Val.completion #[nat t, ← value v, ← value w]
  | .closure a cs => of ``Val.closure #[nat a, listOf valueType (← cs.mapM value)]
  | .alg a => of ``Val.alg #[nat a]
  | .node t n => of ``Val.node #[nat t, ← parseNode n]
  | .text s => of ``Val.text #[toExpr s]
  | .real x => of ``Val.real #[real x]
  | .charSet A => of ``Val.charSet #[mkApp2 (const ``Ecma.CharSet.mk) (toExpr A.chars) (toExpr A.strings)]
  | .interval lo n down => of ``Val.interval #[toExpr lo, nat n, bool down]
  | .prop o k => of ``Val.prop #[nat o, ← value k]
  | .rest vs => of ``Val.rest #[listOf valueType (← vs.mapM value)]
  | .absent => of ``Val.absent #[]

instance : Literal (Val EcmaEngine.sorts) := ⟨valueType, value⟩

def key : Key EcmaEngine.sorts → Expr
  | .str s => mkApp2 (const ``Key.str) sorts (toExpr s)
  | .sym r => mkApp2 (const ``Key.sym) sorts (nat r)

/-- What a property or a variable has. That it is a value of the language is what the kernel computes of its constructor. -/
def languageValue (v : LanguageValue EcmaEngine.sorts) : LitM Expr :=
  return mkApp3 (const ``LanguageValue.mk) sorts (← value v.val) (mkApp2 (.const ``Eq.refl [1]) (const ``Bool) (const ``Bool.true))

def property : Property EcmaEngine.sorts → LitM Expr
  | .data v w e c => return mkApp5 (const ``Property.data) sorts (← languageValue v) (bool w) (bool e) (bool c)
  | .accessor g s e c =>
    return mkApp5 (const ``Property.accessor) sorts (← languageValue g) (← languageValue s) (bool e) (bool c)

def binding : Binding EcmaEngine.sorts → LitM Expr
  | .direct v m s d => return mkApp5 (const ``Binding.direct) sorts (← languageValue v) (bool m) (bool s) (bool d)
  | .uninitialized m s d => return mkApp4 (const ``Binding.uninitialized) sorts (bool m) (bool s) (bool d)
  | .indirect m n => return mkApp3 (const ``Binding.indirect) sorts (← value m) (toExpr n)

def frame : Frame EcmaEngine.sorts → LitM Expr
  | .alg id pc locals dst => do
    let locals := arrayOf valueType (← locals.toList.mapM value)
    return mkApp5 (const ``Frame.alg) sorts (nat id) (nat pc) locals (nat dst)
  | .resumed c dst => return mkApp3 (const ``Frame.resumed) sorts (nat c) (nat dst)

def frameType : Expr := mkApp (const ``Frame) sorts

/-! ## The store -/

/-- 32 values, with the proof that they are 32. -/
def block (b : Vector (Val EcmaEngine.sorts) 32) : LitM Expr := do
  let size := mkRawNatLit 32
  return mkApp4 (mkConst ``Vector.mk [0]) valueType size (arrayOf valueType (← b.toList.mapM value))
    (mkApp2 (mkConst ``Eq.refl [1]) (const ``Nat) size)

def blocks : Trie (Vector (Val EcmaEngine.sorts) 32) → LitM Expr
  | .leaf => return mkApp (const ``Trie.leaf) blockType
  | .node b l r => return mkApp4 (const ``Trie.node) blockType (optionOf blockType (← b.mapM block)) (← blocks l) (← blocks r)
where
  blockType := mkApp2 (mkConst ``Vector [0]) valueType (mkRawNatLit 32)

def cell (c : Cell) : LitM Expr := do
  let nameType := const ``Ecma.Name
  let keyType := mkApp (const ``Key) sorts
  let propertyType := mkApp (const ``Property) sorts
  let bindingType := mkApp (const ``Binding) sorts
  let stringType := const ``Text
  let list {α β : Type} (a b : Expr) (l : List (α × β)) (f : α → Expr) (g : β → LitM Expr) : LitM Expr :=
    return listOf (pairType a b) (← l.mapM fun (x, y) => return pair a b (f x) (← g y))
  -- Pairs are a list for the kernel, whatever compiled code keeps them in (`Pairs.set_eq`).
  let pairs {α β : Type} (a b hashed : Expr) (l : List (α × β)) (f : α → Expr) (g : β → LitM Expr) : LitM Expr :=
    return mkApp4 (const ``Pairs.of) a b hashed (mkApp3 (const ``Layout.few) a b (← list a b l f g))
  let before ← match c.before with
    | .none => pure (mkApp (const ``Blocks.none) valueType)
    | .some n t gone => pure <| mkApp4 (const ``Blocks.some) valueType (nat n) (← blocks t) (nat gone)
  let e := mkAppN (const ``Cell.mk) #[nat c.kind, ← list nameType valueType c.fields nat value,
    before, arrayOf valueType (← c.last.toList.mapM value),
    ← pairs keyType propertyType (const ``EcmaEngine.hashedKey) c.props.toList key property,
    ← pairs stringType bindingType (const ``EcmaEngine.hashedText) c.bindings.toList toExpr binding, listOf frameType (← c.suspended.mapM frame)]
  constant (const ``Cell) e

def cellType : Expr := const ``Cell

def Written.size : Written → Nat
  | .leaf => 0
  | .node _ n _ _ _ => n

def Written.term : Written → Expr
  | .leaf => mkApp (const ``Cells.leaf) cellType
  | .node e _ _ _ _ => e

/-- Write a part of the store, given what was written there last: the cell at the address `b`, and those below it, which are at `a * k + b` for
a `k` that `Cells` looks up here. A part in which every cell is the same in memory is the same term. Every third level has constants, so a
changed cell takes a few small ones on the way from the root. -/
partial def cells (σ : Store) (depth a b : Nat) (last : Written) : LitM Written := do
  let some c := σ.cell? b | return .leaf
  let (lastCell, lastLeft, lastRight) : Option (Cell × Expr) × Written × Written := match last with
    | .leaf => (none, .leaf, .leaf)
    | .node _ _ c l r => (some c, l, r)
  let written ← match lastCell with
    | some (c', e) => if isTheSame c c' then pure (c', e) else pure (c, ← cell c)
    | none => pure (c, ← cell c)
  let l ← cells σ (depth + 1) (2 * a) (a + b) lastLeft
  let r ← cells σ (depth + 1) (2 * a) (2 * a + b) lastRight
  if let .node _ _ (c', _) l' r' := last then if isTheSame c c' && isTheSame l l' && isTheSame r r' then return last
  let size := l.size + r.size + 1
  let e := mkApp4 (const ``Cells.node) cellType (optionOf cellType (some written.2)) l.term r.term
  let e ← if depth % 3 == 0 && size > 1 then constant (mkApp (const ``Cells) cellType) e else pure e
  return .node e size written l r

def store (σ : Store) : LitM Expr := do
  let w ← cells σ 0 1 0 (← get).cells
  modify fun s => { s with cells := w }
  return mkApp2 (const ``Store.of) (nat σ.size) (mkApp3 (const ``Memory.of) cellType (nat σ.size) w.term)

/-! ## Configurations -/

variable {p : Profile} {H : HostOps (model p)}

/-- A configuration as a constant. `m` and `h` are the terms of the model and of the host's operations. -/
def config [Literal H.State] (m h : Expr) (c : Config (model p) H) : LitM Expr := do
  let number := const ``Nat
  let e := mkAppN (const ``Ecma.Machine.Config.mk) #[m, h, listOf frameType (← c.frames.mapM frame),
    listOf number (c.context.map nat), nat c.agent, ← store c.store, ← Literal.term c.host, nat c.steps]
  constant (mkApp2 (const ``Ecma.Machine.Config) m h) e

/-! ## What every host keeps -/

deriving instance ToExpr for Host.UserEvent
deriving instance ToExpr for Host.Origin
deriving instance ToExpr for Host.Cause
deriving instance ToExpr for Host.CauseRow
deriving instance ToExpr for Host.Causes
deriving instance ToExpr for Host.RequestKind
deriving instance ToExpr for Host.StorageArea
deriving instance ToExpr for Host.Level
deriving instance ToExpr for Host.Stream
deriving instance ToExpr for Host.FsOp

instance : ToExpr ByteArray where
  toTypeExpr := mkConst ``ByteArray
  toExpr b := mkApp (mkConst ``ByteArray.mk) (toExpr b.data)

deriving instance ToExpr for Host.Effect
deriving instance ToExpr for Host.EffectEntry
deriving instance ToExpr for Host.ErrorKind
deriving instance ToExpr for Host.ErrorReport
deriving instance ToExpr for Host.Ledger
deriving instance ToExpr for Host.Response
deriving instance ToExpr for Host.ResponseSpec
deriving instance ToExpr for Host.IoResult
deriving instance ToExpr for Host.Choice

end Check.Literal
