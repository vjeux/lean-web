import Wasm.Soundness

/-!
# Types with variables

"The typing rules still allow deriving *principal types* for instruction sequences. That is, every valid instruction sequence has one particular type scheme, possibly containing some unconstrained place holder *type variables*, that is
a subtype of all its valid instruction types, after substituting its type variables with suitable specific types." (`appendix/properties.rst`)

Here are these types, and what the appendix says of them and of subtyping, each statement under its name. A proof is a theorem with that type: `Wasm.Lattice` has those of the four statements about bounds of value types, and the others are not proved yet (spec 016 FR16, spec 001 DEC-12).
-/

namespace Wasm.Principal

/-- `null ::= NULL^? | α_null` -/
inductive Nullability where
  | given (null? : Option Null)
  | var (a : Nat)
deriving DecidableEq

/-- `heaptype ::= … | α_heaptype` -/
inductive OpenHeapType where
  | given (ht : HeapType)
  | var (a : Nat)
deriving DecidableEq

/-- `reftype ::= REF null heaptype` -/
structure OpenRefType where
  null : Nullability
  heaptype : OpenHeapType
deriving DecidableEq

/-- `valtype ::= … | α_valtype | α_numvectype`. "The special class `numvectype` is defined as `numtype | vectype | BOT`, and is only needed to handle unannotated `SELECT` instructions." -/
inductive OpenValType where
  | given (t : ValType)
  | ref (rt : OpenRefType)
  | var (a : Nat)
  | numvec (a : Nat)
deriving DecidableEq

/-- `resulttype ::= [α_valtype*^? valtype*]` -/
structure OpenResultType where
  var : Option Nat
  types : List OpenValType
deriving DecidableEq

/-- An instruction type whose input and output can have variables. -/
structure OpenInstrType where
  input : OpenResultType
  locals : List LocalIdx
  output : OpenResultType
deriving DecidableEq

/-- `numvectype ::= numtype | vectype | BOT` -/
inductive NumVecType where
  | num (nt : NumType)
  | vec (vt : VecType)
  | bot
deriving DecidableEq

def NumVecType.toValType : NumVecType → ValType
  | .num nt => nt.toValType
  | .vec vt => vt.toValType
  | .bot => .BOT

/-- "A *type substitution* `σ` is a finite mapping from type variables to closed types of the respective syntactic class." A variable outside of its domain stays. -/
structure Substitution where
  null : Nat → Option (Option Null)
  heaptype : Nat → Option HeapType
  valtype : Nat → Option ValType
  numvec : Nat → Option NumVecType
  valtypes : Nat → Option (List ValType)
  finite : ∃ n, ∀ a ≥ n, null a = none ∧ heaptype a = none ∧ valtype a = none ∧ numvec a = none ∧ valtypes a = none

/-! "When applied to an open type, it replaces the type variables `α` from its domain with the respective `σ(α)`." -/

def OpenHeapType.subst (σ : Substitution) : OpenHeapType → OpenHeapType
  | .var a => (σ.heaptype a).elim (.var a) .given
  | ht => ht

def Nullability.subst (σ : Substitution) : Nullability → Nullability
  | .var a => (σ.null a).elim (.var a) .given
  | n => n

def OpenValType.subst (σ : Substitution) : OpenValType → OpenValType
  | .given t => .given t
  | .ref rt => .ref ⟨rt.null.subst σ, rt.heaptype.subst σ⟩
  | .var a => (σ.valtype a).elim (.var a) .given
  | .numvec a => (σ.numvec a).elim (.numvec a) fun t => .given t.toValType

def OpenResultType.subst (σ : Substitution) (r : OpenResultType) : OpenResultType :=
  match r.var.bind σ.valtypes with
  | some ts => ⟨none, ts.map .given ++ r.types.map (·.subst σ)⟩
  | none => ⟨r.var, r.types.map (·.subst σ)⟩

def OpenInstrType.subst (σ : Substitution) (it : OpenInstrType) : OpenInstrType := ⟨it.input.subst σ, it.locals, it.output.subst σ⟩

/-! "A type is *closed* when it does not contain any type variables, and *open* otherwise." Such a type is one of the language. -/

def OpenValType.closed? : OpenValType → Option ValType
  | .given t => some t
  | .ref ⟨.given null?, .given ht⟩ => some (.REF null? ht)
  | _ => none

def OpenResultType.closed? (r : OpenResultType) : Option (List ValType) := if r.var.isNone then r.types.mapM OpenValType.closed? else none

def OpenInstrType.closed? (it : OpenInstrType) : Option InstrType := do return ⟨← it.input.closed?, it.locals, ← it.output.closed?⟩

/-- A sequence is valid with an open type if it is with every closed one that a substitution makes of it. -/
def Valid (C : Context) (is : List Instr) (it : OpenInstrType) : Prop := ∀ σ it', (it.subst σ).closed? = some it' → Spec.Instrtype_ok C it' → Spec.Instrs_ok C is it'

/-! ## The statements -/

/-- "**Theorem (Preservation).** If a configuration `S;T` is valid with result type `[t*]` …, and steps to `S';T'` …, then `S';T'` is a valid configuration with the same result type …. Furthermore, `S'` is an extension of `S` …." Host functions
have to be valid. -/
def Preservation (H : Host) (P : Choices) : Prop := ∀ c c' ts, H.Valid c.state.store → Spec.Config_ok c ts → Spec.Step H P c c' → Spec.Config_ok c' ts ∧ Spec.Extend_store c.state.store c'.state.store

/-- "A *terminal* thread is one whose sequence of instructions is a result. A terminal configuration is a configuration whose thread is terminal." -/
def Terminal (c : Config) : Prop := ∃ r, c.instrs = Spec.lift_result r

/-- "**Theorem (Progress).** If a configuration `S;T` is valid …, then either it is terminal, or it can step to some configuration `S';T'` …." -/
def Progress (H : Host) (P : Choices) : Prop := ∀ c ts, H.Valid c.state.store → Spec.Config_ok c ts → Terminal c ∨ ∃ c', Spec.Step H P c c'

/-- "**Corollary (Soundness).** If a configuration `S;T` is valid …, then it either diverges or takes a finite number of steps to reach a terminal configuration `S';T'` … that is valid with the same result type … and where `S'` is an extension of `S` …." -/
def Soundness (H : Host) (P : Choices) : Prop := ∀ c ts, H.Valid c.state.store → Spec.Config_ok c ts →
  (∃ run : Nat → Config, run 0 = c ∧ ∀ n, Spec.Step H P (run n) (run (n + 1))) ∨
    ∃ c', Spec.Steps H P c c' ∧ Terminal c' ∧ Spec.Config_ok c' ts ∧ Spec.Extend_store c.state.store c'.state.store

/-- "**Theorem (Principal Types).** If an instruction sequence `instr*` is valid with some closed instruction type `instrtype` …, then it is also valid with a possibly open instruction type `instrtype_min` …, such that for *every* closed type `instrtype'`
with which `instr*` is valid …, there exists a substitution `σ`, such that `σ(instrtype_min)` is a subtype of `instrtype'` …." -/
def IsPrincipal (C : Context) (is : List Instr) (least : OpenInstrType) : Prop :=
  Valid C is least ∧ ∀ it', Spec.Instrs_ok C is it' → ∃ σ it'', (least.subst σ).closed? = some it'' ∧ Spec.Instrtype_sub C it'' it'

def PrincipalTypes : Prop := ∀ C is it, Spec.Instrs_ok C is it → ∃ least, IsPrincipal C is least

/-- "Furthermore, `instrtype_min` is unique up to the choice of type variables." Two of them can differ in more than names: `(UNREACHABLE) (SELECT)` has `[α*] → [β* α_numvectype]` and `[α*] → [β* BOT]` (`wasm-words-beside-rules`). What holds is that
each closed type of the one has a smaller one of the other, and the other way round. -/
theorem principal_types_are_equivalent {C : Context} {is : List Instr} {least least' : OpenInstrType} (h : IsPrincipal C is least) (h' : IsPrincipal C is least') (σ' : Substitution) (it' : InstrType)
    (closed : (least'.subst σ').closed? = some it') (ok : Spec.Instrtype_ok C it') : ∃ σ it, (least.subst σ).closed? = some it ∧ Spec.Instrtype_sub C it it' :=
  h.2 it' (h'.1 σ' it' closed ok)

/-- "**Theorem (Closed Principal Forward Types).** If closed input type `[t_1*]` is given and the instruction sequence `instr*` is valid with instruction type `[t_1*] →_x* [t_2*]` …, then it is also valid with instruction type
`[t_1*] →_x* [α_valtype* t*]` …, where all `t*` are closed, such that for *every* closed result type `[t'_2*]` with which `instr*` is valid …, there exists a substitution `σ`, such that `[t'_2*] = [σ(α_valtype*) t*]`." The two are not always the same:
`ref.null none` is valid with `[] → [REF NULL NONE]` and, by subsumption, with `[] → [REF NULL ANY]`. Here the one is a subtype of the other (`wasm-words-beside-rules`). -/
def ClosedPrincipalForwardTypes : Prop := ∀ C is t_1s xs t_2s, Spec.Instrs_ok C is ⟨t_1s, xs, t_2s⟩ → ∃ (var : Option Nat) (ts : List ValType),
  Valid C is ⟨⟨none, t_1s.map .given⟩, xs, ⟨var, ts.map .given⟩⟩ ∧ ∀ t'_2s, Spec.Instrs_ok C is ⟨t_1s, xs, t'_2s⟩ →
    ∃ (σ : Substitution) (us : List ValType), ((⟨var, ts.map .given⟩ : OpenResultType).subst σ).closed? = some us ∧ Spec.Resulttype_sub C us t'_2s

/-- What the theorem on greatest lower bounds says of `t`: it is valid, a subtype of both, and every valid value type that is one is a subtype of it. -/
def GreatestLowerBound (C : Context) (t_1 t_2 t : ValType) : Prop := Spec.Valtype_ok C t ∧ Spec.Valtype_sub C t t_1 ∧ Spec.Valtype_sub C t t_2 ∧
  ∀ t', Spec.Valtype_ok C t' → Spec.Valtype_sub C t' t_1 → Spec.Valtype_sub C t' t_2 → Spec.Valtype_sub C t' t

/-- "**Theorem (Greatest Lower Bounds for Value Types).** For any two value types … there exists a valid value type … that is a subtype of both … such that *every* valid value type … that also is a subtype of both … is a subtype of …" The context is
valid, as the appendix has it of what it speaks of. -/
def GreatestLowerBounds : Prop := ∀ C t_1 t_2, Spec.Context_ok C → Spec.Valtype_ok C t_1 → Spec.Valtype_ok C t_2 → ∃ t, GreatestLowerBound C t_1 t_2 t

/-- What the theorem on least upper bounds says of `t`: it is valid, a supertype of both, and every valid value type that is one is a supertype of it. -/
def LeastUpperBound (C : Context) (t_1 t_2 t : ValType) : Prop := Spec.Valtype_ok C t ∧ Spec.Valtype_sub C t_1 t ∧ Spec.Valtype_sub C t_2 t ∧
  ∀ t', Spec.Valtype_ok C t' → Spec.Valtype_sub C t_1 t' → Spec.Valtype_sub C t_2 t' → Spec.Valtype_sub C t t'

/-- "**Theorem (Conditional Least Upper Bounds for Value Types).** Any two value types … either have no common supertype, or there exists a valid value type … that is a supertype of both … such that *every* valid value type … that also is a supertype of
both … is a supertype of …" -/
def ConditionalLeastUpperBounds : Prop := ∀ C t_1 t_2, Spec.Context_ok C → Spec.Valtype_ok C t_1 → Spec.Valtype_ok C t_2 →
  (¬∃ t, Spec.Valtype_ok C t ∧ Spec.Valtype_sub C t_1 t ∧ Spec.Valtype_sub C t_2 t) ∨ ∃ t, LeastUpperBound C t_1 t_2 t

/-- The value types with a provisional top type, which is `none`: all are below it, and it is below itself alone. -/
def BelowWithTop (C : Context) (a b : Option ValType) : Prop := ∀ t_2, b = some t_2 → ∃ t_1, a = some t_1 ∧ Spec.Valtype_sub C t_1 t_2

/-- "**Corollary (Type Lattice).** Assuming the addition of a provisional top type, … form a lattice with respect to their …" subtype relation: that is an order, and in it any two have a greatest lower bound and a least upper bound. Two types that are
below each other need not be written alike, as two indices of one definition are not, so it is an order of types up to that (`wasm-words-beside-rules`). -/
def TypeLattice : Prop := ∀ C, Spec.Context_ok C → ∀ Ok : Option ValType → Prop, (Ok = fun t? => ∀ t, t? = some t → Spec.Valtype_ok C t) →
  (∀ a, Ok a → BelowWithTop C a a) ∧ (∀ a b c, Ok a → Ok b → Ok c → BelowWithTop C a b → BelowWithTop C b c → BelowWithTop C a c) ∧
  (∀ a b, Ok a → Ok b → ∃ m, Ok m ∧ BelowWithTop C m a ∧ BelowWithTop C m b ∧ ∀ d, Ok d → BelowWithTop C d a → BelowWithTop C d b → BelowWithTop C d m) ∧
  ∀ a b, Ok a → Ok b → ∃ j, Ok j ∧ BelowWithTop C a j ∧ BelowWithTop C b j ∧ ∀ d, Ok d → BelowWithTop C a d → BelowWithTop C b d → BelowWithTop C j d

/-- `BOT` and `REF BOT`, which are below types of every hierarchy. -/
def IsBottom (t : ValType) : Prop := t = .BOT ∨ ∃ null?, t = .REF null? .BOT

/-- "**Theorem (Disjoint Subtype Hierarchies).** The greatest lower bound of two … is … or … if and only if they do not have a least upper bound." The two are `BOT` and `REF BOT`. It has to be about other types than these two: `BOT` and
`I32` have the lower bound `BOT` and the upper bound `I32` (`wasm-words-beside-rules`). -/
def DisjointHierarchies : Prop := ∀ C t_1 t_2, Spec.Context_ok C → Spec.Valtype_ok C t_1 → Spec.Valtype_ok C t_2 → ¬IsBottom t_1 → ¬IsBottom t_2 →
  ((∃ null?, GreatestLowerBound C t_1 t_2 (.REF null? .BOT)) ∨ GreatestLowerBound C t_1 t_2 .BOT ↔ ¬∃ t, LeastUpperBound C t_1 t_2 t)

/-- "**Theorem (Composition).** If two instruction sequences `instr_1*` and `instr_2*` are valid with types `[t_1*] →_x_1* [t*]` and `[t*] →_x_2* [t_2*]`, respectively …, then the concatenated instruction sequence `(instr_1* instr_2*)` is valid
with type `[t_1*] →_x_1*x_2* [t_2*]` …." -/
def Composition : Prop := ∀ C is_1 is_2 t_1s x_1s ts x_2s t_2s, Spec.Context_ok C → Spec.Instrs_ok C is_1 ⟨t_1s, x_1s, ts⟩ → Spec.Instrs_ok C is_2 ⟨ts, x_2s, t_2s⟩ →
  Spec.Instrs_ok C (is_1 ++ is_2) ⟨t_1s, x_1s ++ x_2s, t_2s⟩

/-- "**Theorem (Decomposition).** If an instruction sequence `instr*` that is valid with type `[t_1*] →_x* [t_2*]` … is split into two instruction sequences `instr_1*` and `instr_2*` at any point …, then these are separately valid with some types
`[t_1*] →_x_1* [t*]` and `[t*] →_x_2* [t_2*]`, respectively …, where `x* = x_1* x_2*`." The second one can use the locals that the first has set, which the document's formula leaves out. And a type can say less than what is set, by subsumption, so `x*` need not be
`x_1* x_2*`: with these the type is a smaller one (`wasm-words-beside-rules`). -/
def Decomposition : Prop := ∀ C is_1 is_2 t_1s xs t_2s, Spec.Context_ok C → Spec.Instrs_ok C (is_1 ++ is_2) ⟨t_1s, xs, t_2s⟩ → ∃ (x_1s x_2s : List LocalIdx) (ts us : List ValType) (C' : Context),
  Spec.Instrs_ok C is_1 ⟨t_1s, x_1s, ts⟩ ∧ x_1s.length = us.length ∧ (∀ x t, (x, t) ∈ List.zip x_1s us → ∃ init, C.LOCALS[x.toNat]? = some (LocalType.mk init t)) ∧
    Spec.with_locals C x_1s (us.map fun t => LocalType.mk .SET t) = some C' ∧ Spec.Instrs_ok C' is_2 ⟨ts, x_2s, t_2s⟩ ∧ Spec.Instrtype_sub C ⟨t_1s, x_1s ++ x_2s, t_2s⟩ ⟨t_1s, xs, t_2s⟩

end Wasm.Principal
