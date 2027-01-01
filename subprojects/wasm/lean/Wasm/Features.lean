import Wasm.Gen.ExecutionConfigurations

/-!
# The proposals that are turned on

The types, formats and rules have what release 3.0 has and what four proposals add to its language (spec 016 FR4). Which of the four are on is for the one who decodes, parses or validates to say. With none on, a
module that has anything of them is refused, so what is accepted is release 3.0. For three of the four the module itself shows it: an instruction, or a memory that is shared. Compact imports are only another
way to write the same module, so there the grammar of the import section is another one.
-/

namespace Wasm

/-- A proposal that changes the language of modules. -/
inductive Proposal where
  | threads
  | legacyExceptions
  | wideArithmetic
  | compactImports
deriving Repr, DecidableEq

def Proposal.text : Proposal → String
  | .threads => "threads"
  | .legacyExceptions => "the legacy exceptions"
  | .wideArithmetic => "wide arithmetic"
  | .compactImports => "compact import sections"

/-- Which proposals are on: none, unless it is said. -/
structure Features where
  threads : Bool := false
  legacyExceptions : Bool := false
  wideArithmetic : Bool := false
  compactImports : Bool := false
deriving Repr, DecidableEq

def Features.has (f : Features) : Proposal → Bool
  | .threads => f.threads
  | .legacyExceptions => f.legacyExceptions
  | .wideArithmetic => f.wideArithmetic
  | .compactImports => f.compactImports

/-- All of them. -/
def Features.all : Features := ⟨true, true, true, true⟩

/-- A proposal in one word, as the suites and the programs that run them name it. -/
def Proposal.word : Proposal → String
  | .threads => "threads"
  | .legacyExceptions => "legacy-exceptions"
  | .wideArithmetic => "wide-arithmetic"
  | .compactImports => "compact-imports"

/-- The proposals with these words, a space between two of them; none when a word is that of no proposal. -/
def Features.ofWords? (words : String) : Option Features := ((words.splitOn " ").filter (!·.isEmpty)).foldlM (init := {}) fun f word =>
  if word = Proposal.threads.word then some { f with threads := true }
  else if word = Proposal.legacyExceptions.word then some { f with legacyExceptions := true }
  else if word = Proposal.wideArithmetic.word then some { f with wideArithmetic := true }
  else if word = Proposal.compactImports.word then some { f with compactImports := true }
  else none

/-! ## Instructions anywhere in a module -/

/-- The proposal that an instruction is of. Release 3.0 has all others. -/
def Instr.proposal? : Instr → Option Proposal
  | .TRY _ _ _ | .TRY_DELEGATE _ _ _ | .RETHROW _ => some .legacyExceptions
  | .WIDEOP _ _ | .EXTWIDEOP _ _ => some .wideArithmetic
  | .ATOMIC_LOAD _ _ _ _ | .ATOMIC_STORE _ _ _ _ | .ATOMIC_RMW _ _ _ _ _ | .ATOMIC_CMPXCHG _ _ _ _ | .MEMORY_NOTIFY _ _ | .MEMORY_WAIT _ _ _ | .ATOMIC_FENCE => some .threads
  | _ => none

mutual
/-- Whether an instruction, or one in it, is as `p` says. -/
def Instr.any (p : Instr → Bool) : Instr → Bool
  | .BLOCK t ins => p (.BLOCK t ins) || Instr.anyOf p ins
  | .LOOP t ins => p (.LOOP t ins) || Instr.anyOf p ins
  | .IF_ELSE t ins others => p (.IF_ELSE t ins others) || (Instr.anyOf p ins || Instr.anyOf p others)
  | .TRY_TABLE t cs ins => p (.TRY_TABLE t cs ins) || Instr.anyOf p ins
  | .TRY t ins cs => p (.TRY t ins cs) || (Instr.anyOf p ins || Instr.anyClause p cs)
  | .TRY_DELEGATE t ins l => p (.TRY_DELEGATE t ins l) || Instr.anyOf p ins
  | i => p i
def Instr.anyOf (p : Instr → Bool) : List Instr → Bool
  | [] => false
  | i :: ins => Instr.any p i || Instr.anyOf p ins
def Instr.anyClause (p : Instr → Bool) : List Clause → Bool
  | [] => false
  | .CATCH _ ins :: cs => Instr.anyOf p ins || Instr.anyClause p cs
  | .CATCH_ALL ins :: cs => Instr.anyOf p ins || Instr.anyClause p cs
end

/-- The expressions of a module: the code of its functions, and what its globals, tables and segments begin with. -/
def Module.exprs (m : Module) : List Expr :=
  m.funcs.map (·.expr) ++ m.globals.map (·.expr) ++ m.tables.map (·.expr) ++
    m.elems.flatMap (fun e => e.exprs ++ match e.elemmode with
      | .ACTIVE _ offset => [offset]
      | _ => []) ++
    m.datas.flatMap fun d => match d.datamode with
      | .ACTIVE _ offset => [offset]
      | .PASSIVE => []

/-- Whether an instruction like this is anywhere in a module, whether or not it can be reached. -/
def Module.anyInstr (m : Module) (p : Instr → Bool) : Bool := m.exprs.any (Instr.anyOf p)

/-- The types of the memories that a module has and imports. -/
def Module.memtypes (m : Module) : List MemType :=
  m.mems.map (·.memtype) ++ m.imports.filterMap fun i => match i.externtype with
    | .MEM mt => some mt
    | _ => none

/-- Whether a module has something of a proposal. That its imports were written in the compact way is nothing that it has. -/
def Module.uses (m : Module) : Proposal → Bool
  | .threads => m.anyInstr (fun i => i.proposal? == some .threads) || m.memtypes.any (·.share?.isSome)
  | .legacyExceptions => m.anyInstr fun i => i.proposal? == some .legacyExceptions
  | .wideArithmetic => m.anyInstr fun i => i.proposal? == some .wideArithmetic
  | .compactImports => false

/-- The proposals whose parts a module shows. -/
def Proposal.shown : List Proposal := [.threads, .legacyExceptions, .wideArithmetic]

/-- A proposal that a module needs and that is off. -/
def Features.missing (f : Features) (m : Module) : Option Proposal := Proposal.shown.find? fun p => m.uses p && !f.has p

/-- Nothing is missing. -/
def Features.Allow (f : Features) (m : Module) : Prop := ∀ p, m.uses p = true → f.has p = true

/-- spec 016 FR4: a module of release 3.0, which has nothing of a proposal. -/
def Module.IsRelease (m : Module) : Prop := ∀ p, m.uses p = false

theorem Features.missing_iff {f : Features} {m : Module} : f.missing m = none ↔ f.Allow m := by
  unfold Features.missing Features.Allow Proposal.shown
  rw [List.find?_eq_none]
  constructor
  · intro h p uses
    have at_ : p ∈ [Proposal.threads, .legacyExceptions, .wideArithmetic] → f.has p = true := fun hp => by simpa [uses] using h p hp
    cases p with
    | compactImports => cases uses
    | _ => exact at_ (by simp)
  · intro h p _ no
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at no
    rw [h p no.1] at no
    cases no.2

theorem Features.allow_none {m : Module} : (Features.Allow {} m) ↔ m.IsRelease := by
  constructor
  · intro h p
    cases e : m.uses p with
    | false => rfl
    | true => have := h p e; cases p <;> cases this
  · intro h p uses; rw [h p] at uses; cases uses

/-! ## The legacy exceptions beside others -/

/-- The heap types that are written in a value type, a type that is defined, and an instruction without those in it. -/
def ValType.heaps : ValType → List HeapType
  | .REF _ ht => [ht]
  | _ => []

def FieldType.heaps : FieldType → List HeapType
  | .mk _ (.REF _ ht) => [ht]
  | _ => []

def CompType.heaps : CompType → List HeapType
  | .STRUCT fts => fts.flatMap FieldType.heaps
  | .ARRAY ft => ft.heaps
  | .FUNC ts us => (ts ++ us).flatMap ValType.heaps

def BlockType.heaps : BlockType → List HeapType
  | .RESULT (some t) => t.heaps
  | _ => []

def Instr.heaps : Instr → List HeapType
  | .BLOCK bt _ | .LOOP bt _ | .IF_ELSE bt _ _ | .TRY_TABLE bt _ _ | .TRY bt _ _ | .TRY_DELEGATE bt _ _ => bt.heaps
  | .SELECT (some ts) => ts.flatMap ValType.heaps
  | .BR_ON_CAST _ rt_1 rt_2 | .BR_ON_CAST_FAIL _ rt_1 rt_2 => [rt_1.heaptype, rt_2.heaptype]
  | .REF_NULL ht => [ht]
  | .REF_TEST rt | .REF_CAST rt => [rt.heaptype]
  | _ => []

def ExternType.heaps : ExternType → List HeapType
  | .GLOBAL gt => gt.valtype.heaps
  | .TABLE tt => [tt.reftype.heaptype]
  | _ => []

/-- Whether a heap type like this is written anywhere in a module, whether or not the code there can be reached. -/
def Module.anyHeap (m : Module) (p : HeapType → Bool) : Bool :=
  (m.types.any fun t => match t.rectype with
    | .REC sts => sts.any fun | .SUB _ _ ct => ct.heaps.any p) ||
    (m.imports.any (·.externtype.heaps.any p)) || (m.globals.any (·.globaltype.valtype.heaps.any p)) || (m.tables.any fun t => p t.tabletype.reftype.heaptype) ||
    (m.funcs.any (·.locals.any (·.valtype.heaps.any p))) || (m.elems.any fun e => p e.reftype.heaptype) || m.anyInstr (·.heaps.any p)

/-- What a module with a legacy instruction cannot have beside it: anything after release 3.0, and what that release has for exceptions otherwise. -/
def Module.legacyBeside (m : Module) : Option String :=
  if m.uses .legacyExceptions = false then none
  else if m.uses .threads then some "a shared memory or an atomic instruction"
  else if m.uses .wideArithmetic then some "an instruction of wide arithmetic"
  else if m.anyInstr fun | .TRY_TABLE _ _ _ | .THROW_REF => true | _ => false then some "try_table or throw_ref"
  else if m.anyHeap fun | .EXN | .NOEXN => true | _ => false then some "a reference to an exception"
  else none

end Wasm
