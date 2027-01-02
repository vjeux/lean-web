import Wasm.Text.Comments

/-!
# Custom sections and annotations

The document's appendix (`appendix/custom.rst`) defines the name section, name annotations and custom annotations by productions of its own, which the source does not have. Each
is here with its line behind a bar, and a test holds these to the page (spec 016 FR17). "Such sections or annotations do not contribute to, or otherwise affect, the WebAssembly
semantics, and may be ignored by an implementation": nothing in the rest of the library uses what is here.
-/

namespace Wasm

/-- Names of the things in an index space: "a list of index/name pairs in order of increasing index value". -/
abbrev NameMap := List (Idx × Name)

/-- "It consists of a list of primary index/name map pairs in order of increasing index value, where each name map in turn maps secondary indices to names." -/
abbrev IndirectNameMap := List (Idx × NameMap)

/-- "in order of increasing index value. Each index must be unique, but the assigned names need not be." -/
def NameMap.Ordered (m : NameMap) : Prop := m.Pairwise fun a b => a.1.toNat < b.1.toNat

/-- "Each primary index must be unique, and likewise each secondary index per individual name map." -/
def IndirectNameMap.Ordered (m : IndirectNameMap) : Prop := (m.Pairwise fun a b => a.1.toNat < b.1.toNat) ∧ ∀ x ∈ m, x.2.Ordered

/-- What a name section says. A subsection that is left out names nothing. -/
structure Names where
  module : Option Name := none
  functions : Option NameMap := none
  locals : Option IndirectNameMap := none
  types : Option NameMap := none
  fields : Option IndirectNameMap := none
  tags : Option NameMap := none
deriving DecidableEq

/-! ## The name section -/

/-- "a one-byte subsection *id*, the u32 *size* of the contents, in bytes, the actual *contents*, whose structure is dependent on the subsection id"

    | \production{name subsection} & \Bnamesubsection_N(\B{B}) &::=&
    | N{:}\Bbyte~~\X{size}{:}\Bu32~~\B{B}
    | & (\iff \X{size} = ||\B{B}||) \\
-/
inductive Spec.Bnamesubsection {α : Type} (N : Nat) (B : List Byte → α → Prop) : List Byte → α → Prop where
  | mk {id : Byte} {bs bs_1 : List Byte} {size : U32} {v : α} : Byte.mk? N = some id → Spec.Bu32 bs size → B bs_1 v → size.toNat = bs_1.length →
      Spec.Bnamesubsection N B (id :: (bs ++ bs_1)) v

/--
    | \production{name association} & \Bnameassoc &::=&
    | \Bidx~\Bname \\
-/
inductive Spec.Bnameassoc : List Byte → Idx × Name → Prop where
  | mk {bs bs_1 : List Byte} {x : Idx} {nm : Name} : Spec.Bu32 bs x → Spec.Bname bs_1 nm → Spec.Bnameassoc (bs ++ bs_1) (x, nm)

/--
    | \production{name map} & \Bnamemap &::=&
    | \Blist(\Bnameassoc) \\
-/
inductive Spec.Bnamemap : List Byte → NameMap → Prop where
  | mk {bs : List Byte} {m : NameMap} : Spec.Blist Spec.Bnameassoc bs m → m.Ordered → Spec.Bnamemap bs m

/--
    | \production{indirect name association} & \Bindirectnameassoc &::=&
    | \Bidx~\Bnamemap \\
-/
inductive Spec.Bindirectnameassoc : List Byte → Idx × NameMap → Prop where
  | mk {bs bs_1 : List Byte} {x : Idx} {m : NameMap} : Spec.Bu32 bs x → Spec.Bnamemap bs_1 m → Spec.Bindirectnameassoc (bs ++ bs_1) (x, m)

/--
    | \production{indirect name map} & \Bindirectnamemap &::=&
    | \Blist(\Bindirectnameassoc) \\
-/
inductive Spec.Bindirectnamemap : List Byte → IndirectNameMap → Prop where
  | mk {bs : List Byte} {m : IndirectNameMap} : Spec.Blist Spec.Bindirectnameassoc bs m → m.Ordered → Spec.Bindirectnamemap bs m

/-- "The *module name subsection* has the id 0."

    | \production{module name subsection} & \Bmodulenamesubsec &::=&
    | \Bnamesubsection_0(\Bname) \\
-/
def Spec.Bmodulenamesubsec : List Byte → Name → Prop := Spec.Bnamesubsection 0 Spec.Bname

/-- "The *function name subsection* has the id 1."

    | \production{function name subsection} & \Bfuncnamesubsec &::=&
    | \Bnamesubsection_1(\Bnamemap) \\
-/
def Spec.Bfuncnamesubsec : List Byte → NameMap → Prop := Spec.Bnamesubsection 1 Spec.Bnamemap

/-- "The *local name subsection* has the id 2."

    | \production{local name subsection} & \Blocalnamesubsec &::=&
    | \Bnamesubsection_2(\Bindirectnamemap) \\
-/
def Spec.Blocalnamesubsec : List Byte → IndirectNameMap → Prop := Spec.Bnamesubsection 2 Spec.Bindirectnamemap

/-- "The *type name subsection* has the id 4."

    | \production{type name subsection} & \Btypenamesubsec &::=&
    | \Bnamesubsection_4(\Bnamemap) \\
-/
def Spec.Btypenamesubsec : List Byte → NameMap → Prop := Spec.Bnamesubsection 4 Spec.Bnamemap

/-- "The *field name subsection* has the id 10."

    | \production{field name subsection} & \Bfieldnamesubsec &::=&
    | \Bnamesubsection_{10}(\Bindirectnamemap) \\
-/
def Spec.Bfieldnamesubsec : List Byte → IndirectNameMap → Prop := Spec.Bnamesubsection 10 Spec.Bindirectnamemap

/-- "The *tag name subsection* has the id 11."

    | \production{tag name subsection} & \Btagnamesubsec &::=&
    | \Bnamesubsection_{11}(\Bnamemap) \\
-/
def Spec.Btagnamesubsec : List Byte → NameMap → Prop := Spec.Bnamesubsection 11 Spec.Bnamemap

/-- `B^?` -/
def Spec.optional {α : Type} (B : List Byte → α → Prop) (bs : List Byte) : Option α → Prop
  | none => bs = []
  | some v => B bs v

/-- "Each subsection may occur at most once, and in order of increasing id."

    | \production{name data} & \Bnamedata &::=&
    | n{:}\Bname & (\iff n = \text{name}) \\ &&&
    | \Bmodulenamesubsec^? \\ &&&
    | \Bfuncnamesubsec^? \\ &&&
    | \Blocalnamesubsec^? \\ &&&
    | \Btypenamesubsec^? \\ &&&
    | \Bfieldnamesubsec^? \\ &&&
    | \Btagnamesubsec^? \\
-/
inductive Spec.Bnamedata : List Byte → Names → Prop where
  | mk {bs_0 bs_1 bs_2 bs_3 bs_4 bs_5 bs_6 : List Byte} {n : Names} : Spec.Bname bs_0 "name".toList → Spec.optional Spec.Bmodulenamesubsec bs_1 n.module →
      Spec.optional Spec.Bfuncnamesubsec bs_2 n.functions → Spec.optional Spec.Blocalnamesubsec bs_3 n.locals → Spec.optional Spec.Btypenamesubsec bs_4 n.types →
      Spec.optional Spec.Bfieldnamesubsec bs_5 n.fields → Spec.optional Spec.Btagnamesubsec bs_6 n.tags →
      Spec.Bnamedata (bs_0 ++ bs_1 ++ bs_2 ++ bs_3 ++ bs_4 ++ bs_5 ++ bs_6) n

/--
    | \production{name section} & \Bnamesec &::=&
    | \Bsection_0(\Bnamedata) \\
-/
inductive Spec.Bnamesec : List Byte → Names → Prop where
  | mk {bs bs_1 : List Byte} {size : U32} {n : Names} : Spec.Bu32 bs size → Spec.Bnamedata bs_1 n → size.toNat = bs_1.length → Spec.Bnamesec (0x00 :: (bs ++ bs_1)) n

/-! ## Name annotations -/

/-- "All name annotations have the following format", and "can be arbitrary UTF-8 strings". Their id is `@name`.

    | \production{name annotation} & \Tnameannot &::=&
    | \text{(@name}~\Tstring~\text{)} \\
-/
inductive Spec.Tnameannot : List Char → Name → Prop where
  | mk {sp s sp' : List Char} {nm : Name} : Spec.Tspace sp → Spec.Tname s nm → Spec.Tspace sp' → Spec.Tnameannot ("(@name".toList ++ sp ++ s ++ sp' ++ [')']) nm

/-- What can have a name annotation. For each the document has a production that says the same as `\Tnameannot`. -/
inductive Named where
  /-- "A *module name annotation* must be placed on a module definition"

    | \production{module name annotation} & \Tmodulenameannot &::=& -/
  | module
  /-- "on a function definition or function import"

    | \production{function name annotation} & \Tfuncnameannot &::=& -/
  | function
  /-- "on a parameter declaration" that "declares exactly one parameter"

    | \production{parameter name annotation} & \Tparamnameannot &::=& -/
  | parameter
  /-- "on a local declaration" that "declares exactly one local"

    | \production{local name annotation} & \Tlocalnameannot &::=& -/
  | local_
  /-- "on a type declaration"

    | \production{type name annotation} & \Ttypenameannot &::=& -/
  | type
  /-- "on the field of a structure type" that "declares exactly one field"

    | \production{field name annotation} & \Tfieldnameannot &::=& -/
  | field
  /-- "on a tag declaration or tag import"

    | \production{tag name annotation} & \Ttagnameannot &::=& -/
  | tag
deriving DecidableEq

/-- The keyword behind which the annotation stands. -/
def Named.keyword : Named → String
  | .module => "module"
  | .function => "func"
  | .parameter => "param"
  | .local_ => "local"
  | .type => "type"
  | .field => "field"
  | .tag => "tag"

/-- Whether an annotation can stand between these tokens: "directly after the … keyword, or if present, after the following … identifier". That of a parameter, a local or a field "may only be placed on a
declaration that declares exactly one": the one type up to the closing bracket. -/
def Named.At (n : Named) (I : IdCtxt) (before after : List String) : Prop :=
  (∃ ts, before = ts ++ ["(", n.keyword] ∨ ∃ id nm, before = ts ++ ["(", n.keyword, id] ∧ Lexeme Spec.Tid [id] nm) ∧
    match n with
    | .parameter | .local_ => ∃ ts t rest, after = ts ++ [")"] ++ rest ∧ Spec.Tvaltype_ I ts t
    | .field => ∃ ts t rest, after = ts ++ [")"] ++ rest ∧ Spec.Tfieldtype_ I ts t
    | _ => True

/-- The name annotations of a text, each with the number of tokens in front of it: "At most one name annotation may be given per binding." -/
def NameAnnotationsOk (I : IdCtxt) (tokens : List String) (annotations : List (Nat × Named × Name)) : Prop :=
  (∀ a ∈ annotations, a.2.1.At I (tokens.take a.1) (tokens.drop a.1)) ∧ annotations.Pairwise fun a b => a.1 ≠ b.1

/-- "If both an identifier and a name annotation are given […] the annotation takes precedence over the identifier as a textual representation of the binding's name." -/
def shownName (id : Option Name) (annotation : Option Name) : Option Name := annotation.or id

/-! ## Custom annotations -/

/-- The known sections, in their order in a module.

    | \production{section} & \Tsec &::=&
-/
inductive Sec where
  | type | import_ | func | table | memory | tag | global_ | export_ | start | elem | datacount | code | data
deriving DecidableEq

/-- The word for a section, where the document has one: `tag` is not in its list.

    | \text{type} \\ &&|&
    | \text{import} \\ &&|&
    | \text{func} \\ &&|&
    | \text{table} \\ &&|&
    | \text{memory} \\ &&|&
    | \text{global} \\ &&|&
    | \text{export} \\ &&|&
    | \text{start} \\ &&|&
    | \text{elem} \\ &&|&
    | \text{code} \\ &&|&
    | \text{data} \\ &&|&
    | \text{datacount} \\
-/
inductive Spec.Tsec : String → Sec → Prop where
  | type : Spec.Tsec "type" .type
  | import_ : Spec.Tsec "import" .import_
  | func : Spec.Tsec "func" .func
  | table : Spec.Tsec "table" .table
  | memory : Spec.Tsec "memory" .memory
  | global_ : Spec.Tsec "global" .global_
  | export_ : Spec.Tsec "export" .export_
  | start : Spec.Tsec "start" .start
  | elem : Spec.Tsec "elem" .elem
  | code : Spec.Tsec "code" .code
  | data : Spec.Tsec "data" .data
  | datacount : Spec.Tsec "datacount" .datacount

/-- Where a custom section goes. `first` and `last` "denote virtual sections before the first and after the last known section". -/
inductive Placement where
  | beforeFirst
  | before (s : Sec)
  | after (s : Sec)
  | afterLast
deriving DecidableEq

/--
    | \production{custom placement} & \Tcustomplace &::=&
    | \text{(}~\text{before}~~\text{first}~\text{)} \\ &&|&
    | \text{(}~\text{before}~~\Tsec~\text{)} \\ &&|&
    | \text{(}~\text{after}~~\Tsec~\text{)} \\ &&|&
    | \text{(}~\text{after}~~\text{last}~\text{)} \\
-/
inductive Spec.Tcustomplace : List String → Placement → Prop where
  | beforeFirst : Spec.Tcustomplace ["(", "before", "first", ")"] .beforeFirst
  | before {t : String} {s : Sec} : Spec.Tsec t s → Spec.Tcustomplace ["(", "before", t, ")"] (.before s)
  | after {t : String} {s : Sec} : Spec.Tsec t s → Spec.Tcustomplace ["(", "after", t, ")"] (.after s)
  | afterLast : Spec.Tcustomplace ["(", "after", "last", ")"] .afterLast

/-- A custom section as an annotation says it. -/
structure CustomSection where
  name : Name
  placement : Placement
  data : List Byte
deriving DecidableEq

/-- The tokens of a custom annotation, whose id is `@custom`. "When the placement directive is omitted, it defaults to `(after last)`."

    | \production{custom annotation} & \Tcustomannot &::=&
    | \text{(@custom}~~\Tstring~~\Tcustomplace^?~~\Tdatastring~~\text{)} \\
-/
inductive Spec.Tcustomannot : List String → CustomSection → Prop where
  | placed {t : String} {nm : Name} {ps ds : List String} {p : Placement} {bs : List Byte} : Lexeme Spec.Tname [t] nm → Spec.Tcustomplace ps p → Spec.Tdatastring ds bs →
      Spec.Tcustomannot (["(@custom", t] ++ ps ++ ds ++ [")"]) ⟨nm, p, bs⟩
  | default {t : String} {nm : Name} {ds : List String} {bs : List Byte} : Lexeme Spec.Tname [t] nm → Spec.Tdatastring ds bs → Spec.Tcustomannot (["(@custom", t] ++ ds ++ [")"]) ⟨nm, .afterLast, bs⟩

/-- "Custom annotations must be placed inside a module definition. They must occur anywhere after the `module` keyword, or if present, after the following module identifier. They must not be
nested into other constructs": between these tokens of a module no bracket is open but the one of the module. -/
def CustomAt (before : List String) : Prop :=
  ∃ head ds, before = head ++ ds ∧ (head = ["(", "module"] ∨ ∃ id nm, head = ["(", "module", id] ∧ Lexeme Spec.Tid [id] nm) ∧ ds.count "(" = ds.count ")" ∧
    ∀ d, d <+: ds → d.count ")" ≤ d.count "("

/-- "That section must exist and be non-empty in the binary encoding of the annotated module." -/
def Placement.MayStand (there : List Sec) : Placement → Prop
  | .before s | .after s => s ∈ there
  | _ => True

/-- What a module's binary encoding consists of: its known sections, those that `@custom` annotations bring, and the name section that its `@name` annotations stand for, whose contents are of the type `N`. -/
inductive Piece (N : Type) where
  | known (s : Sec)
  | custom (c : CustomSection)
  | names (n : N)
deriving DecidableEq

variable {N : Type}

/-- All sections in their order, as they are known. -/
def allSections : List Sec := [.type, .import_, .func, .table, .memory, .tag, .global_, .export_, .start, .elem, .datacount, .code, .data]

/-- The order of the sections of a module that has the known sections `there`, and names that annotations give: "If multiple placement directives appear for the same position, then the sections are all placed there, in order of their
appearance in the text. For this purpose, the position `after` a section is considered different from the position `before` the consecutive section, and the former occurs before the latter." A
section that is not there still has its place among the others, as the document's example has it.

"If a custom section with a specific section id is given as well as annotations representing the same custom section (e.g., `@name` annotations as well as a `@custom` annotation for a `name` section),
then two sections are assumed to be created. Their relative placement will depend on the placement directive given for the `@custom` annotation as well as the implicit placement requirements of the custom section,
which are applied to the other annotation": a name section goes behind the data section. -/
def placed (there : List Sec) (cs : List CustomSection) (names : Option N) : List (Piece N) :=
  let at_ (p : Placement) : List (Piece N) := (cs.filter fun c => c.placement = p).map .custom
  at_ .beforeFirst ++ (allSections.flatMap fun s => at_ (.before s) ++ (if s ∈ there then [.known s] else []) ++ at_ (.after s)) ++ names.toList.map .names ++ at_ .afterLast

/-- Whether a section has names. -/
def Piece.IsNames : Piece N → Prop
  | .custom c => c.name = "name".toList
  | .known _ => False
  | .names _ => True

/-- "The name section should appear only once in a module, and only after the data section": behind it there is no other one, and no known section. -/
def NamesInPlace (ps : List (Piece N)) : Prop := ∀ before p after, ps = before ++ p :: after → p.IsNames → ∀ q ∈ after, ¬q.IsNames ∧ ∀ s, q ≠ .known s

/-- spec 016 FR17: the names that annotations give are in their place, if no `@custom` annotation is for a name section, too. -/
theorem names_in_place {there : List Sec} {cs : List CustomSection} (no : ∀ c ∈ cs, c.name ≠ "name".toList) (names : Option N) : NamesInPlace (placed there cs names) := by
  have quiet {p : Placement} {q : Piece N} (m : q ∈ (cs.filter fun c => c.placement = p).map Piece.custom) : ¬q.IsNames ∧ ∀ s, q ≠ .known s := by
    obtain ⟨c, there, rfl⟩ := List.mem_map.mp m
    exact ⟨no c (List.mem_filter.mp there).1, fun s e => by cases e⟩
  intro before p after e isNames
  unfold placed at e
  -- Nothing in front of the names is one.
  let front : List (Piece N) := (cs.filter fun c => c.placement = .beforeFirst).map Piece.custom ++ (allSections.flatMap fun s =>
    (cs.filter fun c => c.placement = .before s).map Piece.custom ++ (if s ∈ there then [.known s] else []) ++ (cs.filter fun c => c.placement = .after s).map Piece.custom)
  have calm : ∀ q ∈ front, ¬q.IsNames := by
    intro q m
    rcases List.mem_append.mp m with m | m
    · exact (quiet m).1
    · obtain ⟨s, _, m⟩ := List.mem_flatMap.mp m
      rcases List.mem_append.mp m with m | m
      · rcases List.mem_append.mp m with m | m
        · exact (quiet m).1
        · split at m
          · obtain rfl := List.mem_singleton.mp m; exact id
          · cases m
      · exact (quiet m).1
  have e : front ++ (names.toList.map .names ++ (cs.filter fun c => c.placement = .afterLast).map Piece.custom) = before ++ p :: after := by rw [← List.append_assoc]; exact e
  have last : ∀ {before after : List (Piece N)}, names.toList.map .names ++ (cs.filter fun c => c.placement = .afterLast).map Piece.custom = before ++ p :: after → ∀ q ∈ after, ¬q.IsNames ∧ ∀ s, q ≠ .known s := by
    intro before after e q m
    cases names with
    | none =>
      have m : q ∈ (cs.filter fun c => c.placement = .afterLast).map Piece.custom := by
        rw [show (cs.filter fun c => c.placement = .afterLast).map Piece.custom = _ from e]; simp [m]
      exact quiet m
    | some n =>
      cases before with
      | nil => cases e; exact quiet m
      | cons b before =>
        have e : (cs.filter fun c => c.placement = .afterLast).map Piece.custom = before ++ p :: after := by injection e
        exact quiet (by rw [e]; simp [m])
  rcases List.append_eq_append_iff.mp e with ⟨x, _, e₂⟩ | ⟨x, e₁, e₂⟩
  · exact last e₂
  · cases x with
    | nil => exact last (before := []) (by simpa using e₂.symm)
    | cons y x =>
      obtain ⟨rfl, _⟩ : p = y ∧ _ := by simpa using e₂
      exact (calm p (by rw [e₁]; simp) isNames).elim

/-- spec 016 FR17: the document's example, "the following module … will result in the following section ordering". It places sections after `import` and after `data`, which its module does not have. -/
theorem order_of_the_example :
    let c (name : String) (p : Placement) (data : String) : CustomSection := ⟨name.toList, p, data.toUTF8.data.toList⟩
    placed (N := Empty) [.type, .func, .table, .code] (names := none) [c "A" .afterLast "aaa", c "B" (.after .func) "bbb", c "C" (.before .func) "ccc", c "D" .afterLast "ddd", c "E" (.after .import_) "eee",
      c "F" (.before .type) "fff", c "G" (.after .data) "ggg", c "H" (.after .code) "hhh", c "I" (.after .func) "iii", c "J" (.before .func) "jjj", c "K" .beforeFirst "kkk"] =
    [.custom (c "K" .beforeFirst "kkk"), .custom (c "F" (.before .type) "fff"), .known .type, .custom (c "E" (.after .import_) "eee"), .custom (c "C" (.before .func) "ccc"),
      .custom (c "J" (.before .func) "jjj"), .known .func, .custom (c "B" (.after .func) "bbb"), .custom (c "I" (.after .func) "iii"), .known .table, .known .code,
      .custom (c "H" (.after .code) "hhh"), .custom (c "G" (.after .data) "ggg"), .custom (c "A" .afterLast "aaa"), .custom (c "D" .afterLast "ddd")] := by
  intro c
  rfl

end Wasm
