import Ecma.Meta.Decide
import EcmaEngine.Answers
import EcmaEngine.KeptLines.Whole
import EcmaEngine.KeptLinesAnnexB.Whole
import EcmaEngine.Settled
import EcmaEngine.ShortcutCorrect

/-!
# No run of ES2026 changes what the invariants of the essential internal methods rest on (§6.1.7.3)

`EcmaEngine.Invariants.Setting.kept` for the standard itself: the kernel has looked at every one of its algorithms (`KeptLines`), and at every one of ES2026 with Annex B (`KeptLinesAnnexB`). Nothing
is asked of the parser, so this is about runs of any text that it reads. Only the keys of String objects, arrays and TypedArrays want something of it: `ReadsLiterals`, for the |StringNumericLiteral|
of a key, which `Run.NumericKeysTest` proves.
-/

namespace EcmaEngine.Invariants

open Ecma Ecma.Machine EcmaEngine.ShortcutCorrect EcmaEngine.Additions KernelTest EcmaEngine.Everywhere

/-- No rule of a syntax-directed operation is an algorithm that is only named, or found as an internal method of its object. -/
def namesItself (o : Notation.Sdo) : Bool := all (fun cases => cases.all fun c => !(isOnlyNamed c.alg.id || isOfItsObject c.alg.id)) o.rules && match o.otherwise with
  | some a => !(isOnlyNamed a.id || isOfItsObject a.id)
  | none => true

theorem flows_plain {q : Proc} {es : List Entry} : flows { q with shortcut := none } es = flows q es := rfl

/-- ES2026 as the machine runs it, with its steps alone and the parser that reads the texts. -/
abbrev es2026With (parser : ParserOps) : Machine.Program := (lower Gen.Es2026.program parser).plain

/-- The same with Annex B, which a browser has. -/
abbrev annexBWith (parser : ParserOps) : Machine.Program := (lower Gen.Es2026.AnnexB.program parser).plain

/-- What the kernel finds of a text, whatever the parser. -/
structure IsFit (p : Notation.Program) : Prop where
  algorithms : ∀ {parser : ParserOps} {a : AlgId} {d : Def}, (lower p parser).def? a = some d → KeptLines.isKeeping (a, d) = true
  sdos : all namesItself p.sdos = true
  steps : ∀ parser : ParserOps, (writing ++ keeping).map (lower p parser).def? = (writing ++ keeping).map Es2026.def?
  objects : ∀ parser : ParserOps, (lower p parser).objects.find? n%"ordinary object" = Es2026.objects.find? n%"ordinary object"
  /-- What it has for the decimal digits of a key: the steps, the rules and no early errors (`EcmaEngine.ShortcutCorrect.Keys`). -/
  numbers : ∀ parser : ParserOps, (naming ++ keying ++ pointing).map (lower p parser).def? = (naming ++ keying ++ pointing).map Es2026.def?
  rules : ∀ parser : ParserOps, operations.map (fun op => alternatives.map (rulesAt (lower p parser) op)) = operations.map fun op => alternatives.map (rulesAt Es2026 op)
  early : ∀ parser : ParserOps, Keys.decimals.map ((lower p parser).earlyErrors.find? ·) = Keys.decimals.map fun _ => none
  settled : ∀ parser : ParserOps, isSettled (lower p parser).plain = true
  /-- A Data Block is no Record of another kind. -/
  blocks : ∀ parser : ParserOps, (lower p parser).schemas.find? n%"Data Block" = none
  /-- Its tables give no object a field of a Property Descriptor. -/
  tables : ∀ parser : ParserOps, tablesSpare (lower p parser).plain = true

section
variable {p : Notation.Program} (fit : IsFit p) {parser : ParserOps}
include fit

/-- Without its shortcuts, an algorithm of the text is as the check asks for it. -/
theorem IsFit.plain_checked {a : AlgId} {q : Proc} (h : (lower p parser).plain.def? a = some (.proc q)) : isChecked a q = true := by
  rw [def?_plain] at h
  cases hd : (lower p parser).def? a with
  | none => rw [hd] at h; cases h
  | some d =>
    rw [hd] at h
    cases d with
    | host => cases h
    | proc q' =>
      cases h
      exact fit.algorithms (d := .proc q') hd

end

section
variable {p : Notation.Program} (fit : IsFit p) {parser : ParserOps}
include fit

theorem IsFit.rules_named : NamesItsRules (lower p parser).plain := by
  intro op table n r n' ht hr
  have ht : (p.sdos.mapWith fun _ o => Lower.lowerSdo p.productions o).find? op = some table := ht
  rw [find?_mapWith] at ht
  obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.1 ht
  have hn := Lines.find?_all fit.sdos ho
  unfold namesItself at hn
  rw [Bool.and_eq_true] at hn
  rcases findRule_isRule hr with ⟨alt, rs, hrs, hm⟩ | ho'
  · have hrs : (o.rules.mapWith (Lower.rulesFor p.productions)).find? alt = some rs := hrs
    rw [find?_mapWith] at hrs
    obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.1 hrs
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hm
    have := List.all_eq_true.1 (Lines.find?_all (p := fun cases => cases.all fun c => !(isOnlyNamed c.alg.id || isOfItsObject c.alg.id)) hn.1 hcs) c hc
    simpa using this
  · have ho' : o.otherwise.map (fun a => ({ optionals := [], proc := a.id, kids := [] } : Rule)) = some r := ho'
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 ho'
    have := hn.2
    rw [ha] at this
    simpa using this

/-- It has the steps that are looked at one by one. -/
theorem IsFit.has_keeping : HasKeeping (lower p parser).plain where
  steps a ha := by rw [def?_plain, List.map_inj_left.1 (fit.steps parser) a ha]
  objects := fit.objects parser
  blocks := fit.blocks parser

omit fit in
theorem has_no_shortcuts : HasNoShortcuts (lower p parser).plain := by
  intro a q h
  rw [def?_plain] at h
  cases hd : (lower p parser).def? a with
  | none => rw [hd] at h; cases h
  | some d => rw [hd] at h; cases d <;> cases h; rfl

theorem IsFit.checked : Checked (lower p parser).plain where
  ids a q h := by
    have := fit.plain_checked h
    unfold isChecked at this
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at this
    exact Nat.eq_of_beq_eq_true this.1.1.1
  spares a q h := by
    have := fit.plain_checked h
    unfold isChecked at this
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at this
    exact this.1.1.2
  exact_ a q hw h := by
    have := fit.plain_checked h
    unfold isChecked at this
    rw [Bool.and_eq_true, Bool.and_eq_true, hw] at this
    exact this.1.2
  methods ms h m g hm hg := by
    have h : (lower p parser).objects.find? n%"ordinary object" = some ms := h
    rw [fit.objects parser] at h
    have all : ((Es2026.objects.find? n%"ordinary object").getD []).all (fun p => !(Nat.beq p.1 n%"DefineOwnProperty" || Nat.beq p.1 n%"PreventExtensions") || !getsForeign p.2) = true := by rfl
    rw [h] at all
    have := List.all_eq_true.1 all _ (mem_of_find? hg)
    rcases hm with rfl | rfl <;> exact (Bool.not_eq_true' _).mp this
  tables := fit.tables parser
  flows a q h hb := by
    have := fit.plain_checked h
    unfold isChecked at this
    rw [Bool.and_eq_true, hb, Bool.false_or] at this
    exact this.2
  rules := fit.rules_named
  gives g hg := by
    have has := fit.has_keeping (parser := parser)
    simp only [givers, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, has.def? (by decide) rfl⟩
  named g hg := by
    have has := fit.has_keeping (parser := parser)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact ⟨_, _, has.def? (by decide) rfl, rfl⟩
    · exact ⟨_, _, has.def? (by decide) rfl, rfl⟩
    · exact ⟨_, _, has.def? (by decide) rfl, rfl⟩
    · exact ⟨_, _, has.def? (by decide) rfl, rfl⟩
  quick := by
    have hq := (fit.has_keeping (parser := parser)).def? (a := n%"MakeBasicObject") (by decide) rfl
    have throws : ¬Throws (lower p parser).plain n%"MakeBasicObject" := by
      rintro ⟨q, h, ht⟩
      rw [hq] at h; cases h; cases ht
    exact ⟨throws, fun pc p i h => everyLine_at (t := fun _ i => isOwn i) (n := 0) (by rfl) (fetch_line hq h)⟩

/-- A text that the kernel has looked at is a program of which everything holds that the proof asks for, for every parser, for every model of its values, and for every host that does nothing to
objects that the invariants forbid. -/
theorem IsFit.setting {M : Ecma.Model} {H : HostOps M} (ha : Additions.Answers M) (hh : HostKeeps (lower p parser).plain H) : Setting M (lower p parser).plain H where
  answers := ha
  host := hh
  checked := fit.checked
  plain := has_no_shortcuts
  has := fit.has_keeping

omit fit in
theorem rulesAt_plain {P : Machine.Program} {op alt : Name} : rulesAt P.plain op alt = rulesAt P op alt := rfl

/-- What it has for the digits of a key. -/
theorem IsFit.has_keys : Keys.HasKeys (lower p parser).plain := by
  have steps {a : AlgId} (ha : a ∈ naming ++ keying ++ pointing) : (lower p parser).plain.def? a = (Es2026.def? a).map Def.plain := by rw [def?_plain, List.map_inj_left.1 (fit.numbers parser) a ha]
  refine ⟨fun a ha => steps ?_, ⟨fun a ha => steps ?_, fun op ho alt ha => ?_⟩, fun a ha => steps ?_, fun a ha => List.map_inj_left.1 (fit.early parser) a ha⟩
  · simp only [List.mem_append]; exact .inl (.inr ha)
  · simp only [List.mem_append]; exact .inl (.inl ha)
  · exact rulesAt_plain.trans (List.map_inj_left.1 (List.map_inj_left.1 (fit.rules parser) op ho) alt ha)
  · simp only [List.mem_append]; exact .inr ha

/-- And which Number a key is can be told by its text alone. -/
theorem IsFit.reads_numbers (reads : ReadsLiterals (lower p parser).plain) : ReadsNumbers (lower p parser).plain := Invariants.reads_numbers (fit.settled parser) reads fit.has_keys.points

/-- Every String object tells the truth, in a model that has room for the texts of indices. -/
theorem IsFit.string_object {M : Ecma.Model} (reads : ReadsLiterals (lower p parser).plain) (bits : 64 ≤ M.limits.bigIntBits) (room : 21 ≤ M.limits.stringLength) {σ : M.Store} {o : Ref} (h : IsStringObject σ o)
    {conv : Key M.toSorts → LanguageValue M.toSorts → Bool} : IsFaithful (lower p parser).plain conv σ o := h.faithful (fit.reads_numbers reads) (reads_indices reads fit.has_keys bits room)

/-- And so does every TypedArray that is complete, but for one on a SharedArrayBuffer that can grow. -/
theorem IsFit.typed_array {M : Ecma.Model} (reads : ReadsLiterals (lower p parser).plain) (bits : 64 ≤ M.limits.bigIntBits) (room : 21 ≤ M.limits.stringLength) {σ : M.Store} {o : Ref}
    (h : IsTypedArray (lower p parser).plain σ o) {conv : Key M.toSorts → LanguageValue M.toSorts → Bool} : IsFaithful (lower p parser).plain conv σ o := h.faithful (fit.reads_numbers reads) (reads_indices reads fit.has_keys bits room)

/-- And so does every array. -/
theorem IsFit.array {M : Ecma.Model} (reads : ReadsLiterals (lower p parser).plain) (bits : 64 ≤ M.limits.bigIntBits) {σ : M.Store} {o : Ref} (h : IsArray σ o) : IsFaithful (lower p parser).plain lengthAsNumber σ o :=
  h.faithful (fit.reads_numbers reads) bits

end

set_option maxRecDepth 100000 in
/-- ES2026 is such a text. -/
theorem the_standard_is_fit : IsFit Gen.Es2026.program where
  algorithms := KeptLines.algorithms_keep
  sdos := by decide +kernel
  steps _ := by kernel_computes
  objects _ := by kernel_computes
  numbers _ := by kernel_computes
  rules _ := by kernel_computes
  early _ := by kernel_computes
  settled _ := by kernel_computes
  blocks _ := by kernel_computes
  tables _ := by kernel_computes

set_option maxRecDepth 100000 in
/-- And so is ES2026 with Annex B. -/
theorem annexB_is_fit : IsFit Gen.Es2026.AnnexB.program where
  algorithms := KeptLinesAnnexB.algorithms_keep
  sdos := by decide +kernel
  steps _ := by kernel_computes
  objects _ := by kernel_computes
  numbers _ := by kernel_computes
  rules _ := by kernel_computes
  early _ := by kernel_computes
  settled _ := by kernel_computes
  blocks _ := by kernel_computes
  tables _ := by kernel_computes

theorem the_standard {M : Ecma.Model} {H : HostOps M} (ha : Additions.Answers M) (parser : ParserOps) (hh : HostKeeps (es2026With parser) H) : Setting M (es2026With parser) H := the_standard_is_fit.setting ha hh

theorem with_annexB {M : Ecma.Model} {H : HostOps M} (ha : Additions.Answers M) (parser : ParserOps) (hh : HostKeeps (annexBWith parser) H) : Setting M (annexBWith parser) H := annexB_is_fit.setting ha hh

/-! ## Nothing of that is assumed in vain -/

section
variable {p : Profile} {answers : EcmaEngine.Answers} {σ : Store}

/-- An answer, if there is one, changes nothing that is there. -/
def OnlyAdds (p : Profile) (answers : EcmaEngine.Answers) (σ : Store) (x : Option (Except Name (Val sorts × Store))) : Prop := ∀ v τ, x = some (.ok (v, τ)) → Grows (M := withAnswers p answers) σ τ

theorem isoDate_adds (day : Int) : OnlyAdds p answers σ (some (.ok (Calendars.isoDate σ day))) := by
  unfold Calendars.isoDate
  split
  rintro v τ e
  cases e
  exact alloc_keeps (M := withAnswers p answers) rfl

theorem calendarDate_adds (calendar : List Nat) (C : Calendars.Rule) (day : Int) : OnlyAdds p answers σ (some (.ok (Calendars.calendarDate calendar C day σ))) := by
  rintro v τ e
  cases e
  exact (alloc_keeps (M := withAnswers p answers) (k := n%"Year-Week Record") rfl).trans (alloc_keeps (M := withAnswers p answers) rfl)

/-- What the exact model answers about calendars changes nothing that is there. -/
theorem calendars_add (what : Name) (args : List (Val sorts)) : OnlyAdds p answers σ (Calendars.answer what args σ) := by
  have same {v : Val sorts} : OnlyAdds p answers σ (some (.ok (v, σ))) := fun _ _ e => by cases e; exact .refl _
  have no : OnlyAdds p answers σ none := fun _ _ e => by cases e
  unfold Calendars.answer
  split
  · split
    · exact no
    · (repeat' split) <;> first
        | exact no
        | exact isoDate_adds _
        | exact calendarDate_adds _ _ _
        | exact same
  · exact no

/-- spec 010 FR12: the exact model with its answers about calendars, and with others that change nothing that is there. -/
theorem exact_answers (h : ∀ what args σ, OnlyAdds p answers σ (answers what args σ)) : Additions.Answers (withAnswers p answers) := by
  intro what args σ v τ e
  have h₁ := h what args σ
  change (match answers what args σ with | some answer => some answer | none => Calendars.answer what args σ) = some (.ok (v, τ)) at e
  revert e h₁
  cases answers what args σ with
  | some x => exact fun h₁ e => h₁ v τ e
  | none => exact fun _ e => calendars_add what args v τ e

end

/-- A host that answers with values, and leaves the store alone. -/
theorem keeps_of_same {M : Ecma.Model} {H : HostOps M} (value : ∀ {a args k σ h v σ' h'}, H.op a args k σ h = .value v σ' h' → σ' = σ) (call : ∀ {a args k σ h b bs σ' h'}, H.op a args k σ h ≠ .call b bs σ' h')
    (choice : ∀ {a args k σ h answer}, H.op a args k σ h ≠ .choose answer) {P : Machine.Program} : HostKeeps P H where
  value h := by obtain rfl := value h; exact .refl _
  call h := absurd h call
  choice h _ := absurd h choice
  spares := ⟨fun h => by obtain rfl := value h; exact ⟨.refl _, spares_written.refl _⟩, fun h => absurd h call, fun h _ => absurd h choice⟩

/-- The host of these tests does. -/
theorem host_keeps {P : Machine.Program} : HostKeeps P host := by
  refine keeps_of_same (fun {a args k σ h v σ' h'} e => ?_) (fun {a args k σ h b bs σ' h'} e => ?_) fun {a args k σ h answer} e => ?_
  all_goals
    change (match Nat.beq a n%"HostRequiresGlobalObject" || Nat.beq a n%"HostRequiresGlobalThis" with
      | true => HostAnswer.value (.bool false) σ h
      | false => match Nat.beq a n%"HostDefineGlobalProperties" with
        | true => .value (.enum n%"unused") σ h
        | false => match Nat.beq a n%"HostResizeArrayBuffer" with
          | true => .value (.completion n%"normal" (.enum n%"unhandled") (.enum n%"empty")) σ h
          | false => .stop (.unsupported a)) = _ at e
    split at e
    · cases e <;> rfl
    · split at e
      · cases e <;> rfl
      · split at e <;> cases e <;> rfl

/-- spec 010 FR12 (§6.1.7.3): **whatever a program does, no object changes in what the invariants of the essential internal methods rest on** (`Stays`), from any time that control passes on to any
later one. That is so for ES2026 (`the_standard_is_fit`) and for it with Annex B (`annexB_is_fit`), for every parser, for the exact model, for every host that changes nothing of that itself, and for
what an implementation answers, when it changes nothing that is there. -/
theorem objects_stay {text : Notation.Program} (fit : IsFit text) (parser : ParserOps) {p : Profile} {answers : EcmaEngine.Answers} {H : HostOps (withAnswers p answers)}
    (ha : ∀ what args σ, OnlyAdds p answers σ (answers what args σ)) (hh : HostKeeps (lower text parser).plain H) {main : AlgId}
    {args : List (Value (withAnswers p answers))} {h : H.State} {c₀ c c' d d' : Config (withAnswers p answers) H} {cs ds : List H.Choice} {x y : Option H.Choice}
    (hs : start (lower text parser).plain H main args h = .ok c₀) (hn : (isOnlyNamed main || isOfItsObject main) = false) (hc : Reaches (lower text parser).plain H c₀ cs c) (hx : Step (lower text parser).plain H c x c')
    (hh₁ : Hands c c') (hd : Reaches (lower text parser).plain H c' ds d) (hy : Step (lower text parser).plain H d y d') (hh₂ : Hands d d') : Stays (lower text parser).plain c'.store d'.store :=
  (fit.setting (exact_answers ha) hh).keeps_objects hs hn hc hx hh₁ hd hy hh₂

/-- spec 005 FR13: another text is not fit as it is: in the one with the texts after ES2026 the steps that are looked at one by one would have to be looked at again. A text without algorithms isn't
either. -/
theorem no_text_is_not_fit : ¬IsFit {} := fun h => by
  have := List.map_inj_left.1 (h.steps KernelTest.parser) n%"OrdinaryGet" (by decide)
  cases this

/-! ## What is refused -/

/-- An algorithm with these steps. -/
def withSteps (id : AlgId) (size : Nat) (code : List Instr) : Proc := { id, params := [.required], size, code := ⟨code.map fun i => ⟨0, i⟩⟩ }

/-- spec 005 FR13: an algorithm that makes an object extensible again, one that gives an object that it gets another prototype, and one that puts a property on it. The check accepts none of them, but
accepts the same writes to an object that the algorithm has just made. Nor may one make an object one that can't be extended by itself: OrdinaryPreventExtensions does so, of a TypedArray only when its
length is fixed (§10.4.5.1). -/
theorem refuses_other_writes :
    flows (withSteps n%"Opens" 1 [.setField (.var 0) n%"Extensible" (.lit (.bool true))]) [] = false ∧
    flows (withSteps n%"Moves" 1 [.setField (.var 0) n%"Prototype" (.lit .null)]) [] = false ∧
    flows (withSteps n%"Adds" 1 [.act .createDataProperty [.lit (.string u%"a"), .var 0, .var 0]]) [] = false ∧
    flows (withSteps n%"Removes" 1 [.act .removeOwnProperty [.lit (.string u%"a"), .var 0]]) [] = false ∧
    flows (withSteps n%"Renames" 1 [.act .setFieldNamed [.var 0, .lit (.enum n%"Extensible"), .lit (.bool true)]]) [] = false ∧
    flows (withSteps n%"Makes" 2 [.call 1 (.alg n%"MakeBasicObject") [.var 0], .setField (.var 1) n%"Prototype" (.lit .null), .ret (.var 1)]) [⟨1, 2, 1, .new⟩] = true ∧
    flows (withSteps n%"Closes" 1 [.setField (.var 0) n%"Extensible" (.lit (.bool false))]) [] = false := by decide +kernel

/-- spec 005 FR13: an object that an algorithm has made is its own only until another one runs, for that can have been given it. -/
theorem refuses_writes_after_a_call :
    flows (withSteps n%"Makes" 3 [.call 1 (.alg n%"MakeBasicObject") [.var 0], .call 2 (.alg n%"Call") [.var 0, .var 1], .setField (.var 1) n%"Prototype" (.lit .null)]) [⟨1, 2, 1, .new⟩] = false ∧
    flows (withSteps n%"Makes" 3 [.call 1 (.alg n%"MakeBasicObject") [.var 0], .call 2 (.alg n%"Call") [.var 0, .var 1], .setField (.var 1) n%"Prototype" (.lit .null)]) [⟨1, 1, 1, .new⟩] = false := by
  decide +kernel

/-- spec 005 FR13 (§10.4.5, §25.1): an algorithm that gives an object that it gets another buffer, another length or other bytes, and one that defines a property on an object of which it isn't known
that it is no TypedArray. Known is it of the one that the internal method of an array gets. -/
theorem refuses_writes_to_typed_arrays :
    flows (withSteps n%"Seats" 1 [.setField (.var 0) n%"ViewedArrayBuffer" (.lit .null)]) [] = false ∧
    flows (withSteps n%"Shortens" 1 [.setField (.var 0) n%"ArrayLength" (.lit (.math 0 1))]) [] = false ∧
    flows (withSteps n%"Detaches" 1 [.setField (.var 0) n%"ArrayBufferData" (.lit .null)]) [] = false ∧
    flows (withSteps n%"Defines" 2 [.call 1 (.alg n%"OrdinaryDefineOwnProperty") [.var 0, .var 0, .var 0]]) [] = false ∧
    flows (withSteps n%"Defines" 2 [.call 1 (.alg n%"OrdinaryDefineOwnProperty") [.var 0, .var 0, .var 0]]) [⟨0, 0, 0, .foreign⟩] = false ∧
    flows (withSteps n%"Array exotic object.[[DefineOwnProperty]]" 2 [.call 1 (.alg n%"OrdinaryDefineOwnProperty") [.var 0, .var 0, .var 0]]) [⟨0, 0, 0, .foreign⟩] = true := by decide +kernel

/-- spec 005 FR13 (§23.2.5.1): a new TypedArray gets its buffer from the activation that has the object alone. Refused is one that gives it to an object that it gets from anybody, and one that hands
its object on to another one before the line up to which it has it alone. -/
theorem refuses_buffers_from_others :
    minds (withSteps n%"Seats" 1 [.setField (.var 0) n%"ViewedArrayBuffer" (.lit .null)]) = false ∧
    minds (withSteps n%"InitializeTypedArrayFromList" 2 [.call 1 (.alg n%"AllocateTypedArrayBuffer") [.var 0]]) = false ∧
    minds (withSteps n%"InitializeTypedArrayFromList" 2 [.eval 1 (.lit .null), .call 1 (.alg n%"AllocateTypedArrayBuffer") [.var 0]]) = true := by decide +kernel

/-- spec 005 FR13: an operation that relies on its callers can't be called with anything. -/
theorem refuses_what_an_operation_does_not_allow :
    flows (withSteps n%"Asks" 1 [.call 0 (.alg n%"ValidateAndApplyPropertyDescriptor") [.var 0, .var 0, .var 0, .var 0, .var 0]]) [] = false ∧
    flows (withSteps n%"Asks" 1 [.call 0 (.alg n%"ValidateAndApplyPropertyDescriptor") [.lit .undefined, .var 0, .var 0, .var 0, .var 0]]) [] = true ∧
    flows (withSteps n%"Fills" 1 [.call 0 (.alg n%"CompletePropertyDescriptor") [.var 0]]) [] = false := by decide +kernel

/-- spec 005 FR13 (§10.1.3, §10.1.6): OrdinaryDefineOwnProperty changes whatever object it gets, so only a step that names it can call it: no value stands for it, and no slot of an object. The
[[DefineOwnProperty]] of ordinary objects is found as that internal method of an object, and neither as another one nor as a value. -/
theorem refuses_other_ways {M : Ecma.Model} (E : Env M) (σ : M.Store) (args : List (Value M)) (o : Ref) :
    resolve E σ .value (.alg n%"OrdinaryDefineOwnProperty" :: args) = .error (.stuck n%"OrdinaryDefineOwnProperty") ∧
    resolve E σ .value (.alg n%"ordinary object.[[DefineOwnProperty]]" :: args) = .error (.stuck n%"ordinary object.[[DefineOwnProperty]]") ∧
    (M.field σ o n%"Get" = .alg n%"ordinary object.[[DefineOwnProperty]]" →
      resolve E σ (.internalMethod n%"Get") (.obj o :: args) = .error (.stuck n%"ordinary object.[[DefineOwnProperty]]")) ∧
    (M.field σ o n%"DefineOwnProperty" = .alg n%"ordinary object.[[DefineOwnProperty]]" →
      resolve E σ (.internalMethod n%"DefineOwnProperty") (.obj o :: args) = .ok ⟨n%"ordinary object.[[DefineOwnProperty]]", .obj o :: args, false⟩) := by
  refine ⟨rfl, rfl, fun h => ?_, fun h => ?_⟩ <;> (unfold resolve internalMethodOf; simp only [h]; rfl)

end EcmaEngine.Invariants
