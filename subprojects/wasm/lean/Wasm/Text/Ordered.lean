import Wasm.Text.Back
import Wasm.Text.Listed

/-!
# All declarations of a text are read as the grammar has them

(spec 016 FR2)
-/

namespace Wasm.Text

variable {J : IdCtxt} {s : Scope} {c : Counts} {o : Order} {es : List Entry} {source : List Char}

/-! ## The order of declarations -/

/-- What a declaration makes of the order, if it can stand there. -/
def Order.step (o : Order) : Decl → Option Order
  | .IMPORT .. => if o.defined.isSome then none else some o
  | .START _ => if o.start then none else some { o with start := true }
  | .TAG _ => some { o with defined := o.defined.or (some "tag") }
  | .GLOBAL .. => some { o with defined := o.defined.or (some "global") }
  | .MEMORY _ => some { o with defined := o.defined.or (some "memory") }
  | .TABLE .. => some { o with defined := o.defined.or (some "table") }
  | .FUNC .. => some { o with defined := o.defined.or (some "function") }
  | _ => some o

theorem step_iff {e : Entry} {o' : Order} : Reads (o.next source e) o' ↔ o.step e.decl = some o' := by
  obtain ⟨d, names, fields⟩ := e
  cases d with
  | IMPORT _ _ _ =>
    show Reads (match o.defined with | some what => fail (.importAfter what) source | none => pure o) o' ↔ (if o.defined.isSome then none else some o) = some o'
    cases o.defined with
    | some _ => exact ⟨fun h => absurd h reads_fail, nofun⟩
    | none => exact reads_pure.trans ⟨fun h => congrArg some h, Option.some.inj⟩
  | START _ =>
    show Reads (if o.start then fail .starts source else pure { o with start := true }) o' ↔ (if o.start then none else some { o with start := true }) = some o'
    cases o.start with
    | true => exact ⟨fun h => absurd h reads_fail, nofun⟩
    | false => exact reads_pure.trans ⟨fun h => congrArg some h, Option.some.inj⟩
  | _ => exact reads_pure.trans ⟨fun h => congrArg some h, Option.some.inj⟩

theorem order_iff {o' : Order} : Reads (es.foldlM (fun o e => o.next source e) o) o' ↔ (es.map (·.decl)).foldlM Order.step o = some o' := by
  induction es generalizing o with
  | nil => exact reads_pure.trans ⟨fun h => congrArg some h, Option.some.inj⟩
  | cons e es ih =>
    rw [List.foldlM_cons, reads_bind, List.map_cons, List.foldlM_cons]
    simp only [step_iff, ih]
    cases o.step e.decl with
    | none => exact ⟨fun ⟨_, h, _⟩ => (nomatch h), fun h => (nomatch h)⟩
    | some o₁ => exact ⟨fun ⟨_, h, h'⟩ => (Option.some.inj h) ▸ h', fun h => ⟨o₁, rfl, h⟩⟩

theorem ordered_none : {ds : List Decl} → Spec.importsd ds = [] → Spec.ordered ds = true
  | [], _ => rfl
  | d :: ds, h => by
    have rest : Spec.importsd ds = [] := by cases d <;> simp_all [Spec.importsd]
    have := ordered_none rest
    cases d <;> simp_all [Spec.ordered, Spec.importsd]

/-- Behind a declaration that is neither an import nor a definition the order is that of the others. -/
theorem ordered_other {d : Decl} {ds : List Decl} (h : Spec.ordered (d :: ds) = if Spec.importsd ds = [] then true else Spec.ordered ds) : Spec.ordered (d :: ds) = Spec.ordered ds := by
  rw [h]; by_cases no : Spec.importsd ds = []
  · rw [ite_eq_left no, ordered_none no]
  · rw [ite_eq_right no]

theorem ordered_definition {d : Decl} {ds : List Decl} (h : Spec.ordered (d :: ds) = if Spec.importsd ds = [] then true else false) : Spec.ordered (d :: ds) = true ↔ Spec.importsd ds = [] := by
  rw [h]; by_cases no : Spec.importsd ds = [] <;> simp [no]

/-- Declarations stand in an order that is allowed where no import is behind a definition, and there is one start at the most. -/
theorem order_spec {ds : List Decl} : (ds.foldlM Order.step o).isSome = true ↔ (if o.defined.isSome then Spec.importsd ds = [] else Spec.ordered ds = true) ∧ (Spec.startsd ds).length + o.start.toNat ≤ 1 := by
  induction ds generalizing o with
  | nil => obtain ⟨st, df⟩ := o; cases st <;> cases df <;> simp [Spec.importsd, Spec.startsd, Spec.ordered]
  | cons d ds ih =>
    rw [List.foldlM_cons]
    have none_ := @ordered_none ds
    obtain ⟨st, df⟩ := o
    cases d with
    | IMPORT _ _ _ =>
      have e {a b : Name} {xt : ExternType} : Spec.ordered (.IMPORT a b xt :: ds) = Spec.ordered ds := by simp [Spec.ordered, Spec.importsd]
      cases df <;> simp [Order.step, Spec.importsd, Spec.startsd, e, ih]
    | START x =>
      have e : Spec.ordered (.START x :: ds) = Spec.ordered ds := ordered_other rfl
      cases st with
      | true => simp [Order.step, Spec.startsd]
      | false => cases df <;> simp [Order.step, Spec.importsd, Spec.startsd, e, ih]
    | TYPE rt =>
      have e : Spec.ordered (.TYPE rt :: ds) = Spec.ordered ds := ordered_other rfl
      cases df <;> simp [Order.step, Spec.importsd, Spec.startsd, e, ih]
    | DATA a b =>
      have e : Spec.ordered (.DATA a b :: ds) = Spec.ordered ds := ordered_other rfl
      cases df <;> simp [Order.step, Spec.importsd, Spec.startsd, e, ih]
    | ELEM a b c =>
      have e : Spec.ordered (.ELEM a b c :: ds) = Spec.ordered ds := ordered_other rfl
      cases df <;> simp [Order.step, Spec.importsd, Spec.startsd, e, ih]
    | EXPORT a b =>
      have e : Spec.ordered (.EXPORT a b :: ds) = Spec.ordered ds := ordered_other rfl
      cases df <;> simp [Order.step, Spec.importsd, Spec.startsd, e, ih]
    | TAG a => cases df <;> simp [Order.step, Spec.importsd, Spec.startsd, ordered_definition (d := .TAG a) (ds := ds) rfl, ih]
    | GLOBAL a b => cases df <;> simp [Order.step, Spec.importsd, Spec.startsd, ordered_definition (d := .GLOBAL a b) (ds := ds) rfl, ih]
    | MEMORY a => cases df <;> simp [Order.step, Spec.importsd, Spec.startsd, ordered_definition (d := .MEMORY a) (ds := ds) rfl, ih]
    | TABLE a b => cases df <;> simp [Order.step, Spec.importsd, Spec.startsd, ordered_definition (d := .TABLE a b) (ds := ds) rfl, ih]
    | FUNC a b c => cases df <;> simp [Order.step, Spec.importsd, Spec.startsd, ordered_definition (d := .FUNC a b c) (ds := ds) rfl, ih]

/-! ## All declarations -/

/-- The keyword of a declaration is no bracket, and its nodes are those of a text. -/
def Declaration.Ok (d : Declaration) : Prop := (d.word ≠ "(" ∧ d.word ≠ ")") ∧ OkAll d.nodes

theorem Declaration.Ok.whole {d : Declaration} (ok : d.Ok) : Whole d.words := .inr ⟨d.word :: wordsOf d.nodes, by simp [words_keyword], (balanced_word ok.1).append (balanced_all _ ok.2)⟩

/-- The words of declarations one behind the other. -/
def wordsOfAll (ds : List Declaration) : List String := (ds.map Declaration.words).flatten

theorem entries_all (f : (⟨s, [], []⟩ : Around).Fits J) {ds : List Declaration} (ok : ∀ d ∈ ds, d.Ok) {acc : List Entry} : Reads (allEntries s c o acc ds) es ↔ ∃ fs, es = acc.reverse ++ fs ∧ DeclsAre J s c (wordsOfAll ds) fs ∧ ((fs.map (·.decl)).foldlM Order.step o).isSome = true := by
  induction ds generalizing c o acc with
  | nil =>
    have step : allEntries s c o acc [] = pure acc.reverse := rfl
    rw [step, reads_pure]
    constructor
    · rintro rfl; exact ⟨[], by simp, .nil, rfl⟩
    · rintro ⟨fs, rfl, h, _⟩
      rw [decls_empty f h rfl]; simp
  | cons d ds ih =>
    have step : allEntries s c o acc (d :: ds) = entries s c d >>= fun es => es.foldlM (fun o e => o.next d.source e) o >>= fun o => allEntries s (es.foldl Counts.add c) o (es.reverseAux acc) ds := rfl
    have okd := ok d (List.mem_cons_self ..)
    have ih := fun {c o acc} => ih (c := c) (o := o) (acc := acc) fun d hd => ok d (List.mem_cons_of_mem _ hd)
    have words : wordsOfAll (d :: ds) = d.words ++ wordsOfAll ds := rfl
    rw [step, reads_bind]
    constructor
    · rintro ⟨es₁, h₁, l₁⟩
      obtain ⟨o₁, h₂, l₂⟩ := reads_bind.mp l₁
      obtain ⟨fs, rfl, h₃, h₄⟩ := ih.mp l₂
      refine ⟨es₁ ++ fs, by simp [List.reverseAux_eq], words ▸ .cons ((entries_iff f okd.2).mp h₁) h₃, ?_⟩
      rw [List.map_append, List.foldlM_append, order_iff.mp h₂]; exact h₄
    · rintro ⟨fs, rfl, h, h'⟩
      rw [words] at h
      generalize eu : d.words ++ wordsOfAll ds = us at h
      cases h with
      | nil => cases eu
      | @cons _ us' vs' es₁ fs₁ g h =>
        obtain ⟨rfl, rfl⟩ := whole_cut okd.whole (declIs_whole (f.once .typeidx) g) eu
        rw [List.map_append, List.foldlM_append] at h'
        cases ho : (es₁.map (·.decl)).foldlM Order.step o with
        | none => rw [ho] at h'; cases h'
        | some o₁ =>
          rw [ho] at h'
          exact ⟨es₁, (entries_iff f okd.2).mpr g, reads_bind.mpr ⟨o₁, order_iff.mpr ho, ih.mpr ⟨fs₁, by simp [List.reverseAux_eq], h, h'⟩⟩⟩

/-- Nothing is counted yet. -/
theorem counted_none : Counted {} noNames := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- spec 016 FR2: the declarations of a module are read as the grammar derives them, with the names that each of them adds, and no import stands behind a definition, and no start beside another. -/
theorem declarations_spec (f : (⟨s, [], []⟩ : Around).Fits J) {ds : List Declaration} (ok : ∀ d ∈ ds, d.Ok) {vs : List (Decl × IdCtxt)} :
    Spec.Tdecldots_ J noNames (wordsOfAll ds) vs ∧ Spec.ordered (vs.map (·.1)) = true ∧ (Spec.startsd (vs.map (·.1))).length ≤ 1 ↔ ∃ es, Reads (allEntries s {} {} [] ds) es ∧ vs = es.map Entry.value := by
  have order {es : List Entry} : ((es.map (·.decl)).foldlM Order.step {}).isSome = true ↔ Spec.ordered (es.map (·.decl)) = true ∧ (Spec.startsd (es.map (·.decl))).length ≤ 1 := order_spec (o := {})
  have names (es : List Entry) : (es.map Entry.value).map (·.1) = es.map (·.decl) := by rw [List.map_map]; rfl
  simp only [entries_all f ok, decls_iff f counted_none]
  constructor
  · rintro ⟨⟨es, rfl, h⟩, h₁, h₂⟩
    rw [names] at h₁ h₂
    exact ⟨es, ⟨es, rfl, h, order.mpr ⟨h₁, h₂⟩⟩, rfl⟩
  · rintro ⟨es, ⟨fs, rfl, h, h'⟩, rfl⟩
    refine ⟨⟨_, rfl, h⟩, ?_⟩
    rw [names]; exact order.mp h'

end Wasm.Text
