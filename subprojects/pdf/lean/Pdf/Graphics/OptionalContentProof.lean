import Pdf.Graphics.OptionalContent

/-!
# Proofs over optional content (ISO 32000-2 Clause 8.11)

Universal laws directly over `expression`, `isVisible`, `applied`, `switched`, `switchedByUser`,
`counting`, `primaryOf`, and `Occasion.name` in `Pdf.Graphics.OptionalContent`, holding for every PDF file
(`place : Place`), every group state (`isOn : Group → Bool` or `GroupStates`), and every recursion
depth (`depth : Nat`).
-/

namespace Pdf.OptionalContent

/-! ## Helper lemmas for lists and `lookup` -/

private theorem all_id_eq_not_any_not (xs : List Bool) : xs.all id = !xs.any (!·) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [ih]

private theorem any_id_eq_not_all_not (xs : List Bool) : xs.any id = !xs.all (!·) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [ih]

private theorem not_all_id_eq_any_not (xs : List Bool) : (!xs.all id) = xs.any (!·) := by
  rw [all_id_eq_not_any_not, Bool.not_not]

private theorem not_any_id_eq_all_not (xs : List Bool) : (!xs.any id) = xs.all (!·) := by
  rw [any_id_eq_not_all_not, Bool.not_not]

private theorem all_id_perm {xs ys : List Bool} (h : xs.Perm ys) : xs.all id = ys.all id := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y zs => cases x <;> cases y <;> simp
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem any_id_perm {xs ys : List Bool} (h : xs.Perm ys) : xs.any id = ys.any id := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y zs => cases x <;> cases y <;> simp
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem any_not_eq_any_map_not (xs : List Bool) : xs.any (!·) = (xs.map (!·)).any id := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.any_cons, id, ih]

private theorem all_not_eq_all_map_not (xs : List Bool) : xs.all (!·) = (xs.map (!·)).all id := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.all_cons, id, ih]

private theorem lookup_map_pair {α β : Type} [BEq α] [LawfulBEq α] (f : α → β) :
    ∀ (xs : List α) (k : α), (xs.map fun x => (x, f x)).lookup k = if xs.contains k then some (f k) else none
  | [], _ => rfl
  | x :: xs, k => by
    simp only [List.map_cons, List.lookup_cons, List.contains_cons]
    by_cases h : k == x
    · have hkx : k = x := beq_iff_eq.mp h
      subst hkx
      simp
    · have h' : (k == x) = false := Bool.eq_false_iff.mpr h
      simp [h', lookup_map_pair f xs k]

private theorem lookup_map_keyed {α β γ : Type} [BEq α] [LawfulBEq α] (f : α → β → γ) :
    ∀ (xs : List (α × β)) (k : α),
      (xs.map fun x => match x with | (a, b) => (a, f a b)).lookup k = (xs.lookup k).map (f k)
  | [], _ => rfl
  | (x, y) :: xs, k => by
    simp only [List.map_cons, List.lookup_cons]
    by_cases h : k == x
    · have hkx : k = x := beq_iff_eq.mp h
      subst hkx
      simp
    · have h' : (k == x) = false := Bool.eq_false_iff.mpr h
      simp [h', lookup_map_keyed f xs k]

private inductive Rel2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : Rel2 R [] []
  | cons {x : α} {y : β} {xs : List α} {ys : List β} : R x y → Rel2 R xs ys → Rel2 R (x :: xs) (y :: ys)

private theorem mapM_except_ok {α β ε : Type} {f : α → Except ε β} :
    ∀ {xs : List α} {ys : List β}, Rel2 (fun x y => f x = .ok y) xs ys →
      xs.mapM f = .ok ys
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons hxy hrest => by
    have ih := mapM_except_ok hrest
    simp [List.mapM_cons, hxy, ih, bind, Except.bind, pure, Except.pure]

private theorem mapM_except_ok_to_rel2 {α β ε : Type} {f : α → Except ε β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = .ok ys →
      Rel2 (fun x y => f x = .ok y) xs ys
  | [], ys, h => by
    simp [List.mapM_nil, pure, Except.pure] at h
    subst h
    exact .nil
  | x :: xs, ys, h => by
    simp only [List.mapM_cons] at h
    cases hx : f x with
    | error e => simp [hx, bind, Except.bind] at h
    | ok y =>
      cases hxs : xs.mapM f with
      | error e => simp [hx, hxs, bind, Except.bind] at h
      | ok ys' =>
        simp [hx, hxs, bind, Except.bind, pure, Except.pure] at h
        subst h
        exact .cons hx (mapM_except_ok_to_rel2 hxs)

private theorem rel2_perm_left {α β : Type} {R : α → β → Prop} {xs xs' : List α} {ys : List β}
    (hp : xs.Perm xs') (hr : Rel2 R xs ys) :
    ∃ ys', ys.Perm ys' ∧ Rel2 R xs' ys' := by
  induction hp generalizing ys with
  | nil =>
    cases hr
    exact ⟨[], .nil, .nil⟩
  | cons x _ ih =>
    cases hr with
    | cons hxy hrest =>
      obtain ⟨ys', hp', hr'⟩ := ih hrest
      exact ⟨_ :: ys', .cons _ hp', .cons hxy hr'⟩
  | swap x₁ x₂ _ =>
    cases hr with
    | cons h₁ hrest =>
      cases hrest with
      | cons h₂ htail =>
        exact ⟨_ :: _ :: _, .swap _ _ _, .cons h₂ (.cons h₁ htail)⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨ys₁, hp₁, hr₁⟩ := ih₁ hr
    obtain ⟨ys₂, hp₂, hr₂⟩ := ih₂ hr₁
    exact ⟨ys₂, hp₁.trans hp₂, hr₂⟩

private theorem mapM_except_perm {α β ε : Type} {f : α → Except ε β} {xs xs' : List α} {ys : List β}
    (hp : xs.Perm xs') (h : xs.mapM f = .ok ys) :
    ∃ ys', xs'.mapM f = .ok ys' ∧ ys.Perm ys' := by
  obtain ⟨ys', hp', hr'⟩ := rel2_perm_left hp (mapM_except_ok_to_rel2 h)
  exact ⟨ys', mapM_except_ok hr', hp'⟩

/-! ## Visibility expressions (`expression`) -/

theorem expression_fuel_zero (place : Place) (isOn : Group → Bool) (object : Object) :
    expression place isOn 0 object = .error (.limit "visibility expressions in each other") := rfl

theorem expression_group {place : Place} {isOn : Group → Bool} {depth : Nat} {object : Object}
    {entries : Dictionary} {group : Group}
    (isDict : place.follow object = .dictionary entries)
    (hasId : place.identifier? object = some group) :
    expression place isOn (depth + 1) object = .ok (isOn group) := by
  simp [expression, isDict, hasId, pure, Except.pure]

theorem expression_not {place : Place} {isOn : Group → Bool} {depth : Nat} {object operator operand : Object} {b : Bool}
    (is : place.follow object = .array [operator, operand]) (named : place.follow operator = .name "Not")
    (own : expression place isOn depth operand = .ok b) : expression place isOn (depth + 1) object = .ok !b := by
  simp [expression, is, named, own, List.mapM_cons, List.mapM_nil, bind, Except.bind, pure, Except.pure]

theorem expression_and {place : Place} {isOn : Group → Bool} {depth : Nat}
    {object operator : Object} {operands : List Object} {values : List Bool}
    (is : place.follow object = .array (operator :: operands))
    (named : place.follow operator = .name "And")
    (nonempty : values ≠ [])
    (eval : operands.mapM (expression place isOn depth) = .ok values) :
    expression place isOn (depth + 1) object = .ok (values.all id) := by
  cases values with
  | nil => exact absurd rfl nonempty
  | cons v vs =>
    simp [expression, is, named, eval, bind, Except.bind, pure, Except.pure]

theorem expression_or {place : Place} {isOn : Group → Bool} {depth : Nat}
    {object operator : Object} {operands : List Object} {values : List Bool}
    (is : place.follow object = .array (operator :: operands))
    (named : place.follow operator = .name "Or")
    (nonempty : values ≠ [])
    (eval : operands.mapM (expression place isOn depth) = .ok values) :
    expression place isOn (depth + 1) object = .ok (values.any id) := by
  cases values with
  | nil => exact absurd rfl nonempty
  | cons v vs =>
    simp [expression, is, named, eval, bind, Except.bind, pure, Except.pure]

theorem expression_not_not {place : Place} {isOn : Group → Bool} {depth : Nat}
    {outer opOuter inner opInner operand : Object} {b : Bool}
    (isOuter : place.follow outer = .array [opOuter, inner])
    (namedOuter : place.follow opOuter = .name "Not")
    (isInner : place.follow inner = .array [opInner, operand])
    (namedInner : place.follow opInner = .name "Not")
    (own : expression place isOn depth operand = .ok b) :
    expression place isOn (depth + 2) outer = .ok b := by
  have hInner : expression place isOn (depth + 1) inner = .ok !b :=
    expression_not isInner namedInner own
  have hOuter : expression place isOn (depth + 2) outer = .ok !(!b) :=
    expression_not isOuter namedOuter hInner
  simpa using hOuter

theorem expression_and_perm {place : Place} {isOn : Group → Bool} {depth : Nat}
    {obj₁ op₁ obj₂ op₂ : Object} {operands₁ operands₂ : List Object} {values : List Bool}
    (is₁ : place.follow obj₁ = .array (op₁ :: operands₁))
    (named₁ : place.follow op₁ = .name "And")
    (is₂ : place.follow obj₂ = .array (op₂ :: operands₂))
    (named₂ : place.follow op₂ = .name "And")
    (perm : operands₁.Perm operands₂)
    (nonempty : values ≠ [])
    (eval₁ : operands₁.mapM (expression place isOn depth) = .ok values) :
    expression place isOn (depth + 1) obj₁ = expression place isOn (depth + 1) obj₂ := by
  obtain ⟨values₂, eval₂, vperm⟩ := mapM_except_perm perm eval₁
  have ne₂ : values₂ ≠ [] := by
    intro h
    subst h
    exact nonempty (List.Perm.eq_nil vperm)
  rw [expression_and is₁ named₁ nonempty eval₁, expression_and is₂ named₂ ne₂ eval₂, all_id_perm vperm]

theorem expression_or_perm {place : Place} {isOn : Group → Bool} {depth : Nat}
    {obj₁ op₁ obj₂ op₂ : Object} {operands₁ operands₂ : List Object} {values : List Bool}
    (is₁ : place.follow obj₁ = .array (op₁ :: operands₁))
    (named₁ : place.follow op₁ = .name "Or")
    (is₂ : place.follow obj₂ = .array (op₂ :: operands₂))
    (named₂ : place.follow op₂ = .name "Or")
    (perm : operands₁.Perm operands₂)
    (nonempty : values ≠ [])
    (eval₁ : operands₁.mapM (expression place isOn depth) = .ok values) :
    expression place isOn (depth + 1) obj₁ = expression place isOn (depth + 1) obj₂ := by
  obtain ⟨values₂, eval₂, vperm⟩ := mapM_except_perm perm eval₁
  have ne₂ : values₂ ≠ [] := by
    intro h
    subst h
    exact nonempty (List.Perm.eq_nil vperm)
  rw [expression_or is₁ named₁ nonempty eval₁, expression_or is₂ named₂ ne₂ eval₂, any_id_perm vperm]

theorem expression_and_comm {place : Place} {isOn : Group → Bool} {depth : Nat}
    {obj₁ op₁ obj₂ op₂ a b : Object} {va vb : Bool}
    (is₁ : place.follow obj₁ = .array [op₁, a, b])
    (named₁ : place.follow op₁ = .name "And")
    (is₂ : place.follow obj₂ = .array [op₂, b, a])
    (named₂ : place.follow op₂ = .name "And")
    (evalA : expression place isOn depth a = .ok va)
    (evalB : expression place isOn depth b = .ok vb) :
    expression place isOn (depth + 1) obj₁ = expression place isOn (depth + 1) obj₂ := by
  have eval₁ : [a, b].mapM (expression place isOn depth) = .ok [va, vb] :=
    mapM_except_ok (.cons evalA (.cons evalB .nil))
  exact expression_and_perm is₁ named₁ is₂ named₂ (.swap b a []) (by simp) eval₁

theorem expression_or_comm {place : Place} {isOn : Group → Bool} {depth : Nat}
    {obj₁ op₁ obj₂ op₂ a b : Object} {va vb : Bool}
    (is₁ : place.follow obj₁ = .array [op₁, a, b])
    (named₁ : place.follow op₁ = .name "Or")
    (is₂ : place.follow obj₂ = .array [op₂, b, a])
    (named₂ : place.follow op₂ = .name "Or")
    (evalA : expression place isOn depth a = .ok va)
    (evalB : expression place isOn depth b = .ok vb) :
    expression place isOn (depth + 1) obj₁ = expression place isOn (depth + 1) obj₂ := by
  have eval₁ : [a, b].mapM (expression place isOn depth) = .ok [va, vb] :=
    mapM_except_ok (.cons evalA (.cons evalB .nil))
  exact expression_or_perm is₁ named₁ is₂ named₂ (.swap b a []) (by simp) eval₁

/-- spec 070 FR12: `Not` of an `And` is the `Or` of each one's `Not`, for a list of any length whose parts have an answer. -/
theorem expression_not_and_eq_or_not_list {place : Place} {isOn : Group → Bool} {depth : Nat}
    {notAnd notOp andObj andOp orNot orOp : Object}
    {operands negOperands : List Object} {values : List Bool}
    (isNotAnd : place.follow notAnd = .array [notOp, andObj])
    (namedNot : place.follow notOp = .name "Not")
    (isAnd : place.follow andObj = .array (andOp :: operands))
    (namedAnd : place.follow andOp = .name "And")
    (isOrNot : place.follow orNot = .array (orOp :: negOperands))
    (namedOr : place.follow orOp = .name "Or")
    (nonempty : values ≠ [])
    (evalOperands : operands.mapM (expression place isOn depth) = .ok values)
    (evalNeg : negOperands.mapM (expression place isOn (depth + 1)) = .ok (values.map (!·))) :
    expression place isOn (depth + 2) notAnd = expression place isOn (depth + 2) orNot := by
  have hAnd : expression place isOn (depth + 1) andObj = .ok (values.all id) :=
    expression_and isAnd namedAnd nonempty evalOperands
  have hLHS : expression place isOn (depth + 2) notAnd = .ok !(values.all id) :=
    expression_not isNotAnd namedNot hAnd
  have neNeg : values.map (!·) ≠ [] := by simpa using nonempty
  have hRHS : expression place isOn (depth + 2) orNot = .ok ((values.map (!·)).any id) :=
    expression_or isOrNot namedOr neNeg evalNeg
  rw [hLHS, hRHS, not_all_id_eq_any_not, any_not_eq_any_map_not]

/-- spec 070 FR12: `Not` of an `Or` is the `And` of each one's `Not`, for a list of any length whose parts have an answer. -/
theorem expression_not_or_eq_and_not_list {place : Place} {isOn : Group → Bool} {depth : Nat}
    {notOr notOp orObj orOp andNot andOp : Object}
    {operands negOperands : List Object} {values : List Bool}
    (isNotOr : place.follow notOr = .array [notOp, orObj])
    (namedNot : place.follow notOp = .name "Not")
    (isOr : place.follow orObj = .array (orOp :: operands))
    (namedOr : place.follow orOp = .name "Or")
    (isAndNot : place.follow andNot = .array (andOp :: negOperands))
    (namedAnd : place.follow andOp = .name "And")
    (nonempty : values ≠ [])
    (evalOperands : operands.mapM (expression place isOn depth) = .ok values)
    (evalNeg : negOperands.mapM (expression place isOn (depth + 1)) = .ok (values.map (!·))) :
    expression place isOn (depth + 2) notOr = expression place isOn (depth + 2) andNot := by
  have hOr : expression place isOn (depth + 1) orObj = .ok (values.any id) :=
    expression_or isOr namedOr nonempty evalOperands
  have hLHS : expression place isOn (depth + 2) notOr = .ok !(values.any id) :=
    expression_not isNotOr namedNot hOr
  have neNeg : values.map (!·) ≠ [] := by simpa using nonempty
  have hRHS : expression place isOn (depth + 2) andNot = .ok ((values.map (!·)).all id) :=
    expression_and isAndNot namedAnd neNeg evalNeg
  rw [hLHS, hRHS, not_any_id_eq_all_not, all_not_eq_all_map_not]

theorem expression_not_and_eq_or_not {place : Place} {isOn : Group → Bool} {depth : Nat}
    {notAnd notOp andObj andOp orNot orOp notA notAOp notB notBOp a b : Object} {va vb : Bool}
    (isNotAnd : place.follow notAnd = .array [notOp, andObj])
    (namedNot : place.follow notOp = .name "Not")
    (isAnd : place.follow andObj = .array [andOp, a, b])
    (namedAnd : place.follow andOp = .name "And")
    (isOrNot : place.follow orNot = .array [orOp, notA, notB])
    (namedOr : place.follow orOp = .name "Or")
    (isNotA : place.follow notA = .array [notAOp, a])
    (namedNotA : place.follow notAOp = .name "Not")
    (isNotB : place.follow notB = .array [notBOp, b])
    (namedNotB : place.follow notBOp = .name "Not")
    (evalA : expression place isOn depth a = .ok va)
    (evalB : expression place isOn depth b = .ok vb) :
    expression place isOn (depth + 2) notAnd = expression place isOn (depth + 2) orNot := by
  have hOps : [a, b].mapM (expression place isOn depth) = .ok [va, vb] :=
    mapM_except_ok (.cons evalA (.cons evalB .nil))
  have hNeg : [notA, notB].mapM (expression place isOn (depth + 1)) = .ok [!va, !vb] :=
    mapM_except_ok (.cons (expression_not isNotA namedNotA evalA)
      (.cons (expression_not isNotB namedNotB evalB) .nil))
  exact expression_not_and_eq_or_not_list isNotAnd namedNot isAnd namedAnd isOrNot namedOr
    (by simp) hOps hNeg

theorem expression_not_or_eq_and_not {place : Place} {isOn : Group → Bool} {depth : Nat}
    {notOr notOp orObj orOp andNot andOp notA notAOp notB notBOp a b : Object} {va vb : Bool}
    (isNotOr : place.follow notOr = .array [notOp, orObj])
    (namedNot : place.follow notOp = .name "Not")
    (isOr : place.follow orObj = .array [orOp, a, b])
    (namedOr : place.follow orOp = .name "Or")
    (isAndNot : place.follow andNot = .array [andOp, notA, notB])
    (namedAnd : place.follow andOp = .name "And")
    (isNotA : place.follow notA = .array [notAOp, a])
    (namedNotA : place.follow notAOp = .name "Not")
    (isNotB : place.follow notB = .array [notBOp, b])
    (namedNotB : place.follow notBOp = .name "Not")
    (evalA : expression place isOn depth a = .ok va)
    (evalB : expression place isOn depth b = .ok vb) :
    expression place isOn (depth + 2) notOr = expression place isOn (depth + 2) andNot := by
  have hOps : [a, b].mapM (expression place isOn depth) = .ok [va, vb] :=
    mapM_except_ok (.cons evalA (.cons evalB .nil))
  have hNeg : [notA, notB].mapM (expression place isOn (depth + 1)) = .ok [!va, !vb] :=
    mapM_except_ok (.cons (expression_not isNotA namedNotA evalA)
      (.cons (expression_not isNotB namedNotB evalB) .nil))
  exact expression_not_or_eq_and_not_list isNotOr namedNot isOr namedOr isAndNot namedAnd
    (by simp) hOps hNeg

/-! ## Membership dictionary visibility (`isVisible`) -/

private theorem map_isOn_filter_counts (counts : Group → Bool) (states : GroupStates) (own : List Group) :
    (own.filter counts).map (fun group => !counts group || (states.lookup group).getD true) =
      (own.filter counts).map (fun group => (states.lookup group).getD true) := by
  apply List.map_congr_left
  intro g hg
  have hc : counts g = true := (List.mem_filter.mp hg).2
  simp [hc]

private theorem isEmpty_map_eq_false {α β : Type} {f : α → β} {xs : List α} (h : xs ≠ []) :
    (xs.map f).isEmpty = false := by
  cases xs with
  | nil => exact absurd rfl h
  | cons _ _ => rfl

/-- spec 070 FR12: an expression loses nothing where all of its groups count (8.11.2.3). -/
theorem counting_all {place : Place} {counts : Group → Bool} (all' : ∀ group, counts group = true) :
    ∀ (depth : Nat) (object : Object) (left : Option Object), counting place counts depth object = .ok left →
      left.isSome = true
  | 0, _, _, h => by simp [counting] at h
  | depth + 1, object, left, h => by
    unfold counting at h
    split at h
    · rename_i operator operands _
      by_cases none' : operands.isEmpty = true
      · simp only [none', ite_true, pure, Except.pure, Except.ok.injEq] at h
        simp [← h]
      · simp only [none', Bool.false_eq_true, ite_false, bind, Except.bind] at h
        split at h
        · cases h
        · rename_i found own
          simp only [pure, Except.pure, Except.ok.injEq] at h
          cases operands with
          | nil => exact absurd rfl none'
          | cons first rest =>
            have some' : found ≠ [] := by
              rw [List.filterMapM_cons] at own
              simp only [bind, Except.bind] at own
              split at own
              · cases own
              · rename_i one is
                have := counting_all all' depth first one is
                obtain ⟨value, rfl⟩ := Option.isSome_iff_exists.mp this
                simp only at own
                split at own
                · cases own
                · simp only [pure, Except.pure, Except.ok.injEq] at own
                  rw [← own]
                  simp
            simp [← h, some']
    · split at h
      · simp only [all', ite_true, pure, Except.pure, Except.ok.injEq] at h
        simp [← h]
      · simp only [pure, Except.pure, Except.ok.injEq] at h
        simp [← h]
    · simp only [pure, Except.pure, Except.ok.injEq] at h
      simp [← h]

/-- spec 070 FR12: the expression of a membership dictionary is that of the groups that count, and without any of them all is seen. -/
theorem isVisible_ocmd_ve {place : Place} {properties configuration : Dictionary} {states : GroupStates}
    {object veObject : Object} {limits : Limits}
    (isOcmd : (place.find? (place.follow object).entries "Type").map place.follow = some (.name "OCMD"))
    (hasVe : Gen.OptionalContentMembership.get place (place.follow object).entries
      Gen.OptionalContentMembership.VE = some veObject) :
    let counts := countsIn place properties configuration
    let isOn (group : Group) : Bool := !counts group || (states.lookup group).getD true
    isVisible place properties configuration states object limits = (counting place counts limits.depth veObject).bind fun
      | some left => expression place isOn limits.depth left
      | none => .ok true := by
  unfold isVisible
  simp only [isOcmd, hasVe]
  rfl

theorem isVisible_ocmd_no_ve_empty {place : Place} {properties configuration : Dictionary} {states : GroupStates}
    {object : Object} {limits : Limits}
    (isOcmd : (place.find? (place.follow object).entries "Type").map place.follow = some (.name "OCMD"))
    (noVe : Gen.OptionalContentMembership.get place (place.follow object).entries
      Gen.OptionalContentMembership.VE = none)
    (hEmpty :
      let counts := countsIn place properties configuration
      let own := match (place.find? (place.follow object).entries "OCGs").map place.follow with
        | some (.dictionary _) => ((place.find? (place.follow object).entries "OCGs").bind place.identifier?).toList
        | obj => groups place obj
      own.filter counts = []) :
    isVisible place properties configuration states object limits = .ok true := by
  let counts := countsIn place properties configuration
  let isOn (group : Group) : Bool := !counts group || (states.lookup group).getD true
  let own := match (place.find? (place.follow object).entries "OCGs").map place.follow with
    | some (.dictionary _) => ((place.find? (place.follow object).entries "OCGs").bind place.identifier?).toList
    | obj => groups place obj
  have hf : own.filter counts = [] := hEmpty
  have hstep : isVisible place properties configuration states object limits =
      if ((own.filter counts).map isOn).isEmpty then .ok true
      else match names place (Gen.OptionalContentMembership.get place (place.follow object).entries
        Gen.OptionalContentMembership.P) with
        | ["AllOn"] => .ok (((own.filter counts).map isOn).all id)
        | ["AnyOff"] => .ok (((own.filter counts).map isOn).any (!·))
        | ["AllOff"] => .ok (((own.filter counts).map isOn).all (!·))
        | _ => .ok (((own.filter counts).map isOn).any id) := by
    unfold isVisible
    simp only [isOcmd, noVe, pure, Except.pure]
    rfl
  rw [hstep, hf]
  rfl

private theorem isVisible_ocmd_no_ve_match {place : Place} {properties configuration : Dictionary} {states : GroupStates}
    {object : Object} {limits : Limits}
    (isOcmd : (place.find? (place.follow object).entries "Type").map place.follow = some (.name "OCMD"))
    (noVe : Gen.OptionalContentMembership.get place (place.follow object).entries
      Gen.OptionalContentMembership.VE = none)
    (hNonempty :
      let counts := countsIn place properties configuration
      let own := match (place.find? (place.follow object).entries "OCGs").map place.follow with
        | some (.dictionary _) => ((place.find? (place.follow object).entries "OCGs").bind place.identifier?).toList
        | obj => groups place obj
      own.filter counts ≠ []) :
    let counts := countsIn place properties configuration
    let own := match (place.find? (place.follow object).entries "OCGs").map place.follow with
      | some (.dictionary _) => ((place.find? (place.follow object).entries "OCGs").bind place.identifier?).toList
      | obj => groups place obj
    let countedStates := (own.filter counts).map fun group => (states.lookup group).getD true
    isVisible place properties configuration states object limits =
      match names place (Gen.OptionalContentMembership.get place (place.follow object).entries
        Gen.OptionalContentMembership.P) with
      | ["AllOn"] => .ok (countedStates.all id)
      | ["AnyOff"] => .ok (countedStates.any (!·))
      | ["AllOff"] => .ok (countedStates.all (!·))
      | _ => .ok (countedStates.any id) := by
  let counts := countsIn place properties configuration
  let isOn (group : Group) : Bool := !counts group || (states.lookup group).getD true
  let own := match (place.find? (place.follow object).entries "OCGs").map place.follow with
    | some (.dictionary _) => ((place.find? (place.follow object).entries "OCGs").bind place.identifier?).toList
    | obj => groups place obj
  have hne : own.filter counts ≠ [] := hNonempty
  have hstep : isVisible place properties configuration states object limits =
      if ((own.filter counts).map isOn).isEmpty then .ok true
      else match names place (Gen.OptionalContentMembership.get place (place.follow object).entries
        Gen.OptionalContentMembership.P) with
        | ["AllOn"] => .ok (((own.filter counts).map isOn).all id)
        | ["AnyOff"] => .ok (((own.filter counts).map isOn).any (!·))
        | ["AllOff"] => .ok (((own.filter counts).map isOn).all (!·))
        | _ => .ok (((own.filter counts).map isOn).any id) := by
    unfold isVisible
    simp only [isOcmd, noVe, pure, Except.pure]
    rfl
  rw [hstep]
  have hmap : (own.filter counts).map isOn = (own.filter counts).map (fun group => (states.lookup group).getD true) :=
    map_isOn_filter_counts counts states own
  rw [hmap, isEmpty_map_eq_false hne]
  rfl

theorem isVisible_ocmd_no_ve_allOn {place : Place} {properties configuration : Dictionary} {states : GroupStates}
    {object : Object} {limits : Limits}
    (isOcmd : (place.find? (place.follow object).entries "Type").map place.follow = some (.name "OCMD"))
    (noVe : Gen.OptionalContentMembership.get place (place.follow object).entries
      Gen.OptionalContentMembership.VE = none)
    (policy : names place (Gen.OptionalContentMembership.get place (place.follow object).entries
      Gen.OptionalContentMembership.P) = ["AllOn"])
    (hNonempty :
      let counts := countsIn place properties configuration
      let own := match (place.find? (place.follow object).entries "OCGs").map place.follow with
        | some (.dictionary _) => ((place.find? (place.follow object).entries "OCGs").bind place.identifier?).toList
        | obj => groups place obj
      own.filter counts ≠ []) :
    let counts := countsIn place properties configuration
    let own := match (place.find? (place.follow object).entries "OCGs").map place.follow with
      | some (.dictionary _) => ((place.find? (place.follow object).entries "OCGs").bind place.identifier?).toList
      | obj => groups place obj
    isVisible place properties configuration states object limits =
      .ok (((own.filter counts).map fun group => (states.lookup group).getD true).all id) := by
  have h := isVisible_ocmd_no_ve_match (states := states) (limits := limits) isOcmd noVe hNonempty
  dsimp only at h ⊢
  simp only [h, policy]

theorem isVisible_ocmd_no_ve_anyOff {place : Place} {properties configuration : Dictionary} {states : GroupStates}
    {object : Object} {limits : Limits}
    (isOcmd : (place.find? (place.follow object).entries "Type").map place.follow = some (.name "OCMD"))
    (noVe : Gen.OptionalContentMembership.get place (place.follow object).entries
      Gen.OptionalContentMembership.VE = none)
    (policy : names place (Gen.OptionalContentMembership.get place (place.follow object).entries
      Gen.OptionalContentMembership.P) = ["AnyOff"])
    (hNonempty :
      let counts := countsIn place properties configuration
      let own := match (place.find? (place.follow object).entries "OCGs").map place.follow with
        | some (.dictionary _) => ((place.find? (place.follow object).entries "OCGs").bind place.identifier?).toList
        | obj => groups place obj
      own.filter counts ≠ []) :
    let counts := countsIn place properties configuration
    let own := match (place.find? (place.follow object).entries "OCGs").map place.follow with
      | some (.dictionary _) => ((place.find? (place.follow object).entries "OCGs").bind place.identifier?).toList
      | obj => groups place obj
    isVisible place properties configuration states object limits =
      .ok (((own.filter counts).map fun group => (states.lookup group).getD true).any (!·)) := by
  have h := isVisible_ocmd_no_ve_match (states := states) (limits := limits) isOcmd noVe hNonempty
  dsimp only at h ⊢
  simp only [h, policy]

theorem isVisible_ocmd_no_ve_allOff {place : Place} {properties configuration : Dictionary} {states : GroupStates}
    {object : Object} {limits : Limits}
    (isOcmd : (place.find? (place.follow object).entries "Type").map place.follow = some (.name "OCMD"))
    (noVe : Gen.OptionalContentMembership.get place (place.follow object).entries
      Gen.OptionalContentMembership.VE = none)
    (policy : names place (Gen.OptionalContentMembership.get place (place.follow object).entries
      Gen.OptionalContentMembership.P) = ["AllOff"])
    (hNonempty :
      let counts := countsIn place properties configuration
      let own := match (place.find? (place.follow object).entries "OCGs").map place.follow with
        | some (.dictionary _) => ((place.find? (place.follow object).entries "OCGs").bind place.identifier?).toList
        | obj => groups place obj
      own.filter counts ≠ []) :
    let counts := countsIn place properties configuration
    let own := match (place.find? (place.follow object).entries "OCGs").map place.follow with
      | some (.dictionary _) => ((place.find? (place.follow object).entries "OCGs").bind place.identifier?).toList
      | obj => groups place obj
    isVisible place properties configuration states object limits =
      .ok (((own.filter counts).map fun group => (states.lookup group).getD true).all (!·)) := by
  have h := isVisible_ocmd_no_ve_match (states := states) (limits := limits) isOcmd noVe hNonempty
  dsimp only at h ⊢
  simp only [h, policy]

theorem isVisible_ocmd_no_ve_default {place : Place} {properties configuration : Dictionary} {states : GroupStates}
    {object : Object} {limits : Limits}
    (isOcmd : (place.find? (place.follow object).entries "Type").map place.follow = some (.name "OCMD"))
    (noVe : Gen.OptionalContentMembership.get place (place.follow object).entries
      Gen.OptionalContentMembership.VE = none)
    (notAllOn : names place (Gen.OptionalContentMembership.get place (place.follow object).entries
      Gen.OptionalContentMembership.P) ≠ ["AllOn"])
    (notAnyOff : names place (Gen.OptionalContentMembership.get place (place.follow object).entries
      Gen.OptionalContentMembership.P) ≠ ["AnyOff"])
    (notAllOff : names place (Gen.OptionalContentMembership.get place (place.follow object).entries
      Gen.OptionalContentMembership.P) ≠ ["AllOff"])
    (hNonempty :
      let counts := countsIn place properties configuration
      let own := match (place.find? (place.follow object).entries "OCGs").map place.follow with
        | some (.dictionary _) => ((place.find? (place.follow object).entries "OCGs").bind place.identifier?).toList
        | obj => groups place obj
      own.filter counts ≠ []) :
    let counts := countsIn place properties configuration
    let own := match (place.find? (place.follow object).entries "OCGs").map place.follow with
      | some (.dictionary _) => ((place.find? (place.follow object).entries "OCGs").bind place.identifier?).toList
      | obj => groups place obj
    isVisible place properties configuration states object limits =
      .ok (((own.filter counts).map fun group => (states.lookup group).getD true).any id) := by
  have h := isVisible_ocmd_no_ve_match (states := states) (limits := limits) isOcmd noVe hNonempty
  dsimp only at h ⊢
  rw [h]
  split
  · next heq => exact absurd heq notAllOn
  · next heq => exact absurd heq notAnyOff
  · next heq => exact absurd heq notAllOff
  · rfl

theorem isVisible_ocmd_no_ve_anyOn {place : Place} {properties configuration : Dictionary} {states : GroupStates}
    {object : Object} {limits : Limits}
    (isOcmd : (place.find? (place.follow object).entries "Type").map place.follow = some (.name "OCMD"))
    (noVe : Gen.OptionalContentMembership.get place (place.follow object).entries
      Gen.OptionalContentMembership.VE = none)
    (policy : names place (Gen.OptionalContentMembership.get place (place.follow object).entries
      Gen.OptionalContentMembership.P) = ["AnyOn"])
    (hNonempty :
      let counts := countsIn place properties configuration
      let own := match (place.find? (place.follow object).entries "OCGs").map place.follow with
        | some (.dictionary _) => ((place.find? (place.follow object).entries "OCGs").bind place.identifier?).toList
        | obj => groups place obj
      own.filter counts ≠ []) :
    let counts := countsIn place properties configuration
    let own := match (place.find? (place.follow object).entries "OCGs").map place.follow with
      | some (.dictionary _) => ((place.find? (place.follow object).entries "OCGs").bind place.identifier?).toList
      | obj => groups place obj
    isVisible place properties configuration states object limits =
      .ok (((own.filter counts).map fun group => (states.lookup group).getD true).any id) :=
  isVisible_ocmd_no_ve_default isOcmd noVe (by simp [policy]) (by simp [policy]) (by simp [policy]) hNonempty

theorem isVisible_ocmd_allOn_dual_anyOff {place : Place} {properties configuration : Dictionary} {states : GroupStates}
    {o₁ o₂ : Object} {limits : Limits}
    (isOcmd₁ : (place.find? (place.follow o₁).entries "Type").map place.follow = some (.name "OCMD"))
    (noVe₁ : Gen.OptionalContentMembership.get place (place.follow o₁).entries
      Gen.OptionalContentMembership.VE = none)
    (policy₁ : names place (Gen.OptionalContentMembership.get place (place.follow o₁).entries
      Gen.OptionalContentMembership.P) = ["AllOn"])
    (isOcmd₂ : (place.find? (place.follow o₂).entries "Type").map place.follow = some (.name "OCMD"))
    (noVe₂ : Gen.OptionalContentMembership.get place (place.follow o₂).entries
      Gen.OptionalContentMembership.VE = none)
    (policy₂ : names place (Gen.OptionalContentMembership.get place (place.follow o₂).entries
      Gen.OptionalContentMembership.P) = ["AnyOff"])
    (sameOcgs : place.find? (place.follow o₁).entries "OCGs" = place.find? (place.follow o₂).entries "OCGs")
    (hNonempty :
      let counts := countsIn place properties configuration
      let own := match (place.find? (place.follow o₁).entries "OCGs").map place.follow with
        | some (.dictionary _) => ((place.find? (place.follow o₁).entries "OCGs").bind place.identifier?).toList
        | obj => groups place obj
      own.filter counts ≠ []) :
    isVisible place properties configuration states o₁ limits =
      (isVisible place properties configuration states o₂ limits).map (!·) := by
  have hNonempty₂ :
      let counts := countsIn place properties configuration
      let own := match (place.find? (place.follow o₂).entries "OCGs").map place.follow with
        | some (.dictionary _) => ((place.find? (place.follow o₂).entries "OCGs").bind place.identifier?).toList
        | obj => groups place obj
      own.filter counts ≠ [] := by
    simpa [sameOcgs] using hNonempty
  have h₁ := isVisible_ocmd_no_ve_allOn (states := states) (limits := limits) isOcmd₁ noVe₁ policy₁ hNonempty
  have h₂ := isVisible_ocmd_no_ve_anyOff (states := states) (limits := limits) isOcmd₂ noVe₂ policy₂ hNonempty₂
  dsimp only at h₁ h₂
  rw [h₁, h₂]
  simp only [sameOcgs, Except.map, all_id_eq_not_any_not]

theorem isVisible_ocmd_anyOn_dual_allOff {place : Place} {properties configuration : Dictionary} {states : GroupStates}
    {o₁ o₂ : Object} {limits : Limits}
    (isOcmd₁ : (place.find? (place.follow o₁).entries "Type").map place.follow = some (.name "OCMD"))
    (noVe₁ : Gen.OptionalContentMembership.get place (place.follow o₁).entries
      Gen.OptionalContentMembership.VE = none)
    (notAllOn₁ : names place (Gen.OptionalContentMembership.get place (place.follow o₁).entries
      Gen.OptionalContentMembership.P) ≠ ["AllOn"])
    (notAnyOff₁ : names place (Gen.OptionalContentMembership.get place (place.follow o₁).entries
      Gen.OptionalContentMembership.P) ≠ ["AnyOff"])
    (notAllOff₁ : names place (Gen.OptionalContentMembership.get place (place.follow o₁).entries
      Gen.OptionalContentMembership.P) ≠ ["AllOff"])
    (isOcmd₂ : (place.find? (place.follow o₂).entries "Type").map place.follow = some (.name "OCMD"))
    (noVe₂ : Gen.OptionalContentMembership.get place (place.follow o₂).entries
      Gen.OptionalContentMembership.VE = none)
    (policy₂ : names place (Gen.OptionalContentMembership.get place (place.follow o₂).entries
      Gen.OptionalContentMembership.P) = ["AllOff"])
    (sameOcgs : place.find? (place.follow o₁).entries "OCGs" = place.find? (place.follow o₂).entries "OCGs")
    (hNonempty :
      let counts := countsIn place properties configuration
      let own := match (place.find? (place.follow o₁).entries "OCGs").map place.follow with
        | some (.dictionary _) => ((place.find? (place.follow o₁).entries "OCGs").bind place.identifier?).toList
        | obj => groups place obj
      own.filter counts ≠ []) :
    isVisible place properties configuration states o₁ limits =
      (isVisible place properties configuration states o₂ limits).map (!·) := by
  have hNonempty₂ :
      let counts := countsIn place properties configuration
      let own := match (place.find? (place.follow o₂).entries "OCGs").map place.follow with
        | some (.dictionary _) => ((place.find? (place.follow o₂).entries "OCGs").bind place.identifier?).toList
        | obj => groups place obj
      own.filter counts ≠ [] := by
    simpa [sameOcgs] using hNonempty
  have h₁ := isVisible_ocmd_no_ve_default (states := states) (limits := limits) isOcmd₁ noVe₁ notAllOn₁ notAnyOff₁ notAllOff₁ hNonempty
  have h₂ := isVisible_ocmd_no_ve_allOff (states := states) (limits := limits) isOcmd₂ noVe₂ policy₂ hNonempty₂
  dsimp only at h₁ h₂
  rw [h₁, h₂]
  simp only [sameOcgs, Except.map, any_id_eq_not_all_not]

/-! ## Configuration application (`applied`) -/

theorem applied_groups_eq_all (place : Place) (properties configuration : Dictionary) (before : GroupStates) :
    (applied place properties configuration before).map Prod.fst = all place properties := by
  simp [applied, Function.comp_def]

theorem applied_lookup_not_in_all {place : Place} {properties configuration : Dictionary}
    {before : GroupStates} {group : Group}
    (hNotIn : group ∉ all place properties) :
    (applied place properties configuration before).lookup group = none := by
  unfold applied
  rw [lookup_map_pair]
  simp [hNotIn]

theorem applied_lookup_on {place : Place} {properties configuration : Dictionary}
    {before : GroupStates} {group : Group}
    (hInAll : group ∈ all place properties)
    (hOn : group ∈ groups place (setting? place properties configuration Gen.OptionalContentConfiguration.ON)) :
    (applied place properties configuration before).lookup group = some true := by
  unfold applied
  rw [lookup_map_pair]
  simp [hInAll, hOn]

theorem applied_lookup_off {place : Place} {properties configuration : Dictionary}
    {before : GroupStates} {group : Group}
    (hInAll : group ∈ all place properties)
    (hNotOn : group ∉ groups place (setting? place properties configuration Gen.OptionalContentConfiguration.ON))
    (hOff : group ∈ groups place (setting? place properties configuration Gen.OptionalContentConfiguration.OFF)) :
    (applied place properties configuration before).lookup group = some false := by
  unfold applied
  rw [lookup_map_pair]
  simp [hInAll, hNotOn, hOff]

theorem applied_lookup_other_base_off {place : Place} {properties configuration : Dictionary}
    {before : GroupStates} {group : Group}
    (hInAll : group ∈ all place properties)
    (hNotOn : group ∉ groups place (setting? place properties configuration Gen.OptionalContentConfiguration.ON))
    (hNotOff : group ∉ groups place (setting? place properties configuration Gen.OptionalContentConfiguration.OFF))
    (hBase : (names place (setting? place properties configuration Gen.OptionalContentConfiguration.BaseState)).headD "ON" = "OFF") :
    (applied place properties configuration before).lookup group = some false := by
  unfold applied
  rw [lookup_map_pair]
  simp [hInAll, hNotOn, hNotOff, -List.headD_eq_head?_getD, hBase]

theorem applied_lookup_other_base_unchanged {place : Place} {properties configuration : Dictionary}
    {before : GroupStates} {group : Group}
    (hInAll : group ∈ all place properties)
    (hNotOn : group ∉ groups place (setting? place properties configuration Gen.OptionalContentConfiguration.ON))
    (hNotOff : group ∉ groups place (setting? place properties configuration Gen.OptionalContentConfiguration.OFF))
    (hBase : (names place (setting? place properties configuration Gen.OptionalContentConfiguration.BaseState)).headD "ON" = "Unchanged") :
    (applied place properties configuration before).lookup group = some ((before.lookup group).getD true) := by
  unfold applied
  rw [lookup_map_pair]
  simp [hInAll, hNotOn, hNotOff, -List.headD_eq_head?_getD, hBase]

theorem applied_lookup_other_base_on {place : Place} {properties configuration : Dictionary}
    {before : GroupStates} {group : Group}
    (hInAll : group ∈ all place properties)
    (hNotOn : group ∉ groups place (setting? place properties configuration Gen.OptionalContentConfiguration.ON))
    (hNotOff : group ∉ groups place (setting? place properties configuration Gen.OptionalContentConfiguration.OFF))
    (hNotOffBase : (names place (setting? place properties configuration Gen.OptionalContentConfiguration.BaseState)).headD "ON" ≠ "OFF")
    (hNotUnchanged : (names place (setting? place properties configuration Gen.OptionalContentConfiguration.BaseState)).headD "ON" ≠ "Unchanged") :
    (applied place properties configuration before).lookup group = some true := by
  unfold applied
  rw [lookup_map_pair]
  simp [hInAll, hNotOn, hNotOff, -List.headD_eq_head?_getD, hNotOffBase, hNotUnchanged]

theorem applied_mem_on {place : Place} {properties configuration : Dictionary}
    {before : GroupStates} {group : Group}
    (hInAll : group ∈ all place properties)
    (hOn : group ∈ groups place (setting? place properties configuration Gen.OptionalContentConfiguration.ON)) :
    (group, true) ∈ applied place properties configuration before := by
  unfold applied
  exact List.mem_map.mpr ⟨group, hInAll, by simp [hOn]⟩

theorem applied_mem_off {place : Place} {properties configuration : Dictionary}
    {before : GroupStates} {group : Group}
    (hInAll : group ∈ all place properties)
    (hNotOn : group ∉ groups place (setting? place properties configuration Gen.OptionalContentConfiguration.ON))
    (hOff : group ∈ groups place (setting? place properties configuration Gen.OptionalContentConfiguration.OFF)) :
    (group, false) ∈ applied place properties configuration before := by
  unfold applied
  exact List.mem_map.mpr ⟨group, hInAll, by simp [hNotOn, hOff]⟩

theorem applied_mem_other {place : Place} {properties configuration : Dictionary}
    {before : GroupStates} {group : Group}
    (hInAll : group ∈ all place properties)
    (hNotOn : group ∉ groups place (setting? place properties configuration Gen.OptionalContentConfiguration.ON))
    (hNotOff : group ∉ groups place (setting? place properties configuration Gen.OptionalContentConfiguration.OFF)) :
    let base := (names place (setting? place properties configuration Gen.OptionalContentConfiguration.BaseState)).headD "ON"
    (group, if base == "OFF" then false else if base == "Unchanged" then (before.lookup group).getD true else true) ∈
      applied place properties configuration before := by
  unfold applied
  exact List.mem_map.mpr ⟨group, hInAll, by simp [hNotOn, hNotOff]⟩

/-! ## Interactive switching and radio-button groups (`switched`, `switchedByUser`) -/

private theorem mem_rb_others_iff {place : Place} {properties configuration : Dictionary}
    {group one : Group} {isOn : Bool} :
    let lists := match (setting? place properties configuration Gen.OptionalContentConfiguration.RBGroups).map place.follow with
      | some (.array items) => items.map fun item => groups place (some item)
      | _ => []
    let others := if isOn then (lists.filter (·.contains group)).flatten.filter (· != group) else []
    others.contains one = true ↔
      isOn = true ∧ one ≠ group ∧ ∃ rb ∈ lists, group ∈ rb ∧ one ∈ rb := by
  cases isOn
  · simp
  · simp only [↓reduceIte, List.contains_iff_mem, List.mem_filter, List.mem_flatten, bne_iff_ne, true_and]
    constructor
    · rintro ⟨⟨rb, ⟨hrb, hgroup⟩, hone⟩, hne⟩
      exact ⟨hne, rb, hrb, hgroup, hone⟩
    · rintro ⟨hne, rb, hrb, hgroup, hone⟩
      exact ⟨⟨rb, ⟨hrb, hgroup⟩, hone⟩, hne⟩

private theorem switched_lookup_eq (place : Place) (properties configuration : Dictionary)
    (group one : Group) (isOn : Bool) (before : GroupStates) :
    let lists := match (setting? place properties configuration Gen.OptionalContentConfiguration.RBGroups).map place.follow with
      | some (.array items) => items.map fun item => groups place (some item)
      | _ => []
    let others := if isOn then (lists.filter (·.contains group)).flatten.filter (· != group) else []
    (switched place properties configuration group isOn before).lookup one =
      (before.lookup one).map fun was => if one == group then isOn else if others.contains one then false else was := by
  unfold switched
  let lists : List (List Group) :=
    match (setting? place properties configuration Gen.OptionalContentConfiguration.RBGroups).map place.follow with
    | some (.array items) => items.map fun item => groups place (some item)
    | _ => []
  let others : List Group := if isOn then (lists.filter (·.contains group)).flatten.filter (· != group) else []
  exact lookup_map_keyed
    (fun (one : Group) (was : Bool) => if one == group then isOn else if others.contains one then false else was)
    before one

theorem switched_lookup_target {place : Place} {properties configuration : Dictionary}
    {group : Group} {isOn : Bool} {before : GroupStates} {was : Bool}
    (hBefore : before.lookup group = some was) :
    (switched place properties configuration group isOn before).lookup group = some isOn := by
  rw [switched_lookup_eq, hBefore]
  simp

theorem switched_lookup_off_preserves_other {place : Place} {properties configuration : Dictionary}
    {group one : Group} {before : GroupStates}
    (hne : one ≠ group) :
    (switched place properties configuration group false before).lookup one = before.lookup one := by
  rw [switched_lookup_eq]
  cases before.lookup one <;> simp [hne]

theorem switched_lookup_turns_off_rb_peer {place : Place} {properties configuration : Dictionary}
    {group one : Group} {before : GroupStates} {was : Bool}
    (hBefore : before.lookup one = some was)
    (hne : one ≠ group)
    (hPeer :
      let lists := match (setting? place properties configuration Gen.OptionalContentConfiguration.RBGroups).map place.follow with
        | some (.array items) => items.map fun item => groups place (some item)
        | _ => []
      ∃ rb ∈ lists, group ∈ rb ∧ one ∈ rb) :
    (switched place properties configuration group true before).lookup one = some false := by
  have hmem := (mem_rb_others_iff (place := place) (properties := properties)
    (configuration := configuration) (group := group) (one := one) (isOn := true)).mpr ⟨rfl, hne, hPeer⟩
  rw [switched_lookup_eq, hBefore]
  simp only [Option.map_some, hne, beq_iff_eq, ↓reduceIte]
  simp only [↓reduceIte] at hmem
  rw [hmem]
  rfl

theorem switched_lookup_preserves_non_rb_peer {place : Place} {properties configuration : Dictionary}
    {group one : Group} {isOn : Bool} {before : GroupStates}
    (hne : one ≠ group)
    (hNotPeer :
      let lists := match (setting? place properties configuration Gen.OptionalContentConfiguration.RBGroups).map place.follow with
        | some (.array items) => items.map fun item => groups place (some item)
        | _ => []
      ∀ rb ∈ lists, ¬ (group ∈ rb ∧ one ∈ rb)) :
    (switched place properties configuration group isOn before).lookup one = before.lookup one := by
  rw [switched_lookup_eq]
  have hfalse :
      (if isOn then
        ((match (setting? place properties configuration Gen.OptionalContentConfiguration.RBGroups).map place.follow with
          | some (.array items) => items.map fun item => groups place (some item)
          | _ => []).filter (List.contains · group)).flatten.filter (· != group)
       else []).contains one = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨_, _, rb, hrb, hg, ho⟩ := (mem_rb_others_iff (place := place) (properties := properties)
      (configuration := configuration) (group := group) (one := one) (isOn := isOn)).mp h
    exact hNotPeer rb hrb ⟨hg, ho⟩
  cases before.lookup one <;> simp only [Option.map_none, Option.map_some, hne, beq_iff_eq, ↓reduceIte, hfalse,
    Bool.false_eq_true]

theorem switched_lookup_changed_implies_self_or_rb_peer {place : Place} {properties configuration : Dictionary}
    {group one : Group} {isOn : Bool} {before : GroupStates}
    (hChanged : (switched place properties configuration group isOn before).lookup one ≠ before.lookup one) :
    one = group ∨ (isOn = true ∧
      let lists := match (setting? place properties configuration Gen.OptionalContentConfiguration.RBGroups).map place.follow with
        | some (.array items) => items.map fun item => groups place (some item)
        | _ => []
      ∃ rb ∈ lists, group ∈ rb ∧ one ∈ rb) := by
  by_cases hEq : one = group
  · exact Or.inl hEq
  · right
    refine Classical.byContradiction fun hNotPeer => ?_
    apply hChanged
    rw [switched_lookup_eq]
    have hfalse :
        (if isOn then
          ((match (setting? place properties configuration Gen.OptionalContentConfiguration.RBGroups).map place.follow with
            | some (.array items) => items.map fun item => groups place (some item)
            | _ => []).filter (List.contains · group)).flatten.filter (· != group)
         else []).contains one = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      obtain ⟨hon, _, rb, hrb, hg, ho⟩ := (mem_rb_others_iff (place := place) (properties := properties)
        (configuration := configuration) (group := group) (one := one) (isOn := isOn)).mp h
      exact hNotPeer ⟨hon, rb, hrb, hg, ho⟩
    cases before.lookup one <;> simp only [Option.map_none, Option.map_some, hEq, beq_iff_eq, ↓reduceIte, hfalse,
      Bool.false_eq_true]

theorem switched_turns_off_all_rb_peers {place : Place} {properties configuration : Dictionary}
    {group one : Group} {before : GroupStates}
    (hne : one ≠ group)
    (hPeer :
      let lists := match (setting? place properties configuration Gen.OptionalContentConfiguration.RBGroups).map place.follow with
        | some (.array items) => items.map fun item => groups place (some item)
        | _ => []
      ∃ rb ∈ lists, group ∈ rb ∧ one ∈ rb) :
    (switched place properties configuration group true before).lookup one ≠ some true := by
  cases hb : before.lookup one with
  | none =>
    rw [switched_lookup_eq, hb]
    simp
  | some was =>
    rw [switched_lookup_turns_off_rb_peer hb hne hPeer]
    simp

/-- spec 070 FR12: where at most one group of each list of `RBGroups` was on, that is so after one is switched. -/
theorem switched_preserves_rb_exclusion {place : Place} {properties configuration : Dictionary}
    {group : Group} {isOn : Bool} {before : GroupStates}
    (hBefore :
      let lists := match (setting? place properties configuration Gen.OptionalContentConfiguration.RBGroups).map place.follow with
        | some (.array items) => items.map fun item => groups place (some item)
        | _ => []
      ∀ rb ∈ lists, ∀ g₁ ∈ rb, ∀ g₂ ∈ rb, g₁ ≠ g₂ →
        before.lookup g₁ = some true → before.lookup g₂ = some true → False) :
    let lists := match (setting? place properties configuration Gen.OptionalContentConfiguration.RBGroups).map place.follow with
      | some (.array items) => items.map fun item => groups place (some item)
      | _ => []
    ∀ rb ∈ lists, ∀ g₁ ∈ rb, ∀ g₂ ∈ rb, g₁ ≠ g₂ →
      (switched place properties configuration group isOn before).lookup g₁ = some true →
      (switched place properties configuration group isOn before).lookup g₂ = some true → False := by
  intro lists rb hrb g₁ hg₁ g₂ hg₂ hne h₁ h₂
  by_cases h1g : g₁ = group
  · subst h1g
    have hOn : isOn = true := by
      rw [switched_lookup_eq] at h₁
      cases hb : before.lookup g₁ with
      | none => simp [hb] at h₁
      | some was => simp [hb] at h₁; exact h₁
    subst hOn
    exact switched_turns_off_all_rb_peers hne.symm ⟨rb, hrb, hg₁, hg₂⟩ h₂
  · by_cases h2g : g₂ = group
    · subst h2g
      have hOn : isOn = true := by
        rw [switched_lookup_eq] at h₂
        cases hb : before.lookup g₂ with
        | none => simp [hb] at h₂
        | some was => simp [hb] at h₂; exact h₂
      subst hOn
      exact switched_turns_off_all_rb_peers hne ⟨rb, hrb, hg₂, hg₁⟩ h₁
    · have hb₁ : before.lookup g₁ = some true := by
        rw [switched_lookup_eq] at h₁
        cases hb : before.lookup g₁ with
        | none => simp [hb] at h₁
        | some was =>
          simp only [hb, Option.map_some, Option.some.injEq, h1g, beq_iff_eq, ↓reduceIte] at h₁
          by_cases hc :
              (if isOn then
                (lists.filter (·.contains group)).flatten.filter (· != group)
               else []).contains g₁ = true
          · rw [ite_eq_left hc] at h₁; cases h₁
          · rw [ite_eq_right hc] at h₁; exact congrArg some h₁
      have hb₂ : before.lookup g₂ = some true := by
        rw [switched_lookup_eq] at h₂
        cases hb : before.lookup g₂ with
        | none => simp [hb] at h₂
        | some was =>
          simp only [hb, Option.map_some, Option.some.injEq, h2g, beq_iff_eq, ↓reduceIte] at h₂
          by_cases hc :
              (if isOn then
                (lists.filter (·.contains group)).flatten.filter (· != group)
               else []).contains g₂ = true
          · rw [ite_eq_left hc] at h₂; cases h₂
          · rw [ite_eq_right hc] at h₂; exact congrArg some h₂
      exact hBefore rb hrb g₁ hg₁ g₂ hg₂ hne hb₁ hb₂

theorem switched_mem_preserves_rb_exclusion {place : Place} {properties configuration : Dictionary}
    {group : Group} {isOn : Bool} {before : GroupStates}
    (hBefore :
      let lists := match (setting? place properties configuration Gen.OptionalContentConfiguration.RBGroups).map place.follow with
        | some (.array items) => items.map fun item => groups place (some item)
        | _ => []
      ∀ rb ∈ lists, ∀ g₁ ∈ rb, ∀ g₂ ∈ rb, g₁ ≠ g₂ →
        (g₁, true) ∈ before → (g₂, true) ∈ before → False) :
    let lists := match (setting? place properties configuration Gen.OptionalContentConfiguration.RBGroups).map place.follow with
      | some (.array items) => items.map fun item => groups place (some item)
      | _ => []
    ∀ rb ∈ lists, ∀ g₁ ∈ rb, ∀ g₂ ∈ rb, g₁ ≠ g₂ →
      (g₁, true) ∈ switched place properties configuration group isOn before →
      (g₂, true) ∈ switched place properties configuration group isOn before → False := by
  intro lists rb hrb g₁ hg₁ g₂ hg₂ hne h₁ h₂
  unfold switched at h₁ h₂
  obtain ⟨⟨k₁, w₁⟩, hm₁, heq₁⟩ := List.mem_map.mp h₁
  obtain ⟨⟨k₂, w₂⟩, hm₂, heq₂⟩ := List.mem_map.mp h₂
  simp only [Prod.mk.injEq] at heq₁ heq₂
  obtain ⟨rfl, hv₁⟩ := heq₁
  obtain ⟨rfl, hv₂⟩ := heq₂
  let others : List Group := if isOn then (lists.filter (·.contains group)).flatten.filter (· != group) else []
  change (if k₁ == group then isOn else if others.contains k₁ then false else w₁) = true at hv₁
  change (if k₂ == group then isOn else if others.contains k₂ then false else w₂) = true at hv₂
  by_cases h1g : k₁ = group
  · subst h1g
    simp only [beq_self_eq_true, ↓reduceIte] at hv₁
    subst hv₁
    have hmem : others.contains k₂ = true := (mem_rb_others_iff (place := place) (properties := properties)
      (configuration := configuration) (group := k₁) (one := k₂) (isOn := true)).mpr ⟨rfl, hne.symm, rb, hrb, hg₁, hg₂⟩
    simp only [hne.symm, beq_iff_eq, ↓reduceIte, hmem] at hv₂
    cases hv₂
  · by_cases h2g : k₂ = group
    · subst h2g
      simp only [beq_self_eq_true, ↓reduceIte] at hv₂
      subst hv₂
      have hmem : others.contains k₁ = true := (mem_rb_others_iff (place := place) (properties := properties)
        (configuration := configuration) (group := k₂) (one := k₁) (isOn := true)).mpr ⟨rfl, hne, rb, hrb, hg₂, hg₁⟩
      simp only [hne, beq_iff_eq, ↓reduceIte, hmem] at hv₁
      cases hv₁
    · simp only [h1g, beq_iff_eq, ↓reduceIte] at hv₁
      simp only [h2g, beq_iff_eq, ↓reduceIte] at hv₂
      have hw₁ : w₁ = true := by
        by_cases hc : others.contains k₁ = true
        · rw [ite_eq_left hc] at hv₁; cases hv₁
        · rw [ite_eq_right hc] at hv₁; exact hv₁
      have hw₂ : w₂ = true := by
        by_cases hc : others.contains k₂ = true
        · rw [ite_eq_left hc] at hv₂; cases hv₂
        · rw [ite_eq_right hc] at hv₂; exact hv₂
      subst hw₁ hw₂
      exact hBefore rb hrb k₁ hg₁ k₂ hg₂ hne hm₁ hm₂

theorem switchedByUser_locked {place : Place} {properties configuration : Dictionary}
    {group : Group} {isOn : Bool} {before : GroupStates}
    (hLocked : group ∈ locked place properties configuration) :
    switchedByUser place properties configuration group isOn before = before := by
  simp [switchedByUser, hLocked]

theorem switchedByUser_unlocked {place : Place} {properties configuration : Dictionary}
    {group : Group} {isOn : Bool} {before : GroupStates}
    (hUnlocked : group ∉ locked place properties configuration) :
    switchedByUser place properties configuration group isOn before =
      switched place properties configuration group isOn before := by
  simp [switchedByUser, hUnlocked]

/-! ## `primaryOf` and `Occasion.name` -/

theorem primaryOf_no_dash (tag : String) (h : tag.splitOn "-" = [tag]) : primaryOf tag = tag.toLower := by simp [primaryOf, h]

theorem primaryOf_with_region (language region : String) (rest : List String) (tag : String)
    (h : tag.splitOn "-" = language :: region :: rest) : primaryOf tag = language.toLower := by simp [primaryOf, h]

theorem occasion_view_name : Occasion.name .view = "View" := rfl

theorem occasion_print_name : Occasion.name .print = "Print" := rfl

theorem occasion_export_name : Occasion.name .export = "Export" := rfl

theorem Occasion.name_injective (a b : Occasion) (h : Occasion.name a = Occasion.name b) : a = b := by
  cases a <;> cases b <;> simp [Occasion.name] at h <;> rfl

end Pdf.OptionalContent
