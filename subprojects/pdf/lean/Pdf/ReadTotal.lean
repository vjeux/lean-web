import Pdf.File

/-!
# Totality and limit bounds of reading a file (spec 070 FR15, FR22)

`File.read` and every function it calls are total structural Lean definitions. This module proves `Pdf.read_total`: for every byte array,
limit configuration, password and envelope opener, `File.read` returns either `.ok file` or `.error stop`, and whenever it succeeds:
- `file.bytes` is no larger than the input;
- `file.sections` has length at most `2 * (bytes.size + 1)`;
- every value in every section's trailer (and hence `file.trailer`) has nesting depth at most `limits.depth`;
- every object in `file.objects` has nesting depth at most `limits.depth`.

It also proves the output size bounds for `Filter.runLength` and `Filter.Lzw.decode` with respect to their `atMost` limit.
-/

namespace Pdf

/-! ## Nesting depth -/

mutual

/-- Maximum nesting depth of arrays, dictionaries and streams inside an object (0 for scalars). -/
def Object.nestingDepth : Object → Nat
  | .array items => itemsNestingDepth items + 1
  | .dictionary entries | .stream entries _ => entriesNestingDepth entries + 1
  | _ => 0

def itemsNestingDepth : List Object → Nat
  | [] => 0
  | item :: rest => max item.nestingDepth (itemsNestingDepth rest)

def entriesNestingDepth : Dictionary → Nat
  | [] => 0
  | (_, value) :: rest => max value.nestingDepth (entriesNestingDepth rest)

end

private theorem itemsNestingDepth_le : ∀ {items : List Object} {d : Nat},
    (∀ o ∈ items, o.nestingDepth ≤ d) → itemsNestingDepth items ≤ d
  | [], _, _ => Nat.zero_le _
  | item :: rest, d, h => by
    simp only [itemsNestingDepth, Nat.max_le]
    exact ⟨h item List.mem_cons_self, itemsNestingDepth_le fun o ho => h o (List.mem_cons_of_mem _ ho)⟩

private theorem entriesNestingDepth_le : ∀ {entries : Dictionary} {d : Nat},
    (∀ p ∈ entries, p.2.nestingDepth ≤ d) → entriesNestingDepth entries ≤ d
  | [], _, _ => Nat.zero_le _
  | (k, v) :: rest, d, h => by
    simp only [entriesNestingDepth, Nat.max_le]
    exact ⟨h (k, v) List.mem_cons_self, entriesNestingDepth_le fun p hp => h p (List.mem_cons_of_mem _ hp)⟩

private theorem mem_entriesNestingDepth_le : ∀ {entries : Dictionary} {p : String × Object},
    p ∈ entries → p.2.nestingDepth ≤ entriesNestingDepth entries
  | [], _, hp => nomatch hp
  | (k, v) :: rest, p, hp => by
    simp only [entriesNestingDepth]
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (mem_entriesNestingDepth_le hp') (Nat.le_max_right _ _)

private theorem mem_object_entries_nestingDepth_le {obj : Object} {p : String × Object} (hp : p ∈ obj.entries) :
    p.2.nestingDepth ≤ obj.nestingDepth := by
  cases obj with
  | dictionary entries =>
    simp only [Object.entries] at hp
    simp only [Object.nestingDepth]
    exact Nat.le_trans (mem_entriesNestingDepth_le hp) (Nat.le_succ _)
  | stream entries _ =>
    simp only [Object.entries] at hp
    simp only [Object.nestingDepth]
    exact Nat.le_trans (mem_entriesNestingDepth_le hp) (Nat.le_succ _)
  | _ => simp [Object.entries] at hp

/-! ## Generic fold invariants -/

private theorem list_foldrM_except_inv {α β ε : Type} (P : β → Prop) (f : α → β → Except ε β)
    (hstep : ∀ a b b', P b → f a b = .ok b' → P b') :
    ∀ {xs : List α} {init out : β}, P init → xs.foldrM f init = .ok out → P out
  | [], _, _, hinit, h => by
    simp only [List.foldrM_nil, pure, Except.pure, Except.ok.injEq] at h
    exact h ▸ hinit
  | x :: rest, init, out, hinit, h => by
    simp only [List.foldrM_cons, bind, Except.bind] at h
    cases hr : rest.foldrM f init with
    | error _ => simp [hr] at h
    | ok mid =>
      simp only [hr] at h
      exact hstep x mid out (list_foldrM_except_inv P f hstep hinit hr) h

private theorem list_foldlM_except_inv {α β ε : Type} (P : β → Prop) (f : β → α → Except ε β)
    (hstep : ∀ b a b', P b → f b a = .ok b' → P b') :
    ∀ {xs : List α} {init out : β}, P init → xs.foldlM f init = .ok out → P out
  | [], _, _, hinit, h => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h
    exact h ▸ hinit
  | x :: rest, init, out, hinit, h => by
    simp only [List.foldlM_cons, bind, Except.bind] at h
    cases hf : f init x with
    | error _ => simp [hf] at h
    | ok mid =>
      simp only [hf] at h
      exact list_foldlM_except_inv P f hstep (hstep init x mid hinit hf) h

/-! ## Object reader depth bound -/

private theorem entriesOf_nestingDepth : ∀ {start : Nat} {items : List Object} {behind : Dictionary} {keys : Std.TreeSet String}
    {result : Dictionary} {d : Nat},
    entriesOf start items behind keys = .ok result →
    (∀ o ∈ items, o.nestingDepth ≤ d) →
    (∀ p ∈ behind, p.2.nestingDepth ≤ d) →
    ∀ p ∈ result, p.2.nestingDepth ≤ d
  | _, [], _, _, _, _, h, _, hb => by
    simp only [entriesOf, Except.ok.injEq] at h
    subst h
    exact hb
  | start, value :: .name key :: rest, behind, keys, result, d, h, hi, hb => by
    simp only [entriesOf] at h
    split at h
    · cases h
    · refine entriesOf_nestingDepth h (fun o ho => hi o ?_) (fun p hp => ?_)
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ho)
      · split at hp
        · exact hb p hp
        · rcases List.mem_cons.mp hp with rfl | hp'
          · exact hi value List.mem_cons_self
          · exact hb p hp'
  | _, [_], _, _, _, _, h, _, _ => by simp [entriesOf] at h
  | _, _ :: .null :: _, _, _, _, _, h, _, _ => by simp [entriesOf] at h
  | _, _ :: .boolean _ :: _, _, _, _, _, h, _, _ => by simp [entriesOf] at h
  | _, _ :: .integer _ :: _, _, _, _, _, h, _, _ => by simp [entriesOf] at h
  | _, _ :: .real _ :: _, _, _, _, _, h, _, _ => by simp [entriesOf] at h
  | _, _ :: .string _ :: _, _, _, _, _, h, _, _ => by simp [entriesOf] at h
  | _, _ :: .array _ :: _, _, _, _, _, h, _, _ => by simp [entriesOf] at h
  | _, _ :: .dictionary _ :: _, _, _, _, _, h, _, _ => by simp [entriesOf] at h
  | _, _ :: .stream _ _ :: _, _, _, _, _, h, _, _ => by simp [entriesOf] at h
  | _, _ :: .reference _ _ :: _, _, _, _, _, h, _, _ => by simp [entriesOf] at h

/-- Every open container on the stack holds already-read objects within the nesting budget of its level. -/
private def StackOk (atMost : Nat) : List Open → Prop
  | [] => True
  | frame :: rest =>
    rest.length < atMost ∧
      (∀ o ∈ frame.before, o.nestingDepth ≤ atMost - rest.length) ∧
      StackOk atMost rest

private theorem opened_stackOk {atMost : Nat} {one : Open} {above above' : List Open} {items : List Object}
    (h : objects.opened atMost one above = .ok above')
    (hbefore : one.before = items)
    (hi : ∀ o ∈ items, o.nestingDepth ≤ atMost - above.length)
    (hs : StackOk atMost above) :
    above' = one :: above ∧ StackOk atMost above' := by
  simp only [objects.opened] at h
  split at h
  · rename_i hlt
    cases h
    exact ⟨rfl, hlt, by simpa [hbefore] using hi, hs⟩
  · cases h

private theorem reference?_nestingDepth {bytes : ByteArray} {chars : List UInt8} {pos : Nat} {refObj : Object} {next : Nat}
    (h : reference? bytes chars pos = some (refObj, next)) : refObj.nestingDepth = 0 := by
  unfold reference? at h
  simp only [bind, Option.bind] at h
  cases ho : objectNumber? chars with
  | none => simp [ho] at h
  | some n =>
    simp only [ho] at h
    cases hg : generationNumber? (regular bytes Class.inFile bytes.size (skip bytes bytes.size pos) []).1 with
    | none => simp [hg] at h
    | some g =>
      simp only [hg] at h
      split at h
      · cases h; rfl
      · cases h

private theorem objects_nestingDepth {bytes : ByteArray} {hasReferences : Bool} {atMost : Nat} :
    ∀ {fuel pos : Nat} {items : List Object} {above : List Open} {result : List Object} {ending : Ending} {next : Nat},
    objects bytes hasReferences atMost fuel pos items above = .ok ((result, ending), next) →
    (∀ o ∈ items, o.nestingDepth ≤ atMost - above.length) →
    StackOk atMost above →
    ∀ o ∈ result, o.nestingDepth ≤ atMost
  | 0, _, _, _, _, _, _, h, _, _ => by simp [objects] at h
  | fuel + 1, pos, items, above, result, ending, next, h, hi, hs => by
    simp only [objects, bind, Except.bind] at h
    cases ht : tokenAt bytes (skip bytes bytes.size pos) with
    | error e => simp [ht, liftM, monadLift, MonadLift.monadLift, Except.mapError] at h
    | ok tok =>
      rcases tok with ⟨token, tnext⟩
      simp only [ht, liftM, monadLift, MonadLift.monadLift, Except.mapError] at h
      cases token with
      | string s =>
        refine objects_nestingDepth h (fun o ho => ?_) hs
        rcases List.mem_cons.mp ho with rfl | ho'
        · simp [Object.nestingDepth]
        · exact hi o ho'
      | name n =>
        refine objects_nestingDepth h (fun o ho => ?_) hs
        rcases List.mem_cons.mp ho with rfl | ho'
        · simp [Object.nestingDepth]
        · exact hi o ho'
      | openArray =>
        cases ho : objects.opened atMost ⟨false, skip bytes bytes.size pos, items⟩ above with
        | error e => simp [ho] at h
        | ok above' =>
          simp only [ho] at h
          rcases opened_stackOk ho rfl hi hs with ⟨rfl, hs'⟩
          exact objects_nestingDepth h (by intro o hm; cases hm) hs'
      | openDictionary =>
        cases ho : objects.opened atMost ⟨true, skip bytes bytes.size pos, items⟩ above with
        | error e => simp [ho] at h
        | ok above' =>
          simp only [ho] at h
          rcases opened_stackOk ho rfl hi hs with ⟨rfl, hs'⟩
          exact objects_nestingDepth h (by intro o hm; cases hm) hs'
      | closeArray =>
        cases above with
        | nil => simp at h
        | cons frame rest =>
          cases frame with
          | mk isDict start before =>
            cases isDict with
            | true => simp at h
            | false =>
              rcases hs with ⟨hlt, hbefore, hrest⟩
              refine objects_nestingDepth h (fun o ho => ?_) hrest
              rcases List.mem_cons.mp ho with rfl | ho'
              · have hmax : itemsNestingDepth items.reverse ≤ atMost - (rest.length + 1) :=
                  itemsNestingDepth_le fun x hx => hi x (List.mem_reverse.mp hx)
                simp only [Object.nestingDepth]
                omega
              · exact hbefore o ho'
      | closeDictionary =>
        cases above with
        | nil => simp at h
        | cons frame rest =>
          cases frame with
          | mk isDict start before =>
            cases isDict with
            | false => simp at h
            | true =>
              cases he : entriesOf start items [] {} with
              | error e => simp [he] at h
              | ok entries =>
                simp only [he] at h
                rcases hs with ⟨hlt, hbefore, hrest⟩
                refine objects_nestingDepth h (fun o ho => ?_) hrest
                rcases List.mem_cons.mp ho with rfl | ho'
                · have hmax : entriesNestingDepth entries ≤ atMost - (rest.length + 1) :=
                    entriesNestingDepth_le (entriesOf_nestingDepth he hi (fun _ hm => by cases hm))
                  simp only [Object.nestingDepth]
                  omega
                · exact hbefore o ho'
      | regular chars =>
        cases hr : (if hasReferences then reference? bytes chars tnext else none) with
        | some ref =>
          rcases ref with ⟨refObj, rnext⟩
          simp only [hr] at h
          have hscalar : refObj.nestingDepth = 0 := by
            split at hr
            · exact reference?_nestingDepth hr
            · cases hr
          refine objects_nestingDepth h (fun o ho => ?_) hs
          rcases List.mem_cons.mp ho with rfl | ho'
          · simp [hscalar]
          · exact hi o ho'
        | none =>
          simp only [hr] at h
          cases hobj : Object.ofRegular? chars with
          | some obj =>
            simp only [hobj] at h
            have hscalar : obj.nestingDepth = 0 := by
              unfold Object.ofRegular? at hobj
              split at hobj <;> try (simp at hobj; subst hobj; rfl)
              split at hobj <;> simp at hobj <;> subst hobj <;> rfl
            refine objects_nestingDepth h (fun o ho => ?_) hs
            rcases List.mem_cons.mp ho with rfl | ho'
            · simp [hscalar]
            · exact hi o ho'
          | none =>
            cases above with
            | nil =>
              simp only [hobj, Except.ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨⟨rfl, _⟩, _⟩
              intro o ho
              simpa using hi o (List.mem_reverse.mp ho)
            | cons _ _ => simp [hobj] at h
      | dataEnd =>
        cases above with
        | nil =>
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨⟨rfl, _⟩, _⟩
          intro o ho
          simpa using hi o (List.mem_reverse.mp ho)
        | cons _ _ => simp at h

/-- Every object returned by `objectsAt` has nesting depth at most `atMost`. -/
theorem objectsAt_nestingDepth {bytes : ByteArray} {pos : Nat} {hasReferences : Bool} {atMost : Nat}
    {result : List Object} {ending : Ending} {next : Nat}
    (h : objectsAt bytes pos hasReferences atMost = .ok ((result, ending), next)) :
    ∀ o ∈ result, o.nestingDepth ≤ atMost :=
  objects_nestingDepth h (fun _ hm => by cases hm) trivial

/-! ## Decryption preserves nesting depth and dictionary shape -/

mutual

private theorem eachString_nestingDepth (f : ByteArray → Option ByteArray) :
    ∀ {obj obj' : Object}, obj.eachString (m := Option) f = some obj' → obj'.nestingDepth = obj.nestingDepth
  | .null, obj', h => by simp [Object.eachString, pure] at h; subst h; rfl
  | .boolean _, obj', h => by simp [Object.eachString, pure] at h; subst h; rfl
  | .integer _, obj', h => by simp [Object.eachString, pure] at h; subst h; rfl
  | .real _, obj', h => by simp [Object.eachString, pure] at h; subst h; rfl
  | .name _, obj', h => by simp [Object.eachString, pure] at h; subst h; rfl
  | .reference _ _, obj', h => by simp [Object.eachString, pure] at h; subst h; rfl
  | .string b, obj', h => by
    simp only [Object.eachString, bind, Option.bind, pure] at h
    cases hf : f b with
    | none => simp [hf] at h
    | some b' => simp [hf] at h; subst h; rfl
  | .array items, obj', h => by
    simp only [Object.eachString, bind, Option.bind, pure] at h
    cases hi : eachItem (m := Option) f items with
    | none => simp [hi] at h
    | some items' =>
      simp [hi] at h
      subst h
      simp [Object.nestingDepth, eachItem_nestingDepth f hi]
  | .dictionary entries, obj', h => by
    simp only [Object.eachString, bind, Option.bind, pure] at h
    cases he : eachEntry (m := Option) f (entries.lookup "ByteRange").isSome entries with
    | none => simp [he] at h
    | some entries' =>
      simp [he] at h
      subst h
      simp [Object.nestingDepth, eachEntry_nestingDepth f he]
  | .stream entries _, obj', h => by
    simp only [Object.eachString, bind, Option.bind, pure] at h
    cases he : eachEntry (m := Option) f false entries with
    | none => simp [he] at h
    | some entries' =>
      simp [he] at h
      subst h
      simp [Object.nestingDepth, eachEntry_nestingDepth f he]

private theorem eachItem_nestingDepth (f : ByteArray → Option ByteArray) :
    ∀ {items items' : List Object}, eachItem (m := Option) f items = some items' →
    itemsNestingDepth items' = itemsNestingDepth items
  | [], items', h => by simp [eachItem, pure] at h; subst h; rfl
  | item :: rest, items', h => by
    simp only [eachItem, bind, Option.bind, pure] at h
    cases hi : item.eachString (m := Option) f with
    | none => simp [hi] at h
    | some item' =>
      simp only [hi] at h
      cases hr : eachItem (m := Option) f rest with
      | none => simp [hr] at h
      | some rest' =>
        simp [hr] at h
        subst h
        simp [itemsNestingDepth, eachString_nestingDepth f hi, eachItem_nestingDepth f hr]

private theorem eachEntry_nestingDepth (f : ByteArray → Option ByteArray) :
    ∀ {isSig : Bool} {entries entries' : Dictionary}, eachEntry (m := Option) f isSig entries = some entries' →
    entriesNestingDepth entries' = entriesNestingDepth entries
  | _, [], entries', h => by simp [eachEntry, pure] at h; subst h; rfl
  | isSig, (k, v) :: rest, entries', h => by
    simp only [eachEntry, bind, Option.bind, pure] at h
    by_cases hsig : (isSig && k == "Contents") = true
    · simp only [hsig, ite_true] at h
      cases hr : eachEntry (m := Option) f isSig rest with
      | none => simp [hr] at h
      | some rest' =>
        simp [hr] at h
        subst h
        simp [entriesNestingDepth, eachEntry_nestingDepth f hr]
    · simp only [hsig, Bool.false_eq_true, ite_false] at h
      cases hv : v.eachString (m := Option) f with
      | none => simp [hv] at h
      | some v' =>
        simp only [hv] at h
        cases hr : eachEntry (m := Option) f isSig rest with
        | none => simp [hr] at h
        | some rest' =>
          simp [hr] at h
          subst h
          simp [entriesNestingDepth, eachString_nestingDepth f hv, eachEntry_nestingDepth f hr]

end

private theorem eachString_isDictionary (f : ByteArray → Option ByteArray)
    {entries : Dictionary} {obj' : Object}
    (h : (Object.dictionary entries).eachString (m := Option) f = some obj') :
    ∃ entries', obj' = .dictionary entries' := by
  simp only [Object.eachString, bind, Option.bind, pure] at h
  cases he : eachEntry (m := Option) f (entries.lookup "ByteRange").isSome entries with
  | none => simp [he] at h
  | some entries' => simp [he] at h; subst h; exact ⟨entries', rfl⟩

private theorem unlocked_preserves {security : Option Security} {defn : Definition} {obj' : Object}
    (h : File.unlocked security defn = some obj') :
    obj'.nestingDepth = defn.value.nestingDepth ∧
      (∀ entries, defn.value = .dictionary entries → ∃ entries', obj' = .dictionary entries') := by
  unfold File.unlocked at h
  cases security with
  | none =>
    cases h
    exact ⟨rfl, fun entries he => ⟨entries, he⟩⟩
  | some sec =>
    dsimp only at h
    by_cases hxref : (defn.data.isSome && defn.value.entries.lookup "Type" == some (.name "XRef")) = true
    · simp only [hxref, ite_true, Option.some.injEq] at h
      subst h
      exact ⟨rfl, fun entries he => ⟨entries, he⟩⟩
    · simp only [hxref, Bool.false_eq_true, ite_false] at h
      unfold Security.unlock at h
      by_cases hdict : sec.dictionary = some (defn.number, defn.generation)
      · simp only [hdict, ite_true, Option.some.injEq] at h
        subst h
        exact ⟨rfl, fun entries he => ⟨entries, he⟩⟩
      · simp only [hdict, ite_false] at h
        refine ⟨eachString_nestingDepth _ h, fun entries he => ?_⟩
        rw [he] at h
        exact eachString_isDictionary _ h

/-! ## Definitions, sections, streams, and object maps -/

private theorem definitionAt_props {bytes : ByteArray} {pos : Nat} {limits : Limits}
    {defn : Definition} {next : Nat}
    (h : definitionAt bytes pos limits = .ok (defn, next)) :
    defn.value.nestingDepth ≤ limits.depth ∧
      (defn.data.isSome → ∃ entries, defn.value = .dictionary entries) := by
  unfold definitionAt at h
  dsimp only at h
  split at h
  · rename_i num gen _ _ _
    simp only [bind, Except.bind] at h
    cases ho : objectsAt bytes (regular bytes Class.inFile bytes.size
        (skip bytes bytes.size (regular bytes Class.inFile bytes.size
          (skip bytes bytes.size (regular bytes Class.inFile bytes.size pos []).2) []).2) []).2
        true limits.depth with
    | error e => simp [ho] at h
    | ok res =>
      have hdep := objectsAt_nestingDepth ho
      rcases res with ⟨⟨objs, ending⟩, endPos⟩
      simp only [ho] at h
      cases objs with
      | nil => simp at h
      | cons obj rest =>
        cases rest with
        | cons _ _ => simp at h
        | nil =>
          cases ending with
          | dataEnd => simp at h
          | word w =>
            by_cases hw1 : w = "endobj"
            · subst hw1
              simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
              rw [← h.1]
              exact ⟨hdep obj List.mem_cons_self, by simp⟩
            · by_cases hw2 : w = "stream"
              · subst hw2
                cases obj with
                | dictionary entries =>
                  change (if (decide (bytes[behindLineEnd bytes endPos - 1]? = some 10) && decide (endPos < behindLineEnd bytes endPos)) = true then
                    pure ({ number := num, generation := gen, value := .dictionary entries, data := some (behindLineEnd bytes endPos) }, behindLineEnd bytes endPos)
                  else throw (.wrong ⟨endPos, .word "stream"⟩) : Except Stop (Definition × Nat)) = .ok (defn, next) at h
                  by_cases hcond : (decide (bytes[behindLineEnd bytes endPos - 1]? = some 10) && decide (endPos < behindLineEnd bytes endPos)) = true
                  · simp only [hcond, ite_true, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
                    rw [← h.1]
                    exact ⟨hdep (.dictionary entries) List.mem_cons_self, fun _ => ⟨entries, rfl⟩⟩
                  · simp [hcond, throw, throwThe, MonadExceptOf.throw] at h
                | _ => simp at h
              · simp [hw1, hw2] at h
  · simp at h

private theorem tableAt_nestingDepth {bytes : ByteArray} {pos : Nat} {limits : Limits} {sec : Section}
    (h : tableAt bytes pos limits = .ok sec) :
    ∀ p ∈ sec.trailer, p.2.nestingDepth ≤ limits.depth := by
  unfold tableAt at h
  simp only [bind, Except.bind] at h
  cases hs : (if isAt bytes pos "xref" then lineEndAt bytes (pos + 4) else none) with
  | none => simp [hs] at h
  | some start =>
    simp only [hs] at h
    by_cases ht : isAt bytes start "trailer" = true
    · simp [pure, Except.pure, ht] at h
    · simp only [pure, Except.pure, ht, Bool.false_eq_true, ite_false] at h
      cases hp : partsAt bytes bytes.size start {} with
      | error e => simp [hp, liftM, monadLift, MonadLift.monadLift, Except.mapError] at h
      | ok p =>
        rcases p with ⟨locs, next⟩
        simp only [hp, liftM, monadLift, MonadLift.monadLift, Except.mapError] at h
        cases ho : objectsAt bytes next true limits.depth with
        | error e => simp [ho] at h
        | ok res =>
          have hdep := objectsAt_nestingDepth ho
          rcases res with ⟨⟨objs, ending⟩, _⟩
          simp only [ho] at h
          cases objs with
          | nil => simp at h
          | cons obj rest =>
            cases rest with
            | cons _ _ => simp at h
            | nil =>
              cases obj with
              | dictionary trailer =>
                cases ending with
                | dataEnd => simp at h
                | word w =>
                  by_cases hw : w = "startxref"
                  · subst hw
                    simp only [Except.ok.injEq] at h
                    rw [← h]
                    intro p hp'
                    exact Nat.le_trans (mem_object_entries_nestingDepth_le (obj := .dictionary trailer) hp')
                      (hdep (.dictionary trailer) List.mem_cons_self)
                  · simp [hw] at h
              | _ => simp at h

private theorem streamAt_nestingDepth {bytes : ByteArray} {pos : Nat} {limits : Limits} {sec : Section}
    (h : streamAt bytes pos limits = .ok sec) :
    ∀ p ∈ sec.trailer, p.2.nestingDepth ≤ limits.depth := by
  unfold streamAt at h
  simp only [bind, Except.bind] at h
  cases hd : definitionAt bytes pos limits with
  | error e => simp [hd] at h
  | ok res =>
    rcases res with ⟨defn, next⟩
    have hdep := (definitionAt_props hd).1
    simp only [hd] at h
    split at h
    · split at h
      · simp at h
      · rename_i start length type second third index _ _ _ _ _ _
        cases hnamed : Filter.named { version := ⟨1, 5⟩ } defn.value.entries with
        | error e => simp [hnamed, liftM, monadLift, MonadLift.monadLift, Except.mapError] at h
        | ok filters =>
          simp only [hnamed, liftM, monadLift, MonadLift.monadLift, Except.mapError] at h
          split at h
          · simp at h
          · cases hda : dataAt bytes start length with
            | error e => simp [hda] at h
            | ok pair =>
              simp only [hda] at h
              cases hdec : decoded { version := ⟨1, 5⟩ } defn.value.entries pair.1 limits with
              | error e => simp [hdec] at h
              | ok raw =>
                simp only [hdec] at h
                cases hidx : indexed raw type second third index 0 {} with
                | error e => simp [hidx] at h
                | ok locs =>
                  simp only [hidx, pure, Except.pure, Except.ok.injEq] at h
                  rw [← h]
                  intro p hp
                  exact Nat.le_trans (mem_object_entries_nestingDepth_le hp) hdep
    · simp at h

private theorem sectionAt_nestingDepth {bytes : ByteArray} {pos : Nat} {limits : Limits} {sec : Section}
    (h : sectionAt bytes pos limits = .ok sec) :
    ∀ p ∈ sec.trailer, p.2.nestingDepth ≤ limits.depth := by
  unfold sectionAt at h
  split at h
  · exact tableAt_nestingDepth h
  · exact streamAt_nestingDepth h

private theorem sectionsFrom_bounds {bytes : ByteArray} {limits : Limits} :
    ∀ {fuel pos : Nat} {seen : List Nat} {sections : List Section},
    sectionsFrom bytes limits fuel pos seen = .ok sections →
    sections.length ≤ 2 * fuel ∧ ∀ sec ∈ sections, ∀ p ∈ sec.trailer, p.2.nestingDepth ≤ limits.depth
  | 0, _, _, _, h => by simp [sectionsFrom] at h
  | fuel + 1, pos, seen, sections, h => by
    unfold sectionsFrom at h
    simp only [bind, Except.bind] at h
    split at h
    · simp at h
    · cases hs : sectionAt bytes pos limits with
      | error e => simp [hs] at h
      | ok own =>
        simp only [hs] at h
        cases hb : before own.trailer "XRefStm" with
        | error e => simp [hb, liftM, monadLift, MonadLift.monadLift, Except.mapError] at h
        | ok xrefPos =>
          simp only [hb, liftM, monadLift, MonadLift.monadLift, Except.mapError] at h
          have hhidden : ∀ {hidden : List Section},
              xrefPos.toList.mapM (streamAt bytes · limits) = .ok hidden →
              hidden.length ≤ 1 ∧ ∀ sec ∈ hidden, ∀ p ∈ sec.trailer, p.2.nestingDepth ≤ limits.depth := by
            intro hidden hh
            cases xrefPos with
            | none =>
              simp only [Option.toList_none, List.mapM_nil, pure, Except.pure, Except.ok.injEq] at hh
              subst hh
              exact ⟨by simp, fun _ hm => by cases hm⟩
            | some x =>
              simp only [Option.toList_some, List.mapM_cons, List.mapM_nil, bind, Except.bind] at hh
              cases hst : streamAt bytes x limits with
              | error e => simp [hst] at hh
              | ok s =>
                simp only [hst, pure, Except.pure, Except.ok.injEq] at hh
                subst hh
                exact ⟨by simp, fun sec hm => by
                  rcases List.mem_cons.mp hm with rfl | hm'
                  · exact streamAt_nestingDepth hst
                  · cases hm'⟩
          cases hh : xrefPos.toList.mapM (streamAt bytes · limits) with
          | error e => simp [hh] at h
          | ok hidden =>
            simp only [hh] at h
            rcases hhidden hh with ⟨hhl, hhd⟩
            cases hp : before own.trailer "Prev" with
            | error e => simp [hp] at h
            | ok prev =>
              simp only [hp] at h
              cases prev with
              | none =>
                simp only [pure, Except.pure, Except.ok.injEq, List.append_nil] at h
                subst h
                refine ⟨by simp; omega, fun sec hm => ?_⟩
                rcases List.mem_cons.mp hm with rfl | hm'
                · exact sectionAt_nestingDepth hs
                · exact hhd sec hm'
              | some prevPos =>
                cases hr : sectionsFrom bytes limits fuel prevPos (pos :: seen) with
                | error e => simp [hr] at h
                | ok rest =>
                  simp only [hr, pure, Except.pure, Except.ok.injEq] at h
                  subst h
                  rcases sectionsFrom_bounds hr with ⟨hrl, hrd⟩
                  refine ⟨by simp; omega, fun sec hm => ?_⟩
                  rcases List.mem_cons.mp hm with rfl | hm'
                  · exact sectionAt_nestingDepth hs
                  · rcases List.mem_append.mp hm' with hm1 | hm2
                    · exact hhd sec hm1
                    · exact hrd sec hm2

/-- Every object stored in `objects` has nesting depth at most `depth`. -/
private def ObjectsWithin (depth : Nat) (objects : Objects) : Prop :=
  ∀ (k : Nat × Nat) (v : Object), objects[k]? = some v → v.nestingDepth ≤ depth

private instance : Std.TransCmp (compareLex (compareOn (Prod.fst : Nat × Nat → Nat)) (compareOn (Prod.snd : Nat × Nat → Nat))) :=
  inferInstance

private instance : Std.LawfulEqCmp (compareLex (compareOn (Prod.fst : Nat × Nat → Nat)) (compareOn (Prod.snd : Nat × Nat → Nat))) where
  eq_of_compare := by
    intro ⟨a1, a2⟩ ⟨b1, b2⟩ h
    simp only [compareLex, compareOn] at h
    cases hc : compare a1 b1 with
    | lt => simp [hc] at h
    | gt => simp [hc] at h
    | eq =>
      simp only [hc] at h
      have ha : a1 = b1 := Std.LawfulEqCmp.eq_of_compare hc
      have hb : a2 = b2 := by
        cases h2 : compare a2 b2 <;> simp [h2, Ordering.then] at h
        exact Std.LawfulEqCmp.eq_of_compare h2
      cases ha; cases hb; rfl

private theorem objectsWithin_empty (d : Nat) : ObjectsWithin d ({} : Objects) := by
  intro k v h
  simp at h

private theorem objectsWithin_insert {d : Nat} {objects : Objects} {k : Nat × Nat} {v : Object}
    (ho : ObjectsWithin d objects) (hv : v.nestingDepth ≤ d) :
    ObjectsWithin d (objects.insert k v) := by
  intro k' v' h
  rw [Std.TreeMap.getElem?_insert] at h
  by_cases hcmp : compareLex (compareOn Prod.fst) (compareOn Prod.snd) k k' = .eq
  · simp only [hcmp, ite_true, Option.some.injEq] at h
    exact h ▸ hv
  · simp only [hcmp, ite_false] at h
    exact ho k' v' h

private theorem objectsWithin_erase {d : Nat} {objects : Objects} {k : Nat × Nat}
    (ho : ObjectsWithin d objects) :
    ObjectsWithin d (objects.erase k) := by
  intro k' v' h
  rw [Std.TreeMap.getElem?_erase] at h
  by_cases hcmp : compareLex (compareOn Prod.fst) (compareOn Prod.snd) k k' = .eq
  · simp [hcmp] at h
  · simp only [hcmp, ite_false] at h
    exact ho k' v' h

private def DefnOk (depth : Nat) (defn : Definition) : Prop :=
  defn.value.nestingDepth ≤ depth ∧ (defn.data.isSome → ∃ entries, defn.value = .dictionary entries)

private theorem definitions_props {bytes : ByteArray} {locations : Locations} {limits : Limits}
    {found : List Definition} {faults : List Fault}
    (h : File.definitions bytes locations limits = .ok (found, faults)) :
    ∀ defn ∈ found, DefnOk limits.depth defn := by
  unfold File.definitions at h
  rw [Std.TreeMap.foldrM_eq_foldrM_toList] at h
  refine list_foldrM_except_inv (fun p : List Definition × List Fault => ∀ d ∈ p.1, DefnOk limits.depth d) _ ?_
    (fun _ hm => by simp at hm) h
  intro ⟨number, location⟩ ⟨f0, fl0⟩ ⟨f1, fl1⟩ hacc hstep
  dsimp only at hstep hacc ⊢
  cases location with
  | inFile offset generation =>
    cases hd : definitionAt bytes offset limits with
    | error e =>
      cases e with
      | wrong fault =>
        simp only [hd, Except.ok.injEq, Prod.mk.injEq] at hstep
        exact hstep.1 ▸ hacc
      | unsupported _ | limit _ | password => simp [hd] at hstep
    | ok pair =>
      rcases pair with ⟨defn, _⟩
      have hok : DefnOk limits.depth defn := definitionAt_props hd
      simp only [hd] at hstep
      by_cases hmatch : (defn.number = number && defn.generation = generation) = true
      · simp only [hmatch, ite_true, Except.ok.injEq, Prod.mk.injEq] at hstep
        rw [← hstep.1]
        intro d hm
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact hok
        · exact hacc d hm'
      · simp only [hmatch, Bool.false_eq_true, ite_false, Except.ok.injEq, Prod.mk.injEq] at hstep
        exact hstep.1 ▸ hacc
  | _ =>
    simp only [Except.ok.injEq, Prod.mk.injEq] at hstep
    exact hstep.1 ▸ hacc

private theorem foldl_insert_within {d : Nat} {defs : List Definition} {objects : Objects}
    (ho : ObjectsWithin d objects) (hd : ∀ defn ∈ defs, defn.value.nestingDepth ≤ d) :
    ObjectsWithin d (defs.foldl (init := objects) fun objects own => objects.insert (own.number, own.generation) own.value) := by
  induction defs generalizing objects with
  | nil => exact ho
  | cons defn rest ih =>
    exact ih (objectsWithin_insert ho (hd defn List.mem_cons_self)) (fun x hx => hd x (List.mem_cons_of_mem _ hx))

private theorem foldl_unlock_within {d : Nat} {security : Option Security} {defs : List Definition}
    {objects : Objects} {faults : List Fault}
    (ho : ObjectsWithin d objects) (hd : ∀ defn ∈ defs, defn.value.nestingDepth ≤ d) :
    ObjectsWithin d (defs.foldl (init := (objects, faults)) fun (objects, faults) own =>
      match File.unlocked security own with
      | some value => (objects.insert (own.number, own.generation) value, faults)
      | none => (objects.erase (own.number, own.generation), ⟨0, .inObject own.number .encryption⟩ :: faults)).1 := by
  induction defs generalizing objects faults with
  | nil => exact ho
  | cons defn rest ih =>
    simp only [List.foldl_cons]
    cases hu : File.unlocked security defn with
    | some value =>
      have hv : value.nestingDepth ≤ d := by
        rw [(unlocked_preserves hu).1]
        exact hd defn List.mem_cons_self
      exact ih (objectsWithin_insert ho hv) (fun x hx => hd x (List.mem_cons_of_mem _ hx))
    | none =>
      exact ih (objectsWithin_erase ho) (fun x hx => hd x (List.mem_cons_of_mem _ hx))

private theorem withStreams_bounds {d : Nat} {bytes : ByteArray} {version : Version} {security : Option Security}
    {streams : List Definition} {objects : Objects}
    (ho : ObjectsWithin d objects)
    (hd : ∀ defn ∈ streams, DefnOk d defn) :
    let res := File.withStreams bytes version security streams objects
    ObjectsWithin d res.1 ∧ ∀ defn ∈ res.2.1, DefnOk d defn := by
  unfold File.withStreams
  dsimp only
  have hinv : ∀ {xs : List Definition}, (∀ defn ∈ xs, DefnOk d defn) →
      let res := xs.foldr (init := (objects, ([] : List Definition), ([] : List Fault)))
        fun definition (objs, others, faults) =>
          let own := (definition.number, definition.generation)
          match (Gen.Stream.get { version, objects } definition.value.entries Gen.Stream.Length).bind Object.natural?, definition.data with
          | some length, some start =>
            match dataAt bytes start length, File.unlocked security definition with
            | .ok (data, _), some value => (objs.insert own (.stream value.entries data), others, faults)
            | .error fault, _ => (objs, others, fault :: faults)
            | _, none => (objs, others, ⟨start, .encryption⟩ :: faults)
          | _, _ => (objs, definition :: others, faults)
      ObjectsWithin d res.1 ∧ ∀ defn ∈ res.2.1, DefnOk d defn := by
    intro xs
    induction xs with
    | nil => intro _; exact ⟨ho, fun _ hm => nomatch hm⟩
    | cons defn rest ih =>
      intro hxs
      have hrest := ih (fun x hx => hxs x (List.mem_cons_of_mem _ hx))
      have hself : DefnOk d defn := hxs defn List.mem_cons_self
      simp only [List.foldr_cons]
      generalize hacc_eq : rest.foldr (init := (objects, ([] : List Definition), ([] : List Fault)))
        (fun definition (objs, others, faults) =>
          let own := (definition.number, definition.generation)
          match (Gen.Stream.get { version, objects } definition.value.entries Gen.Stream.Length).bind Object.natural?, definition.data with
          | some length, some start =>
            match dataAt bytes start length, File.unlocked security definition with
            | .ok (data, _), some value => (objs.insert own (.stream value.entries data), others, faults)
            | .error fault, _ => (objs, others, fault :: faults)
            | _, none => (objs, others, ⟨start, .encryption⟩ :: faults)
          | _, _ => (objs, definition :: others, faults)) = acc
      rw [hacc_eq] at hrest
      rcases acc with ⟨objs, others, faults⟩
      rcases hrest with ⟨ho', hr'⟩
      dsimp only
      cases hlen : (Gen.Stream.get { version, objects } defn.value.entries Gen.Stream.Length).bind Object.natural? with
      | some length =>
        cases hdata : defn.data with
        | some start =>
          cases hda : dataAt bytes start length with
          | error fault =>
            simp only [hda]
            exact ⟨ho', hr'⟩
          | ok pair =>
            rcases pair with ⟨data, _⟩
            cases hu : File.unlocked security defn with
            | none =>
              simp only [hda]
              exact ⟨ho', hr'⟩
            | some value =>
              simp only [hda]
              refine ⟨objectsWithin_insert ho' ?_, hr'⟩
              rcases hself with ⟨hdep, hdict⟩
              rcases unlocked_preserves hu with ⟨hvalDep, hvalDict⟩
              rcases hdict (by simp [hdata]) with ⟨entries, hentries⟩
              rcases hvalDict entries hentries with ⟨entries', hentries'⟩
              rw [hentries'] at hvalDep ⊢
              simp only [Object.entries, Object.nestingDepth] at hvalDep ⊢
              rw [hvalDep]
              exact hdep
        | none =>
          exact ⟨ho', fun x hx => (List.mem_cons.mp hx).elim (fun e => e ▸ hself) (hr' x)⟩
      | none =>
        exact ⟨ho', fun x hx => (List.mem_cons.mp hx).elim (fun e => e ▸ hself) (hr' x)⟩
  exact hinv hd

private theorem compressed_item_nestingDepth {raw : ByteArray} {first : Nat} {limits : Limits}
    {pair : (Nat × Nat) × Nat} {out : Nat × Except Fault Object}
    (h : (do
      let start := first + pair.1.2
      match objectsAt (raw.extract start pair.2) 0 true limits.depth with
      | .ok (([.reference ..], _), _) => return (pair.1.1, .error ⟨start, .object⟩)
      | .ok (([object], .dataEnd), _) => return (pair.1.1, .ok object)
      | .ok _ => return (pair.1.1, .error ⟨start, .object⟩)
      | .error (.wrong fault) => return (pair.1.1, .error ⟨start + fault.place, fault.wrong⟩)
      | .error stop => throw stop : Except Stop (Nat × Except Fault Object)) = .ok out) :
    ∀ obj, out.2 = .ok obj → obj.nestingDepth ≤ limits.depth := by
  intro obj hobj
  cases ho : objectsAt (raw.extract (first + pair.1.2) pair.2) 0 true limits.depth with
  | error e =>
    cases e with
    | wrong _ => simp [ho, pure, Except.pure] at h; cases h; cases hobj
    | _ => simp [ho, throw, throwThe, MonadExceptOf.throw] at h
  | ok res =>
    have hdep := objectsAt_nestingDepth ho
    rcases res with ⟨⟨objs, ending'⟩, _⟩
    simp only [ho] at h
    cases objs with
    | nil => simp [pure, Except.pure] at h; cases h; cases hobj
    | cons o rest =>
      cases rest with
      | cons _ _ => simp [pure, Except.pure] at h; cases h; cases hobj
      | nil =>
        cases o with
        | reference _ _ => simp [pure, Except.pure] at h; cases h; cases hobj
        | _ =>
          cases ending' with
          | word _ => simp [pure, Except.pure] at h; cases h; cases hobj
          | dataEnd =>
            simp only [pure, Except.pure, Except.ok.injEq] at h
            rw [← h] at hobj
            simp only [Except.ok.injEq] at hobj
            rw [← hobj]
            exact hdep _ List.mem_cons_self

private theorem compressed_nestingDepth {place : Place} {entries : Dictionary} {data : ByteArray} {limits : Limits}
    {found : Array (Nat × Except Fault Object)}
    (h : File.compressed place entries data limits = .ok found) :
    ∀ pair ∈ found, ∀ obj, pair.2 = .ok obj → obj.nestingDepth ≤ limits.depth := by
  unfold File.compressed at h
  simp only [bind, Except.bind] at h
  cases ht : Gen.ObjectStream.get place entries Gen.ObjectStream.Type with
  | none => simp [ht] at h
  | some t =>
    cases t with
    | name tn =>
      by_cases htn : tn = "ObjStm"
      · subst htn
        cases hn : (Gen.ObjectStream.get place entries Gen.ObjectStream.N).bind Object.natural? with
        | none => simp [ht, hn] at h
        | some count =>
          cases hf : (Gen.ObjectStream.get place entries Gen.ObjectStream.First).bind Object.natural? with
          | none => simp [ht, hn, hf] at h
          | some first =>
            simp only [ht, hn, hf] at h
            cases hdec : decoded place entries data limits with
            | error e => simp [hdec] at h
            | ok raw =>
              simp only [hdec] at h
              cases hhdr : objectsAt (raw.extract 0 first) 0 true limits.depth with
              | error e => simp [hhdr] at h
              | ok hdr =>
                rcases hdr with ⟨⟨header, ending⟩, _⟩
                simp only [hhdr] at h
                cases hpairs : File.pairs header with
                | none => simp [hpairs, throw, throwThe, MonadExceptOf.throw] at h
                | some numbers =>
                  simp only [hpairs] at h
                  split at h
                  · simp at h
                  · split at h
                    · cases h
                    · rename_i all hm
                      simp only [pure, Except.pure, Except.ok.injEq] at h
                      subst h
                      have hmem : ∀ {xs : List ((Nat × Nat) × Nat)} {ys : List (Nat × Except Fault Object)},
                          xs.mapM (fun (x : (Nat × Nat) × Nat) =>
                            (match objectsAt (raw.extract (first + x.1.2) x.2) 0 true limits.depth with
                            | Except.ok (([.reference _ _], _), _) => pure (x.1.1, Except.error ⟨first + x.1.2, .object⟩)
                            | Except.ok (([object], .dataEnd), _) => pure (x.1.1, Except.ok object)
                            | Except.ok _ => pure (x.1.1, Except.error ⟨first + x.1.2, .object⟩)
                            | Except.error (.wrong fault) => pure (x.1.1, Except.error ⟨first + x.1.2 + fault.place, fault.wrong⟩)
                            | Except.error stop => throw stop : Except Stop (Nat × Except Fault Object))) = .ok ys →
                          ∀ pair ∈ ys, ∀ obj, pair.2 = .ok obj → obj.nestingDepth ≤ limits.depth := by
                        intro xs
                        induction xs with
                        | nil =>
                          intro ys hy
                          simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at hy
                          subst hy
                          intro _ hp; cases hp
                        | cons x rest ih =>
                          intro ys hy
                          simp only [List.mapM_cons, bind, Except.bind] at hy
                          split at hy
                          · cases hy
                          · rename_i head hi
                            split at hy
                            · cases hy
                            · rename_i tail hr
                              simp only [pure, Except.pure, Except.ok.injEq] at hy
                              subst hy
                              intro pair hp obj hobj
                              rcases List.mem_cons.mp hp with rfl | htail
                              · exact compressed_item_nestingDepth (raw := raw) (first := first) (pair := x) hi obj hobj
                              · exact ih hr pair htail obj hobj
                      intro pair hp obj hobj
                      exact hmem hm pair (Array.mem_toList_iff.mpr hp) obj hobj
      · simp [ht, htn] at h
    | _ => simp [ht] at h

private theorem foldl_stream_objects_within {d : Nat} {found : Array (Nat × Except Fault Object)} {stream : Nat}
    (hf : ∀ pair ∈ found, ∀ obj, pair.2 = .ok obj → obj.nestingDepth ≤ d)
    {own : List (Nat × Nat)} {all : Objects} {faults : List Fault}
    (ho : ObjectsWithin d all) :
    ObjectsWithin d (own.foldl (init := (all, faults)) fun (all, faults) (number, index) =>
      let other : Fault := ⟨0, .inStream stream (.otherNumber number)⟩
      match (found[index]? : Option (Nat × Except Fault Object)) with
      | some (is, object) =>
        if is ≠ number then (all, other :: faults)
        else match object with
          | .ok object => (all.insert (number, 0) object, faults)
          | .error fault => (all, ⟨fault.place, .inStream stream (.inObject number fault.wrong)⟩ :: faults)
      | none => (all, other :: faults)).1 := by
  induction own generalizing all faults with
  | nil => exact ho
  | cons p rest ih =>
    rcases p with ⟨number, index⟩
    simp only [List.foldl_cons]
    cases hget : found[index]? with
    | none => exact ih ho
    | some pair =>
      rcases pair with ⟨is, objRes⟩
      have hmem : (is, objRes) ∈ found := Array.mem_of_getElem? hget
      by_cases hne : is = number
      · subst hne
        simp only [ne_eq, not_true_eq_false, ite_false]
        cases objRes with
        | error _ => exact ih ho
        | ok obj => exact ih (objectsWithin_insert ho (hf (is, .ok obj) hmem obj rfl))
      · simp only [ne_eq, hne, not_false_eq_true, ite_true]
        exact ih ho

private theorem withCompressed_within {version : Version} {security : Option Security} {limits : Limits}
    {locations : Locations} {objects objects' : Objects} {faults' : List Fault}
    (ho : ObjectsWithin limits.depth objects)
    (h : File.withCompressed version security limits locations objects = .ok (objects', faults')) :
    ObjectsWithin limits.depth objects' := by
  unfold File.withCompressed at h
  rw [Std.TreeMap.foldlM_eq_foldlM_toList] at h
  refine list_foldlM_except_inv (fun p : Objects × List Fault => ObjectsWithin limits.depth p.1) _ ?_ ho h
  intro ⟨all0, fl0⟩ ⟨stream, own⟩ ⟨all1, fl1⟩ hacc hstep
  dsimp only at hstep hacc ⊢
  cases hobj : objects[(stream, 0)]? with
  | none =>
    simp only [hobj, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hstep
    exact hstep.1.symm ▸ hacc
  | some obj =>
    cases obj with
    | stream entries data =>
      simp only [hobj] at hstep
      have handleRaw : ∀ {raw : ByteArray},
          (match File.compressed { version, objects } entries raw limits with
            | .ok found => Except.ok (own.foldl (init := (all0, fl0)) fun (all : Objects × List Fault) (p : Nat × Nat) =>
                let (all, faults) := all
                let (number, index) := p
                let other : Fault := ⟨0, .inStream stream (.otherNumber number)⟩
                match (found[index]? : Option (Nat × Except Fault Object)) with
                | some (is, object) =>
                  if is ≠ number then (all, other :: faults)
                  else match object with
                    | .ok object => (all.insert (number, 0) object, faults)
                    | .error fault => (all, ⟨fault.place, .inStream stream (.inObject number fault.wrong)⟩ :: faults)
                | none => (all, other :: faults))
            | .error (.wrong fault) => Except.ok (all0, ⟨fault.place, .inStream stream fault.wrong⟩ :: fl0)
            | .error stop => Except.error stop) = .ok (all1, fl1) →
          ObjectsWithin limits.depth all1 := by
        intro raw hraw
        cases hcomp : File.compressed { version, objects } entries raw limits with
        | error e =>
          cases e with
          | wrong fault =>
            simp only [hcomp, Except.ok.injEq, Prod.mk.injEq] at hraw
            exact hraw.1.symm ▸ hacc
          | unsupported _ | limit _ | password =>
            simp [hcomp] at hraw
        | ok found =>
          simp only [hcomp, Except.ok.injEq] at hraw
          have hfst : all1 = (own.foldl (init := (all0, fl0)) fun (all : Objects × List Fault) (p : Nat × Nat) =>
              let (all, faults) := all
              let (number, index) := p
              let other : Fault := ⟨0, .inStream stream (.otherNumber number)⟩
              match (found[index]? : Option (Nat × Except Fault Object)) with
              | some (is, object) =>
                if is ≠ number then (all, other :: faults)
                else match object with
                  | .ok object => (all.insert (number, 0) object, faults)
                  | .error fault => (all, ⟨fault.place, .inStream stream (.inObject number fault.wrong)⟩ :: faults)
              | none => (all, other :: faults)).1 := congrArg Prod.fst hraw.symm
          rw [hfst]
          exact foldl_stream_objects_within (compressed_nestingDepth hcomp) hacc
      cases security with
      | none =>
        exact handleRaw hstep
      | some sec =>
        cases hsd : sec.streamData { version, objects } false stream 0 entries data with
        | none =>
          simp only [hsd, Option.elim, Except.ok.injEq, Prod.mk.injEq] at hstep
          exact hstep.1.symm ▸ hacc
        | some raw =>
          simp only [hsd, Option.elim] at hstep
          exact handleRaw hstep
    | null | boolean _ | integer _ | real _ | string _ | name _ | array _ | dictionary _ | reference _ _ =>
      simp only [hobj, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hstep
      exact hstep.1.symm ▸ hacc

private theorem withoutEncryption_within {d : Nat} {place : Place} {security : Security}
    (ho : ObjectsWithin d place.objects) :
    ObjectsWithin d (File.withoutEncryption place security).1 := by
  unfold File.withoutEncryption
  rw [Std.TreeMap.foldl_eq_foldl_toList]
  have go : ∀ {xs : List ((Nat × Nat) × Object)} {objs : Objects} {fls : List Fault},
      ObjectsWithin d objs → (∀ p ∈ xs, p.2.nestingDepth ≤ d) →
      ObjectsWithin d (xs.foldl (init := (objs, fls)) fun (objects, faults) ((number, generation), object) =>
        match object with
        | .stream entries data =>
          match security.streamData place ((if security.embedded = security.streams then ({} : File.Numbers) else File.embeddedFiles place).contains number) number generation entries data with
          | some data => (objects.insert (number, generation) (.stream entries data), faults)
          | none => (objects.erase (number, generation), ⟨0, .inStream number .encryption⟩ :: faults)
        | _ => (objects, faults)).1 := by
    intro xs
    induction xs with
    | nil => intro objs fls h _; exact h
    | cons p rest ih =>
      intro objs fls h hxs
      rcases p with ⟨⟨number, generation⟩, obj⟩
      have hself : obj.nestingDepth ≤ d := hxs ((number, generation), obj) List.mem_cons_self
      have hrest : ∀ q ∈ rest, q.2.nestingDepth ≤ d := fun q hq => hxs q (List.mem_cons_of_mem _ hq)
      simp only [List.foldl_cons]
      cases obj with
      | stream entries data =>
        cases hsd : security.streamData place ((if security.embedded = security.streams then ({} : File.Numbers) else File.embeddedFiles place).contains number) number generation entries data with
        | some data' =>
          simp only [hsd]
          exact ih (objectsWithin_insert h hself) hrest
        | none =>
          simp only [hsd]
          exact ih (objectsWithin_erase h) hrest
      | _ => exact ih h hrest
  refine go ho fun p hp => ho p.1 p.2 (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hp)

/-! ## Filter size limits (spec 070 FR15) -/

/-- spec 070 FR15: `Filter.runLength` never returns more than `atMost` bytes. -/
theorem Filter.runLength_size_le {data output : ByteArray} {atMost used : Nat}
    (h : Filter.runLength data atMost = .ok (output, used)) :
    output.size ≤ atMost := by
  have go : ∀ {fuel pos : Nat} {before output : ByteArray} {used : Nat},
      Filter.runLengthFrom data atMost fuel pos before = .ok (output, used) →
      output.size ≤ atMost := by
    intro fuel
    induction fuel with
    | zero => intro _ _ _ _ h; simp [Filter.runLengthFrom] at h
    | succ fuel ih =>
      intro pos before output used h
      unfold Filter.runLengthFrom at h
      cases hget : data[pos]? with
      | none => simp [hget] at h
      | some len =>
        simp only [hget] at h
        by_cases hlim : atMost < before.size
        · simp [hlim] at h
        · simp only [hlim, ite_false] at h
          by_cases h128 : len.toNat = 128
          · simp only [h128, ite_true, Except.ok.injEq, Prod.mk.injEq] at h
            rw [← h.1]
            omega
          · simp only [h128, ite_false] at h
            by_cases hlt : len.toNat < 128
            · simp only [hlt, ite_true] at h
              split at h
              · exact ih h
              · cases h
            · simp only [hlt, ite_false] at h
              split at h
              · exact ih h
              · cases h
  exact go h

/-- spec 070 FR15: `Filter.Lzw.decode` never returns more than `atMost` bytes. -/
theorem Filter.Lzw.decode_size_le {data output : ByteArray} {early atMost used : Nat}
    (h : Filter.Lzw.decode data early atMost = .ok (output, used)) :
    output.size ≤ atMost := by
  unfold Filter.Lzw.decode at h
  simp only [bind, Except.bind] at h
  cases hr : Filter.Lzw.run data early atMost (8 * data.size / 9 + 1) 0 9 #[] none .empty with
  | error e => simp [hr] at h
  | ok pair =>
    rcases pair with ⟨out, u⟩
    simp only [hr] at h
    by_cases hlim : atMost < out.size
    · simp [hlim] at h
    · simp only [hlim, ite_false, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      rw [← h.1]
      omega

/-! ## Main theorem (spec 070 FR15, FR22) -/

/-- spec 070 FR15, FR22: when `File.read` succeeds, every returned bound respects the input and `limits`. -/
theorem read_ok_bounds {bytes : ByteArray} {limits : Limits} {password : Option String}
    {envelopes : Option Security.PublicKey.OpenEnvelope} {file : File}
    (h : File.read bytes limits password envelopes = .ok file) :
    file.bytes.size ≤ bytes.size ∧
    file.sections.length ≤ 2 * (bytes.size + 1) ∧
    (∀ sec ∈ file.sections, ∀ p ∈ sec.trailer, p.2.nestingDepth ≤ limits.depth) ∧
    (∀ (k : Nat × Nat) (obj : Object), file.objects[k]? = some obj → obj.nestingDepth ≤ limits.depth) := by
  unfold File.read at h
  simp only [bind, Except.bind] at h
  cases hfind : find? bytes "%PDF-" bytes.size 0 with
  | none => simp [hfind] at h
  | some start =>
    simp only [hfind] at h
    let sliced := bytes.extract start bytes.size
    have hsliced : sliced.size ≤ bytes.size := by
      simp [sliced, ByteArray.size_extract]
    change (do
      let version ← (headerAt sliced 0 : Except Stop Version)
      let sections ← sectionsFrom sliced limits (sliced.size + 1) (← (lastSection sliced : Except Stop Nat)) []
      let locations := locations sections
      let (definitions, faults) ← File.definitions sliced locations limits
      let (streams, plain) := definitions.partition (·.data.isSome)
      let objects : Objects := plain.foldl (init := {}) fun objects own => objects.insert (own.number, own.generation) own.value
      let trailer := (sections.head?.map (·.trailer)).getD []
      let security ← Security.of? { version, objects } trailer password envelopes
      let (objects, faults) : Objects × List Fault := if security.isNone then (objects, faults) else plain.foldl (init := (objects, faults))
        fun (objects, faults) own => match File.unlocked security own with
          | some value => (objects.insert (own.number, own.generation) value, faults)
          | none => (objects.erase (own.number, own.generation), ⟨0, .inObject own.number .encryption⟩ :: faults)
      let (objects, streams, more) := File.withStreams sliced version security streams objects
      let (objects, wrong) ← File.withCompressed version security limits locations objects
      let (objects, streams, last) := File.withStreams sliced version security streams objects
      let without := streams.map fun own => ⟨own.data.getD 0, .length⟩
      let security := security.map (·.withMetadata { version, objects } trailer)
      let (objects, sealed) := (security.map (File.withoutEncryption { version, objects })).getD (objects, [])
      let others := (security.map Security.faults).getD [] ++ File.trailerFaults { version, objects } trailer
      return { bytes := sliced, version, sections, objects, security, faults := faults ++ more ++ wrong ++ last ++ without ++ sealed ++ others } : Except Stop File) = .ok file at h
    simp only [bind, Except.bind] at h
    cases hhdr : headerAt sliced 0 with
    | error e => simp [hhdr, liftM, monadLift, MonadLift.monadLift, Except.mapError] at h
    | ok version =>
      simp only [hhdr, liftM, monadLift, MonadLift.monadLift, Except.mapError] at h
      cases hlast : lastSection sliced with
      | error e => simp [hlast] at h
      | ok xrefPos =>
        simp only [hlast] at h
        cases hsecs : sectionsFrom sliced limits (sliced.size + 1) xrefPos [] with
        | error e => simp [hsecs] at h
        | ok sections =>
          rcases sectionsFrom_bounds hsecs with ⟨hsecLen, hsecDep⟩
          simp only [hsecs] at h
          cases hdefs : File.definitions sliced (locations sections) limits with
          | error e => simp [hdefs] at h
          | ok defPair =>
            rcases defPair with ⟨defs, faults⟩
            have hdefProps := definitions_props hdefs
            simp only [hdefs] at h
            rcases hpart : defs.partition (·.data.isSome) with ⟨streams, plain⟩
            have hstreamsProps : ∀ d ∈ streams, DefnOk limits.depth d := fun d hd =>
              hdefProps d ((List.mem_filter.mp (by rw [List.partition_eq_filter_filter] at hpart; exact (Prod.mk.inj hpart).1 ▸ hd)).1)
            have hplainDep : ∀ d ∈ plain, d.value.nestingDepth ≤ limits.depth := fun d hd =>
              (hdefProps d ((List.mem_filter.mp (by rw [List.partition_eq_filter_filter] at hpart; exact (Prod.mk.inj hpart).2 ▸ hd)).1)).1
            simp only [hpart] at h
            let objs0 : Objects := plain.foldl (init := {}) fun objects own => objects.insert (own.number, own.generation) own.value
            have hobjs0 : ObjectsWithin limits.depth objs0 := foldl_insert_within (objectsWithin_empty _) hplainDep
            cases hsecOpt : Security.of? { version, objects := objs0 } ((sections.head?.map (·.trailer)).getD []) password envelopes with
            | error e =>
              rw [hsecOpt] at h
              cases h
            | ok security =>
              simp only [objs0] at hsecOpt
              simp only [hsecOpt] at h
              have hobjs1 : ObjectsWithin limits.depth
                  (if security.isNone then (objs0, faults) else plain.foldl (init := (objs0, faults))
                    fun (objects, faults) own => match File.unlocked security own with
                      | some value => (objects.insert (own.number, own.generation) value, faults)
                      | none => (objects.erase (own.number, own.generation), ⟨0, .inObject own.number .encryption⟩ :: faults)).1 := by
                split
                · exact hobjs0
                · exact foldl_unlock_within hobjs0 hplainDep
              rcases hws1 : File.withStreams sliced version security streams
                  (if security.isNone then (objs0, faults) else plain.foldl (init := (objs0, faults))
                    fun (objects, faults) own => match File.unlocked security own with
                      | some value => (objects.insert (own.number, own.generation) value, faults)
                      | none => (objects.erase (own.number, own.generation), ⟨0, .inObject own.number .encryption⟩ :: faults)).1 with ⟨objs2, streams2, more⟩
              have ⟨hobjs2, hstreams2⟩ : ObjectsWithin limits.depth objs2 ∧ ∀ defn ∈ streams2, DefnOk limits.depth defn := by
                have hb := withStreams_bounds (bytes := sliced) (version := version) (security := security) hobjs1 hstreamsProps
                rw [hws1] at hb
                exact hb
              have hws1' := hws1
              simp only [objs0] at hws1'
              rw [hws1'] at h
              cases hwc : File.withCompressed version security limits (locations sections) objs2 with
              | error e => simp [hwc] at h
              | ok compPair =>
                rcases compPair with ⟨objs3, wrong⟩
                have hobjs3 : ObjectsWithin limits.depth objs3 := withCompressed_within hobjs2 hwc
                simp only [hwc] at h
                rcases hws2 : File.withStreams sliced version security streams2 objs3 with ⟨objs4, streams4, last⟩
                have ⟨hobjs4, _⟩ : ObjectsWithin limits.depth objs4 ∧ ∀ defn ∈ streams4, DefnOk limits.depth defn := by
                  have hb := withStreams_bounds (bytes := sliced) (version := version) (security := security) hobjs3 hstreams2
                  simpa [hws2] using hb
                simp only [hws2, pure, Except.pure, Except.ok.injEq] at h
                subst h
                dsimp only
                refine ⟨hsliced, by omega, hsecDep, ?_⟩
                cases hsecMap : security.map (·.withMetadata { version, objects := objs4 } ((sections.head?.map (·.trailer)).getD [])) with
                | none =>
                  intro k obj hget
                  simp only [Option.map_none, Option.getD_none] at hget
                  exact hobjs4 k obj hget
                | some sec =>
                  intro k obj hget
                  simp only [Option.map_some, Option.getD_some] at hget
                  exact withoutEncryption_within (place := { version, objects := objs4 }) (security := sec) hobjs4 k obj hget

/-- spec 070 FR15, FR22: reading terminates for every byte array, limit configuration, password and envelope opener, returning either a
document within its limits or a named `Stop`. -/
theorem read_total (bytes : ByteArray) (limits : Limits := {}) (password : Option String := none)
    (envelopes : Option Security.PublicKey.OpenEnvelope := none) :
    (∃ file,
        File.read bytes limits password envelopes = .ok file ∧
        file.bytes.size ≤ bytes.size ∧
        file.sections.length ≤ 2 * (bytes.size + 1) ∧
        (∀ sec ∈ file.sections, ∀ p ∈ sec.trailer, p.2.nestingDepth ≤ limits.depth) ∧
        (∀ (k : Nat × Nat) (obj : Object), file.objects[k]? = some obj → obj.nestingDepth ≤ limits.depth)) ∨
    (∃ stop, File.read bytes limits password envelopes = .error stop) := by
  cases h : File.read bytes limits password envelopes with
  | ok file => exact Or.inl ⟨file, rfl, read_ok_bounds h⟩
  | error stop => exact Or.inr ⟨stop, rfl⟩

/-- spec 070 FR15, FR22: every entry value in the active trailer of a successfully read file has nesting depth at most `limits.depth`. -/
theorem read_trailer_nestingDepth_le {bytes : ByteArray} {limits : Limits} {password : Option String}
    {envelopes : Option Security.PublicKey.OpenEnvelope} {file : File}
    (h : File.read bytes limits password envelopes = .ok file) :
    ∀ p ∈ file.trailer, p.2.nestingDepth ≤ limits.depth := by
  have hsecs := (read_ok_bounds h).2.2.1
  unfold File.trailer
  cases hhead : file.sections with
  | nil => simp
  | cons sec rest =>
    intro p hp
    exact hsecs sec (by simp [hhead]) p (by simpa using hp)

end Pdf
