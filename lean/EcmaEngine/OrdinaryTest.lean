import EcmaEngine.KeptTest
import EcmaEngine.Ordinary

/-!
# What the calls of an ordinary object return over time (§6.1.7.3, §10.1)

`ordinary_objects_keep` is `Setting.program_keeps` for ES2026 itself, without Annex B and with it. Then a program makes an object, gives it a constant and a property that can be written, calls each
essential internal method of it, closes it, and calls them again. Many calls run inside of others: [[DefineOwnProperty]] asks for the property first, and [[Set]] defines it. Here the calls are found
in the run, each with a proof that it is one (`seenIn`), so the theorem speaks of this history (`the_program_keeps`), and what it says is computed as well.
`tests/profiles/internal-methods-of-an-ordinary-object.js` asks three engines the same. Last come texts with one wrong step: the same program breaks a rule in each (spec 005 FR13).
-/

namespace EcmaEngine.OrdinaryTest

open Ecma Ecma.Machine Ecma.Invariants EcmaEngine.Invariants EcmaEngine.ShortcutCorrect KernelTest

/-- spec 010 FR12 (§6.1.7.3): **in every run, the calls of an ordinary object keep the rules for the essential internal methods.** That is so for ES2026 (`the_standard_is_fit`) and for it with Annex B
(`annexB_is_fit`), for every parser, with the exact model and with every other one whose answers change nothing that is there, and with every host that does nothing to objects that the rules forbid.
-/
theorem ordinary_objects_keep {text : Notation.Program} (fit : IsFit text) (parser : ParserOps) {M : Ecma.Model} {H : HostOps M} (ha : Additions.Answers M) (hh : HostKeeps (lower text parser).plain H) {at_ : Nat → Config M H}
    {last : Nat} {o : Ref} {main : AlgId} {args : List (Value M)} {h : H.State} (hs : start (lower text parser).plain H main args h = .ok (at_ 0)) (hn : (isOnlyNamed main || isOfItsObject main) = false)
    (hr : IsRun (lower text parser).plain H at_ last) (calls : List (Seen (lower text parser).plain at_ o)) (order : (calls.map (·.ends)).Pairwise (· < ·)) (hlast : ∀ c ∈ calls, c.ends ≤ last)
    (ordinary : ∀ c ∈ calls, (∀ c' ∈ calls, c.begins ≤ c'.begins) → IsOrdinary (at_ c.begins).store o) :
    ∀ r ∈ rules .undefined (fun _ _ => false), keeps r (history calls) = true :=
  (fit.setting ha hh).program_keeps hs hn hr calls order hlast fun c hc h => (ordinary c hc h).faithful

/-! ## A program -/

abbrev M : Ecma.Model := EcmaEngine.model .v8

/-- The object, and the getter that the program makes, in its locals. -/
def o : Exp := .var 0
def key (s : Utf16) : Exp := .lit (.string s)
def one : Exp := .lit (.number (.rational 1 1))
def two : Exp := .lit (.number (.rational 2 1))
def descriptor (fields : List Name) (values : List Exp) : Exp := .record n%"Property Descriptor" fields values

def call (m : Name) (args : List Exp) : Instr := .call 1 (.internalMethod m) (o :: args)

/-- Each essential internal method of an object, before and after it can't be extended any more. -/
def callEach : List Instr := [
  call n%"IsExtensible" [], call n%"GetPrototypeOf" [], call n%"SetPrototypeOf" [.var 2], call n%"GetPrototypeOf" [],
  call n%"GetOwnProperty" [key u%"constant"], call n%"GetOwnProperty" [key u%"variable"], call n%"GetOwnProperty" [key u%"missing"],
  call n%"DefineOwnProperty" [key u%"constant", descriptor [n%"Value"] [one]], call n%"DefineOwnProperty" [key u%"constant", descriptor [n%"Value"] [two]],
  call n%"DefineOwnProperty" [key u%"missing", descriptor [n%"Value", n%"Configurable"] [one, .lit (.bool true)]],
  call n%"HasProperty" [key u%"constant"], call n%"Get" [key u%"constant", o], call n%"Get" [key u%"variable", o], call n%"Set" [key u%"constant", two, o], call n%"Set" [key u%"variable", two, o],
  call n%"GetOwnProperty" [key u%"variable"], call n%"Delete" [key u%"constant"], call n%"Delete" [key u%"missing"], call n%"OwnPropertyKeys" [], call n%"PreventExtensions" []]

def main : Proc where
  id := n%"The main algorithm of a test that calls the internal methods of an ordinary object"
  size := 3
  onLimit := .passes
  code := ⟨(([
    .call 0 (.alg n%"OrdinaryObjectCreate") [.lit .null], .call 2 (.alg n%"OrdinaryObjectCreate") [.lit .null],
    call n%"DefineOwnProperty" [key u%"constant", descriptor [n%"Value", n%"Writable", n%"Enumerable", n%"Configurable"] [one, .lit (.bool false), .lit (.bool true), .lit (.bool false)]],
    call n%"DefineOwnProperty" [key u%"variable", descriptor [n%"Value", n%"Writable", n%"Enumerable", n%"Configurable"] [one, .lit (.bool true), .lit (.bool true), .lit (.bool false)]]] : List Instr)
      ++ callEach ++ callEach ++ [Instr.ret one]).map fun i => ⟨0, i⟩⟩

def program : Machine.Program := adding main es2026.plain

/-! ## The calls in a run -/

section
variable {H : HostOps M} {P : Machine.Program}

/-- The configurations of a run, as many as there are up to a bound: the last one is that in which it is done, stops, asks for a choice or has no more steps. -/
def trail (P : Machine.Program) (H : HostOps M) : Nat → Config M H → List (Config M H)
  | 0, c => [c]
  | n + 1, c => match step P H c with
    | .next c' => c :: trail P H n c'
    | _ => [c]

theorem trail_cons {n : Nat} {c : Config M H} : ∃ rest, trail P H n c = c :: rest := by
  cases n with
  | zero => exact ⟨[], rfl⟩
  | succ n => unfold trail; split <;> exact ⟨_, rfl⟩

/-- They are a run, one step after the other. -/
theorem trail_steps : ∀ {n : Nat} {c : Config M H} {i : Nat} {d d' : Config M H}, (trail P H n c)[i]? = some d → (trail P H n c)[i + 1]? = some d' → step P H d = .next d'
  | 0, c, i, d, d', _, h => by cases h
  | n + 1, c, i, d, d', h, h' => by
    unfold trail at h h'
    split at h
    · next c₁ hc =>
      simp only [hc] at h'
      cases i with
      | zero =>
        cases h
        obtain ⟨rest, hr⟩ := trail_cons (P := P) (n := n) (c := c₁)
        have h' : (trail P H n c₁)[0]? = some d' := h'
        rw [hr] at h'; cases h'; exact hc
      | succ i => exact trail_steps (n := n) (i := i) h h'
    · next hc =>
      split at h'
      · next c₁ hc' => exact absurd hc' (hc c₁)
      · cases i <;> cases h'

/-- The configuration at a place of a run; behind its end, the last one. -/
def at' (cs : Array (Config M H)) (c : Config M H) (i : Nat) : Config M H := cs[i]?.getD c

theorem trail_isRun {n : Nat} {c : Config M H} {cs : Array (Config M H)} (h : cs = (trail P H n c).toArray) : IsRun P H (at' cs c) (cs.size - 1) := by
  intro i hi
  subst h
  simp only [List.size_toArray] at hi
  have h₁ : i < (trail P H n c).length := by omega
  have h₂ : i + 1 < (trail P H n c).length := by omega
  refine ⟨none, step_spec.2 (.inl ⟨trail_steps (n := n) (c := c) (i := i) ?_ ?_, rfl⟩)⟩
  · simp only [at', List.getElem?_toArray, List.getElem?_eq_getElem h₁, Option.getD_some]
  · simp only [at', List.getElem?_toArray, List.getElem?_eq_getElem h₂, Option.getD_some]

/-- The normal completion with a value, when that is what a local has. -/
def normalIn? (v : Value M) : Option { w : Value M // v = normal w } :=
  match v with
  | .completion t w (.enum x) => if h : t = n%"normal" ∧ x = n%"empty" then some ⟨w, by obtain ⟨rfl, rfl⟩ := h; rfl⟩ else none
  | _ => none

/-- A place in a run, whose step performs a call of an internal method of `o`. -/
structure Performs (P : Machine.Program) (at_ : Nat → Config M H) (o : Ref) (i : Nat) where
  (a : AlgId) (pc : Nat) (L : Locals M) (dst : Nat) (rest : List (Frame M.toSorts))
  (p : Notation.StepPath) (d : Nat) (m : Name) (es : List Exp) (args : List (Value M)) (σ : M.Store)
  frames : (at_ i).frames = .alg a pc L dst :: rest
  instr : Machine.fetch P a pc = some ⟨p, .call d (.internalMethod m) es⟩
  local_ : d < L.size
  values : Machine.evalArgs (env P (at_ i) rest) L es (at_ i).store = .ok (.obj o :: args) σ

def performs? (P : Machine.Program) (at_ : Nat → Config M H) (o : Ref) (i : Nat) : Option (Performs P at_ o i) :=
  match hf : (at_ i).frames with
  | .alg a pc L dst :: rest => match hi : Machine.fetch P a pc with
    | some ⟨p, .call d (.internalMethod m) es⟩ => if hd : d < L.size then
        match hv : Machine.evalArgs (env P (at_ i) rest) L es (at_ i).store with
        | .ok (.obj r :: args) σ => if h : r = o then some ⟨a, pc, L, dst, rest, p, d, m, es, args, σ, hf, hi, hd, by rw [hv, h]⟩ else none
        | _ => none
      else none
    | _ => none
  | _ => none

/-- Where a call ends that the step after `i` performs: the first configuration behind it with no more activations than there were. -/
def endOf (at_ : Nat → Config M H) (bound i : Nat) : (fuel j : Nat) → (∀ k, i < k → k < j → bound < (at_ k).frames.length) → Option { j : Nat // ∀ k, i < k → k < j → bound < (at_ k).frames.length }
  | 0, _, _ => none
  | fuel + 1, j, h => if hj : bound < (at_ j).frames.length then
      endOf at_ bound i fuel (j + 1) fun k h₁ h₂ => if e : k = j then e ▸ hj else h k h₁ (by omega)
    else some ⟨j, h⟩

/-- A key as a value. -/
def keyIn? (v : Value M) : Option { k : Key M.toSorts // v = k.val } :=
  match v with
  | .str s => some ⟨.str s, rfl⟩
  | .sym r => some ⟨.sym r, rfl⟩
  | _ => none

/-- The keys in a List. -/
def keysIn? : (vs : List (Value M)) → Option { ks : List (Key M.toSorts) // vs = ks.map Key.val }
  | [] => some ⟨[], rfl⟩
  | v :: vs => match keyIn? v, keysIn? vs with
    | some ⟨k, h⟩, some ⟨ks, h'⟩ => some ⟨k :: ks, by rw [h, h']; rfl⟩
    | _, _ => none

abbrev Observed := Observation (Key M.toSorts) (LanguageValue M.toSorts)

/-- What a call of an internal method is as an observation, by its name, its arguments and its value. -/
def observes? (o : Ref) (σ σ' : M.Store) (m : Name) (args : List (Value M)) (v : Value M) : Option { obs : Observed // Observes o σ σ' m args v obs } :=
  if h : m = n%"GetPrototypeOf" then match args with
    | [] => some ⟨.getPrototypeOf (prototypeOf v), by rw [h]; exact .getPrototypeOf⟩
    | _ => none
  else if h : m = n%"SetPrototypeOf" then match args, v with
    | [w], .bool r => some ⟨.setPrototypeOf (prototypeOf w) r, by rw [h]; exact .setPrototypeOf⟩
    | _, _ => none
  else if h : m = n%"IsExtensible" then match args, v with
    | [], .bool r => some ⟨.isExtensible r, by rw [h]; exact .isExtensible⟩
    | _, _ => none
  else if h : m = n%"PreventExtensions" then match args, v with
    | [], .bool r => some ⟨.preventExtensions r, by rw [h]; exact .preventExtensions⟩
    | _, _ => none
  else if h : m = n%"GetOwnProperty" then match args, v with
    | [k], .undefined => match keyIn? k with
      | some ⟨k, hk⟩ => some ⟨.getOwnProperty k none, by rw [h, hk]; exact .noProperty⟩
      | none => none
    | [k], .record c => match keyIn? k, hd : toldOf σ' c with
      | some ⟨k, hk⟩, some d => some ⟨.getOwnProperty k (some d), by rw [h, hk]; exact .property hd⟩
      | _, _ => none
    | _, _ => none
  else if h : m = n%"DefineOwnProperty" then match args, v with
    | [k, .record d], .bool r => match keyIn? k with
      | some ⟨k, hk⟩ => some ⟨.defineOwnProperty k (askedFor σ d) r, by rw [h, hk]; exact .defineOwnProperty⟩
      | none => none
    | _, _ => none
  else if h : m = n%"HasProperty" then match args, v with
    | [k], .bool r => match keyIn? k with
      | some ⟨k, hk⟩ => some ⟨.hasProperty k r, by rw [h, hk]; exact .hasProperty⟩
      | none => none
    | _, _ => none
  else if h : m = n%"Get" then match args with
    | [k, _] => if hv : v.isLanguageValue = true then match keyIn? k with
        | some ⟨k, hk⟩ => some ⟨.get k ⟨v, hv⟩, by rw [h, hk]; exact .get (v := ⟨v, hv⟩)⟩
        | none => none
      else none
    | _ => none
  else if h : m = n%"Set" then match args, v with
    | [k, w, _], .bool r => if hw : w.isLanguageValue = true then match keyIn? k with
        | some ⟨k, hk⟩ => some ⟨.set k ⟨w, hw⟩ r, by rw [h, hk]; exact .set (w := ⟨w, hw⟩)⟩
        | none => none
      else none
    | _, _ => none
  else if h : m = n%"Delete" then match args, v with
    | [k], .bool r => match keyIn? k with
      | some ⟨k, hk⟩ => some ⟨.delete k r, by rw [h, hk]; exact .delete⟩
      | none => none
    | _, _ => none
  else if h : m = n%"OwnPropertyKeys" then match args, v with
    | [], .list l => match keysIn? (M.elems σ' l) with
      | some ⟨ks, hk⟩ => some ⟨.ownPropertyKeys ks, by rw [h]; exact .ownPropertyKeys hk⟩
      | none => none
    | _, _ => none
  else none

/-- The call that the step after a place performs, when it is one of `o` that returned normally and that is seen. -/
def seenAt (P : Machine.Program) (at_ : Nat → Config M H) (last : Nat) (o : Ref) (i : Nat) : Option { c : Seen P at_ o // c.begins = i } :=
  match performs? P at_ o i with
  | none => none
  | some w => match endOf at_ (w.rest.length + 1) i last (i + 1) fun k h₁ h₂ => by omega with
    | none => none
    | some ⟨j, hj⟩ =>
      if hij : i < j then match hf : (at_ j).frames with
        | .alg a pc L dst :: rest => match normalIn? (local? L w.d) with
          | some ⟨v, hv⟩ =>
            if he : a = w.a ∧ pc = w.pc + 1 ∧ dst = w.dst ∧ rest = w.rest ∧ L = setLocal w.L w.d (normal v) then
              match observes? o (at_ (i + 1)).store (at_ j).store w.m w.args v with
              | some ⟨obs, ho⟩ => some ⟨{
                  begins := i, ends := j, method := w.m, args := w.args, value := v, observation := obs, observes := ho
                  call := ⟨hij, w.a, w.pc, w.L, w.dst, w.rest, w.p, w.d, w.es, w.σ, w.frames, w.instr, w.local_, w.values, hj, by
                    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := he; exact hf⟩ }, rfl⟩
              | none => none
            else none
          | none => none
        | _ => none
      else none

/-- All of these calls of a run, in the order in which they returned. -/
def seenIn (P : Machine.Program) (at_ : Nat → Config M H) (last : Nat) (o : Ref) : List (Seen P at_ o) :=
  ((List.range last).filterMap fun i => (seenAt P at_ last o i).map (·.1)).mergeSort fun c c' => Nat.ble c.ends c'.ends

end

/-! ## What the theorem says of this program -/

/-- The check accepts the main algorithm: it changes the object by its internal methods alone. -/
theorem main_is_checked : flows main (entriesOf main.id) = true ∧ minds main = true ∧ ((writing ++ keeping).all fun a => Nat.blt (ownerOf 8 a) main.id) = true := by decide +kernel

/-- What the model answers about calendars changes nothing that is there. -/
theorem answers : Additions.Answers M := by
  intro what args σ v τ h
  exact calendars_add (p := .v8) (answers := fun _ _ _ => none) what args v τ h

theorem setting : Setting M program host := (the_standard answers KernelTest.parser host_keeps).adding host_keeps main_is_checked.1 rfl main_is_checked.2.1 (by decide) main_is_checked.2.2

/-- Whether an object is an ordinary one (`IsOrdinary`), to be computed. -/
def isOrdinary (σ : M.Store) (o : Ref) : Bool :=
  (M.kind σ o == some n%"Object") && [n%"GetPrototypeOf", n%"IsExtensible", n%"PreventExtensions", n%"GetOwnProperty", n%"DefineOwnProperty", n%"HasProperty", n%"Get", n%"Set", n%"Delete", n%"OwnPropertyKeys",
    n%"SetPrototypeOf"].all (fun m => match M.field σ o m with | .absent => true | _ => false) && match M.field σ o n%"Extensible" with | .bool _ => true | _ => false

theorem isOrdinary_ok {σ : M.Store} {o : Ref} (h : isOrdinary σ o = true) : IsOrdinary σ o := by
  unfold isOrdinary at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := h
  have at_ {m : Name} (hm : m ∈ [n%"GetPrototypeOf", n%"IsExtensible", n%"PreventExtensions", n%"GetOwnProperty", n%"DefineOwnProperty", n%"HasProperty", n%"Get", n%"Set", n%"Delete", n%"OwnPropertyKeys",
      n%"SetPrototypeOf"]) : M.field σ o m = .absent := by
    have := List.all_eq_true.1 h₂ m hm
    split at this
    · next e => exact e
    · cases this
  refine ⟨eq_of_beq h₁, fun m hm => at_ ?_, .inl (at_ (by decide)), ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
    rcases hm with h | h | h | h | h | h | h | h | h | h <;> simp only [h, true_or, or_true]
  · split at h₃
    · next b e => exact ⟨b, e⟩
    · cases h₃

/-- The object that the first local of the main algorithm has, from when it has one. -/
def objectOf (cs : Array (Config M host)) (c : Config M host) : Option Ref := (List.range cs.size).findSome? fun i => match (at' cs c i).frames with
  | [.alg _ _ L _] => match local? L 0 with
    | .obj o => some o
    | _ => none
  | _ => none

/-- How many calls a program sees of the object that the first local of its main algorithm has, and the rules that they break, by their places. `conv` has the values of which the object makes other
ones. -/
def brokenBy (P : Machine.Program) (main : AlgId) (conv : Key M.toSorts → LanguageValue M.toSorts → Bool := fun _ _ => false) (steps : Nat := 20000) : Option (Nat × List Nat) :=
  match start P host main [] () with
  | .error _ => none
  | .ok c =>
    let cs := (trail P host steps c).toArray
    (objectOf cs c).map fun o =>
      let calls := seenIn P (at' cs c) (cs.size - 1) o
      let h := history calls
      (calls.length, ((rules (V := LanguageValue M.toSorts) .undefined conv).zipIdx.filter fun r => !keeps r.1 h).map (·.2))

/-- What is seen of an object in a run of any such program breaks no rule, if the object is a faithful one where each call begins. -/
theorem seen_keeps {P : Machine.Program} (s : Setting M P host) {main : AlgId} (hn : (isOnlyNamed main || isOfItsObject main) = false) {c : Config M host} (hs : start P host main [] () = .ok c) {cs : Array (Config M host)} {steps : Nat}
    (hc : cs = (trail P host steps c).toArray) (o : Ref) (order : ((seenIn P (at' cs c) (cs.size - 1) o).map (·.ends)).Pairwise (· < ·)) (ends : ∀ x ∈ seenIn P (at' cs c) (cs.size - 1) o, x.ends ≤ cs.size - 1)
    {conv : Key M.toSorts → LanguageValue M.toSorts → Bool} (faithful : ∀ x ∈ seenIn P (at' cs c) (cs.size - 1) o, IsFaithful P conv (at' cs c x.begins).store o) :
    ∀ r ∈ rules .undefined conv, keeps r (history (seenIn P (at' cs c) (cs.size - 1) o)) = true := by
  have h0 : at' cs c 0 = c := by
    subst hc
    obtain ⟨rest, hr⟩ := trail_cons (P := P) (H := host) (n := steps) (c := c)
    simp only [at', List.getElem?_toArray, hr]; rfl
  exact s.program_keeps (hs.trans (by rw [h0])) hn (trail_isRun hc) _ order ends fun x hx _ => faithful x hx

/-- spec 010 FR12 (§6.1.7.3): the theorem speaks of this history: whatever is computed, it has nothing that breaks a rule, if the object is an ordinary one where each call begins. -/
theorem the_program_keeps {c : Config M host} (hs : start program host main.id [] () = .ok c) {cs : Array (Config M host)} (hc : cs = (trail program host 20000 c).toArray) (o : Ref)
    (order : ((seenIn program (at' cs c) (cs.size - 1) o).map (·.ends)).Pairwise (· < ·)) (ends : ∀ x ∈ seenIn program (at' cs c) (cs.size - 1) o, x.ends ≤ cs.size - 1)
    (ordinary : ∀ x ∈ seenIn program (at' cs c) (cs.size - 1) o, isOrdinary (at' cs c x.begins).store o = true) :
    ∀ r ∈ rules .undefined (fun _ _ => false), keeps r (history (seenIn program (at' cs c) (cs.size - 1) o)) = true :=
  seen_keeps setting (by rfl) hs hc o order ends fun x hx => (isOrdinary_ok (ordinary x hx)).faithful

/-! ## Texts with a wrong step -/

/-- A program with other steps in one algorithm. -/
def changed (P : Machine.Program) (a : AlgId) (f : Array Line → Array Line) : Machine.Program :=
  let defs := P.defs.modify (fun ds => ds.map fun (id, d) => match d with
    | .proc q => if Nat.beq id a then (id, .proc { q with code := f q.code }) else (id, d)
    | .host => (id, d)) a
  { P with defs, index := noIndex defs }

/-- The instructions of a step stand in for those at a place. -/
def putting (i : Nat) (x : Instr) (code : Array Line) : Array Line := code.modify i fun l => { l with instr := x }

/-- spec 010 FR12, spec 005 FR13: the program sees 80 calls of its object, some of them while another one runs, and breaks no rule. In each of these texts one step is wrong, and the same program
breaks a rule:
- [[PreventExtensions]] returns *true* and does nothing (§10.1.4.1, step 1);
- a property that is not configurable is changed as any other (§10.1.6.3, step 5);
- and it is deleted (§10.1.10.1, step 3). -/
def found : List (Option (Nat × List Nat)) := [program, changed program n%"OrdinaryPreventExtensions" (putting 0 (.jump 0)), changed program n%"ValidateAndApplyPropertyDescriptor" (putting 15 (.jump 28)),
  changed program n%"OrdinaryDelete" (putting 4 (.jump 0))].map (brokenBy · main.id)

#guard found == [some (80, []), some (80, [3, 7, 9]), some (80, [4, 8, 11]), some (87, [4, 5, 10, 11, 15, 17])]

/-- What `the_program_keeps` asks of a run: the calls are in the order in which they returned, and the object is one of its kind where each of them begins. -/
def asked (P : Machine.Program) (main : AlgId) (isOne : M.Store → Ref → Bool) (steps : Nat := 20000) : Option Bool :=
  match start P host main [] () with
  | .error _ => none
  | .ok c =>
    let cs := (trail P host steps c).toArray
    (objectOf cs c).map fun o =>
      let calls := seenIn P (at' cs c) (cs.size - 1) o
      decide ((calls.map (·.ends)).Pairwise (· < ·)) && calls.all (fun x => Nat.ble x.ends (cs.size - 1)) && calls.all fun x => isOne (at' cs c x.begins).store o

/-- spec 005 FR13: none of it is assumed in vain. -/
def holds : Bool := asked program main.id isOrdinary == some true

#guard holds

end EcmaEngine.OrdinaryTest
