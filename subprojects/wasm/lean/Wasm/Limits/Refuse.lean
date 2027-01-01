import Wasm.Limits.Modules
import Wasm.Text.Parser

/-!
# Modules that are too large

"If the limits of an implementation are exceeded for a given module, then the implementation may reject the validation, compilation, or instantiation of that module with an implementation-specific error"
(`appendix/implementation.rst`, Structure). Here a module is refused as it is read, for its structure, its bytes or its text, and the error says which dimension has more than is allowed (spec 016 FR13).
-/

namespace Wasm.Limit

def Structure.all : List Structure :=
  [.types, .functions, .tables, .memories, .globals, .tags, .elementSegments, .dataSegments, .imports, .exports, .subtypesOfGroup, .subtypingDepth, .fields, .parameters, .results, .blockParameters, .blockResults, .locals, .instructions,
    .instructionsOfBlock, .blocks, .blockDepth, .tableLabels, .constantInstructions, .branchDistance, .branchDepth, .fixedArray, .elementSegment, .dataSegment, .name, .characters]

def Binary.all : List Binary := [.module, .section_, .code, .block, .constant, .sections]

def Text.all : List Text := [.source, .element, .token, .folded, .identifiers, .characters]

theorem Structure.every (d : Structure) : d ∈ Structure.all := by cases d <;> simp [Structure.all]
theorem Binary.every (d : Binary) : d ∈ Binary.all := by cases d <;> simp [Binary.all]
theorem Text.every (d : Text) : d ∈ Text.all := by cases d <;> simp [Text.all]

/-- Why there is no module: what is wrong with it, or the dimension of which it has more than is allowed, which is `most`. -/
inductive Refused (ε : Type) where
  | wrong (why : ε)
  | structure_ (d : Structure) (most : Nat)
  | binary (d : Binary) (most : Nat)
  | text (d : Text) (most : Nat)
deriving Repr, DecidableEq

instance {ε : Type} [ToString ε] : ToString (Refused ε) where
  toString
    | .wrong why => toString why
    | .structure_ d most => above d.text most
    | .binary d most => above d.text most
    | .text d most => above d.text most

/-- A module that was read, unless its structure has more than is allowed. -/
def structured {ε : Type} (a : Allowed) (m : Module) : Except (Refused ε) Module := match firstOver a.structure_ (Structure.of m) Structure.all with
  | some (d, most) => .error (.structure_ d most)
  | none => .ok m

/-- The module that some bytes are, if nothing of them and of it is more than is allowed. Locals are counted before there is a list of them: a few bytes can ask for billions. -/
def decode (a : Allowed) (bytes : ByteArray) (f : Features := {}) : Except (Refused Wasm.Binary.Error) Module := match firstOver a.binary (Binary.of bytes) Binary.all with
  | some (d, most) => .error (.binary d most)
  | none => match Wasm.Binary.decode bytes { locals := a.structure_ .locals } f, a.structure_ .locals with
    | .error .tooManyLocals, some most => .error (.structure_ .locals most)
    | .error why, _ => .error (.wrong why)
    | .ok m, _ => structured a m

/-- The module that a text is, if nothing of it is more than is allowed. Where the text has no tokens, they are not counted. -/
def parse (a : Allowed) (source : String) (f : Features := {}) : Except (Refused Wasm.Text.Error) Module :=
  let words := ((Wasm.Text.tokens source.toList).toOption.getD []).map (·.text)
  match firstOver a.text (Text.of source.toList words) Text.all with
  | some (d, most) => .error (.text d most)
  | none => match Wasm.Text.parse source f with
    | .error why => .error (.wrong why)
    | .ok m => structured a m

theorem structured_ok {ε : Type} {a : Allowed} {m m' : Module} : (structured a m : Except (Refused ε) Module) = .ok m' ↔ m' = m ∧ ∀ d, ¬Exceeded a.structure_ (Structure.of m) d := by
  rw [← firstOver_none Structure.every]
  unfold structured
  split
  · next e => rw [e]; simp
  · next e => rw [e]; simp [eq_comm]

theorem most_le {ns : List Nat} {most : Nat} : ns.foldl max 0 ≤ most ↔ ∀ n ∈ ns, n ≤ most := by
  suffices ∀ k, ns.foldl max k ≤ most ↔ k ≤ most ∧ ∀ n ∈ ns, n ≤ most from (this 0).trans (and_iff_right (Nat.zero_le _))
  induction ns with
  | nil => intro k; simp
  | cons n ns ih => intro k; rw [List.foldl_cons, ih, Nat.max_le, List.forall_mem_cons, and_assoc]

/-- The reader keeps to the limit on locals exactly where the module does. -/
theorem locals_allowed {a : Allowed} {m : Module} : Wasm.Binary.Limits.Allow { locals := a.structure_ .locals } m ↔ ¬Exceeded a.structure_ (Structure.of m) .locals := by
  show (∀ most ∈ a.structure_ .locals, ∀ f ∈ m.funcs, f.locals.length ≤ most) ↔ ¬∃ n, a.structure_ .locals = some n ∧ n < (m.funcs.map fun f => f.locals.length).foldl max 0
  constructor
  · rintro h ⟨n, e, less⟩
    refine absurd less (Nat.not_lt.mpr (most_le.mpr fun k mem => ?_))
    obtain ⟨f, there, rfl⟩ := List.mem_map.mp mem
    exact h n e f there
  · intro h most e f mem
    have le := Nat.le_of_not_lt fun less => h ⟨most, e, less⟩
    exact most_le.mp le _ (List.mem_map.mpr ⟨f, mem, rfl⟩)

/-- What the reader gives with a limit on locals is what it gives without one, where the limit is kept. -/
theorem read_iff {a : Allowed} {bytes : ByteArray} {f : Features} {m : Module} :
    Wasm.Binary.decode bytes { locals := a.structure_ .locals } f = .ok m ↔ Wasm.Binary.decode bytes {} f = .ok m ∧ ¬Exceeded a.structure_ (Structure.of m) .locals := by
  rw [Wasm.Binary.decode_within, Wasm.Binary.decode_within, locals_allowed, and_iff_left (show Wasm.Binary.Limits.Allow {} m from nofun)]

/-- spec 016 FR13: **bytes are refused for their size, or for that of their module, only where a limit is exceeded**, and what is not refused so is what `Binary.decode` reads. -/
theorem decode_iff {a : Allowed} {bytes : ByteArray} {f : Features} {m : Module} :
    decode a bytes f = .ok m ↔ Wasm.Binary.decode bytes {} f = .ok m ∧ (∀ d, ¬Exceeded a.binary (Binary.of bytes) d) ∧ ∀ d, ¬Exceeded a.structure_ (Structure.of m) d := by
  rw [← firstOver_none Binary.every]
  have read := read_iff (a := a) (bytes := bytes) (f := f) (m := m)
  unfold decode
  split
  · next e => rw [e]; simp
  · next e =>
    rw [e]
    have same : (∃ m', Wasm.Binary.decode bytes { locals := a.structure_ .locals } f = .ok m' ∧ structured (ε := Wasm.Binary.Error) a m' = .ok m) ↔
        Wasm.Binary.decode bytes {} f = .ok m ∧ (none : Option (Binary × Nat)) = none ∧ ∀ d, ¬Exceeded a.structure_ (Structure.of m) d := by
      constructor
      · rintro ⟨m', h, k⟩
        obtain ⟨rfl, all⟩ := structured_ok.mp k
        exact ⟨(read.mp h).1, rfl, all⟩
      · rintro ⟨h, _, all⟩; exact ⟨m, read.mpr ⟨h, all _⟩, structured_ok.mpr ⟨rfl, all⟩⟩
    rw [← same]
    split
    · next h _ => simp [h]
    · next _ _ h _ => simp [h]
    · next _ _ h => simp [h]

/-- spec 016 FR13: and the dimension that is named is exceeded. Of too many locals the reader doesn't say how many there are. -/
theorem decode_refuses {a : Allowed} {bytes : ByteArray} {f : Features} {r : Refused Wasm.Binary.Error} (h : decode a bytes f = .error r) :
    (∃ why, r = .wrong why ∧ Wasm.Binary.decode bytes { locals := a.structure_ .locals } f = .error why) ∨ (∃ d most, r = .binary d most ∧ a.binary d = some most ∧ most < Binary.of bytes d) ∨
      ∃ d most, r = .structure_ d most ∧ a.structure_ d = some most ∧
        ((d = .locals ∧ Wasm.Binary.decode bytes { locals := some most } f = .error .tooManyLocals) ∨ ∃ m, Wasm.Binary.decode bytes {} f = .ok m ∧ most < Structure.of m d) := by
  unfold decode at h
  split at h
  · next d most e => cases h; exact .inr (.inl ⟨d, most, rfl, (firstOver_some e).2⟩)
  · split at h
    · next most e e' =>
      cases h
      rw [e'] at e
      exact .inr (.inr ⟨_, _, rfl, e', .inl ⟨rfl, e⟩⟩)
    · next why e _ => cases h; exact .inl ⟨why, rfl, e⟩
    · next m e =>
      unfold structured at h
      split at h
      · next d most over =>
        cases h
        exact .inr (.inr ⟨d, most, rfl, (firstOver_some over).2.1, .inr ⟨m, (read_iff.mp e).1, (firstOver_some over).2.2⟩⟩)
      · cases h

/-- spec 016 FR13: the same for a text. -/
theorem parse_iff {a : Allowed} {source : String} {f : Features} {m : Module} :
    parse a source f = .ok m ↔ Wasm.Text.parse source f = .ok m ∧ (∀ d, ¬Exceeded a.text (Text.of source.toList (((Wasm.Text.tokens source.toList).toOption.getD []).map (·.text))) d) ∧ ∀ d, ¬Exceeded a.structure_ (Structure.of m) d := by
  rw [← firstOver_none Text.every]
  unfold parse
  dsimp only
  split
  · next e => rw [e]; simp
  · next e =>
    rw [e]
    split
    · next why e' => rw [e']; simp
    · next m' e' =>
      rw [e', structured_ok]
      constructor
      · rintro ⟨rfl, h⟩; exact ⟨rfl, rfl, h⟩
      · rintro ⟨h, _, h'⟩; cases h; exact ⟨rfl, h'⟩

/-- spec 016 FR13: so it is in a text. -/
theorem parse_refuses {a : Allowed} {source : String} {f : Features} {r : Refused Wasm.Text.Error} (h : parse a source f = .error r) :
    (∃ why, r = .wrong why ∧ Wasm.Text.parse source f = .error why) ∨
      (∃ d most, r = .text d most ∧ a.text d = some most ∧ most < Text.of source.toList (((Wasm.Text.tokens source.toList).toOption.getD []).map (·.text)) d) ∨
      ∃ d most, r = .structure_ d most ∧ a.structure_ d = some most ∧ ∃ m, Wasm.Text.parse source f = .ok m ∧ most < Structure.of m d := by
  unfold parse at h
  dsimp only at h
  split at h
  · next d most e => cases h; exact .inr (.inl ⟨d, most, rfl, (firstOver_some e).2⟩)
  · split at h
    · next why e => cases h; exact .inl ⟨why, rfl, e⟩
    · next m e =>
      unfold structured at h
      split at h
      · next d most over => cases h; exact .inr (.inr ⟨d, most, rfl, (firstOver_some over).2.1, m, e, (firstOver_some over).2.2⟩)
      · cases h

end Wasm.Limit
