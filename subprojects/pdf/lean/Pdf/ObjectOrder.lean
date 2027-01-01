import Pdf.Object

/-!
# Objects that say the same (ISO 32000-2, 7.3.7)

The entries of a dictionary have no order (0x1997937d, 0xbb5a3830), one whose value is null is as if it weren't there (0xb83fbf01), and a
number is the same with a point and without one (J.3.2, 0x0d7461f9). So two objects can be written in different ways and say the same.
`Object.plain` is the one way in which they are compared.
-/

namespace Pdf

namespace Object

def isNull : Object → Bool
  | .null => true
  | _ => false

/-- Entries in the order of their keys. -/
def byKeys (entries : Dictionary) : Dictionary := entries.mergeSort fun a b => decide (a.1 ≤ b.1)

mutual

/-- An object with the entries of all its dictionaries in the order of their keys, without those that are null, and with each number that is
a whole one as an integer. References stay as they are. -/
def plain : Object → Object
  | .real x => if x.den = 1 then .integer x.num else .real x
  | .array items => .array (plainItems items)
  | .dictionary entries => .dictionary (byKeys (plainEntries entries))
  | .stream entries data => .stream (byKeys (plainEntries entries)) data
  | object => object

def plainItems : List Object → List Object
  | [] => []
  | item :: rest => item.plain :: plainItems rest

def plainEntries : Dictionary → Dictionary
  | [] => []
  | (key, value) :: rest => if value.isNull then plainEntries rest else (key, value.plain) :: plainEntries rest

end

private theorem byKeys_perm {a b : Dictionary} (perm : a.Perm b) (keys : (a.map (·.1)).Nodup) : byKeys a = byKeys b := by
  have isSorted (entries : Dictionary) : (byKeys entries).Pairwise fun x y => decide (x.1 ≤ y.1) = true :=
    List.pairwise_mergeSort (fun _ _ _ ab bc => by simp at *; exact Std.le_trans ab bc)
      (fun a b => by simp; exact Std.le_total (a := a.1) (b := b.1)) entries
  have same : (byKeys a).Perm (byKeys b) := (List.mergeSort_perm a _).trans (perm.trans (List.mergeSort_perm b _).symm)
  refine same.eq_of_pairwise (fun x y hx hy xy yx => ?_) (isSorted a) (isSorted b)
  have key : x.1 = y.1 := Std.le_antisymm (by simpa using xy) (by simpa using yx)
  have inA : x ∈ a := (List.mergeSort_perm a _).mem_iff.mp hx
  have inA' : y ∈ a := perm.mem_iff.mpr ((List.mergeSort_perm b _).mem_iff.mp hy)
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp inA
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp inA'
  have : i = j := (keys.getElem_inj (hi := by simpa using hi) (hj := by simpa using hj)).mp (by simpa using key)
  subst this
  rfl

private theorem plainEntries_eq (entries : Dictionary) :
    plainEntries entries = entries.filterMap fun (key, value) => if value.isNull then none else some (key, value.plain) := by
  induction entries with
  | nil => rfl
  | cons entry rest own =>
    obtain ⟨key, value⟩ := entry
    rw [plainEntries, own, List.filterMap_cons]
    by_cases isNull : value.isNull = true <;> simp [isNull]

private theorem plainEntries_keys (entries : Dictionary) : ((plainEntries entries).map (·.1)).Sublist (entries.map (·.1)) := by
  induction entries with
  | nil => simp [plainEntries]
  | cons entry rest own =>
    obtain ⟨key, value⟩ := entry
    rw [plainEntries]
    split
    · exact own.trans (List.sublist_cons_self _ _)
    · simpa using own

/-- spec 070 FR1, FR16: in whatever order a file has the entries of a dictionary, and no two have the same key, it says the same. -/
theorem plain_perm {a b : Dictionary} (perm : a.Perm b) (keys : (a.map (·.1)).Nodup) :
    (Object.dictionary a).plain = (Object.dictionary b).plain := by
  have same : (plainEntries a).Perm (plainEntries b) := plainEntries_eq a ▸ plainEntries_eq b ▸ perm.filterMap _
  rw [plain, plain, byKeys_perm same (keys.sublist (plainEntries_keys a))]

/-- spec 070 FR1, FR16: an entry whose value is null is as if it weren't there. -/
theorem plain_null (key : String) (entries : Dictionary) :
    (Object.dictionary ((key, .null) :: entries)).plain = (Object.dictionary entries).plain := by
  simp [plain, plainEntries, isNull]

/-- Whether two objects say the same as they stand, without what their references lead to. -/
def saysSame (a b : Object) : Bool := a.plain == b.plain

end Object

end Pdf
