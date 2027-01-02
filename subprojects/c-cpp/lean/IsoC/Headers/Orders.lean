import IsoC.Profile.Faults

/-!
# What no program here can show

Of a few sentences our three profiles have one side only. Here stands the other one: an implementation with another order of bytes, and a freestanding one that has the arithmetic of ISO/IEC 60559.
-/

namespace IsoC

/-- An implementation like `Profile.gcc` with another order of bytes. -/
def Profile.withOrder (order : ByteOrder) : Profile := { Profile.gcc with storage := { Profile.gcc.storage with order } }

/-- An order that is neither of the two: two bytes change places, as on a PDP-11. -/
def ByteOrder.middle : ByteOrder := .other fun _ number => if number % 2 = 0 then number + 1 else number - 1

/-- Where the bytes of a number go that has four of them, the least significant one first here (C23 7.18.2p1/2 to 7.18.2p1/6). -/
theorem bytes_stand_as_the_order_says :
    (Profile.withOrder .little).ordered [1, 2, 3, 4] = [1, 2, 3, 4] ∧ (Profile.withOrder .big).ordered [1, 2, 3, 4] = [4, 3, 2, 1] ∧ (Profile.withOrder .middle).ordered [1, 2, 3, 4] = [2, 1, 4, 3] := by
  decide +kernel

/-- `__STDC_ENDIAN_NATIVE__` is one of the two others where the order is, and something else where it is neither (C23 7.18.2p3/1 to 7.18.2p3/3). -/
theorem order_has_its_value :
    Headers.nativeOrder .little = Headers.littleEndian ∧ Headers.nativeOrder .big = Headers.bigEndian ∧ Headers.nativeOrder .middle ≠ Headers.littleEndian ∧ Headers.nativeOrder .middle ≠ Headers.bigEndian := by
  decide +kernel

/-- `Profile.least` with arithmetic by ISO/IEC 60559. -/
def Profile.leastWith60559 : Profile := { Profile.least with floating := { Profile.least.floating with isIec60559 := true } }

/-- A freestanding implementation has <fenv.h>, <math.h> and some functions of <stdlib.h> where it says that it has that arithmetic, and not without (C23 4p8/1). -/
theorem freestanding_with_60559 :
    (Headers.extentOf .leastWith60559 "math.h").isSome ∧ (Headers.extentOf .leastWith60559 "fenv.h").isSome ∧ (Headers.extentOf .least "math.h").isNone ∧ (Headers.extentOf .least "fenv.h").isNone ∧
      Headers.named? (Headers.extentOf .leastWith60559 "stdlib.h") "strtod" ∧ !Headers.named? (Headers.extentOf .least "stdlib.h") "strtod" := by
  decide +kernel

/-- Annex H asks for binary or for decimal arithmetic by ISO/IEC 60559: with neither of them nobody has it, and a profile that says so breaks that sentence (C23 H.1p2/2). -/
theorem annex_h_needs_60559 :
    (∀ own : FloatingProfile, own.hasAnnexH → own.isIec60559 ∨ own.hasDecimal) ∧
      Place.mk "H.1" 2 ∈ ({ Profile.least with floating := { Profile.least.floating with hasInterchange := true } } : Profile).faults := by
  refine ⟨fun own holds => ?_, by decide +kernel⟩
  simp only [FloatingProfile.hasAnnexH, Bool.and_eq_true, Bool.or_eq_true] at holds
  exact holds.2

end IsoC
