import IsoC.Profile.Linux

/-!
# An implementation that has only what each one has

A freestanding implementation (C23 4p7) without decimal and complex types, atomic objects, threads and arrays with a variable length (C23 6.10.10.4p1), and without Annexes F and G, so that what the text says for such a one can be run. It has the headers of the library all the
same (C23 5.2.2.2p1/2), and everything else of it is as on Linux.
-/

namespace IsoC

/-- An implementation with nothing that C23 leaves to it: no annex, no locale but `"C"`, and nothing that C23 6.10.10.4 makes optional. -/
def Profile.least : Profile :=
  let own := Profile.gcc
  { own with
    name := "least"
    floating := { own.floating with
      hasDecimal := false, hasComplex := false, interchange := [], extended := [], isIec60559 := false, isComplexIec60559 := false }
    translation := { own.translation with hasAtomics := false, hasThreads := false, hasVariableLength := false, isHosted := false } }

end IsoC
