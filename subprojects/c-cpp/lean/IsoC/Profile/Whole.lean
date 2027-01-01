import IsoC.Profile.Linux

/-!
# An implementation that has everything

C23 leaves it to each implementation whether it has complex and imaginary types, the types of Annex H, the functions of Annex K and some others (C23 6.10.10.4p1). This one has them all, so that what the text says of them can be run. Everything else of it is as on Linux.
-/

namespace IsoC

def Profile.whole : Profile :=
  let own := Profile.gcc
  { own with
    name := "everything"
    floating := { own.floating with
      hasImaginary := true, hasInterchange := true, interchange := [16, 32, 64, 128, 256], extended := [32, 64, 128], decimalInterchange := [96, 256], decimalExtended := [64, 128], encodings := [160], decimalEncodings := [160, 192] }
    translation := { own.translation with isAnalyzable := true }
    library := { own.library with hasBounds := true } }

end IsoC
