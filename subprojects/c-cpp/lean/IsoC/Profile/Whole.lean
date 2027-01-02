import IsoC.Profile.Linux

/-!
# An implementation that has everything

C23 leaves it to each implementation whether it has complex and imaginary types, the types of Annex H, the functions of Annex K and some others (C23 6.10.10.4p1). This one has them all, so that what the text says of them can be run. Everything else of it is as on Linux.
-/

namespace IsoC

/-- A locale that has other forms for everything that can have them: a comma in numbers, years that are counted from 2000 on and letters as digits for the modifiers of `strftime` (C23 7.29.3.6p4), and the twelve as a word for `strtol`. -/
def Locale.everything : Locale :=
  let digits (n : Int) : String := String.ofList ((toString n).toList.map fun c => if c.isDigit then Char.ofNat (c.toNat + 49) else c)
  { Locale.c with
    name := "everything", others := []
    texts := [("decimal_point", ","), ("thousands_sep", ".")]
    numbers := []
    spelled := fun _ text => if (("dozen".toList.map Char.toNat).isPrefixOf text) then some (5, 12) else none
    time := { Locale.english with
      alternative := fun modifier letter own => match modifier, letter with
        | 'E', 'C' => some "since 2000"
        | 'E', 'y' => some (toString (own.year - 100))
        | 'E', 'Y' => some s!"{own.year - 100} since 2000"
        | 'O', 'd' => some (digits own.mday)
        | 'O', 'H' => some (digits own.hour)
        | _, _ => none } }

def Profile.whole : Profile :=
  let own := Profile.gcc
  { own with
    name := "everything"
    -- C23 6.2.5p6/1
    integers := { own.integers with extended := [128] }
    floating := { own.floating with
      -- C23 F.2.2p8, F.3p10/2
      signalsNans := true, hasTiesAway := true, hasImaginary := true, hasInterchange := true, interchange := [16, 32, 64, 128, 256], extended := [32, 64, 128], decimalInterchange := [96, 256], decimalExtended := [64, 128], encodings := [160], decimalEncodings := [160, 192] }
    translation := { own.translation with isAnalyzable := true }
    library := { own.library with
      hasBounds := true
      -- C23 7.29.1p3/1
      timeBases := [("TIME_UTC", 1, 1), ("TIME_MONOTONIC", 2, 1000), ("TIME_ACTIVE", 3, 1000), ("TIME_THREAD_ACTIVE", 4, 1000)]
      -- The time of Paris and Berlin.
      zone := { name := "CET", offset := 3600, summer := some { name := "CEST", offset := 7200, start := { month := 2, week := 4, weekday := 0, seconds := 7200 }, stop := { month := 9, week := 4, weekday := 0, seconds := 10800 } } }
      localHasOwn := true
      locales := own.library.locales ++ [Locale.everything] } }

end IsoC
