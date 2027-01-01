import Intl.Zones.Names

/-!
# What ICU says of time zones

The engines take the names of time zones from ICU, whose data come with each version of the time zone database: names of zones, regions, groups of zones with a common name, and clocks (`Gen/Icu2026e.lean` and its neighbours). They have
more than the locale data of Unicode at the same time, and say otherwise which of two times is the standard one (`names-of-zones-by-icu`).
-/

namespace Intl.Zones

/-- From when on a zone has a name of its group, and how long, where the data don't say it: from the first day of 1970 to the last minute of 9999. Seen in ICU's `zonemeta.cpp` on Jan 1 2027 and confirmed by asking: all three engines
change the names there, to the millisecond (`tests/profiles/groups-of-time-zones.js`), and the data have the same two bounds for some zones. -/
def rangeByIcu : Int × Int := (0, daysFromCivil 9999 12 31 * 86400 + 23 * 3600 + 59 * 60)

/-- Standard offsets such as `600,-2155293832 3600`: the first one, and each other one with the instant from which on it holds. -/
def readSteps? (s : String) : Option (List (Option Int × Int)) := (s.splitOn ",").mapM fun step => match step.splitOn " " with
  | [offset] => offset.toInt?.map (none, ·)
  | [start, offset] => do some (some (← start.toInt?), ← offset.toInt?)
  | _ => none

/-- Read a line behind others: a word for its kind, and its fields behind tabs. `none` when there is no such line. -/
def Directory.addLine (d : Directory) (line : String) : Option Directory := match line.splitOn "\t" with
  | "zone" :: zone :: name :: region :: today =>
    let d := { d with canonical := d.canonical.insert zone zone, short := d.short.insert name zone, iana := today.foldl (·.insert zone ·) d.iana }
    some (if region == "001" then d else { d with region := d.region.insert zone region, count := d.count.alter region fun n => some (n.getD 0 + 1) })
  | ["offsets", zone, steps] => (readSteps? steps).map fun steps => { d with standard := d.standard.insert zone steps.reverse }
  | ["alias", other, zone] => some { d with canonical := d.canonical.insert other zone }
  | "use" :: zone :: metazone :: range => do
    let (first, last) ← match range with
      | [] => some rangeByIcu
      | [first, last] => do some (← readInstant first, ← readInstant last)
      | _ => none
    some { d with uses := d.uses.alter zone fun uses => some (uses.getD [] ++ [{ metazone, first := some first, last := some last, standard := none, daylight := none }]) }
  | ["place", metazone, region, zone] => some { d with preferred := d.preferred.insert (metazone, region) zone }
  | ["primary", zone] => some { d with primary := zone :: d.primary }
  | _ => none

/-- What ICU's data say, by the lines that `tzdb gen` has made of them: nothing where one of these is none (`linesOfIcu` looks at all). -/
def directoryByIcu (zones groups : String) : Directory := ((zones.splitOn "\n" ++ groups.splitOn "\n").foldlM Directory.addLine {}).getD {}

end Intl.Zones
