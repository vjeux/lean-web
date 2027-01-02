import EcmaEngine.V8.Fdlibm

/-!
# The sun and the moon as ICU reckons them

V8 and JavaScriptCore have the calendars of China and Korea, and V8 the calendar `islamic` too, from ICU, which looks for new moons and solar terms. This module was converted on Jan 1 2027 from `astro.cpp` of ICU 78.3, with its names and the order
of its steps (notice: `spec-data/icu/79.1/LICENSE.md`); the lines that each definition names are those of this file:
https://github.com/unicode-org/icu/blob/21d1eb0f306e1141c10931e914dfc038c06121da/icu4c/source/i18n/astro.cpp

The remarks in that file name a book for its formulas, Peter Duffett-Smith, "Practical Astronomy with your Calculator", pages 86 to 147. The book is not here, and nobody has compared the two. Instants are milliseconds from the start of 1970, whole ones,
as they are there, and angles are radians. Each operation is one of binary64 with one rounding, and the sines are those of fdlibm (`EcmaEngine.V8.Fdlibm`). Whether the C library of an engine gives the same last digits was not looked at; the dates that come of
them are the same (`EcmaEngine.Calendars.ByIcu`).
-/

namespace EcmaEngine.Calendars.Astronomy

open EcmaEngine.V8.Fdlibm

local instance : Add Binary64 := ⟨Binary64.add⟩
local instance : Neg Binary64 := ⟨Binary64.neg⟩
local instance : Sub Binary64 := ⟨fun x y => Binary64.add x (Binary64.neg y)⟩
local instance : Mul Binary64 := ⟨Binary64.mul⟩
local instance : Div Binary64 := ⟨Binary64.div⟩

/-- A number of the C code: so many units of the last of its digits behind the point. -/
def decimal (digits : Int) (behind : Nat) : Binary64 := Binary64.ofRat (digits / (10 ^ behind : Nat))

/-- `ClockMath::floorDivide` and `floor` of a Number that can be negative. -/
def floorOf (x : Binary64) : Int := let n := truncate x; if lt x (ofInt n) then n - 1 else n
/-- `uprv_ceil` -/
def ceilOf (x : Binary64) : Int := let n := truncate x; if lt (ofInt n) x then n + 1 else n

/-- `CalendarAstronomer::PI`, whose digits are those of the nearest Number. -/
def PI : Binary64 := pi
def PI2 : Binary64 := PI * two
/-- A number of degrees as the C code has it in radians: `degrees * PI / 180`. -/
def degrees (x : Binary64) : Binary64 := x * PI / ofInt 180

/-- `normalize` with 2π, lines 214 to 232: an angle from 0 to 2π. -/
def norm2PI (angle : Binary64) : Binary64 := angle - PI2 * ofInt (floorOf (angle / PI2))
/-- An angle from -π to π. -/
def normPI (angle : Binary64) : Binary64 := norm2PI (angle + PI) - PI

def dayInMilliseconds : Int := 86400000

/-- `getJulianDay`, lines 308 to 313. -/
def julianDay (time : Int) : Binary64 := ofInt (time + 210866760000000) / ofInt dayInMilliseconds

/-! ## The sun -/

/-- `JD_EPOCH`, the day from which the orbits are reckoned, January 0 of 1990. -/
def epoch : Binary64 := decimal 24478915 1
def SUN_ETA_G : Binary64 := degrees (decimal 279403303 6)
def SUN_OMEGA_G : Binary64 := degrees (decimal 282768422 6)
def SUN_E : Binary64 := decimal 16713 6
def TROPICAL_YEAR : Binary64 := decimal 365242191 6
def SYNODIC_MONTH : Binary64 := decimal 29530588853 9

/-- `trueAnomaly`, lines 423 to 438: Kepler's equation by Newton's method, until a step is at most a hundred thousandth. With the eccentricity of the sun's orbit three steps are enough; `fuel` is how many there are at most. -/
def trueAnomaly (meanAnomaly eccentricity : Binary64) : Binary64 :=
  let rec solve : (fuel : Nat) → Binary64 → Binary64
    | 0, E => E
    | fuel + 1, E =>
      let delta := E - eccentricity * sin E - meanAnomaly
      let E := E - delta / (one - eccentricity * cos E)
      if lt (decimal 1 5) (abs delta) then solve fuel E else E
  let E := solve 20 meanAnomaly
  two * atan (tan (E / two) * Binary64.sqrt ((one + eccentricity) / (one - eccentricity)))

/-- `getSunLongitude`, lines 466 to 486: the longitude of the sun, and its mean anomaly. -/
def sun (time : Int) : Binary64 × Binary64 :=
  let day := julianDay time - epoch
  let epochAngle := norm2PI (PI2 / TROPICAL_YEAR * day)
  let meanAnomaly := norm2PI (epochAngle + SUN_ETA_G - SUN_OMEGA_G)
  (norm2PI (trueAnomaly meanAnomaly SUN_E + SUN_OMEGA_G), meanAnomaly)

def sunLongitude (time : Int) : Binary64 := (sun time).1

/-! ## The moon -/

def moonL0 : Binary64 := degrees (decimal 318351648 6)
def moonP0 : Binary64 := degrees (decimal 36340410 6)
def moonN0 : Binary64 := degrees (decimal 318510107 6)
def moonI : Binary64 := degrees (decimal 5145366 6)

/-- `getMoonAge` with `getMoonPosition`, lines 545 to 645: how far the moon is before the sun, from 0 to 2π: 0 is a new moon. -/
def moonAge (time : Int) : Binary64 :=
  let (sunLongitude, meanAnomalySun) := sun time
  let day := julianDay time - epoch
  let meanLongitude := norm2PI (degrees (decimal 131763966 7) * day + moonL0)
  let meanAnomalyMoon := norm2PI (meanLongitude - degrees (decimal 1114041 7) * day - moonP0)
  let evection := degrees (decimal 12739 4) * sin (two * (meanLongitude - sunLongitude) - meanAnomalyMoon)
  let annual := degrees (decimal 1858 4) * sin meanAnomalySun
  let a3 := degrees (decimal 3700 4) * sin meanAnomalySun
  let meanAnomalyMoon := meanAnomalyMoon + (evection - annual - a3)
  let center := degrees (decimal 62886 4) * sin meanAnomalyMoon
  let a4 := degrees (decimal 2140 4) * sin (two * meanAnomalyMoon)
  let moonLongitude := meanLongitude + evection + center - annual + a4
  let variation := degrees (decimal 6583 4) * sin (two * (moonLongitude - sunLongitude))
  let moonLongitude := moonLongitude + variation
  let nodeLongitude := norm2PI (moonN0 - degrees (decimal 529539 7) * day)
  let nodeLongitude := nodeLongitude - degrees (decimal 16 2) * sin meanAnomalySun
  let y := sin (moonLongitude - nodeLongitude)
  let x := cos (moonLongitude - nodeLongitude)
  let moonEclipLong := atan2 (y * cos moonI) x + nodeLongitude
  norm2PI (moonEclipLong - sunLongitude)

/-! ## When an angle is reached -/

/-- `timeOfAngle`, lines 699 to 765: the next or the last time at which an angle has a value. It begins with the mean period and corrects by the angle that it finds, until a correction is at most a minute. Where the corrections grow, it begins again an
eighth of the period later or earlier. `restarts` and `fuel` are how often and how long at most: the C code has no end of its own. -/
def timeOfAngle (angleAt : Int → Binary64) (desired periodDays : Binary64) (isNext : Bool) : (restarts : Nat) → (start : Int) → Int
  | 0, start => start
  | restarts + 1, start =>
    let period := periodDays * ofInt dayInMilliseconds
    let lastAngle := angleAt start
    let deltaAngle := norm2PI (desired - lastAngle)
    let deltaT := (deltaAngle + if isNext then Binary64.zero false else -PI2) * period / PI2
    let rec correct : (fuel : Nat) → (time : Int) → (deltaT lastAngle : Binary64) → Option Int
      | 0, time, _, _ => some time
      | fuel + 1, time, lastDelta, lastAngle =>
        let angle := angleAt time
        let factor := abs (lastDelta / normPI (angle - lastAngle))
        let deltaT := normPI (desired - angle) * factor
        if lt (abs lastDelta) (abs deltaT) then none
        else
          let time := time + ceilOf deltaT
          if lt (ofInt 60000) (abs deltaT) then correct fuel time deltaT angle else some time
    match correct 50 (start + ceilOf deltaT) deltaT lastAngle with
    | some time => time
    | none =>
      let delta := ceilOf (period / ofInt 8)
      timeOfAngle angleAt desired periodDays isNext restarts (start + if isNext then delta else -delta)

/-- `getSunTime(WINTER_SOLSTICE, true)`: the next winter solstice. -/
def nextSolstice (time : Int) : Int := timeOfAngle sunLongitude (PI * three / two) TROPICAL_YEAR true 20 time

/-- `getMoonTime(NEW_MOON, next)`: the next new moon, or the last one. -/
def newMoon (isNext : Bool) (time : Int) : Int := timeOfAngle moonAge (Binary64.zero false) SYNODIC_MONTH isNext 20 time

end EcmaEngine.Calendars.Astronomy
