# The example of negative radii in `COLR`

**Clause**: OpenType 1.9.1, the page [“COLR”](https://learn.microsoft.com/en-us/typography/opentype/spec/colr), section “Radial gradients”, the paragraph about negative radii after the figures (`colr#radial-gradients`).

**What the text says.** The radius of the circle at ω is r(ω) = (r₁ − r₀)ω + r₀. The paragraph works out an example with the radii of the two circles below 0, and gives the radius that follows, and from which ω on it is not below 0.

**The problem.** The radii of the example are r₀ = −1 and r₁ = −2, and then r(ω) = (−2 − (−1))ω − 1 = −ω − 1, which is above 0 for ω < −1. The paragraph says ω − 2 instead, and that it is not below 0 from ω = 2 on. That is the radius of r₀ = −2 and r₁ = −1: (−1 − (−2))ω − 2 = ω − 2.

**An example.** Two circles around (0, 0), the first of radius −1 and the second of radius −2, and the point (1, 0). The circle of ω has its center at (0, 0) and its radius is −ω − 1, so the point is on it where −ω − 1 = 1, at ω = −2. With the radii as the paragraph computes them the point is at ω = 3.

**What the transcription does.** The formula, for every pair of radii; `Fonts.Colr.Test.radial_gradients` holds the example with the radii that the paragraph's result has.

**Proposed change.** Either r₀ = −2 and r₁ = −1 in the example, or r(ω) = −ω − 1, above 0 for ω < −1.
