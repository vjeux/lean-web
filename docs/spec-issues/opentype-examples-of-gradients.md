# Two examples of gradients in `CPAL` and `COLR`

**Clause**: OpenType 1.9.1, the page [“CPAL”](https://learn.microsoft.com/en-us/typography/opentype/spec/cpal), section “Interpolation of colors” (`cpal#interpolation-of-colors/4,5`), and the page [“COLR”](https://learn.microsoft.com/en-us/typography/opentype/spec/colr), section “Sweep gradients” (`colr#sweep-gradients/22-25`).

**What the text says.** The first page mixes the colors of two stops at 0.5 and 0.9 for the position 0.8: “The color value of the first color stop will contribute 75% of the value ((0.8 - 0.5) / (0.9 - 0.5)), and the color value of the second color stop will contribute 25% of the value.” The second one has a sweep gradient from 110° to 230° with the mode pad, “hence the color for angles below 110° is yellow, and the color for angles above 150° is red”.

**The problem.** In the first example the two parts stand for the wrong stops. 0.8 is three quarters of the way from 0.5 to 0.9, so the second color has 75% and the first one 25%. With the numbers as the page has them a color line would begin with its second color and jump at every stop, and the same sentence speaks of “linear interpolation between color stop positions”. In the second example 150° should be 230°: the red stop is at the end angle, which is 230°, and the description of the figure has “from 110° to 230°” and then red “from 230° to 360°”.

**An example.** A color line with black at 0.5 and white at 0.9 is three quarters white at 0.8, and not one quarter. The sweep gradient is a third of the way from yellow to red at 150°.

**What the transcription does.** What the two sections say but for these numbers: `Fonts.Colr.Line.color` mixes by how far a position is from the first of two stops, and `Fonts.Colr.sweep?` takes the end angle as it stands.

**What engines do.** Not looked at for these two numbers. `subprojects/fonts/` compares the gradients of fonts with HarfBuzz and skrifa (`differential fonts/colors`), and both are as here but for what `docs/disagreements.md` lists.

**Known elsewhere.** Not in the specification's list of errata. Not searched elsewhere yet.
