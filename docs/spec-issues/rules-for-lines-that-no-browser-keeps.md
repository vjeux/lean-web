# Rules for lines that no browser keeps

- **Standards**: Cascading Style Sheets Level 2 Revision 1, Recommendation of Jun 7 2011, §8.3.1, §9.2.1.1, §9.5 and §9.5.2; CSS Inline Layout Module Level 3, Working Draft of Dec 18 2024, §4.2.2; CSS Text Module Level 4, Working Draft of Aug 14 2026, §7.1, §7.3 and §8.2; CSS Flexible Box Layout Module Level 1, Candidate Recommendation Draft of Oct 14 2025, §9.2.
- **Places**: (1) “the inline box … [is] broken around the block-level box”, which makes the block no box of it; (2) “The position of the element's top border edge is the same as it would have been if the element had a non-zero bottom border”; (3) “If a shortened line box is too small to contain any content, then the line box is shifted downward”; (4) `clear` “Applies to: block-level elements”; (5) “aligned in the block axis by positioning its alignment baseline to match the corresponding baseline of its parent”; (6) “inserting half of the additional spacing on each side; except it is not applied at the beginning or end of a line”; (7) `text-align` “sets the text-align-all and text-align-last properties”; (8) “the sizing calculations that floor the content box size at zero when applying box-sizing are also ignored”.
- **Not what anybody does**:
  1. `<span><div style="height: 10px"></div></span>` has three client rectangles, and the second is the block's.
  2. Behind a block of 20 pixels, `<span><div style="margin: 30px 0 40px"></div></span>` has its block at 60 pixels and not at 50.
  3. With `white-space: nowrap`, a line of 130 pixels begins beside a float of 30 in a block of 100, and not below it.
  4. Behind `<br style="clear: both">` the next line begins below the floats.
  5. `vertical-align: middle`, `text-top` and `text-bottom` put the middle, the top and the bottom of the box with the height `line-height` there, as CSS 2 §10.8.1 has it, and not a baseline of the font.
  6. The whole spacing stands behind each character, also behind the last one of a line.
  7. `text-align-all` isn't known, and `text-align` is a property by itself. So `text-align-last` keeps its value where `text-align` comes later.
  8. `flex: 1; box-sizing: border-box; padding: 0 20px` beside `flex: 1` makes items of 170 and 130 pixels in a container of 300, and not two of 150.
- **Here**: as the browsers have it, in `spec-data/css2/20110607/` (`GiveABoxTo` and `AsABoxOfTheInlineBoxesAround`, `LayOutABlockInTheFlow`, `PutTheLineBesideTheFloats`, `LayOutTheNextLine`), `spec-data/css-inline-3/20241218/layout.notation` (`TheAlignedPointOf`), `spec-data/css-text-4/20260814/measuring.notation` (`MeasureTheInlineItems`), `spec-data/css2/20110607/lines.notation` (`TheAlignmentOfALine`) and `spec-data/css-flexbox-1/20251014/layout.notation` (`TheUsedFlexBasisOf`).
- **Profiles**: all.
- **Reported upstream**: not searched yet.
