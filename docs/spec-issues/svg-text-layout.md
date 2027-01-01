# The layout of SVG's text: names of other steps, and steps that no browser takes

**Section**: SVG 2 (Candidate Recommendation Snapshot of October 6 2026) §11.5 Text layout – Algorithm. The numbers are those of its list.

## Names

**What the text says, and the problem.** Eight steps name something that is not there or that belongs to another step.

| Step | The text | What is there |
|---|---|---|
| 3.2.1.6.1.1 | “If _i_ < _new_check_count_” | step 3.2.1.3 makes _new_chunk_count_ |
| 3.2.1.6.1.3, 3.2.1.6.1.5 | on a path, “unset _resolve_x_[_index_]”, or _resolve_y_ | the entry of this character is at _index_ + _j_; read as written, only the first one's is taken back, again and again |
| 3.2.1.6.1.6 | “set _resolve_dx_[_index_ + _j_] to _dy_[_i_]” | the condition is about _dx_ |
| 6.2 | “Set _index_ = 1.” | the first character is at 0, as in step 8.1: read as written, its `x` and `y` do nothing |
| 8.5.1, 8.5.2 | “If the character at index _i_ is …” | the loop goes over _index_ |
| 8.5.1.2.5 | the advance of “character _k_” | the same |

**A program.** On a page with this picture:

```html
<svg width=400 height=300>
  <text x="10 30 50" dx="0 3 5" dy="0 1 2" y=20>abcdef</text>
  <text x=10 y=60 rotate="10 20">abcd</text>
  <path id=p d="M10,100 h300" fill=none /><text><textPath href=#p><tspan y="50 60 70">abc</tspan></textPath></text>
</svg>
```

```js
const [shifted, turned, along] = document.querySelectorAll("text");
const at = (text, i) => { const { x, y } = text.getStartPositionOfChar(i); return `${x},${y}`; };
console.log(at(shifted, 0), at(shifted, 1), at(shifted, 2));
console.log([0, 1, 2, 3].map((i) => turned.getRotationOfChar(i)).join(" "));
console.log(at(along, 0), at(along, 1).split(",")[1], at(along, 2).split(",")[1]);
```

**What browsers do.** Chromium 159.0.8154.112 and Firefox 162.0.2 log `10,20 33,21 55,23` and `10 20 20 20`. For the text on a path Chromium logs `10,100 100 100`: it ignores `y` for each character, as the note at step 3.2.1.6.1.5 says. Firefox adds it, `10,150 160 170`, which no reading of the text does. They were run on Dec 29 2026.

## Steps

With these names a run comes to its end, and puts characters where they shouldn't be. Chromium, Firefox and WebKit 27.2 (Playwright's build 2413) were asked 361 questions about text in Ahem on Jan 1 2027 (`tests/operations/svgtext.js`). In the first seven rows all three do the same, and not what the steps do. In the last four they differ, and the text says something else elsewhere.

| Step | What it does | What we do | Why |
|---|---|---|---|
| 3.2.1.6.1.1 | takes the flag “anchored chunk” away where an element inside has no `x` and `y`, and that of the start of a line where nothing has any: `<text text-anchor="middle">abc</text>` is not centered | only sets it | all three center it |
| 3.2.1.6.1.8 | past the end of `rotate`, takes all that is known of the character before, its flags included; a space that collapsed has no angle | the last number of `rotate` | all three; “the rotation value specified by the last number must be used” (§11.2.1) |
| 3.2.2.2 | begins a `textPath` where the text in front of it ended, `y` included | at the start of the path, unless `x` says where; its own `dx` and `dy` count | all three |
| 5.2.2.4.4 | divides by 0 where `textLength` is about one character | nothing is added | all three leave it where it is |
| 6.3.1, 6.3.2 | take `dx` and `dy` of a character away when it has an `x` or `y` | both count | all three: `x="10 30" dx="0 3"` puts the second one at 33 |
| 7.1 | joins what comes behind a `textPath` with the last anchored chunk in it, so that text on a path isn't centered | a chunk ends with its `textPath` | all three center what is on the path by itself |
| 8.5.1.2.6 | adds the angle of the path to one that is still “unspecified” | adds it to 0 | all three |
| 5.2.2.4.6 | moves the characters in the order of the text, and counts a descendant with its own `textLength` at its first character: that one is then torn apart | in the order in which they stand on the line, and such a descendant moves as one | “each resolved descendant node is treated as if it were a single typographic character”; “in visual rendering order after any bidirectional reordering” (§11.2.1) |
| 5.2.2 | reads `textLength` of a `text` and a `tspan`, and not of a `textPath` | of a `textPath`, too | it is an attribute of `textPath` in the index of attributes; Chromium and WebKit; web-platform-tests, `textpath-textlength-text-anchor-001.tentative.svg` |
| 5.2.2.4 | says nothing of `lengthAdjust="spacingAndGlyphs"` | advances and glyphs become wider by one factor, but for a descendant with its own `textLength` | Chromium and WebKit; web-platform-tests, `lengthadjust-char-positions.html` |
| 6.3.1, 6.3.2 | give a letter behind an accent the place that an `x` for the accent names | such an `x` is skipped | “skipped (for 'x' and 'y')” (§11.5); Chromium and WebKit |

What browsers do differently from each other is in [docs/disagreements.md](../disagreements.md#svg-2).

**What the transcription does.** The generated steps have what the tables say (`spec-data/svg2/20261006/corrections.txt`, `svg-text-layout`); [DIFFERENCES.md](../../DIFFERENCES.md) lists them. The transcription has the text's own words: _resolved_x_ and `CSS_positions`, for _resolve_x_ and _CSS_positions_, are read as the same name.

**Known elsewhere.** The newest draft has the same steps. [w3c/svgwg#617](https://github.com/w3c/svgwg/issues/617) is about names in step 4, [#839](https://github.com/w3c/svgwg/issues/839) about the flag “anchored chunk”, and [#1304](https://github.com/w3c/svgwg/pull/1304) proposes to keep the positions and rotations of each character; all three were open on Dec 29 2026, when we read them.
