# Half of a number below 0 in the map of an incremental font

**Clause**: Incremental Font Transfer, Candidate Recommendation Draft of October 13 2026, §5.3, "Patch Map Table", `entryIdDelta`, and §5.3.1, "Interpret Patch Map Entry", step 8.

**What the text says.** The identifier of a patch is the last one, plus 1, plus half of a number with a sign, whose lowest bit says that another number follows:

> Set entry id to entry id + 1 + floor(delta value / 2).

**The problem.** With another number behind it the value is odd, and half of an odd number below 0 lies between two whole ones. `floor` takes the lower one. The working group's own encoder writes the number for the upper one: `EncodeEntryIds` of `ift/proto/format_2_patch_map.cc` doubles the difference and then takes 1 away from one below 0, "without changing the result of next_delta/2", which holds in C++, where a division goes towards 0. The library that Chromium has reads it like that.

**A unit.** An entry with the identifiers 3 and 9 behind one with 5. The first difference is 3 − 5 − 1 = −3.

| Who writes it | The number | By `floor` | Towards 0 |
|---|---|---|---|
| the text | −5, which is 2 · −3 + 1 | −3, so 3 | −2, so 4 |
| the encoder | −7, which is 2 · −3 − 1 | −4, so 2 | −3, so 3 |

So a font of the encoder in which an entry has several patches, the first with a lower number than the one before it, asks for files that nobody wrote when a client follows the text.

**What the transcription does.** `Fonts.Incremental.Client.half` is as the text says, and towards 0 for the profile `chromium`, which has the field `halvesTowardsZero` for it ([disagreements](../disagreements.md#incremental-font-transfer)). The case is `ift/half-of-a-number-below-0`.

**What implementations do.** The encoder at 46bc01c4 and fontations' `incremental-font-transfer`, 0.10.0 as in Chromium 159 and 0.11.2 at d2ffc40a, go towards 0. Of the two fonts that the tests of fontations have, both made by that encoder, `Roboto-IFT` has 15 entries with such a number: by the text, 15 of its 370 addresses belong to files that are not there, and by the other reading every address has its file.

**Known elsewhere.** The text's repository at df3eaea5 still says `floor`. The issues there were not looked at yet.
