# Rules that only ICU takes

`tailorings` runs ICU's own tests of collation with rules (`collationtest.txt`, the same file in 78.3 and 79.1): 202 sections, each with a collator by rules or of a locale and strings in their order. 199 of them pass. Three have rules in a syntax that UTS #35 Part 5 does not have, and ours refuses them, as it refuses everything that no production of the text gives (`Unicode.Collation.Rules.read`).

| The section, by its line | What its rules have | What UTS #35 says |
|---|---|---|
| 426, *very simple rules* | `;` for `<<` and `,` for `<<<`: `&a=e<<<<q<<<<r<x<<<X<<y<<<Y;z,Z` | the operators of a relation are `<`, `<<`, `<<<`, `<<<<` and `=` (`#Orderings`, table 1), and every other sign of ASCII that is no letter or digit is kept for the syntax (`#Rules`, paragraph 3) |
| 2310, *@ is equivalent to [backwards 2]* | `@` for `[backwards 2]`: `&b<a @ &v<<w` | the setting is written `[backwards 2]` (`#Setting_Options`, table 1) |
| 2452, where the file itself says that `und` is the one of a proper language tag | `root` in a tag: `[import root-u-co-search]` | the root is `und` there, and not `root` (`#Special_Purpose_Commands`, paragraph 3) |

No collation of CLDR 48.1, 48.2 or 49.1 has any of them: all of their rules are read here. So no locale of a browser depends on it, and a program cannot hand rules to `Intl.Collator`.

ICU has the first two from older versions of its syntax, of which UTS #35 says that its own is a part (`#Rules`, paragraph 1). Until Jan 2 2027 the third one passed here, because `root` was taken for the root collation; an example of that sentence showed it.

## What only the text has

The other way round, ICU 78.3 refuses these, and ours has them since Jan 2 2027 as the text says (`Unicode.Collation.beyondIcu`, `variableTops`, `keysOfTags`):

| What | Where ICU refuses it | Where UTS #35 has it |
|---|---|---|
| a letter behind a character without a first weight, `&\u0301<x` | `collationbuilder.cpp`, line 706 | `#Orderings`, the steps of a relation |
| a fourth weight behind a character that is ignored, `&\u0001<<<<x` | `collationbuilder.cpp`, line 713 | the same |
| `[hiraganaQ on]` | `collationruleparser.cpp`, line 598 | `#Setting_Options`, table 1, where it is given up |
| the keys `kh` and `vt` of a language tag | `coll.cpp`, lines 326 to 345 | the same |
| `[variable top]` in the place of a string behind `<` | not looked up: ICU has it as a position of a reset | the same |
| `&[first Hani]` | `collationruleparser.cpp`, its list of positions, lines 442 to 454 | `#Interpretation_reordering`, and not in the list of `#Logical_Reset_Positions` |

Where the text leaves something open, it is our choice, and nobody else has read it yet: a letter behind a mark stands in front of all others and behind U+FFFE; what has only a fourth weight is above all others at that level; and `[first Hani]` is the edge in front of the ideographs, as `[last regular]` is. No program sees any of this: `Intl.Collator` takes no rules, and the keys that it reads are `co`, `kf` and `kn` (ECMA-402 §10.2.3).
