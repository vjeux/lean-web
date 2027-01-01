# Rules that only ICU takes

`tailorings` runs ICU's own tests of collation with rules (`collationtest.txt`, the same file in 78.3 and 79.1): 202 sections, each with a collator by rules or of a locale and strings in their order. 200 of them pass. Two have rules in a syntax that UTS #35 Part 5 does not have, and ours refuses them, as it refuses everything that no production of the text gives (`Unicode.Collation.Rules.read`).

| The section, by its line | What its rules have | What UTS #35 says |
|---|---|---|
| 426, *very simple rules* | `;` for `<<` and `,` for `<<<`: `&a=e<<<<q<<<<r<x<<<X<<y<<<Y;z,Z` | the operators of a relation are `<`, `<<`, `<<<`, `<<<<` and `=` (`#Orderings`, table 1), and every other sign of ASCII that is no letter or digit is kept for the syntax (`#Rules`, paragraph 3) |
| 2310, *@ is equivalent to [backwards 2]* | `@` for `[backwards 2]`: `&b<a @ &v<<w` | the setting is written `[backwards 2]` (`#Setting_Options`, table 1) |

No collation of CLDR 48.1, 48.2 or 49.1 has either of them: all of their rules are read here. So no locale of a browser depends on it, and a program cannot hand rules to `Intl.Collator`.

ICU has both from older versions of its syntax, of which UTS #35 says that its own is a part (`#Rules`, paragraph 1).
