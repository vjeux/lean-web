# A color well parses an attribute

**Section**: HTML (Review Draft of July 2026) §4.10.5.1.14, “To update a color well control color”, step 2.1.

**What the text says.** “If _element_'s dirty value flag is false, then return the result of getting an attribute by namespace and local name given null, *"value"*, and _element_.” The next step is “Let _color_ be the result of parsing _value_.”

**The problem.** The result of getting an attribute is an attribute, or null where there is none (DOM §4.9). Neither is a string, and only a string can be parsed as a color.

**What the transcription does.** It takes the attribute's value, and the empty string without an attribute, whose color is black: `TheValueOrTheEmptyString` in `spec-data/html/2026-07/input-values.notation`.

**Known elsewhere.** Not looked for yet.
