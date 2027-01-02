# What `checkValidity()` and `reportValidity()` of `ElementInternals` return

**Section**: HTML (Review Draft of July 2026) §4.10.21.3, “The `checkValidity()` method of the `ElementInternals` interface must run these steps” and “The `reportValidity()` method …”.

**What the text says.** The last step of each is “Run the check validity steps on _element_.” and “Run the report validity steps on _element_.” Nothing is returned.

**The problem.** The IDL of both methods says `boolean`. The steps that they run return true or false, and the words of the methods of the elements themselves leave it out as well: “The `checkValidity()` method, when invoked, must run the check validity steps on this element.”

**What the transcription does.** Both return what the steps return: `correction what-check-validity-returns` in `spec-data/html/2026-07/corrections.txt`.

**Known elsewhere.** Not looked for yet.
