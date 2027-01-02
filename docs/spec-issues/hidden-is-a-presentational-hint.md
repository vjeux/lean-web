# The attribute `hidden` is a presentational hint

- **Standard**: HTML (Review Draft of July 2026) §15.3.1, with §15.2 and CSS Cascading and Inheritance Level 5 §6.5 and §7.3.
- **Place**: “The CSS rules given in these subsections are, except where otherwise specified, expected to be used as part of the user-agent level style sheet defaults for all documents that contain HTML elements”, and the style sheet of §15.3.1 with `[hidden]:not([hidden=until-found i]):not(embed) { display: none; }`.
- **Not what anybody does**: `<p hidden style="display: revert">` has `display: block` in the three browsers, and by the text it is `none`, for `revert` goes back to the style sheet of the user agent, where the rule is. The same with `content-visibility: revert` and `hidden=until-found`. `revert-layer` leaves both as they are, as it does with a presentational hint.
- **Here**: the three rules of this style sheet that are about the attribute are presentational hints, in `spec-data/html/2026-07/user-agent-styles.notation` (`TheRulesForTheAttributeHidden`); the others stay with the user agent.
- **Profiles**: all.
- **Reported upstream**: not searched yet.
