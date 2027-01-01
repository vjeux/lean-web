# What the viewers of browsers ask of optional content

**Clause**: ISO 32000-2:2020 with its corrections, 8.11.2 to 8.11.4, tables 96 to 101.

**What the text says.** A group of optional content is on or off as the configuration says that holds. What its `Usage` says for an occasion, a size, a language or a person changes that only where a dictionary in `AS` of the configuration
asks for it. A group whose `Intent` is none of the configuration's has no effect at all.

**The problem.** The text is clear, and each of the two viewers goes a way of its own.

**What the transcription does.** `Pdf.OptionalContent.isSeen`, by profile:

- `chromium` (`isSeenInChromium`) asks the usage of a group first, `ViewState` or `PrintState`, whatever the configuration says; then the first of `Configs` that names the intent `View`, and only without one the default configuration. A group
  without the intent `View` is on. What is no expression hides.
- `firefox` (`isSeenInFirefox`) goes by the default configuration, hides a group whose usage is `OFF` and shows none for a usage `ON`, and knows no intents. What is no expression, and a group that the document doesn't list, shows.
- `standard` does what both of them do where they come to the same, by the rule at the head of [DIFFERENCES.md](../../DIFFERENCES.md), and otherwise what the text says. That differs from the text where a usage is `OFF` without an `AS`, where an
  `AS` asks for a size, a language or a person, and for `Not` of a group that is on and has no effect. Whoever says who looks at the document and how, or chooses another configuration, which no viewer can do, gets what the text says.

**What viewers do.** Chromium 159.0.8154.112 and Firefox 162.0.2 were shown the files of `layers-by-their-intents.case`, `layers-by-their-usage.case`, `layers-of-another-configuration.case` and `layers-of-broken-expressions.case` in
`tests/profiles/iso32000-2/` on Jan 1 2027. In PDFium it is `CPDF_OCContext`, and in pdf.js `OptionalContentConfig` with `#readOptionalContentGroup` and `parseMarkedContentProps`. In Firefox a user can switch groups in a list, also locked ones.

**A report would say.** Nothing is wrong in the text. The viewers could be told of `AS`.

**Known elsewhere.** It is not among the corrections of the PDF Association's Errata Collection 3, and its public list was not searched.
