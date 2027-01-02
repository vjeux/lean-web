# Whole pages, beside three browsers

Pages with their scripts and the files beside them: what each shows when it is opened in Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit, and what the Lean program `lean-web-page` makes of it by the generated steps of HTML and of the texts that it calls (spec 020 FR4, FR13, FR24).

- `<topic>.txt` has the pages of a topic. `== <name>` begins one, and its HTML follows up to the next such line. `-- <path>` begins a file beside the page, and `-- <path> as <type>` one with another type than its name says. The lines before the first page say what the topic is.
- `answers/<topic>.txt` is what the browsers show, one line for all where they agree. On it are the lines that the scripts have printed with `print(…)`, each with `⏎` behind it, then the class of each error and each rejection that nobody has caught, and then the tree of the page when nothing happens any more, with `↵` for a new line.

| Topic | What its pages are about |
|---|---|
| `writing` | `document.write()` and what a script does to the tree while the page is read |
| `scripts` | the order in which scripts, events, timers and promises run |
| `boxes` | where the boxes of blocks and floats are: margins that collapse, clearance, what stands beside a float, and widths that fit their content (CSS 2 §8.3.1, §9 and §10; spec 022 FR7 to FR9). They run a second time as `each-time`, with nothing kept that depends on a text alone and with every rule of a style sheet held against every element, and have to show the same |
| `blocks` | pages that a program has made of such boxes, with two to seven elements and random values for all properties that the layout reads. A landing runs the first 60, the cycle all of them |
| `sentences` | one page for each sentence that says where a box is, which elements have one, or when a comparison in `@media` holds, with the place of the sentence in its name: `CSS 2 §9.5.1 rule 3: rule-3-just-fits` (spec 022 FR5, FR7 to FR9) |
| `things` | one page for each thing that says where a box is. What has no steps yet stops by its name, as `unsupported`, and never gives a box as if nothing was asked |
| `lines` | lines of text: how high they are, what stands in them and where, where they end, and what floats and blocks do to them (CSS 2 §9.4.2, CSS Inline 3, CSS Text 4; spec 022 FR8) |
| `positions` | positioned boxes, their containing blocks and their static positions (CSS Positioned Layout 3; spec 022 FR8) |
| `flex` | flex containers: sizes, places, lines and alignment (CSS Flexbox 1; spec 022 FR8) |

## Run them

```sh
cargo xtask conformance pages
```

A page is right when it shows what one of the browsers does. What is wrong stands in `tests/expectations/pages/latest.txt`.

One page alone, from a file, with the files of its folder for what it asks the network for:

```sh
.lake/build/bin/lean-web-page page.html
.lake/build/bin/lean-web-page --eval "document.title" --throws page.html
```

## Ask the browsers again

```sh
cargo run --release -p operations-tests -- ask-pages [only=<topic>] chromium=<directory> firefox=<directory> webkit=<directory>
```

opens every page in each of the three, whose directories are those of the inputs in `external.toml`, and writes `answers/` anew. Each page comes from a server of its own in a frame, whose window has `print` before the page is there. A page that says another thing each time has no place here: what depends on which of two files arrives first is in none of them.
