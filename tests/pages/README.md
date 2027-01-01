# Whole pages, beside three browsers

Pages with their scripts and the files beside them: what each shows when it is opened in Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit, and what the Lean program `lean-web-page` makes of it by the generated steps of HTML and of the texts that it calls (spec 020 FR4, FR13, FR24).

- `<topic>.txt` has the pages of a topic. `== <name>` begins one, and its HTML follows up to the next such line. `-- <path>` begins a file beside the page, and `-- <path> as <type>` one with another type than its name says. The lines before the first page say what the topic is.
- `answers/<topic>.txt` is what the browsers show, one line for all where they agree. On it are the lines that the scripts have printed with `print(…)`, each with `⏎` behind it, then the class of each error and each rejection that nobody has caught, and then the tree of the page when nothing happens any more, with `↵` for a new line.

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
cargo run --release -p operations-tests -- ask-pages chromium=<directory> firefox=<directory> webkit=<directory>
```

opens every page in each of the three, whose directories are those of the inputs in `external.toml`, and writes `answers/` anew. Each page comes from a server of its own in a frame, whose window has `print` before the page is there. A page that says another thing each time has no place here: what depends on which of two files arrives first is in none of them.
