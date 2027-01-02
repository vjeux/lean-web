//! `cargo xtask test-knowledge`: nothing of a test suite is in the libraries (spec 002 FR17). A module that has a test's
//! name, its input or its answer in it may have been written for the test, and not from the text that the test is about.
//!
//! What a module says are the strings, the numbers and the lists of numbers in its code. What a test says too, and no text
//! that the project is written from, is refused, unless `xtask/literals.toml` says where it comes from. Both sides are read
//! in the same way, so that it does not matter how either writes something: a number in another base, bytes as a list or as
//! hexadecimal digits, a character as an escape. What a module calculates, no such check can see.
//!
//! The runners are read like the libraries, for a table of answers would do most in the program that is asked. But they speak
//! to our own programs, and what those say as a string too is a name of what they agreed on: `x25519 public key`.
//!
//! The tables of a generator have numbers by the thousands, and any of them can be in some test by chance. So of a module that a generator
//! writes, only the strings are looked for, and of the generator what it says itself, and its data: what is in neither, it has from the inputs
//! that it reads. That these are no tests is made sure of by having it write the same where it finds no others.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::ops::Range;
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

use anyhow::{Context as _, Result, ensure};
use serde::Deserialize;
use versions::Versions;

use crate::cli::{Args, Verdict};
use crate::layout;
use crate::literals::{
    Base, LEAST, LEAST_NUMBERS, Literal, decimals, decoded, files_of_rust, hex, in_lists, is_binary64,
    joined, literals, literals_of_data, literals_of_rust, number, sequences, strings_of_rust,
    without_escapes, without_references, without_tags, words,
};
use crate::modules::{self, Module};
use crate::programs::Programs;
use crate::repo::Repo;
use crate::tree::{self, Finding, Tree};
use crate::{deps, differential, fetch, gates, generate, processes, reach, remembered, words};
use processors::in_parallel;

/// Where the exceptions are, each with its origin.
const LIST: &str = "xtask/literals.toml";

/// Something longer is looked for in parts: a table that is written as one list or as one string is in no test as a whole,
/// and has the answers of many in it. So many bytes of a list are a part, and so many of a string, whose words a test can have
/// by chance.
const PART: usize = 16;
const PART_OF_A_STRING: usize = 32;

/// What the inputs have that are not all of one kind: the tests, and the texts that say what is right or what a host has to
/// do, by the beginnings of their paths. The rest of these inputs is neither. A text whose sentences are counted is not here: it is one
/// as a whole, also when a suite opens its file or has its examples (`parts`).
const PARTS: &[(&str, &[&str], &[&str])] = &[
    // A suite holds the library to the texts that it is made from, and reads the letters of a PDF by the three lists.
    ("adobe-core14-metrics", &[], &[""]),
    ("adobe-glyph-list", &[], &[""]),
    ("av1-spec", &[], &["0", "10.", "annex."]),
    // A comparison runs Brotli and mbrotli. Their tests are in these directories, and their sources are nobody's test.
    ("brotli-source", &["java/"], &[]),
    // The suite `locales` holds the data itself to ECMA-402. Unicode's own tests of them are in these places.
    ("cldr", &["data/common/testData/", "data/common/uca/CollationTest_CLDR_"], &[""]),
    // A suite reads each collection's table from characters to codes. What the library has is made from the maps beside it.
    (
        "cmap-resources",
        &[
            "Adobe-CNS1-7/cid2code.txt",
            "Adobe-GB1-6/cid2code.txt",
            "Adobe-Japan1-7/cid2code.txt",
            "Adobe-KR-9/cid2code.txt",
            "Adobe-Korea1-2/cid2code.txt",
        ],
        &[""],
    ),
    ("encoding", &[], &[""]),
    // A suite holds what comments quote to the texts that they name.
    ("rfc9110", &[], &[""]),
    ("h264", &[], &[""]),
    ("vp9-bitstream", &[], &[""]),
    // A suite reads the file that the text is in.
    ("bt601", &[], &[""]),
    ("bt709", &[], &[""]),
    ("bt2020", &[], &[""]),
    ("bt2100", &[], &[""]),
    ("dct-filters", &[], &[""]),
    ("ebu-tech-3306", &[], &[""]),
    ("g711", &[], &[""]),
    // The compiler with which a suite is built that is a program in Go, and its library. Beside that suite stand the modules that it names.
    ("go", &[], &[]),
    ("h2spec", &["client/", "generic/", "hpack/", "http2/", "spec/"], &[]),
    ("h222-0", &[], &[""]),
    ("h265", &[], &[""]),
    ("h273", &[], &[""]),
    ("icc", &[], &[""]),
    // ICU's own tests, and the file that its data are made by, whose lists of locales the library has.
    (
        "icu",
        &["icu4c/source/test/"],
        &[
            "tools/cldr/cldr-to-icu/",
            "icu4c/source/common/",
            "icu4c/source/data/misc/",
            "icu4c/source/tools/tzcode/",
        ],
    ),
    ("icc-v2", &[], &[""]),
    ("iso32000-2", &[], &[""]),
    // A suite reads its test fonts; its sources are nobody's test.
    ("harfbuzz", &["src/graph/test-", "src/test-", "test/"], &[]),
    ("mbrotli", &["mbrotli/mbrotli-0.5.23/testdata/", "mbrotli/mbrotli-0.5.23/tests/"], &[]),
    // A suite and a comparison run zlib. What it says of an error is in its `inflate.c`, and browsers pass it on (spec 062 FR12); none of these files is a test.
    ("zlib-source", &[], &[""]),
    // The suite `trees` has the tree construction tests. The rest is for the suite `wpt`, which isn't there yet: with it this line goes, and what
    // libraries have in common with the other tests of WPT (43 strings on Jan 1 2027, names of texts nearly all) gets its lines in `xtask/literals.toml`.
    ("wpt", &["html/syntax/parsing/resources/"], &[]),
    ("node", &["test/"], &["doc/", "lib/"]),
    // A suite reads its own files with a program of it. What else is in `deps` are headers of other libraries, for the compiler, with tests of theirs beside them: nothing here is made from it.
    (
        "node-source",
        &[],
        &[
            "LICENSE",
            "deps/acorn/",
            "deps/amaro/",
            "deps/brotli/",
            "deps/cares/",
            "deps/histogram/",
            "deps/llhttp/",
            "deps/merve/",
            "deps/minimatch/",
            "deps/nbytes/",
            "deps/ncrypto/",
            "deps/nghttp2/",
            "deps/openssl/",
            "deps/sqlite/",
            "deps/undici/",
            "deps/uv/",
            "deps/uvwasi/",
            "deps/v8/include/",
            "deps/v8/tools/",
            "deps/zlib/",
            "deps/zstd/",
            "node.gyp",
            "src/",
            "typings/",
        ],
    ),
    // A suite compares with the text itself, which may be gone (`kept-for`): what is found must not depend on that.
    ("opentype", &[], &[]),
    // Hosts with their registrable domains, beside the page that says how the Public Suffix List is read.
    ("psl-format", &["tests/"], &["docs/"]),
    // A suite reads the names of registries, as the library does: the list says what these are, and tests nothing.
    ("public-suffix-list", &[], &[""]),
    // The fields of WebSocket's compression come from this text, and a suite has its streams.
    ("rfc7692", &[], &[""]),
    // The archive of the text has the streams of a suite too, and a program that reads them.
    ("t88", &["recommendation/Software/"], &["recommendation/ITU-T_T_88"]),
    // The pictures of T.803 have every byte somewhere, and its descriptions every number: what a library could have from it are the streams and files that the suite decodes.
    (
        "t803-files",
        &[
            "insert/files/codestreams_hifi/",
            "insert/files/codestreams_profile",
            "insert/files/testfiles_jp2/",
        ],
        &[],
    ),
    // Rust's library runs from this source (spec 073 DEC-3), and a suite loads it: nothing is made from it, and its tests are no suite of ours yet.
    ("rust-src", &[], &[]),
    ("test262", &["harness/", "src/", "test/"], &["INTERPRETING.md"]),
    ("unicode", &["NormalizationTest.txt"], &[""]),
    ("wasm", &["test/"], &["document/", "specification/", "spectec/"]),
    // WebAssembly's proposals: a suite runs their tests, and their documents say what is new. The one for threads has no source beside its document.
    ("wasm-compact-import-section", &["test/"], &["document/", "proposals/", "specification/"]),
    ("wasm-extended-name-section", &["test/"], &["document/", "proposals/", "specification/"]),
    ("wasm-threads", &["test/"], &["document/", "proposals/"]),
    ("wasm-wide-arithmetic", &["test/"], &["document/", "proposals/", "specification/"]),
    // clang with its headers, which reads the C of `node-source`; the rest of the package is a library of Zig's, and nothing here is made from it.
    ("zig", &[], &[]),
    // Comparisons run zlib, whose sources are nobody's test, and Chromium's zlib, which the encoder is written from, has its tables.
    ("zlib-source", &[], &[]),
];

/// Our own tests, but for what is expected of a suite and the records of `cargo xtask measure`, which our own programs said, and for the scripts that ask the library's operations by the names that these have
/// there (`tests/operations/README.md`), with what browsers show for them.
const OWN: (&str, &[&str]) = ("tests/", &["tests/expectations/", "tests/measured/", "tests/operations/"]);

/// The pages beside them are ours too, and no test: they say in our words what a suite has and what we make of it, and a library can have the same words.
const PAGES: &str = ".md";

/// The exceptions: what comes from an engine, or from a text that is not fetched.
#[derive(Debug, Default, Deserialize)]
#[serde(deny_unknown_fields)]
struct Listed {
    /// Strings, and lists of numbers as the check shows them.
    #[serde(default)]
    strings: BTreeMap<String, String>,
    /// As the module writes them, in lowercase and without separators.
    #[serde(default)]
    numbers: BTreeMap<String, String>,
    /// In hexadecimal digits.
    #[serde(default)]
    bytes: BTreeMap<String, String>,
    /// The names of suites, each with the modules that may say it and why.
    #[serde(default)]
    suites: BTreeMap<String, SuiteName>,
    /// Files of ours with what a program has answered, by their paths.
    #[serde(default)]
    answers: BTreeMap<String, Answers>,
    /// Whether every module that a line can be about is here. Without the text that one is made from, nobody can say that a line is not needed.
    #[serde(skip, default = "yes")]
    is_whole: bool,
}

/// What a landing says of a line of an exceptions' list that nothing needs, in front of the line. Whoever wrote it had not every text and suite, needed it there, and could not know, so the landing goes on. The cycle refuses it on the main branch, where it is
/// taken out: on Jan 1 2027 two landings of six minutes each were refused for eight such lines, and everything else in them was right.
pub const NOT_NEEDED: &str = "left for the cycle to refuse: ";

fn yes() -> bool {
    true
}

/// Where the name of a suite is also the name of something else.
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct SuiteName {
    /// By their paths. A generator gives the modules of a long list numbers, and a list that grows has other ones in them, so `Gen/Variables*.lean` is each of these.
    modules: Vec<String>,
    why: String,
}

/// Whether a path of the list means a module: itself, or a generated one with a number in the place of `*`.
fn means(listed: &str, path: &str) -> bool {
    let Some((before, behind)) = listed.split_once('*') else { return listed == path };
    let number = path.strip_prefix(before).and_then(|rest| rest.strip_suffix(behind));
    generate::is_generated(path)
        && number.is_some_and(|number| !number.is_empty() && number.bytes().all(|b| b.is_ascii_digit()))
}

/// Names, numbers and texts that a program gives to who asks it, in a file of ours: where no standard has them, the program does, and a test asks it again. They say where something comes from for the library that is made from them, as a text does, and for no
/// other.
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Answers {
    /// The directory of the library.
    library: String,
    /// The test that asks the program, and compares.
    test: String,
    why: String,
}

/// One line of the exceptions.
struct Line {
    table: &'static str,
    key: String,
    /// The bytes that it stands for.
    forms: Vec<Vec<u8>>,
}

impl Line {
    /// Whether it is about this part of a literal.
    fn has(&self, literal: &Literal, part: &Key) -> bool {
        match (literal, part) {
            (Literal::Number(number) | Literal::Decimal(number), Key::Number(..) | Key::Binary64(_)) => {
                self.table == "numbers" && self.key == *number
            }
            (_, Key::Bytes(part)) => {
                self.forms.iter().any(|form| form.windows(part.len()).any(|window| window == part))
            }
            _ => false,
        }
    }
}

impl Listed {
    fn read(text: &str) -> Result<Listed> {
        let listed: Listed = toml::from_str(text)?;
        for (literal, why) in listed.strings.iter().chain(&listed.numbers).chain(&listed.bytes) {
            ensure!(!why.trim().is_empty(), "`{literal}` does not say where it comes from");
        }
        for (suite, SuiteName { modules, why }) in &listed.suites {
            ensure!(!why.trim().is_empty(), "`{suite}` does not say what else it is the name of");
            ensure!(!modules.is_empty(), "`{suite}` does not say in which modules");
            for module in modules.iter().filter(|module| module.contains('*')) {
                ensure!(
                    generate::is_generated(module),
                    "{module}: only what a generator numbers can be meant so"
                );
            }
        }
        for (file, Answers { library, why, .. }) in &listed.answers {
            ensure!(!why.trim().is_empty(), "`{file}` does not say whose answers it has");
            ensure!(
                library.ends_with('/'),
                "`{file}` does not say which library it is for, by its directory"
            );
        }
        Ok(listed)
    }

    /// Where the answers of programs are, each with the directory of its library. One that is not there, or that no test asks for again, says nothing.
    fn answers_in(&self, repo: &Repo, tree: &Tree) -> Result<Vec<(String, Source)>> {
        let one = |(file, Answers { library, test, .. }): (&String, &Answers)| {
            ensure!(tree.files.contains_key(file), "[answers] in {LIST}: {file} is not there");
            let asks = format!("fn {test}()");
            let is_asked =
                tree.files.iter().any(|(path, text)| path.ends_with(".rs") && text.contains(&asks));
            ensure!(is_asked, "[answers] in {LIST}: no test `{test}` asks for what is in {file}");
            Ok((library.clone(), (file.clone(), repo.path(file))))
        };
        self.answers.iter().map(one).collect()
    }

    fn lines(&self) -> Vec<Line> {
        let strings = self.strings.keys().map(|key| ("strings", key, Literal::Text(key.clone())));
        let numbers = self.numbers.keys().map(|key| ("numbers", key, Literal::Number(key.clone())));
        let bytes = self.bytes.keys().map(|key| ("bytes", key, Literal::Bytes(decoded(key.as_bytes()))));
        let all = strings.chain(numbers).chain(bytes);
        all.map(|(table, key, literal)| Line { table, key: key.clone(), forms: sequences(&literal) })
            .collect()
    }
}

/// A file of an input or of ours: what to call it, and where it is.
type Source = (String, PathBuf);

/// Everything there is to compare with.
#[derive(Debug, Default)]
struct Corpus {
    tests: Vec<Source>,
    texts: Vec<Source>,
    /// The texts that nobody can fetch, and the libraries that are made from them. Only for these do they say where something comes from: another
    /// library has the same literals where nobody has the text.
    own_copies: Vec<Source>,
    made_from_them: BTreeSet<String>,
    /// What programs have answered, each for the library in a directory.
    answers: Vec<(String, Source)>,
    /// The names of the suites.
    suites: BTreeSet<String>,
    /// The inputs that are not here, on a machine that has those of one lane.
    gone: BTreeSet<String>,
    /// The strings of our own programs, each by its path.
    programs: Vec<(String, BTreeSet<String>)>,
}

pub fn test_knowledge(repo: &Repo, args: &Args) -> Result<Verdict> {
    let modules = modules::after(repo, generate::write)?;
    // What the change starts from was judged where every text is.
    let base = args
        .flag("here")
        .then(|| args.value("base").map_or_else(|| repo.merge_base(), |rev| Ok(rev.to_string())));
    check(
        repo,
        args.value("versions").unwrap_or(versions::DEFAULT_SET),
        &modules,
        base.transpose()?.as_deref(),
        args.flag("landing"),
    )
}

/// What is left of what was found where some suites and texts are not here. A literal that the file says at the base too stands there since a landing has judged it with every text: here the one that it comes from can be missing, and no line of
/// the list is needed for it. That is only so while the tests are those of the base: what a test says that the change brings (`brings`) was never judged beside that literal. What is new may come from a missing text as well, and then whoever wrote it knows from which.
fn of_this_change(
    found: Vec<Found>,
    at_base: &dyn Fn(&str) -> String,
    brings: &dyn Fn(&str) -> bool,
) -> Vec<Found> {
    let mut known: BTreeMap<String, BTreeSet<Literal>> = BTreeMap::new();
    let is_new = |Found { literal, finding, test }: &Found| {
        if brings(test) {
            return true;
        }
        let own = known.entry(finding.path.clone()).or_insert_with(|| {
            let text = at_base(&finding.path);
            let all = match finding.path.rsplit_once('.') {
                Some((_, "lean")) => literals(&text),
                Some((_, "rs")) => literals_of_rust(&text),
                _ => literals_of_data(&text),
            };
            all.into_iter().map(|(_, literal)| without_lines(literal)).collect()
        });
        !own.contains(&without_lines(literal.clone()))
    };
    found.into_iter().filter(is_new).collect()
}

/// Whether a change since this commit brings a test, by its name here: a file of ours that is another one, or what is of an input with another pin.
fn brought(repo: &Repo, base: &str) -> Result<impl Fn(&str) -> bool + use<>> {
    let files: BTreeSet<String> = gates::changed(repo, base)?.into_iter().collect();
    let inputs = reach::inputs_since(repo, base)?;
    Ok(move |test: &str| {
        let is_of_another = || test.split_once('/').is_some_and(|(input, _)| inputs.contains(input));
        files.contains(test) || is_of_another()
    })
}

/// A line that is further down now is no other number.
fn without_lines(literal: Literal) -> Literal {
    match literal {
        Literal::Row(row) => Literal::Row(row.into_iter().map(|(number, _)| (number, 0)).collect()),
        other => other,
    }
}

/// The modules but for those of the libraries whose text is not here, and the names of these. Git has what is made from a text that it does not have, and there nobody can say where something comes from
/// that a test has too.
fn whose_texts_are_here<'a, 'b>(
    modules: &'b [Says<'a>],
    without_text: &BTreeSet<String>,
) -> (Vec<&'b Says<'a>>, Vec<String>) {
    let (without, there): (Vec<&Says<'_>>, Vec<&Says<'_>>) =
        modules.iter().partition(|own| without_text.contains(own.module.library()));
    let libraries: BTreeSet<String> = without.iter().map(|own| own.module.library().to_string()).collect();
    (there, libraries.into_iter().collect())
}

/// `base` is where a change starts, for whoever has not every suite and text: these are gone without then, and only what the change brings is judged. A landing only says which lines of the list nothing needs.
fn check(repo: &Repo, set: &str, modules: &[Module], base: Option<&str>, lands: bool) -> Result<Verdict> {
    let text = std::fs::read_to_string(repo.path(LIST)).with_context(|| format!("reading {LIST}"))?;
    let mut listed = Listed::read(&text).with_context(|| format!("reading {LIST}"))?;
    let lacking = generate::lacking(repo)?;
    let mut corpus = Corpus::load(repo, set, base.is_some())?;
    // Without a suite, what it has is seen nowhere else, and what the list says of it cannot be held to it.
    listed.is_whole = lacking.says().is_none() && corpus.gone.is_empty();
    let base = base.filter(|_| !corpus.gone.is_empty());
    let brings = base.map(|base| brought(repo, base)).transpose()?;
    if let Some(brings) = &brings {
        // What is found is called by the first test that has it: so by one that the change brings only if no other has it.
        corpus.tests.sort_by_cached_key(|(name, _)| (brings(name), name.clone()));
    }
    if !corpus.gone.is_empty() {
        let gone = corpus.gone.iter().cloned().collect::<Vec<_>>().join(", ");
        println!(
            "without these, which are not here, so that only what the change brings is judged, and a landing can still find something of them: {gone}"
        );
    }
    let tree = Tree::load(repo)?;
    corpus.answers = listed.answers_in(repo, &tree)?;
    let (generators, mut findings) = of_generators(&tree)?;
    let says = Says::of_all(modules);
    let (known, without) = whose_texts_are_here(&says, &lacking.without_text);
    let said = said(&known, &generators);
    let programs = Programs::build(repo)?;
    let write = |place: &Repo, packages: &[&str]| generate::write_in(&programs, place, packages);
    findings.extend(write_without_tests(repo, &programs, &tree, modules, write)?);
    let mut found = compare(&said, &corpus, &listed)?;
    if let Some((base, brings)) = base.zip(brings) {
        found.0 = of_this_change(found.0, &|path| reach::at(repo, base, path), &brings);
    }
    let (names, unneeded) = names_of_suites(&says, &corpus.suites, &listed);
    let unneeded = found.1.into_iter().chain(unneeded);
    findings.extend(found.0.into_iter().map(|found| found.finding).chain(names));
    findings.extend(judged_by_the_cycle(unneeded, lands));
    let verdict = tree::report("test-knowledge", &mut findings);
    if let Some(why) = lacking.says().filter(|_| !without.is_empty()) {
        let without = without.join(", ");
        println!("test-knowledge: nobody can say here where what {without} says comes from: {why}");
    }
    println!(
        "test-knowledge: {} strings, numbers and lists of {} modules against {} files of {} suites and of our tests, and \
         {} of the texts",
        said.len(),
        known.len(),
        corpus.tests.len(),
        corpus.suites.len(),
        corpus.texts.len()
    );
    Ok(verdict)
}

/// The lines of a list of exceptions that nothing needs, as what is wrong: none of them in a landing, which says them and goes on (`NOT_NEEDED`).
pub fn judged_by_the_cycle(unneeded: impl Iterator<Item = Finding>, lands: bool) -> Vec<Finding> {
    let (said, wrong): (Vec<Finding>, Vec<Finding>) = unneeded.partition(|_| lands);
    said.iter().for_each(|finding| println!("{NOT_NEEDED}{finding}"));
    wrong
}

/// A module with what it says. Each is read once for all that is asked of it, side by side: one after the other that took 8 s, and it was done twice (Jan 1 2027).
struct Says<'a> {
    module: &'a Module,
    literals: Vec<(usize, Literal)>,
}

impl<'a> Says<'a> {
    /// Those of the modules that are none of test cases, which have them by their nature.
    fn of_all(modules: &'a [Module]) -> Vec<Says<'a>> {
        let modules: Vec<&Module> = modules.iter().filter(|module| !deps::is_test(&module.name)).collect();
        in_parallel(&modules, |module| Says { module, literals: literals(&module.text) })
    }
}

/// What the modules say, and where each first says it, in a runner only if no library does.
/// Of a module that a generator writes, only the strings are here. Its numbers and lists are what the generator says itself, which is here in
/// their place, or what it reads, and that is no test (`write_without_tests`).
fn said(modules: &[&Says<'_>], generators: &[Said]) -> BTreeMap<Literal, (String, usize)> {
    let mut said = BTreeMap::new();
    let mut modules: Vec<&Says<'_>> = modules.to_vec();
    // What a library says too is not only a runner's.
    modules.sort_by_key(|own| {
        (generate::is_generated(&own.module.path), deps::is_of_a_program(&own.module.name))
    });
    for Says { module, literals } in modules {
        let is_generated = generate::is_generated(&module.path);
        for (line, literal) in literals {
            if !is_generated || matches!(literal, Literal::Text(_)) {
                said.entry(literal.clone()).or_insert_with(|| (module.path.clone(), *line));
            }
        }
    }
    for (path, line, literal) in generators {
        said.entry(literal.clone()).or_insert_with(|| (path.clone(), *line));
    }
    said
}

/// Whether only a generator says this. A string of its own is looked for in what it writes, and here only for the digits in it: they can be
/// numbers there.
fn is_of_a_generator(path: &str) -> bool {
    !path.ends_with(".lean")
}

/// Something that a file says, with its path and its line.
type Said = (String, usize, Literal);

/// The variable that tells a program at any place where the checkout is that it was built in.
const BUILT_AT: &str = "CARGO_MANIFEST_DIR";

/// What the generators say themselves, in their own crates, in those of this project that they are built from, and in the data that they read
/// beside their inputs. What of a program nobody could see that way is refused: a file that is no text, one that it has in it and that is not
/// read here, and what a crate does while it is built.
fn of_generators(tree: &Tree) -> Result<(Vec<Said>, Vec<Finding>)> {
    let crates = generate::directories(tree)?;
    let packages = generate::packages(tree)?;
    let data = packages.values().flatten().map(|writes| format!("{}spec-data/", layout::part(writes).0));
    let data: BTreeSet<String> = data.collect();
    let in_a_crate =
        |path: &str| crates.iter().find_map(|own| path.strip_prefix(own.as_str())).map(str::to_string);
    let programs = tree.files.iter().filter(|(path, _)| path.ends_with(".rs") && in_a_crate(path).is_some());
    let tests_apart: Vec<String> = programs.filter_map(|(path, text)| tests_apart(path, text)).collect();
    let is_read = |path: &str| match in_a_crate(path) {
        // What people read about it, and its tests, are no part of the program.
        Some(inside) => {
            let is_about_it = inside == "README.md" || inside.starts_with("LICENSE");
            let is_test =
                inside.starts_with("tests/") || tests_apart.iter().any(|tests| is_part_of(path, tests));
            !is_about_it && !is_test
        }
        None => !is_about_units(path) && data.iter().any(|data| path.starts_with(data)),
    };
    let mut findings = Vec::new();
    let mut refuse = |path: &str, line: usize, what: &str| {
        let message = format!("{what}: nobody can see what a generator has of a test then (spec 002 FR17)");
        findings.push(Finding::new(path, line, message));
    };
    let mut found = Vec::new();
    for (path, text) in tree.files.iter().filter(|(path, _)| is_read(path)) {
        if in_a_crate(path).is_some() && path.ends_with(".rs") {
            for (line, name) in files_of_rust(text) {
                let name = name.unwrap_or_default();
                let file = inside_of(path, &name);
                if !file.is_some_and(|file| tree.files.contains_key(&file) && is_read(&file)) {
                    refuse(path, line, &format!("it has the file `{name}` in it, which is not looked at"));
                }
            }
        }
        for (line, literal) in
            if path.ends_with(".rs") { literals_of_rust(text) } else { literals_of_data(text) }
        {
            if literal == Literal::Text(BUILT_AT.to_string()) {
                refuse(path, line, "it knows where it was built, and finds from there what it may not read");
            }
            found.push((path.clone(), line, literal));
        }
    }
    for directory in &crates {
        let manifest = format!("{directory}Cargo.toml");
        let text = tree.files.get(&manifest).with_context(|| format!("no {manifest}"))?;
        let entries: toml::Table = text.parse().with_context(|| format!("reading {manifest}"))?;
        let has = |table: &str, key: &str| entries.get(table).is_some_and(|table| table.get(key).is_some());
        if has("package", "build") || tree.files.contains_key(&format!("{directory}build.rs")) {
            refuse(&manifest, 0, "it has a program that runs while it is built");
        }
        if has("lib", "proc-macro") {
            refuse(&manifest, 0, "it is a macro, which runs while others are built");
        }
    }
    for path in tree.binary.iter().filter(|path| is_read(path)) {
        refuse(path, 0, "it is no text");
    }
    Ok((found, findings))
}

/// Whether a file of `spec-data/` says what makes each unit of a text true, or who has read that: names of units, `6.2/14`, and of Lean, which
/// no generator writes into a module.
fn is_about_units(path: &str) -> bool {
    path.rsplit('/').next().is_some_and(remembered::is_about_units)
}

/// The file that another one names, by its path from there; nothing for one outside of the repository.
fn inside_of(file: &str, name: &str) -> Option<String> {
    let mut parts: Vec<&str> = file.split('/').collect();
    parts.pop();
    for part in name.split('/') {
        match part {
            "." => {}
            ".." => drop(parts.pop()?),
            part => parts.push(part),
        }
    }
    Some(parts.join("/"))
}

/// The module of tests that a file of Rust declares in a file of its own, without its ending.
fn tests_apart(path: &str, text: &str) -> Option<String> {
    let (_, tests) = text.split_once("#[cfg(test)]")?;
    let (name, _) = tests.trim_start().strip_prefix("mod ")?.split_once(';')?;
    let is_name = name.bytes().all(|byte| byte.is_ascii_alphanumeric() || byte == b'_');
    is_name.then(|| beside(path, name))
}

/// Where the generators write once more, with no test to be found, and what each of them has written there last. It is outside of the
/// checkout, so that what is above it is no way to the tests.
const WRITTEN: &str = "target/test-knowledge/generators.json";

/// Have each generator write in a place of its own, where the only inputs are those that it says it reads, without what of them is a test
/// (`PARTS`), and refuse a module that is another one there: what it says can be from a test, or somebody who only wants the library would
/// miss an input. In each of its directories there is a module already that nobody writes, and that is gone afterwards, or Lake would build what an
/// earlier generator has left (spec 003 FR8). What a generator has written there once, has come from no test, so it is not asked again while its
/// program and its modules are the same and it may read the same.
fn write_without_tests(
    repo: &Repo,
    programs: &Programs,
    tree: &Tree,
    modules: &[Module],
    write: impl Fn(&Repo, &[&str]) -> Result<BTreeMap<String, String>> + Sync,
) -> Result<Vec<Finding>> {
    let (allowed, mut findings) = allowed(repo)?;
    let is_of = |writes: &[String], module: &Module| writes.iter().any(|own| module.path.starts_with(own));
    let mut generators = generate::packages(tree)?;
    // One whose text is not here has written nothing.
    let lacking = generate::lacking(repo)?;
    generators.retain(|package, _| !lacking.has(package));
    // And one that takes too long for a landing is asked by the cycle.
    let left = generate::left_to_the_cycle(tree)?;
    generators.retain(|package, _| !left.contains(package));
    if !left.is_empty() {
        let left: Vec<&str> = left.iter().map(String::as_str).collect();
        println!(
            "test-knowledge: left to the cycle, whether {} writes the same without tests",
            left.join(", ")
        );
    }
    let (reads, sees) = (generate::reads(tree)?, generate::sees(tree)?);
    let hash = |package: &str, writes: &[String], modules: &[Module]| {
        // What it writes, and what it reads of our own.
        let is_its = |module: &&Module| {
            let is_below =
                |seen: &String| module.path.strip_prefix(seen).is_some_and(|rest| rest.starts_with('/'));
            is_of(writes, module) || sees[package].iter().any(is_below)
        };
        let own = modules.iter().filter(is_its);
        let own = own.map(|module| format!("{} {}\n", module.path, fetch::sha256(module.text.as_bytes())));
        let says = allowed.of(&reads[package], writes).says;
        // Another one can read something else and write the same.
        let program = std::fs::read(programs.path(package)).unwrap_or_default();
        let program = fetch::sha256(&program);
        fetch::sha256(format!("{program}\n{says}{LEFT_OVER}\n{}", own.collect::<String>()).as_bytes())
    };
    let record = std::fs::read_to_string(repo.path(WRITTEN)).unwrap_or_default();
    let mut written: BTreeMap<String, String> = serde_json::from_str(&record).unwrap_or_default();
    let is_new =
        |package: &str, writes: &[String]| written.get(package) != Some(&hash(package, writes, modules));
    let new: BTreeMap<&String, &Vec<String>> =
        generators.iter().filter(|(package, writes)| is_new(package, writes)).collect();
    if new.is_empty() {
        return Ok(findings);
    }
    let places = std::env::temp_dir().join(format!("lean-web-without-tests-{}", std::process::id()));
    let there = |package: &str| -> Result<(BTreeMap<String, String>, Vec<Module>)> {
        let place = Repo { root: places.join(package) };
        allowed.of(&reads[package], &generators[package]).lay_out(&place)?;
        for seen in &sees[package] {
            link(&repo.path(seen), &place.path(seen), &|_| true)?;
        }
        for directory in &generators[package] {
            let left = place.path(directory).join(LEFT_OVER);
            std::fs::create_dir_all(left.parent().context("a file is in a directory")?)?;
            std::fs::write(&left, "").with_context(|| format!("writing {}", left.display()))?;
        }
        Ok((write(&place, &[package])?, modules::load(&place)?))
    };
    let there: Vec<Result<_>> = std::thread::scope(|scope| {
        let running: Vec<_> = new.keys().map(|package| scope.spawn(|| there(package))).collect();
        running.into_iter().map(|one| one.join().expect("no generator panics here")).collect()
    });
    let _ = std::fs::remove_dir_all(&places);
    for ((package, writes), there) in new.into_iter().zip(there) {
        let (failed, there) = there?;
        if let Some(why) = failed.get(package) {
            let message = format!(
                "does not write where it finds only the inputs that it says it reads, without their tests (`reads`, spec 003 FR8; spec 002 \
                 FR17): {why}"
            );
            findings.push(Finding::new(package, 0, message));
            continue;
        }
        let texts = |modules: &[Module]| -> BTreeMap<String, String> {
            let own = modules.iter().filter(|module| is_of(writes, module));
            own.map(|module| (module.path.clone(), module.text.clone())).collect()
        };
        let there = texts(&there);
        let left: Vec<&String> = writes
            .iter()
            .filter(|directory| there.contains_key(&format!("{directory}{LEFT_OVER}")))
            .collect();
        for directory in &left {
            let message = format!(
                "keeps a module in {directory} that it does not write: another version of it has left that, and Lake would build it \
                 (`crates/generated`, spec 003 FR8)"
            );
            findings.push(Finding::new(package, 0, message));
        }
        let others: Vec<String> = texts(modules)
            .into_iter()
            .filter(|(path, text)| there.get(path) != Some(text))
            .map(|(path, _)| path)
            .collect();
        if others.is_empty() && left.is_empty() {
            written.insert(package.clone(), hash(package, writes, modules));
        }
        findings.extend(others.iter().map(|path| {
            let message = match there.contains_key(path) {
                true => format!("{package} writes another one where it finds only the inputs that it says it reads, without their tests: it has read something else (spec 002 FR17)"),
                false => format!("{package} does not write it where it finds only the inputs that it says it reads, without their tests: it has read something else (spec 002 FR17), or the module is left over from another branch and can be removed"),
            };
            Finding::new(path, 0, message)
        }));
    }
    let record = repo.path(WRITTEN);
    std::fs::create_dir_all(record.parent().context("a record without a directory")?)?;
    std::fs::write(&record, serde_json::to_string_pretty(&written)?)
        .with_context(|| format!("writing {}", record.display()))?;
    Ok(findings)
}

/// A module that no generator writes, in a directory that none has.
const LEFT_OVER: &str = "LeftOver/Module.lean";

/// What generators may read.
struct Allowed {
    /// Each with where it is in a place of their own.
    files: Vec<(PathBuf, String)>,
    /// The inputs among them, by their hashes, and what of them is left out.
    says: String,
}

/// The tests and the texts of an input, by the beginnings of their paths; none where a suite and something else read it, and nobody has said
/// which is which.
fn parts(name: &str, input: &versions::Input) -> Option<(&'static [&'static str], &'static [&'static str])> {
    let is_for = |command: &str| input.used_by.iter().any(|line| line == command);
    let is_of_a_suite = input.used_by.iter().any(|line| line.starts_with("conformance "));
    match PARTS.iter().find(|(part, ..)| *part == name) {
        Some((_, tests, texts)) => Some((tests, texts)),
        None if is_for("coverage") => Some((&[], &[""])),
        None if is_of_a_suite && is_for("gen") => None,
        None if is_of_a_suite => Some((&[""], &[])),
        None if is_for("gen") => Some((&[], &[""])),
        // An engine.
        None => Some((&[], &[])),
    }
}

/// What generators may read: what is pinned, `spec-data/`, and every version of the inputs that say `gen`, but for the tests in them.
fn allowed(repo: &Repo) -> Result<(Allowed, Vec<Finding>)> {
    let mut findings = Vec::new();
    let mut files: Vec<(PathBuf, String)> =
        ["external.toml", "versions.toml"].map(|file| (repo.path(file), file.to_string())).into();
    let data = layout::folders().map(|folder| format!("{folder}spec-data"));
    files.extend(data.map(|data| (repo.path(&data), data)).filter(|(from, _)| from.is_dir()));
    let mut says = String::new();
    let versions = Versions::load(&repo.root)?;
    for (name, input) in versions.inputs().filter(|(_, input)| input.used_by.iter().any(|line| line == "gen"))
    {
        let Some((tests, _)) = parts(name, input) else {
            let message = format!(
                "generators and a suite read `{name}`: PARTS in xtask/src/test_knowledge.rs has to say what of it is a test (spec 002 FR17)"
            );
            findings.push(Finding::new("external.toml", 0, message));
            continue;
        };
        for (version, pin) in &input.versions {
            says += &format!("{name} {version} {} without {tests:?}\n", pin.hash);
            let from = versions.directory(name, version);
            // One that is not fetched can't be read here either.
            if !from.is_dir() {
                continue;
            }
            // By the hash beside it a program knows that it is what is pinned.
            if versions::stamp(&from).is_some() {
                files.push((versions::stamp_path(&from), format!("external/{name}/{version}.sha256")));
            }
            files.extend(
                without(&from, tests)?
                    .into_iter()
                    .map(|path| (from.join(&path), format!("external/{name}/{version}/{path}"))),
            );
        }
    }
    Ok((Allowed { files, says }, findings))
}

/// What is below a directory and in none of these, `test/` or `data/test/`: each entry whole, and of one that has some of them in it what is beside these.
fn without(directory: &Path, tests: &[&str]) -> Result<Vec<String>> {
    let mut found = Vec::new();
    let mut open = vec![String::new()];
    while let Some(within) = open.pop() {
        let at = directory.join(&within);
        for entry in std::fs::read_dir(&at).with_context(|| format!("reading {}", at.display()))? {
            let path = format!("{within}{}", entry?.file_name().to_string_lossy());
            let is_one = |test: &&str| test.trim_end_matches('/') == path;
            if tests.iter().any(|test| test.trim_end_matches('/').starts_with(&format!("{path}/"))) {
                open.push(format!("{path}/"));
            } else if !tests.iter().any(is_one) {
                found.push(path);
            }
        }
    }
    found.sort();
    Ok(found)
}

impl Allowed {
    /// What a generator may read that writes these directories and says that it reads these inputs: of `spec-data/` only that of its own part of the project. By this
    /// alone a command knows that it has written already (`remembered`).
    fn of(&self, inputs: &BTreeSet<String>, writes: &[String]) -> Allowed {
        let folders: Vec<&str> = writes.iter().map(|writes| layout::part(writes).0).collect();
        let is_its_own =
            |path: &str| match path.strip_prefix("external/").and_then(|rest| rest.split('/').next()) {
                Some(input) => inputs.contains(input),
                None => {
                    let (folder, inside) = layout::part(path);
                    inside != "spec-data" || folders.contains(&folder)
                }
            };
        let says =
            self.says.lines().filter(|line| line.split(' ').next().is_some_and(|name| inputs.contains(name)));
        Allowed {
            files: self.files.iter().filter(|(_, path)| is_its_own(path)).cloned().collect(),
            says: says.map(|line| format!("{line}\n")).collect(),
        }
    }

    /// Links to all of it in this place, but to what somebody has written or read of a text (`remembered::is_about_units`).
    fn lay_out(&self, place: &Repo) -> Result<()> {
        std::fs::create_dir_all(place.path("lean"))
            .with_context(|| format!("creating {}", place.root.display()))?;
        for (from, to) in &self.files {
            let is_data = layout::part(to).1 == "spec-data";
            link(from, &place.path(to), &|name| !is_data || !remembered::is_about_units(name))?;
        }
        Ok(())
    }
}

/// A link to a file, or to each file below a directory whose name passes. Where all do, one for the whole directory.
fn link(from: &Path, to: &Path, passes: &dyn Fn(&str) -> bool) -> Result<()> {
    std::fs::create_dir_all(to.parent().context("a file is in a directory")?)?;
    if to.file_name().and_then(|name| name.to_str()) != Some("spec-data") {
        return std::os::unix::fs::symlink(from, to).with_context(|| format!("linking {}", to.display()));
    }
    let mut open = vec![(from.to_path_buf(), to.to_path_buf())];
    while let Some((from, to)) = open.pop() {
        std::fs::create_dir_all(&to).with_context(|| format!("creating {}", to.display()))?;
        for entry in std::fs::read_dir(&from).with_context(|| format!("reading {}", from.display()))? {
            let entry = entry?;
            let name = entry.file_name();
            let (from, to) = (entry.path(), to.join(&name));
            if from.is_dir() {
                open.push((from, to));
            } else if name.to_str().is_some_and(passes) {
                std::os::unix::fs::symlink(&from, &to)
                    .with_context(|| format!("linking {}", to.display()))?;
            }
        }
    }
    Ok(())
}

/// The names of suites that modules say, but for those that may, each in its own modules; and what is listed and not needed. In
/// each module, for another one that may say a name lets no other say it.
fn names_of_suites(
    modules: &[Says<'_>],
    suites: &BTreeSet<String>,
    listed: &Listed,
) -> (Vec<Finding>, Vec<Finding>) {
    let Listed { suites: listed, is_whole, .. } = listed;
    let mut findings = Vec::new();
    let mut needed: BTreeSet<(&str, &str)> = BTreeSet::new();
    for Says { module, literals } in modules {
        for (line, literal) in literals {
            let Literal::Text(text) = literal else { continue };
            let Some(suite) = suites.get(text) else { continue };
            let may =
                listed.get(suite).and_then(|name| name.modules.iter().find(|path| means(path, &module.path)));
            match may {
                Some(path) => drop(needed.insert((suite, path))),
                None => findings.push(Finding::new(
                    &module.path,
                    *line,
                    format!(
                        "{text:?} is the name of a suite: a library knows none (spec 002 FR17). If it is the name of \
                         something else here, [suites.{suite}] in {LIST} says of what"
                    ),
                )),
            }
        }
    }
    let mut unneeded = Vec::new();
    for (suite, SuiteName { modules, .. }) in listed.iter().filter(|_| *is_whole) {
        for path in modules.iter().filter(|path| !needed.contains(&(suite.as_str(), path.as_str()))) {
            let message = format!("{path} does not say {suite:?}, or that is no suite");
            unneeded.push(Finding::new(LIST, 0, message));
        }
    }
    (findings, unneeded)
}

/// What is in the tests and in no text, and is not listed; and what is listed and not needed.
/// What is refused, and the lines of the list that nothing needs.
type Refused = (Vec<Found>, Vec<Finding>);

/// Something that a module says and that is in a test, with the name of that.
struct Found {
    literal: Literal,
    finding: Finding,
    test: String,
}

fn compare(said: &BTreeMap<Literal, (String, usize)>, corpus: &Corpus, listed: &Listed) -> Result<Refused> {
    let lines = listed.lines();
    let mut needed: HashSet<usize> = HashSet::new();
    let mut findings = Vec::new();
    // A row is a whole module: which line of it is meant depends on what was found there.
    let mut refuse = |literal: &Literal, at: usize, test: &str, what: String| {
        let (path, first) = &said[literal];
        let line = match literal {
            Literal::Row(row) => row.get(at).map_or(*first, |(_, line)| *line),
            _ => *first,
        };
        let finding = Finding::new(path, line, what);
        findings.push(Found { literal: literal.clone(), finding, test: test.to_string() });
    };
    let mut wanted = Wanted::default();
    for literal in said.keys() {
        let path = &said[literal].0;
        let is_said_elsewhere = matches!(literal, Literal::Text(_)) && is_of_a_generator(path);
        match literal {
            // In a runner too: what asks a suite says its name, and what is asked has no use for it but to know it. Which
            // modules may say it is asked of each, below.
            Literal::Text(text) if corpus.suites.contains(text) => {}
            _ => wanted.add(literal, is_said_elsewhere || corpus.is_agreed(literal, path)),
        }
    }
    let in_tests = look(&corpus.tests, &wanted.index())?;
    let extensions: HashSet<&str> = corpus
        .tests
        .iter()
        .filter_map(|(name, _)| name.rsplit_once('.'))
        .map(|(_, extension)| extension)
        .collect();
    // The words of the names that a generator may have put together.
    let names = |literal: &Literal| match literal {
        Literal::Text(text) if generate::is_generated(&said[literal].0) => words_of_a_name(text, &extensions),
        _ => None,
    };
    let words: Vec<Key> = said.keys().filter_map(names).flatten().flat_map(Word::keys).collect();
    let found: Vec<Sought<'_>> = wanted.found(&in_tests).collect();
    // Whoever has a number in one of its forms has it: a text its digits, and a test its bits.
    let is_a_number = |literal: &Literal| matches!(literal, Literal::Number(_) | Literal::Decimal(_));
    let is_in_a_test = |sought: &&Sought<'_>| {
        is_a_number(sought.literal) && sought.parts.iter().any(|(_, key)| in_tests.contains_key(key))
    };
    let forms = || found.iter().filter(is_in_a_test).flat_map(|sought| &sought.parts).map(|(_, key)| key);
    let of_texts = || Index::of(in_tests.keys().chain(&words).chain(forms()));
    let in_texts = look(&corpus.texts, &of_texts())?;
    let in_copies = look(&corpus.own_copies, &of_texts())?;
    let answered = corpus
        .answers
        .iter()
        .map(|(library, file)| Ok((library, look(std::slice::from_ref(file), &of_texts())?)))
        .collect::<Result<Vec<_>>>()?;
    let is_in_a_text = |literal: &Literal, key: &Key| {
        let module = &said[literal].0;
        let is_made_from_one = || corpus.made_from_them.contains(generate::library_of(module));
        let is_answered = || {
            answered.iter().any(|(library, found)| module.starts_with(*library) && found.contains_key(key))
        };
        in_texts.contains_key(key) || in_copies.contains_key(key) && is_made_from_one() || is_answered()
    };
    let mut last = None;
    for Sought { literal, bytes, parts, .. } in &found {
        let literal = *literal;
        if is_a_number(literal) && parts.iter().any(|(_, key)| is_in_a_text(literal, key)) {
            continue;
        }
        // The first of its parts that a test has, and no text and no line, and as much as follows it without a gap.
        let mut wrong: Option<(Range<usize>, &str)> = None;
        for (place, key) in parts {
            let Some(test) = in_tests.get(key).filter(|_| !is_in_a_text(literal, key)) else { continue };
            let its: Vec<usize> = (0..lines.len()).filter(|i| lines[*i].has(literal, key)).collect();
            if its.is_empty() {
                match &mut wrong {
                    None => wrong = Some((place.clone(), test)),
                    Some((all, _)) if place.start <= all.end => all.end = all.end.max(place.end),
                    Some(_) => {}
                }
            }
            needed.extend(its);
        }
        // One finding for a literal, although it can be looked for in several forms.
        let Some((place, test)) = wrong.filter(|_| last != Some(literal)) else { continue };
        if names(literal)
            .is_some_and(|words| words.iter().all(|word| word.is_in(&|key| is_in_a_text(literal, key))))
        {
            continue;
        }
        last = Some(literal);
        let part = &bytes[place.clone()];
        let shown = match (literal, std::str::from_utf8(part)) {
            _ if part == bytes => String::new(),
            (Literal::Text(_) | Literal::Numbers(_), Ok(words)) => {
                format!("{:?} of ", words.trim_matches(','))
            }
            _ => format!("the bytes {} of ", hex(part)),
        };
        refuse(
            literal,
            place.start,
            test,
            format!(
                "{shown}{} is in {test} and in no text that this is written from: what a test says has no place in a \
                 library (spec 002 FR17). If it comes from somewhere else, {LIST} says from where",
                conformance::excerpt(&literal.to_string())
            ),
        );
    }
    let unneeded = (0..lines.len()).filter(|i| listed.is_whole && !needed.contains(i));
    let unneeded = unneeded.map(|i| &lines[i]).map(|Line { table, key, .. }| {
        let message =
            format!("`{key}` in [{table}] is not needed: no library says it, or no test, or a text does too");
        Finding::new(LIST, 0, message)
    });
    Ok((findings, unneeded.collect()))
}

/// A word of a name: as a text has it, or put together from several of its words, `currentState` from “current state”.
struct Word {
    whole: Key,
    /// These words, each as the name has it and with a small letter first; only one when it is not put together.
    pieces: Vec<[Key; 2]>,
}

impl Word {
    fn of(word: &str) -> Word {
        let bytes = word.as_bytes();
        let starts =
            (1..bytes.len()).filter(|i| !bytes[i - 1].is_ascii_uppercase() && bytes[*i].is_ascii_uppercase());
        let places: Vec<usize> = [0].into_iter().chain(starts).chain([bytes.len()]).collect();
        let key = |piece: &[u8]| Key::Word(piece.to_vec());
        let spelled = |place: &[usize]| {
            let piece = &bytes[place[0]..place[1]];
            [key(piece), key(&[&[piece[0].to_ascii_lowercase()], &piece[1..]].concat())]
        };
        Word { whole: key(bytes), pieces: places.windows(2).map(spelled).collect() }
    }

    fn keys(self) -> impl Iterator<Item = Key> {
        [self.whole].into_iter().chain(self.pieces.into_iter().flatten())
    }

    fn is_in(&self, is_in_a_text: &dyn Fn(&Key) -> bool) -> bool {
        let has_piece = |spelled: &[Key; 2]| spelled.iter().any(is_in_a_text);
        is_in_a_text(&self.whole) || self.pieces.len() > 1 && self.pieces.iter().all(has_piece)
    }
}

/// The words of a name that a generator puts together from a text, by the standard's own rules: `%Array.prototype.sort%`
/// (§6.1.7.4), `get dotAll` (§18), `BoundNames@ForBinding.2`, and `Evaluation@DefaultClause.1-2` for an alternative without
/// what is optional in it; and by those of the notation, `new DOMQuad` and `currentState` (docs/notation.md). A property of CSS
/// in quotes, `'accent-color'`, is its type in the value definition syntax, which `crates/notation/src/web/grammars.rs` makes of its
/// name. What is called like a file of a test is no such name.
fn words_of_a_name(text: &str, extensions: &HashSet<&str>) -> Option<Vec<Word>> {
    if let Some(property) = text.strip_prefix('\'').and_then(|text| text.strip_suffix('\'')) {
        let is_part = |part: &&str| !part.is_empty() && part.bytes().all(|byte| byte.is_ascii_lowercase());
        let parts: Vec<&str> = property.split('-').collect();
        return parts.iter().all(is_part).then(|| parts.into_iter().map(Word::of).collect());
    }
    let name = text.strip_prefix('%').and_then(|text| text.strip_suffix('%')).unwrap_or(text);
    let name = ["get ", "set ", "new "].iter().find_map(|kind| name.strip_prefix(kind)).unwrap_or(name);
    let is_alternative = |last: &str| {
        last.starts_with(|c: char| c.is_ascii_digit())
            && last.bytes().all(|byte| byte.is_ascii_digit() || b"+-".contains(&byte))
    };
    let name = name.rsplit_once('.').filter(|(_, last)| is_alternative(last)).map_or(name, |(name, _)| name);
    let words: Vec<&str> = name.split(['.', '@']).collect();
    let is_word = |word: &&str| {
        !word.is_empty() && word.bytes().all(|byte| byte.is_ascii_alphanumeric() || b"_$".contains(&byte))
    };
    if !words.iter().all(is_word) || extensions.contains(words.last()?) {
        return None;
    }
    let is_composed = name != text || words.len() > 1;
    let words: Vec<Word> = words.into_iter().map(Word::of).collect();
    // One word is a name of the text only as it is, unless it is put together from several.
    (is_composed || words[0].pieces.len() > 1).then_some(words)
}

impl Corpus {
    /// What there is in a version set, of the inputs that commands read, and in our own `tests/`. `spec-data/` is neither
    /// a test nor a text: what is generated from it is a library, and what it has from a standard is in the standard.
    fn load(repo: &Repo, set: &str, is_of_what_is_here: bool) -> Result<Corpus> {
        let versions = Versions::load(&repo.root)?;
        let set = versions.set(set)?;
        let mut corpus = Corpus::default();
        let of_crates = fetch::of_crates(repo)?;
        for (name, input) in versions.inputs().filter(|(name, _)| fetch::is_used(&versions, &of_crates, name))
        {
            let is_suite = input.used_by.iter().any(|line| line.starts_with("conformance "));
            let is_engine = differential::ENGINES.contains(&name);
            // Until somebody has said which is which, all of it is a test.
            let (tests, texts) = parts(name, input).unwrap_or((&[""], &[]));
            // Neither, so it does not matter whether it is there.
            if tests.is_empty() && texts.is_empty() {
                continue;
            }
            // A text that a suite reads, and that has no test, is no suite: the web's `encoding` is a word like others.
            if is_suite && !is_engine && !tests.is_empty() {
                corpus.suites.insert(name.to_string());
            }
            // A text that nobody can fetch, and nobody has got here. What is made from it is not here either.
            let is_by_hand = input.versions.values().any(|pin| pin.by_hand.is_some());
            if is_by_hand && set.if_there(name)?.is_none() {
                continue;
            }
            let before = corpus.texts.len();
            let directories = || -> Result<Vec<PathBuf>> {
                Ok(std::iter::once(set.directory(name)?).chain(set.others_of_profiles(name)?).collect())
            };
            let directories = match directories() {
                Ok(there) => there,
                Err(_) if is_of_what_is_here => {
                    corpus.gone.insert(name.to_string());
                    continue;
                }
                Err(why) => return Err(why),
            };
            for directory in directories {
                corpus.add(name, &directory, tests, texts)?;
            }
            if is_by_hand {
                corpus.own_copies.extend(corpus.texts.split_off(before));
            }
        }
        if !corpus.own_copies.is_empty() {
            corpus.made_from_them = generate::made_from_copies_here(repo)?;
        }
        let mut programs = Vec::new();
        for crates in layout::folders().map(|folder| format!("{folder}crates/")) {
            if repo.path(&crates).is_dir() {
                programs.extend(files(&crates, &repo.path(&crates))?);
            }
        }
        programs.retain(|(path, _)| path.ends_with(".rs"));
        let read = |(path, place): &Source| -> Result<(Option<String>, BTreeSet<String>)> {
            let text = std::fs::read_to_string(place).with_context(|| format!("reading {path}"))?;
            // Its own tests may have a string of a suite, there or in a file of their own.
            let program = text.split_once("#[cfg(test)]").map_or(&*text, |(program, _)| program);
            Ok((self::tests_apart(path, &text), strings_of_rust(program)))
        };
        let mut tests_apart = Vec::new();
        for ((path, _), read) in programs.iter().zip(in_parallel(&programs, read)) {
            let (apart, strings) = read?;
            tests_apart.extend(apart);
            corpus.programs.push((path.clone(), strings));
        }
        corpus.programs.retain(|(path, _)| !tests_apart.iter().any(|tests| is_part_of(path, tests)));
        let (tests, said) = OWN;
        for folder in layout::folders() {
            let tests = format!("{folder}{tests}");
            let said: Vec<String> = said.iter().map(|said| format!("{folder}{said}")).collect();
            if repo.path(&tests).is_dir() {
                let files = files(&tests, &repo.path(&tests))?;
                let is_test = |(name, _): &Source| {
                    !name.ends_with(PAGES) && !said.iter().any(|said| name.starts_with(said))
                };
                corpus.tests.extend(files.into_iter().filter(is_test));
            }
        }
        for sources in [&mut corpus.tests, &mut corpus.texts, &mut corpus.own_copies] {
            sources.sort();
            sources.dedup();
        }
        // What a text says as a PDF is compressed. A PDF of a test is looked at as it is.
        let texts = corpus.texts.iter_mut().chain(&mut corpus.own_copies);
        let pages: Vec<&mut Source> = texts.filter(|(name, _)| name.ends_with(".pdf")).collect();
        let places: Vec<&Path> = pages.iter().map(|(_, place)| place.as_path()).collect();
        let plain = words::plain(repo, &places)?;
        for ((name, place), plain) in pages.into_iter().zip(plain) {
            *place = plain.with_context(|| format!("the text of {name}"))?;
        }
        Ok(corpus)
    }

    /// Whether a module of a runner says this, and one of the programs of the same part of the project has it as a string:
    /// then it is a name that the two agreed on.
    fn is_agreed(&self, literal: &Literal, module: &str) -> bool {
        let Literal::Text(text) = literal else { return false };
        let (folder, _) = layout::part(module);
        let name = Module::new(module, "").name;
        let has = |(path, strings): &(String, BTreeSet<String>)| {
            path.starts_with(&format!("{folder}crates/")) && strings.contains(text)
        };
        deps::is_of_a_program(&name) && self.programs.iter().any(has)
    }

    /// The files of an input.
    fn add(&mut self, name: &str, directory: &Path, tests: &[&str], texts: &[&str]) -> Result<()> {
        ensure!(directory.is_dir(), "{} is not there: `cargo xtask fetch {name}`", directory.display());
        for (path, place) in files("", directory)? {
            let is_in = |beginnings: &[&str]| beginnings.iter().any(|start| path.starts_with(start));
            let source = (format!("{name}/{path}"), place);
            if is_in(tests) {
                self.tests.push(source);
            } else if is_in(texts) {
                self.texts.push(source);
            }
        }
        Ok(())
    }
}

/// Where a module of Rust is that a file declares, without its ending: `src/lib.rs` and `src/main.rs` have theirs beside them,
/// and `src/parse.rs` in `src/parse/`.
fn beside(file: &str, module: &str) -> String {
    let stem = file.strip_suffix(".rs").unwrap_or(file);
    let (directory, name) = stem.rsplit_once('/').unwrap_or(("", stem));
    match name {
        "lib" | "main" | "mod" => format!("{directory}/{module}"),
        _ => format!("{stem}/{module}"),
    }
}

/// Whether a file is that module, or a part of it.
fn is_part_of(file: &str, module: &str) -> bool {
    file.strip_prefix(module).is_some_and(|rest| rest == ".rs" || rest.starts_with('/'))
}

/// The files below a directory, each called by `name` and its path from there.
fn files(name: &str, directory: &Path) -> Result<Vec<Source>> {
    let mut found = Vec::new();
    let mut open = vec![(name.to_string(), directory.to_path_buf())];
    while let Some((name, directory)) = open.pop() {
        let entries = std::fs::read_dir(&directory);
        for entry in entries.with_context(|| format!("reading {}", directory.display()))? {
            let entry = entry?;
            let kind = entry.file_type()?;
            // What a link leads to is there by itself, or is of somebody else.
            let called = format!("{name}{}", entry.file_name().to_string_lossy());
            if kind.is_dir() {
                open.push((format!("{called}/"), entry.path()));
            } else if kind.is_file() {
                found.push((called, entry.path()));
            }
        }
    }
    Ok(found)
}

/// How many different steps lead from one number to the next. Bytes with one or two say nothing: `0, 1, 2, 3, 0, 1, 2, 3`.
fn steps(numbers: impl Iterator<Item = u64> + Clone) -> usize {
    let next = numbers.clone().skip(1);
    numbers.zip(next).map(|(one, next)| next.wrapping_sub(one)).collect::<BTreeSet<u64>>().len()
}

/// Whether bytes are words of two, four or eight bytes that go on in even steps, in either order and from any of the first bytes on. That says
/// no more than the steps do: `0e 01 0e 02 0e 03` is how the sections `14.1`, `14.2`, `14.3` are numbered, and how a test has the first letters
/// of an alphabet. All the bytes have to be of such words, also those of a word that begins before them or ends after them: `ff ff ff ff ff
/// ff ff ff ff ff ff ff ff ff fe 00` is a key of a test, though it has three words that are the same. Two whole words are too few to go on in any way.
fn counts_in_words(bytes: &[u8]) -> bool {
    let is_so = |width: usize, start: usize, is_little: bool| {
        let number = |word: &[u8]| {
            let join = |number: i128, byte: &u8| number << 8 | i128::from(*byte);
            if is_little { word.iter().rev().fold(0, join) } else { word.iter().fold(0, join) }
        };
        let words: Vec<i128> =
            bytes.get(start..).unwrap_or_default().chunks_exact(width).map(number).collect();
        let [first, second, _, ..] = words[..] else { return false };
        let step = second - first;
        // From the word before the first one on; none where it is no number of that many bytes.
        let word = std::iter::successors(Some(first - step), |word| Some(word + step));
        let of = |word: i128| {
            let is_one = (0..1 << (8 * width)).contains(&word);
            (0..width).map(move |i| {
                let place = if is_little { i } else { width - 1 - i };
                is_one.then(|| (word >> (8 * place) & 0xFF) as u8)
            })
        };
        word.flat_map(of).skip(width - start).zip(bytes).all(|(is, byte)| is == Some(*byte))
    };
    [2, 4, 8]
        .into_iter()
        .any(|width| (0..width).any(|start| is_so(width, start, false) || is_so(width, start, true)))
}

/// How many of these numbers are one more than the one before them. To count is to say nothing: a module numbers its rules, and
/// in a test it is a key, `2, 3, 4, …, 15`.
fn counted(bytes: &[u8]) -> usize {
    bytes.windows(2).filter(|two| two[0].checked_add(1) == Some(two[1])).count()
}

/// Whether bytes are more than even steps, also as words, and more than a list that counts for more than half of it, which a string that has
/// an alphabet does not do; whether more than half of them are not 0; and whether in a string they are no round number.
fn says_something(bytes: &[u8], is_text: bool) -> bool {
    let number = is_text.then(|| number(bytes, Base::Decimal)).flatten();
    steps(bytes.iter().map(|byte| u64::from(*byte))) > 2
        && (is_text || 2 * counted(bytes) <= bytes.len() && !counts_in_words(bytes))
        && 2 * bytes.iter().filter(|byte| **byte != 0).count() > bytes.len()
        && number.is_none_or(|number| number.says_something())
}

impl Sought<'_> {
    /// Whether what is here stands between words as in a sentence, and not between the marks of a table: `a=no cause;b=1`.
    fn is_in_a_sentence(&self, place: Range<usize>) -> bool {
        let is_begun = place.start == 0 || b" (\"'`".contains(&self.bytes[place.start - 1]);
        let next = self.bytes[place.end..].iter().find(|byte| !b".,:;!?)\"'`".contains(byte));
        is_begun && next.is_none_or(|byte| b" \n".contains(byte))
    }
}

/// A word or two in small letters, the first of which may be a capital, and no more than eleven characters.
fn is_a_phrase(text: &[u8]) -> bool {
    let is_word = |(i, word): (usize, &[u8])| {
        let rest = word.strip_prefix(&word[..usize::from(i == 0).min(word.len())]).unwrap_or(word);
        word.iter().all(u8::is_ascii_alphabetic)
            && !word.is_empty()
            && rest.iter().all(u8::is_ascii_lowercase)
    };
    let words = || text.split(|byte| *byte == b' ');
    text.len() < 12 && words().count() <= 2 && words().enumerate().all(is_word)
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum Key {
    Bytes(Vec<u8>),
    /// Bytes that a test has as a whole, between quotes or as a list. They are there as `Bytes` too.
    Whole(Vec<u8>),
    /// By its digits in hexadecimal and in decimal.
    Number(Vec<u8>, Vec<u8>),
    /// By its bits.
    Binary64(u64),
    /// A whole word.
    Word(Vec<u8>),
}

/// Something that is looked for: a literal in one of its forms, by its parts.
struct Sought<'a> {
    literal: &'a Literal,
    bytes: Vec<u8>,
    /// The bytes are the characters of a string.
    is_text: bool,
    parts: Vec<(Range<usize>, Key)>,
}

impl Sought<'_> {
    /// Whether something that a test has as a whole, between quotes or as a list, is at this place. In a string, it neither
    /// begins nor ends within a word, and a word or two of English there are no test's: `no cause` in `it keeps no cause`.
    fn has(&self, at: usize, whole: &[u8]) -> bool {
        let is_word =
            |at: usize| self.bytes.get(at).is_some_and(|byte| byte.is_ascii_alphanumeric() || *byte >= 0x80);
        let is_within = |at: usize| self.is_text && at > 0 && is_word(at - 1) && is_word(at);
        let is_english = || {
            self.is_text
                && self.bytes.trim_ascii() != whole
                && is_a_phrase(whole)
                && self.is_in_a_sentence(at..at + whole.len())
        };
        let is_there = self.bytes[at..].starts_with(whole) && !is_within(at) && !is_within(at + whole.len());
        is_there && !is_english()
    }
}

/// Everything that is looked for.
#[derive(Default)]
struct Wanted<'a> {
    all: Vec<Sought<'a>>,
}

impl<'a> Wanted<'a> {
    /// Look for a literal in all its forms, but as a string only if it is no name that is agreed on, and none that is looked for in what a
    /// generator writes. Digits stay digits.
    fn add(&mut self, literal: &'a Literal, is_agreed: bool) {
        for (i, bytes) in sequences(literal).into_iter().enumerate().skip(usize::from(is_agreed)) {
            let is_text = i == 0 && matches!(literal, Literal::Text(_));
            let windows = |length: usize| {
                let starts = 0..bytes.len().saturating_sub(length) + 1;
                let places = starts.map(|start| start..bytes.len().min(start + length));
                let says = |place: &Range<usize>| {
                    place.len() >= LEAST && says_something(&bytes[place.clone()], is_text)
                };
                places.filter(says).map(|place| (place.clone(), Key::Bytes(bytes[place].to_vec()))).collect()
            };
            let parts: Vec<(Range<usize>, Key)> = match (literal, i) {
                (Literal::Number(_) | Literal::Decimal(_), 0) => {
                    of_a_number(&bytes).into_iter().map(|key| (0..bytes.len(), key)).collect()
                }
                (Literal::Text(_), 0) => windows(PART_OF_A_STRING),
                (Literal::Numbers(numbers), 0) => of_numbers(numbers),
                (Literal::Row(_), _) => {
                    let mut parts: Vec<(Range<usize>, Key)> = windows(PART);
                    // Of a whole module, fewer in a row or the same few again and again can be anything.
                    parts.retain(|(place, _)| {
                        let different: BTreeSet<u8> = bytes[place.clone()].iter().copied().collect();
                        place.len() == PART && different.len() >= LEAST
                    });
                    parts
                }
                _ => windows(PART),
            };
            self.all.push(Sought { literal, bytes, is_text, parts });
        }
    }

    fn index(&self) -> Index<'_> {
        let mut index = Index::of(self.all.iter().flat_map(|sought| &sought.parts).map(|(_, key)| key));
        // `line 231`, and not `293a4b5c6d`.
        let has_number = |bytes: &[u8]| {
            let ends = [bytes.first(), bytes.last()].iter().any(|end| end.is_some_and(u8::is_ascii_digit));
            ends && bytes.iter().any(|byte| byte.is_ascii_alphabetic() && !byte.is_ascii_hexdigit())
        };
        let is_whole = |sought: &Sought<'_>| {
            sought.is_text && sought.bytes.len() <= PART_OF_A_STRING && has_number(&sought.bytes)
        };
        let (whole, others): (Vec<&Sought<'_>>, Vec<&Sought<'_>>) =
            self.all.iter().partition(|own| is_whole(own));
        index.numbered = whole.into_iter().map(|sought| &sought.bytes[..]).collect();
        // The same bytes as a part of something longer, or as a list, can go on with any other.
        for (_, key) in others.iter().flat_map(|sought| &sought.parts) {
            if let Key::Bytes(bytes) = key {
                index.numbered.remove(&bytes[..]);
            }
        }
        for sought in self.all.iter().filter(|sought| !matches!(sought.literal, Literal::Row(_))) {
            index.look_inside(sought);
        }
        index
    }

    /// What was found of each, with what a test has as a whole and one of these has in it.
    fn found(self, in_tests: &HashMap<Key, String>) -> impl Iterator<Item = Sought<'a>> {
        // By their beginnings, for there can be many.
        let mut wholes = Sequences::default();
        for key in in_tests.keys() {
            if let Key::Whole(bytes) = key {
                wholes.add(bytes);
            }
        }
        self.all.into_iter().map(move |mut sought| {
            let mut inside = Vec::new();
            let is_row = matches!(sought.literal, Literal::Row(_));
            for at in (0..sought.bytes.len()).filter(|_| !is_row) {
                let here = wholes.at_the_start_of(&sought.bytes[at..]).filter(|whole| sought.has(at, whole));
                inside.extend(here.map(|whole| (at..at + whole.len(), Key::Bytes(whole.to_vec()))));
            }
            sought.parts.extend(inside);
            sought.parts.sort_by_key(|(place, _)| (place.start, place.end));
            sought
        })
    }
}

/// What a number is looked for as. The bits of a binary64 and its decimal digits are the same number.
fn of_a_number(written: &[u8]) -> Vec<Key> {
    let whole = |written: &[u8]| {
        let number = number(written, Base::Decimal)?;
        let (hexadecimal, decimal) = number.both();
        Some((Key::Number(hexadecimal, decimal), number.value()))
    };
    let mut keys = Vec::new();
    decimals(written, |_, bits| {
        keys.push(Key::Binary64(bits));
        keys.extend(whole(bits.to_string().as_bytes()).map(|(key, _)| key));
    });
    if let Some((key, value)) = whole(written) {
        keys.push(key);
        keys.extend(value.filter(|bits| is_binary64(*bits)).map(Key::Binary64));
    }
    keys
}

fn of_numbers(numbers: &[u64]) -> Vec<(Range<usize>, Key)> {
    let mut parts = Vec::new();
    let mut at = 0;
    for four in numbers.windows(LEAST_NUMBERS) {
        let bytes = joined(four);
        if four.iter().any(|number| *number > 0xff) && steps(four.iter().copied()) > 1 {
            parts.push((at..at + bytes.len(), Key::Bytes(bytes)));
        }
        at += four[0].to_string().len() + 1;
    }
    parts
}

/// Sequences of bytes by their first eight and by how long they are: thousands can begin alike, with the spaces of a text that is set in columns.
#[derive(Default)]
struct Sequences<'a>(HashMap<&'a [u8], BTreeMap<usize, HashSet<&'a [u8]>>>);

impl<'a> Sequences<'a> {
    fn add(&mut self, whole: &'a [u8]) {
        self.0.entry(&whole[..LEAST]).or_default().entry(whole.len()).or_default().insert(whole);
    }

    /// Those with which some bytes begin.
    fn at_the_start_of<'b>(&'b self, bytes: &'b [u8]) -> impl Iterator<Item = &'a [u8]> + 'b {
        let all = bytes.get(..LEAST).and_then(|start| self.0.get(start));
        all.into_iter().flatten().filter_map(|(length, all)| all.get(bytes.get(..*length)?).copied())
    }
}

/// What is looked for, in a form in which a gigabyte is read in seconds.
struct Index<'a> {
    sequences: Sequences<'a>,
    /// The places where something that a test has as a whole could begin, by the eight bytes there.
    places: HashMap<&'a [u8], Vec<(&'a Sought<'a>, usize)>>,
    /// A bit for each beginning of the two, by its hash: most places of a text are no beginning.
    beginnings: Vec<u64>,
    /// By their digits, in hexadecimal and in decimal.
    numbers: [HashMap<&'a [u8], &'a Key>; 2],
    binary64: HashSet<u64>,
    words: HashMap<&'a [u8], &'a Key>,
    /// The whole strings that begin or end with a number after words, which is a whole one in a test, too: `line 231` is not in `line 2310`. One that is digits alone, also in hexadecimal, can be a part of any row of them.
    numbered: HashSet<&'a [u8]>,
}

const HASH_BITS: u32 = 24;

fn hash(start: &[u8]) -> usize {
    let start = start.first_chunk::<LEAST>().map_or(0, |start| u64::from_le_bytes(*start));
    (start.wrapping_mul(0x9e37_79b9_7f4a_7c15) >> (64 - HASH_BITS)) as usize
}

impl<'a> Index<'a> {
    fn of(keys: impl Iterator<Item = &'a Key>) -> Index<'a> {
        let mut index = Index {
            sequences: Sequences::default(),
            places: HashMap::new(),
            beginnings: vec![0; 1 << (HASH_BITS - 6)],
            numbers: Default::default(),
            binary64: HashSet::new(),
            words: HashMap::new(),
            numbered: HashSet::new(),
        };
        for key in keys.collect::<HashSet<_>>() {
            match key {
                Key::Bytes(bytes) => {
                    index.mark(&bytes[..LEAST]);
                    index.sequences.add(bytes);
                }
                Key::Number(hexadecimal, decimal) => {
                    index.numbers[0].insert(hexadecimal, key);
                    index.numbers[1].insert(decimal, key);
                }
                Key::Binary64(bits) => drop(index.binary64.insert(*bits)),
                Key::Word(word) => drop(index.words.insert(word, key)),
                Key::Whole(_) => {}
            }
        }
        index
    }

    fn mark(&mut self, start: &[u8]) {
        let hash = hash(start);
        self.beginnings[hash / 64] |= 1 << (hash % 64);
    }

    fn is_marked(&self, start: &[u8]) -> bool {
        let hash = hash(start);
        self.beginnings[hash / 64] >> (hash % 64) & 1 == 1
    }

    /// What a test has as a whole is looked for in this.
    fn look_inside(&mut self, sought: &'a Sought<'a>) {
        for (at, start) in sought.bytes.windows(LEAST).enumerate() {
            if sought.has(at, &sought.bytes[at..]) {
                self.mark(start);
                self.places.entry(start).or_default().push((sought, at));
            }
        }
    }

    /// Something that a file has as a whole: a string if `is_text`, otherwise a list.
    fn as_a_whole(&self, whole: &[u8], is_text: bool, found: &mut HashSet<Key>) {
        if whole.len() < LEAST || !self.is_marked(&whole[..LEAST]) {
            return;
        }
        let mut places = self.places.get(&whole[..LEAST]).into_iter().flatten();
        if places.any(|(sought, at)| sought.is_text == is_text && sought.has(*at, whole))
            && says_something(whole, is_text)
        {
            found.extend([Key::Bytes(whole.to_vec()), Key::Whole(whole.to_vec())]);
        }
    }

    /// What is in these bytes.
    fn in_bytes(&self, bytes: &[u8], found: &mut HashSet<Key>) {
        let is_digit = |at: usize| bytes.get(at).is_some_and(u8::is_ascii_digit);
        let is_cut = |at: usize| at > 0 && is_digit(at - 1) && is_digit(at);
        for (at, _) in bytes.windows(LEAST).enumerate().filter(|(_, start)| self.is_marked(start)) {
            let here = self.sequences.at_the_start_of(&bytes[at..]);
            let is_there =
                |whole: &&[u8]| !self.numbered.contains(whole) || !is_cut(at) && !is_cut(at + whole.len());
            found.extend(here.filter(is_there).map(|whole| Key::Bytes(whole.to_vec())));
        }
    }

    /// What is between quotes in a text, and each line of it.
    fn in_quotes(&self, text: &[u8], found: &mut HashSet<Key>) {
        text.split(|byte| *byte == b'\n').for_each(|line| self.as_a_whole(line.trim_ascii(), true, found));
        for (at, quote) in text.iter().enumerate().filter(|(_, byte)| b"'\"`".contains(byte)) {
            let rest = &text[at + 1..];
            let mut end = 0;
            while end < rest.len() && rest[end] != *quote && rest[end] != b'\n' {
                end += if rest[end] == b'\\' { 2 } else { 1 };
            }
            if rest.get(end) != Some(quote) || end < LEAST {
                continue;
            }
            self.as_a_whole(without_escapes(&rest[..end], false).trim_ascii(), true, found);
        }
    }

    /// What a file has, in its name or in what it says: as it is, with what its escapes stand for, between quotes, in its
    /// lists, and as numbers.
    fn in_file(&self, name: &str, text: &[u8]) -> HashSet<Key> {
        let mut found = HashSet::new();
        self.in_bytes(name.as_bytes(), &mut found);
        self.in_bytes(text, &mut found);
        if is_binary(text) {
            return found;
        }
        if text.contains(&b'\\') {
            self.in_bytes(&without_escapes(text, false), &mut found);
            if text.windows(2).any(|two| two == b"\\x") {
                self.in_bytes(&without_escapes(text, true), &mut found);
            }
        }
        if !self.places.is_empty() {
            self.in_quotes(text, &mut found);
        }
        // As HTML writes these characters.
        if let Some(plain) = without_references(text) {
            self.in_bytes(&plain, &mut found);
        }
        // A sentence that C has in several strings, one for each line.
        if let Some(joined) = with_strings_joined(name, text) {
            self.in_bytes(&without_escapes(&joined, false), &mut found);
        }
        // And what a page says between its tags: the IDL of the HTML Standard has a link on nearly every name, `<a href=…>Element</a>`.
        if let Some(plain) = without_tags(text) {
            self.in_bytes(&plain, &mut found);
            if let Some(plain) = without_references(&plain) {
                self.in_bytes(&plain, &mut found);
            }
        }
        in_lists(text, &mut |bytes| {
            self.in_bytes(bytes, &mut found);
            self.as_a_whole(bytes, false, &mut found);
        });
        decimals(text, |_, bits| found.extend(self.binary64.get(&bits).map(|bits| Key::Binary64(*bits))));
        words(text, |_, word| {
            found.extend(self.words.get(word).map(|key| (*key).clone()));
            let Some(number) = (word.len() >= LEAST).then(|| number(word, Base::Either)).flatten() else {
                return;
            };
            let of = |base: usize| self.numbers[base].get(&number.digits[..]).map(|key| (*key).clone());
            found.extend(of(0));
            // Digits alone can be meant in either base.
            if !number.is_hexadecimal {
                found.extend(of(1));
            }
        });
        found
    }
}

/// A file in C or C++ with the strings in it that stand beside each other as one, `"a " "b"`, which is what they are to a compiler ([lex.phases], 1.6), also over the lines of a macro. None when it has no such strings.
fn with_strings_joined(name: &str, text: &[u8]) -> Option<Vec<u8>> {
    let (_, ending) = name.rsplit_once('.')?;
    if !["c", "cc", "cpp", "h", "hpp"].contains(&ending) {
        return None;
    }
    let is_escaped = |at: usize| text[..at].iter().rev().take_while(|byte| **byte == b'\\').count() % 2 == 1;
    let is_blank =
        |at: usize| text[at].is_ascii_whitespace() || text[at] == b'\\' && text.get(at + 1) == Some(&b'\n');
    let (mut out, mut from, mut at) = (Vec::new(), 0, 0);
    while let Some(quote) = text[at..].iter().position(|byte| *byte == b'"').map(|n| at + n) {
        at = quote + 1;
        let next = (at..text.len()).find(|i| !is_blank(*i));
        if let Some(next) = next.filter(|next| text[*next] == b'"' && *next > at && !is_escaped(quote)) {
            out.extend_from_slice(&text[from..quote]);
            (from, at) = (next + 1, next + 1);
        }
    }
    if from == 0 {
        return None;
    }
    out.extend_from_slice(&text[from..]);
    Some(out)
}

/// Whether a file is no text: it has a zero among its first bytes, as git tells it, and is not in UTF-8 either, which a test of JavaScript with U+0000 in it is. A stream of H.264 or a font has the bytes that it has, and what looks like a list, a word or
/// something between quotes is there by chance. (On Jan 1 2027 the streams of H.264's own tests were 4.2 of the 6.9 GB of all tests, and more than half of the time went into reading them as texts.)
fn is_binary(text: &[u8]) -> bool {
    text[..text.len().min(8_000)].contains(&0) && std::str::from_utf8(text).is_err()
}

/// What is in these files, each with the first file that has it.
fn look(sources: &[Source], index: &Index) -> Result<HashMap<Key, String>> {
    // The largest first: one of 264 MB that somebody begins when all others are done keeps everybody waiting.
    let sizes = in_parallel(sources, |(_, path)| std::fs::metadata(path).map_or(0, |own| own.len()));
    let mut order: Vec<usize> = (0..sources.len()).collect();
    order.sort_by_key(|i| std::cmp::Reverse(sizes[*i]));
    let next = AtomicUsize::new(0);
    let found: Mutex<HashMap<Key, usize>> = Mutex::default();
    let work = || -> Result<()> {
        loop {
            let Some(&i) = order.get(next.fetch_add(1, Ordering::Relaxed)) else { return Ok(()) };
            let (name, path) = &sources[i];
            let text = std::fs::read(path).with_context(|| format!("reading {}", path.display()))?;
            let here = index.in_file(name, &text);
            let mut found = found.lock().expect("no thread panicked");
            for key in here {
                let first = found.entry(key).or_insert(i);
                *first = i.min(*first);
            }
        }
    };
    std::thread::scope(|scope| {
        let threads: Vec<_> = (0..processes::jobs(256)).map(|_| scope.spawn(work)).collect();
        threads.into_iter().try_for_each(|thread| thread.join().expect("no thread panicked"))
    })?;
    let found = found.into_inner().expect("no thread panicked");
    Ok(found.into_iter().map(|(key, i)| (key, sources[i].0.clone())).collect())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::repo::Scratch;

    /// spec 002 FR17, spec 003 FR7: what is neither a test nor a text is not looked at, and need not be there. Another
    /// input has to be.
    #[test]
    fn what_may_be_gone_is_not_asked_for() {
        let repo =
            Repo { root: std::env::temp_dir().join(format!("lean-web-known-gone-{}", std::process::id())) };
        let load = |name: &str| {
            let external = format!(
                "[{name}]\ntitle = \"x\"\nused-by = [\"conformance fonts/structures\"]\nkept-for = \"a week\"\n\
                 latest = {{ fixed = \"it is one\" }}\n[{name}.versions.1]\n\
                 files = {{ \"a.md\" = \"https://example.com/a\" }}\nhash = \"sha256:{}\"\nlicense = \"MIT\"\n",
                "0".repeat(64)
            );
            std::fs::create_dir_all(&repo.root).unwrap();
            std::fs::write(repo.path("external.toml"), external).unwrap();
            std::fs::write(repo.path("versions.toml"), format!("[latest]\n{name} = \"1\"\n")).unwrap();
            Corpus::load(&repo, "latest", false)
        };
        let corpus = load("opentype").unwrap();
        assert!(corpus.tests.is_empty() && corpus.texts.is_empty() && corpus.suites.is_empty());
        assert!(load("demo").is_err());
        std::fs::remove_dir_all(&repo.root).unwrap();
    }

    /// spec 002 FR17, spec 003 FR8: of a library whose text is not on this machine, whose Lean git has all the same, nobody asks where it has something from; of the others as always.
    #[test]
    fn a_library_without_its_text_is_not_asked() {
        let modules = [
            Module::new("subprojects/pdf/lean/Pdf/Gen/A.lean", "def a := \"startxref\"\n"),
            Module::new("subprojects/pdf/lean/Pdf/B.lean", "def b := \"DCTDecode\"\n"),
            Module::new("subprojects/crypto/lean/Crypto/A.lean", "def c := \"an odd input\"\n"),
        ];
        let modules = Says::of_all(&modules);
        let names =
            |all: Vec<&Says<'_>>| -> Vec<String> { all.iter().map(|own| own.module.name.clone()).collect() };
        let (there, without) = whose_texts_are_here(&modules, &["Pdf".to_string()].into());
        assert_eq!((names(there), without), (vec!["Crypto.A".to_string()], vec!["Pdf".to_string()]));
        let (there, without) = whose_texts_are_here(&modules, &BTreeSet::new());
        assert_eq!((there.len(), without.len()), (3, 0));
    }

    /// spec 002 FR17: strings beside each other are one in C, over lines and in a macro too, so a sentence that is made from them is from that text. In another language they are not.
    #[test]
    fn strings_beside_each_other_are_one_in_c() {
        let joined = |name: &str, text: &str| {
            with_strings_joined(name, text.as_bytes()).map(|text| String::from_utf8(text).unwrap())
        };
        let of = |text: &str| joined("node-source/src/a.cc", text);
        assert_eq!(
            of("f(\"not there, \"\n    \"and nobody knows\\n\");").unwrap(),
            "f(\"not there, and nobody knows\\n\");"
        );
        assert_eq!(
            of("#define A(x) \\\n  \"one \"   \\\n  \"two \" x \" three\"").unwrap(),
            "#define A(x) \\\n  \"one two \" x \" three\""
        );
        assert_eq!(of("g(\"a\" \"b\" \"c\", \"d\")").unwrap(), "g(\"abc\", \"d\")");
        // An escaped quote ends no string, and an empty one is none beside another.
        for alone in ["g(\"a \\\" \", 1)", "g(\"a\", \"\", \"b\")", "g('a')"] {
            assert_eq!(of(alone), None, "{alone}");
        }
        assert_eq!(joined("node/lib/a.js", "f(\"a\" \"b\")"), None);
        let whole = "the cache was not initialized, and so on".to_string();
        let keys = [Key::Bytes(whole.clone().into_bytes())];
        let index = Index::of(keys.iter());
        let text = b"Debug(\"%s the cache was not \"\n      \"initialized, and so on\\n\", a);";
        assert_eq!(index.in_file("src/a.cc", text).len(), 1);
        assert!(index.in_file("src/a.js", text).is_empty());
    }

    /// spec 002 FR17: what is no text has its bytes, and no list, no word and nothing between quotes: a library that has the bytes of a stream is found, and one that has a number which stands there by chance is not.
    #[test]
    fn a_binary_file_has_only_its_bytes() {
        let keys =
            [Key::Bytes(vec![0, 0, 1, 0x67, 0x42, 0, 0x1e, 0xab]), Key::Bytes(b"a whole sentence".to_vec())];
        let list = Key::Bytes(vec![11, 12, 13, 14, 15, 16, 17, 18]);
        let index = Index::of(keys.iter().chain([&list]));
        let stream =
            [&[0, 0, 1, 0x67, 0x42, 0, 0x1e, 0xab][..], b"a whole sentence, 11, 12, 13, 14, 15, 16, 17, 18,"]
                .concat();
        assert_eq!(index.in_file("h264/a.bits", &stream), keys.clone().into());
        // A zero alone makes no stream of a text: a test of JavaScript can have U+0000 in it.
        for text in [&stream[8..], &[b"\0 ", &stream[8..]].concat()] {
            assert_eq!(index.in_file("h264/a.txt", text), [keys[1].clone(), list.clone()].into());
        }
    }

    /// spec 002 FR17: a library knows no suite by its name, but it may say the name of a text that has no test and that a suite reads.
    #[test]
    fn a_text_that_a_suite_reads_is_no_suite() {
        let repo =
            Repo { root: std::env::temp_dir().join(format!("lean-web-known-text-{}", std::process::id())) };
        let hash = format!("sha256:{}", "0".repeat(64));
        let of = |name: &str, besides: &str| {
            let external = format!(
                "[{name}]\ntitle = \"x\"\nused-by = [\"{besides}\", \"conformance fonts/structures\"]\nlatest = {{ fixed = \"it is one\" }}\n\
                 [{name}.versions.1]\nfiles = {{ \"a.txt\" = \"https://example.com/a\" }}\nhash = \"{hash}\"\nlicense = \"MIT\"\n"
            );
            let input = repo.path(format!("external/{name}/1"));
            std::fs::create_dir_all(&input).unwrap();
            std::fs::write(input.join("a.txt"), "a line").unwrap();
            std::fs::write(versions::stamp_path(&input), &hash).unwrap();
            std::fs::write(repo.path("external.toml"), external).unwrap();
            std::fs::write(repo.path("versions.toml"), format!("[latest]\n{name} = \"1\"\n")).unwrap();
            let corpus = Corpus::load(&repo, "latest", false).unwrap();
            (corpus.suites.contains(name), corpus.texts.len())
        };
        assert_eq!((of("encoding", "gen"), of("unicode", "gen")), ((false, 1), (true, 1)));
        // One whose sentences are counted is a text, whichever suite opens it.
        assert_eq!((of("demo", "coverage"), of("demo", "readmes pdf")), ((false, 1), (true, 0)));
        std::fs::remove_dir_all(&repo.root).unwrap();
    }

    /// The same of modules that nobody has read yet.
    fn said(modules: &[Module], generators: &[Said]) -> BTreeMap<Literal, (String, usize)> {
        super::said(&Says::of_all(modules).iter().collect::<Vec<_>>(), generators)
    }

    /// Both that a module says a name and that a line is not needed.
    fn named(modules: &[Module], suites: &BTreeSet<String>, listed: &Listed) -> Vec<Finding> {
        let (said, unneeded) = names_of_suites(&Says::of_all(modules), suites, listed);
        said.into_iter().chain(unneeded).collect()
    }

    fn all_of((refused, unneeded): Refused) -> Vec<Finding> {
        refused.into_iter().map(|found| found.finding).chain(unneeded).collect()
    }

    /// spec 002 FR17, spec 003 FR6: where a text is missing that says where something comes from, what a module says at the base too is judged by a landing, and what a change brings is refused as ever, also beside that.
    #[test]
    fn without_a_text_only_what_is_new_is_judged() {
        let demo = Demo::new("here");
        let old = "def a := \"an odd input\"\ndef b := [16, 17, 18, 0, 8, 7, 9, 6]";
        let with = |path: &str, now: &str, brings: &str| -> Vec<(usize, String)> {
            let modules = [Module::new(path, now)];
            let (found, _) = compare(&said(&modules, &[]), &demo.corpus, &Listed::default()).unwrap();
            let at_base =
                |path: &str| if path == "lean/Ecma/A.lean" { old.to_string() } else { String::new() };
            let found = of_this_change(found, &at_base, &|test| test == brings);
            found.into_iter().map(|own| (own.finding.line, own.finding.message)).collect()
        };
        let of = |path: &str, now: &str| with(path, now, "");
        assert!(of("lean/Ecma/A.lean", old).is_empty());
        assert!(of("lean/Ecma/A.lean", &format!("-- a line\n\n{old}")).is_empty());
        assert_eq!(of("lean/Ecma/New.lean", old).len(), 2);
        let found = of("lean/Ecma/A.lean", &format!("{old}\ndef c := \"téléphone\""));
        assert!(found.len() == 1 && found[0].0 == 3 && found[0].1.contains("téléphone"), "{found:?}");
        // No landing has judged what stands there since before against a test that the change brings.
        let found = with("lean/Ecma/A.lean", old, JS);
        assert!(found.len() == 1 && found[0].0 == 1 && found[0].1.contains("an odd input"), "{found:?}");
    }

    /// spec 002 FR17: what a change brings is what its commits and its checkout have since the base: a file of ours, and the files of an input with another pin.
    #[test]
    fn a_test_that_a_change_brings_is_known() {
        let scratch = Scratch::new("brought");
        let pin = |name: &str, hash: &str| {
            format!(
                "[{name}]\ntitle = \"x\"\nused-by = [\"conformance demo\"]\nlatest = {{ fixed = \"it is one\" }}\n[{name}.versions.1]\nfiles = {{ \"a.txt\" = \"https://example.com/a\" }}\n\
                 hash = \"sha256:{}\"\nlicense = \"x\"\n",
                hash.repeat(64)
            )
        };
        let before = pin("old", "1") + &pin("other", "1");
        let sets = "[latest]\nold = \"1\"\nother = \"1\"\n";
        let files = [("external.toml", before.as_str()), ("versions.toml", sets), ("tests/a.js", "1")];
        scratch.commit(&files.map(|(path, text)| (path, Some(text))), "One");
        let base = scratch.git(&["rev-parse", "HEAD"]).trim().to_string();
        let now = pin("old", "1") + &pin("other", "2") + &pin("new", "1");
        let sets = "[latest]\nold = \"1\"\nother = \"1\"\nnew = \"1\"\n";
        let files = [("external.toml", now.as_str()), ("versions.toml", sets), ("tests/b.js", "1")];
        scratch.commit(&files.map(|(path, text)| (path, Some(text))), "Two");
        std::fs::write(scratch.0.path("tests/c.js"), "1").unwrap();
        let brings = brought(&scratch.0, &base).unwrap();
        let all = ["tests/a.js", "tests/b.js", "tests/c.js", "old/a.txt", "other/a.txt", "new/a.txt"];
        assert_eq!(all.map(brings), [false, true, true, false, true, true]);
    }

    /// spec 002 FR17: a page beside our tests says in our words what a suite has, and is no test.
    #[test]
    fn a_page_beside_the_tests_is_no_test() {
        let repo = Repo::find().unwrap();
        let corpus = Corpus::load(&repo, versions::DEFAULT_SET, true).unwrap();
        let own =
            || corpus.tests.iter().filter(|(name, _)| name.contains("tests/") && repo.path(name).is_file());
        assert!(own().count() > 100 && own().all(|(name, _)| !name.ends_with(".md")));
        assert!(repo.path("tests/idl/README.md").is_file());
    }

    /// spec 002 FR17: a string that begins or ends with a number is in a test when that has the whole number.
    #[test]
    fn a_number_at_the_end_of_a_string_is_whole() {
        let demo = Demo::new("numbered");
        let is_refused = |text: &str| !demo.refused(&format!("def a := {text:?}"), "").is_empty();
        assert!(is_refused("Count = 1717986918400123") && !is_refused("Count = 17179869184001"));
        assert!(is_refused("1717986918400123\nDigits") && !is_refused("6918400123\nDigits = "));
        // A part of a longer one is cut anywhere.
        assert!(is_refused("there: Count = 1717986918400123\nDigits = 34323631373430353530, and more"));
    }

    /// A directory of its own with the files of a suite and a text, removed at the end.
    struct Demo {
        root: PathBuf,
        corpus: Corpus,
    }

    impl Demo {
        fn new(name: &str) -> Demo {
            let root = std::env::temp_dir().join(format!("lean-web-known-{name}-{}", std::process::id()));
            let write = |files: &[(&str, &str)]| -> Vec<Source> {
                let place = |(name, text): &(&str, &str)| {
                    let path = root.join(name);
                    std::fs::create_dir_all(path.parent().unwrap()).unwrap();
                    std::fs::write(&path, text).unwrap();
                    (name.to_string(), path)
                };
                files.iter().map(place).collect()
            };
            let (tests, texts) = (write(TESTS), write(TEXTS));
            let programs =
                PROGRAMS.iter().map(|(path, text)| (path.to_string(), strings_of_rust(text))).collect();
            let suites = ["demo262".to_string()].into();
            Demo { corpus: Corpus { tests, texts, suites, programs, ..Corpus::default() }, root }
        }

        /// What is refused in a library module with this text, each with its line.
        fn refused(&self, module: &str, listed: &str) -> Vec<String> {
            let modules = [Module::new("lean/Ecma/A.lean", module)];
            let listed = Listed::read(listed).unwrap();
            let mut found = all_of(compare(&said(&modules, &[]), &self.corpus, &listed).unwrap());
            found.extend(named(&modules, &self.corpus.suites, &listed));
            found.iter().map(|finding| format!("{}: {}", finding.line, finding.message)).collect()
        }

        /// Each of these modules says something of this test and is refused for it.
        fn refuses(&self, test: &str, modules: &[&str]) {
            for module in modules {
                let found = self.refused(module, "");
                assert!(!found.is_empty() && found.iter().all(|f| f.contains(test)), "{module}: {found:?}");
            }
        }
    }

    impl Drop for Demo {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.root);
        }
    }

    const JS: &str = "demo262/test/S15.4.2_A1.js";
    const VECTORS: &str = "demo262/test/vectors.rsp";
    const SPACED: &str = "demo262/test/spaced.txt";
    const C: &str = "demo262/test/list.c";
    const DATA: &str = "demo262/test/tree.dat";
    const FLOATS: &str = "demo262/test/floats.js";
    const TESTS: &[(&str, &str)] = &[
        (
            JS,
            "assert.sameValue(f('an odd input'), \"what it gives\"); g(0x3fd62e42); h('t\\u00e9l\\xe9phone\\n'); 'a < b && c'; 'get dotAll'; 'table.js'; 'no cause'; 'callCount'; 'no causes at'; 'whatGives'; 'whatAnswers'",
        ),
        (
            VECTORS,
            "Msg = 00d1a5b2c3e4f60718293a4b5c6d7e8f\nMD = 9f86d081884c7d659a2feaa0c55ad015\nCount = 1717986918400123\nDigits = 34323631373430353530\nYears = 07d107d207d307d407d507d607d707d8\nThai = 0e010e020e030e040e050e060e070e080e090e0a, 010e020e030e040e050e060e070e080e\nKey = fffffffffffffffffffffffffffffe00\nCounter = fffffffeffffffff0000000000000001",
        ),
        (
            SPACED,
            "key: c0 c1 c2 07 c4 05 c6 c7, iv = 51:e2:53:54:55:06:57:58, s = \"\\x71\\x02\\x73\\x74\\x05\\x76\\xf7\\x78\"",
        ),
        (
            C,
            "int code[] = { 16, 17, 18, 0, 8, 7,\n  9, 6, 10 }; short wide[] = {1000, 2001, 3002, 4004}, small[] = {31, 41, 59, 26, 53, 258};\n\
             char key[] = { 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 9, 2, 3, 4, 5, 6, 7, 8, 9, 0, 1, 2, 4, 5, 6, 8, 10, 11, 12, 15 };",
        ),
        (DATA, "#data\n<p>one<p>two\n#document\n"),
        (
            FLOATS,
            "sum(0.30000000000000004, -1.7976931348623157E+308); view.setBigUint64(0, 0x400921fb54442d18n); f('x0123456789abcdefghijklmnopqrstuv'); e = 0x4005bf0a8b145769n;",
        ),
    ];
    const PROGRAMS: &[(&str, &str)] = &[
        ("crates/demo/src/main.rs", "ask(\"get dotAll\", \"demo262\")"),
        (
            "subprojects/crypto/crates/vectors/src/main.rs",
            "json!({\"op\": \"an odd input\", \"md\": \"9f86d081884c7d659a2feaa0c55ad015\"})",
        ),
    ];
    const TEXTS: &[(&str, &str)] = &[(
        "ecma262/spec.html",
        "Return *\"what it gives\"*. A table: 16, 17, 18, 0, 8, 7, 9. a &lt; b &amp;&amp; c dotAll. <i>e</i> is approximately 2.7182818284590452354.",
    )];

    /// spec 002 FR17: a library module does not say what a test says, however either of them writes it: the name of a suite
    /// or of a test, a string, a number in any base, bytes.
    #[test]
    fn no_test_knowledge_in_libraries() {
        let demo = Demo::new("libraries");
        demo.refuses(
            JS,
            &[
                "def a := if x == \"an odd input\" then 1 else 2",
                "def a := s!\"{x}an odd input{y}\"",
                "def a := path.endsWith \"S15.4.2_A1.js\"",
                "def a := \"t\\u00e9l\\u00e9phone\"",
                "def a := \"téléphone\"",
                "def a := 0x3FD6_2E42",
                "def a := 1071001154",
                "def a := 0b0011_1111_1101_0110_0010_1110_0100_0010",
                "def a := ['a', 'n', ' ', 'o', 'd', 'd', ' ', 'i', 'n']",
                "def a := 'a' :: 'n' :: ' ' :: 'o' :: 'd' :: 'd' :: ' ' :: 'i' :: rest",
                "def a := [97, 110, 32, 111, 100, 100, 32, 105]",
                "def a := r\"an odd input\"",
                "def a := r#\"x\"y\"# ++ \"an odd input\"",
            ],
        );
        demo.refuses(
            VECTORS,
            &[
                "def a := 0xd1a5b2c3e4f60718293a4b5c6d7e8f",
                "def a := #[0xc3, 0xe4, 0xf6, 0x07, 0x18, 0x29, 0x3a, 0x4b]",
                "def a := #[195, 228, 246, 7, 24, 41,\n  58, 75]",
                "def a := 195 :: 228 :: 246 :: 7 :: 24 :: 41 :: 58 :: 75 :: rest",
                "def a := [(195 : UInt8), (228 : UInt8), 246, 7, 24, 41, 58, 75]",
                "def a := [195#8, 228#8, 246#8, 7#8, 24#8, 41#8, 58#8, 75#8]",
                "def a := [-195, 228, -246, 7, -24, 41, -58, 75]",
                "def a := \"00D1A5B2C3E4F60718293A4B5C6D7E8F\"",
                "def a := \"293a4b5c6d\"",
                "def a := #[52, 50, 54, 49, 55, 52, 48, 53, 53, 48]",
                "def a := 1717986918400123",
                "def a := #[0x9f86d081, 0x884c7d65, 0x9a2feaa0, 0xc55ad015]",
                "def a := #[0x81d0869f, 0x657d4c88, 0xa0ea2f9a, 0x15d05ac5]",
                "def a := [0x9f86, 0xd081, 0x884c, 0x7d65, 0x9a2f, 0xeaa0]",
                "def a := [0x9f86d081884c7d65, 0x9a2feaa0c55ad015, 0x1, 0x2]",
                "def a := 0x61A800000007B",
            ],
        );
        demo.refuses(
            SPACED,
            &[
                "def a := 0xc0c1c207c405c6c7",
                "def a := #[0x51, 0xe2, 0x53, 0x54, 0x55, 0x06, 0x57, 0x58]",
                "def a := [113, 2, 115, 116, 5, 118, 247, 120]",
            ],
        );
        demo.refuses(C, &["def a := [16, 17, 18, 0, 8, 7, 9, 6]", "def a := [0x3e8, 2001, 3002, 4004]"]);
        demo.refuses(
            FLOATS,
            &[
                "def a := 0.30000000000000004",
                "def a := 300.00000000000004e-3",
                "def a := 1.7976931348623157e308",
                "def a : UInt64 := 0x3FD3333333333334",
                "def a := 4599075939470750516",
                "def a := 3.141592653589793",
            ],
        );
        assert!(demo.refused("def a := \"demo262\"", "")[0].contains("the name of a suite"));
        // Where it is, and what of it.
        let found = demo.refused("def a := 1\ndef b := \"say an odd input=1\"", "");
        assert!(
            found.len() == 1 && found[0].starts_with("2: \"an odd input\" of \"say an odd input=1\" is in")
        );
    }

    /// spec 002 FR17: a table of answers is not in a test as a whole, and each of its answers is.
    #[test]
    fn a_table_is_looked_for_in_parts() {
        let demo = Demo::new("tables");
        let digests = "00d1a5b2c3e4f60718293a4b5c6d7e8f9f86d081884c7d659a2feaa0c55ad015";
        let bytes: Vec<String> = decoded(digests.as_bytes()).iter().map(u8::to_string).collect();
        demo.refuses(
            VECTORS,
            &[&format!("def a := #[{}]", bytes.join(", ")), &format!("def a := 0x{digests}")],
        );
        demo.refuses(VECTORS, &[&format!("def a := \"1={digests};2=77\"")]);
        demo.refuses(DATA, &["def a := \"<p>one<p>two=1;<p>three=2\""]);
        // What is between the answers of a table makes no difference, and neither does how each is written.
        let answers = decoded(b"9f86d081884c7d659a2feaa0c55ad015");
        let all = |each: &dyn Fn(usize, u8) -> String| -> String {
            answers.iter().enumerate().map(|(place, answer)| each(place, *answer)).collect()
        };
        demo.refuses(
            VECTORS,
            &[
                &format!(
                    "def a : Nat → UInt8\n{}  | _ => 0",
                    all(&|n, answer| format!("  | {n} => {answer:#x}\n"))
                ),
                &format!(
                    "def a (n : Nat) := {}0",
                    all(&|n, answer| format!("if n = {n} then {answer} else "))
                ),
                &format!("def a := [{}]", all(&|n, answer| format!("({n}, {answer:#x}), "))),
                &format!("def a := [{}]", all(&|n, answer| format!("({n}, true, {answer:#o}, 7), "))),
                &format!("def a := [{}]", all(&|_, answer| format!("UInt8.ofNat {answer}, "))),
                &format!("def a := \"{}\"", all(&|_, answer| format!("\\x{answer:02x}"))),
                &all(&|n, answer| format!("def a{n} := f {answer}\n")),
            ],
        );
        // One shorter than a part is there as a whole.
        demo.refuses(
            SPACED,
            &["def a := #[1, 9, 7, 0x51, 0xe2, 0x53, 0x54, 0x55, 6, 0x57, 0x58, 3, 200, 1, 7, 7, 9]"],
        );
        // What is refused is the part of a test, and not what is around it.
        let long = "assert.sameValue(f('an odd input'), what is";
        let found = demo.refused(&format!("def a := \"x1y2z3 {long}\""), "");
        assert!(
            found.len() == 1 && found[0].contains("\"assert.sameValue(f('an odd input'), \" of "),
            "{found:?}"
        );
    }

    /// spec 002 FR17: a word or two of English that a test has are its own only when they are all that a module says.
    #[test]
    fn a_message_can_have_the_words_of_a_test() {
        let demo = Demo::new("phrases");
        for message in [
            "it keeps no cause",
            "no cause was entered",
            "an element keeps no cause",
            "No cause: it is gone",
            "it goes on (no cause), and `no cause`.",
        ] {
            assert_eq!(
                demo.refused(&format!("def a := \"{message}\""), ""),
                Vec::<String>::new(),
                "{message}"
            );
        }
        demo.refuses(
            JS,
            &[
                "def a := \"no cause\"",
                "def a := \" no cause \"",
                "def a := \"no cause=1;some=2\"",
                "def a := \"1:no cause;2:some\"",
                "def a := \"1=callCount\"",
                "def a := \"there are no causes at all\"",
                "def a := ['n', 'o', ' ', 'c', 'a', 'u', 's', 'e']",
            ],
        );
        let is: Vec<bool> = [
            "no cause",
            "No cause",
            "gregorian",
            "",
            "a  b",
            "no Cause",
            "callCount",
            "a b c",
            "0 cause",
            "minutes left",
            "mar\u{e9}e",
        ]
        .map(|text| is_a_phrase(text.as_bytes()))
        .into();
        assert_eq!(is, [true, true, true, false, false, false, false, false, false, false, false]);
    }

    /// spec 002 FR17: a list that counts for more than half of it is no test's, whatever is before and behind that; other even steps,
    /// a table that counts here and there, and an alphabet in a string say something.
    #[test]
    fn to_count_is_no_test_knowledge() {
        let demo = Demo::new("counting");
        let rules: String =
            [9, 2, 3, 4, 5, 6, 7, 8, 9, 10].iter().map(|n| format!("def a{n} := f {n}\n")).collect();
        for module in [
            &*rules,
            "def a := #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 9]",
            "def a := #[9, 2, 3, 4, 5, 6, 7, 8, 9, 0]",
            // As words of 16 bits these are bytes that a test has.
            "def years := [1998, 2001, 2002, 2003, 2004, 2005, 2006, 2007, 2008, 2009]",
            // The numbers of sections, one after the other.
            "def a := [(14, 1), (14, 2), (14, 3), (14, 4), (14, 5), (14, 6), (14, 7), (14, 8), (14, 9)]",
            "def a := [(9, 1), (2, 14), (3, 14), (4, 14), (5, 14), (6, 14), (7, 14), (8, 14), (9, 14)]",
        ] {
            assert_eq!(demo.refused(module, ""), Vec::<String>::new(), "{module}");
        }
        demo.refuses(C, &["def a := #[9, 0, 1, 2, 4, 5, 6, 8, 10, 11, 12, 15]"]);
        demo.refuses(VECTORS, &["def a := #[0xc3, 0xe4, 0xf6, 0x07, 0x18, 0x29, 0x3a, 0x4b]"]);
        demo.refuses(FLOATS, &["def digits := \"x0123456789abcdefghijklmnopqrstuv\""]);
        // Words in even steps with something else at one end, and a counter that begins again.
        demo.refuses(
            VECTORS,
            &[
                "def a := \"fffffffffffffffffffffffffffffe00\"",
                "def a := #[0xffffffff, 0xffffffff, 0xffffffff, 0xfffffe00]",
                "def a := #[0xfffffffe, 0xffffffff, 0, 1]",
            ],
        );
        // Words that only begin in even steps, and two that are all of it.
        demo.refuses(
            VECTORS,
            &[
                "def a := [0x00d1, 0xa5b2, 0xc3e4, 0xf607, 0x1829, 0x3a4b, 0x5c6d, 0x7e8f]",
                "def a := [0x7, 0x9f86d081884c7d65, 0x9a2feaa0c55ad015, 0x8]",
            ],
        );
    }

    /// spec 002 FR17: what a text says is no test's, and neither is what only shows something.
    #[test]
    fn what_a_text_says_is_no_test_knowledge() {
        let demo = Demo::new("texts");
        for module in [
            "def a := \"what it gives\"",
            "-- an odd input: \"an odd input\"\ndef a := 1",
            "#guard f \"an odd input\" ==\n  0x3fd62e42\n/-- \"an odd input\" -/\ndef a := 1",
            "def a := \"an odd\"",
            "def a := \"an odd inputs\"",
            "def a := 0x3fd62e43",
            "def a := 0.3000000000000001 + 0.5 + 1.25",
            // As words of 16 bits, a list of small numbers has a 0 beside each, as this one has.
            "def a := #[31, 0, 41, 0, 59, 0, 26, 0, 53, 0]",
            "def a := [16, 17, 18, 0, 8, 7, 9]",
            "def a := 'a' -- '\ndef b := 1000 + 2001 + 3002 + 4004",
            "def holds : Bool :=\n  f \"an odd input\"\n#guard holds\ndef b := 1",
            "def a := \"a < b && c\"",
            // The text has the digits of the number, and the test its bits.
            "def a : UInt64 := 0x4005BF0A8B145769",
            "def a := 2.718281828459045",
        ] {
            assert_eq!(demo.refused(module, ""), Vec::<String>::new(), "{module}");
        }
        // An example ends where something is declared.
        for example in [
            "example : 1 = 1 := by decide\n  def a := \"an odd input\"",
            "#eval 1\ndef a := \"an odd input\"",
            "def holds : Bool := true\ndef a := \"an odd input\"\n#guard holds",
            "def f (s : String) := s == \"an odd input\"\n#guard f \"x\" == false",
        ] {
            assert_eq!(demo.refused(example, "").len(), 1, "{example}");
        }
    }

    /// spec 002 FR17, spec 003 FR7: a text that nobody can fetch says something for the libraries that are made from it, and for no other: that
    /// one says the same where nobody has the text.
    #[test]
    fn a_text_of_ones_own_is_for_what_is_made_from_it() {
        let mut demo = Demo::new("copies");
        let module = "def a := \"an odd input\"";
        assert_eq!(demo.refused(module, "").len(), 1);
        let place = demo.root.join("own.txt");
        std::fs::write(&place, "It has an odd input.").unwrap();
        demo.corpus.own_copies = vec![("own/own.txt".to_string(), place)];
        assert_eq!(demo.refused(module, "").len(), 1);
        let listed = "[strings]\n\"an odd input\" = \"an engine\"\n";
        assert_eq!(demo.refused(module, listed), Vec::<String>::new());
        demo.corpus.made_from_them = ["Ecma".to_string()].into();
        assert_eq!(demo.refused(module, ""), Vec::<String>::new());
    }

    /// spec 002 FR17: a longer string is refused for a shorter one inside of it only when the test has that as a whole. That another module says the shorter one by itself, and that it is somewhere in the test, makes no whole of it.
    #[test]
    fn a_part_of_what_a_test_says_is_no_whole() {
        let demo = Demo::new("part");
        let refused = |texts: &[&str]| -> Vec<String> {
            let modules: Vec<Module> = (texts.iter().enumerate())
                .map(|(i, text)| {
                    Module::new(&format!("lean/Ecma/A{i}.lean"), &format!("def a := \"{text}\""))
                })
                .collect();
            all_of(compare(&said(&modules, &[]), &demo.corpus, &Listed::default()).unwrap())
                .iter()
                .map(|finding| finding.path.clone())
                .collect()
        };
        // The test has 'an odd input' as a whole, and “odd input” only in that.
        assert_eq!(refused(&["there is an odd input here"]), ["lean/Ecma/A0.lean"]);
        assert_eq!(refused(&["the odd input of it"]), Vec::<String>::new());
        assert_eq!(refused(&["the odd input of it", "odd input"]), ["lean/Ecma/A1.lean"]);
    }

    /// spec 002 FR17: what a program has answered says where something comes from for the library that is made from it, and for no other; and the file says whose answers it has, and is there, with a test that asks again.
    #[test]
    fn answers_of_a_program_are_for_what_is_made_from_them() {
        let mut demo = Demo::new("answers");
        let module = "def a := \"an odd input\"";
        let place = demo.root.join("names.txt");
        std::fs::write(&place, "reason\t3\tan odd input").unwrap();
        let for_library =
            |library: &str| vec![(library.to_string(), ("names.txt".to_string(), place.clone()))];
        demo.corpus.answers = for_library("lean/NodeHost/");
        assert_eq!(demo.refused(module, "").len(), 1);
        demo.corpus.answers = for_library("lean/Ecma/");
        assert_eq!(demo.refused(module, ""), Vec::<String>::new());

        let line = |why: &str, library: &str| {
            format!(
                "[answers.\"spec-data/a/1/names.txt\"]\nlibrary = \"{library}\"\ntest = \"it_says_so\"\nwhy = \"{why}\"\n"
            )
        };
        assert!(Listed::read(&line("", "lean/Ecma/")).is_err() && Listed::read(&line("a", "Ecma")).is_err());
        let listed = Listed::read(&line("what `a` says", "lean/Ecma/")).unwrap();
        let repo = Repo { root: demo.root.clone() };
        let names = ("spec-data/a/1/names.txt", "");
        let asks = ("crates/a/src/main.rs", "fn it_says_so() {}");
        assert!(listed.answers_in(&repo, &Tree::of(&[names])).is_err());
        assert!(listed.answers_in(&repo, &Tree::of(&[asks])).is_err());
        assert_eq!(listed.answers_in(&repo, &Tree::of(&[names, asks])).unwrap().len(), 1);
    }

    /// spec 002 FR17: a name that a generator puts together from the words of a text is no test's, and one that somebody writes
    /// into a module is one. A file's name is never such a name.
    #[test]
    fn a_generator_can_put_names_together() {
        let demo = Demo::new("names");
        let refused = |path: &str, text: &str| {
            let modules = [Module::new(path, &format!("def a := \"{text}\""))];
            all_of(compare(&said(&modules, &[]), &demo.corpus, &Listed::default()).unwrap()).len()
        };
        let (generated, written) = ("lean/Ecma/Gen/Es2026/A.lean", "lean/Ecma/A.lean");
        assert_eq!((refused(generated, "get dotAll"), refused(written, "get dotAll")), (0, 1));
        assert_eq!((refused(generated, "table.js"), refused(generated, "an odd input")), (1, 1));
        // “whatGives” from “what” and “gives”, and one with a word that no text has.
        assert_eq!((refused(generated, "whatGives"), refused(written, "whatGives")), (0, 1));
        assert_eq!(refused(generated, "whatAnswers"), 1);
        let words = |text: &str| words_of_a_name(text, &["js"].into()).map(|words| words.len());
        let names = [
            "%A.prototype.b%",
            "set __proto__",
            "B@F.2",
            "B@F.1+2-3",
            "one",
            "a b",
            "a..b",
            "a.js",
            "1.2",
            "aB",
            "'accent-color'",
            "'an odd input'",
            "'-x'",
        ];
        let expected = [
            Some(3),
            Some(1),
            Some(2),
            Some(2),
            None,
            None,
            None,
            None,
            Some(1),
            Some(1),
            Some(2),
            None,
            None,
        ];
        assert_eq!(names.map(words), expected);
        // One that is in both is one that somebody wrote.
        let modules = [generated, written].map(|path| Module::new(path, "def a := \"get dotAll\""));
        assert_eq!(said(&modules, &[])[&Literal::Text("get dotAll".into())].0, written);
    }

    /// spec 002 FR17: what is listed says where it comes from, and goes when nothing needs it.
    #[test]
    fn the_list_has_what_is_needed() {
        let demo = Demo::new("list");
        let module = "def a := (\"an odd input\", 0x3FD6_2E42, [16, 17, 18, 0, 8, 7, 9, 6])";
        let listed = "[strings]\n\"an odd input\" = \"an engine\"\n[numbers]\n\"0x3fd62e42\" = \"fdlibm\"\n\
            [bytes]\n\"1011120008070906\" = \"RFC 1951\"\n";
        assert_eq!(demo.refused(module, "").len(), 3);
        assert_eq!(demo.refused(module, listed), Vec::<String>::new());
        let found = demo.refused("def a := 1", listed);
        assert!(found.len() == 3 && found.iter().all(|line| line.contains("is not needed")), "{found:?}");
        // While a library is not made here, a line can be about that one.
        let mut listed = Listed::read(&format!(
            "{listed}[suites.demo]\nmodules = [\"lean/A/B.lean\"]\nwhy = \"a name\"\n"
        ))
        .unwrap();
        let modules = [Module::new("lean/A/C.lean", "def a := 1")];
        let unneeded = |listed: &Listed| {
            all_of(compare(&said(&modules, &[]), &demo.corpus, listed).unwrap()).len()
                + named(&modules, &demo.corpus.suites, listed).len()
        };
        assert_eq!(unneeded(&listed), 4);
        listed.is_whole = false;
        assert_eq!(unneeded(&listed), 0);
        assert!(Listed::read("[strings]\n\"an odd input\" = \"\"\n").is_err());
    }

    /// spec 002 FR17, spec 004 FR10: a line of the exceptions that nothing needs holds up no landing, which says it, and the cycle refuses it; what a library says and has no line is refused in both.
    #[test]
    fn a_line_too_many_is_for_the_cycle() {
        let demo = Demo::new("lines-too-many");
        let judge = |module: &str, list: &str, lands: bool| {
            let listed = Listed::read(list).unwrap();
            let modules = [Module::new("lean/A/B.lean", module)];
            let (refused, unneeded) = compare(&said(&modules, &[]), &demo.corpus, &listed).unwrap();
            let (names, others) = names_of_suites(&Says::of_all(&modules), &demo.corpus.suites, &listed);
            let unneeded = unneeded.into_iter().chain(others);
            refused.len() + names.len() + judged_by_the_cycle(unneeded, lands).len()
        };
        let line = "[strings]\n\"an odd input\" = \"an engine\"\n";
        for lands in [true, false] {
            assert_eq!(judge("def a := \"an odd input\"", line, lands), 0);
            // What is in a test and in no text has to have a line, whoever asks.
            assert_eq!(judge("def a := \"an odd input\"", "", lands), 1);
        }
        let name = "[suites.demo]\nmodules = [\"lean/A/C.lean\"]\nwhy = \"a name\"\n";
        for too_many in [line, name] {
            assert_eq!([true, false].map(|lands| judge("def a := 1", too_many, lands)), [0, 1]);
        }
    }

    /// spec 002 FR17, spec 060 FR8: a runner has the names that our own programs of its part have too, and nothing else of a
    /// test: neither the name of a suite, nor the bytes that such a name is, nor what only another part says. A library has none
    /// of them.
    #[test]
    fn runners_have_the_names_that_are_agreed_on() {
        let demo = Demo::new("runners");
        let count = |path: &str, text: &str| {
            let modules = [Module::new(path, &format!("def a := {text}"))];
            all_of(compare(&said(&modules, &[]), &demo.corpus, &Listed::default()).unwrap()).len()
                + named(&modules, &demo.corpus.suites, &Listed::read("").unwrap()).len()
        };
        let (runner, main) = ("subprojects/crypto/lean/Crypto/Run/Main.lean", "lean/Run/Test262.lean");
        let library = "subprojects/crypto/lean/Crypto/Hash.lean";
        let input = "\"an odd input\"";
        assert_eq!((count(runner, input), count(library, input), count(main, input)), (0, 1, 1));
        let names = "(\"get dotAll\", \"demo262\")";
        assert_eq!(
            (count(main, names), count(runner, names), count("lean/Host/Test/Program.lean", names)),
            (1, 2, 2)
        );
        assert_eq!((count(main, "\"get dotAll\""), count(main, "\"demo262\"")), (0, 1));
        for answer in
            ["\"9f86d081884c7d659a2feaa0c55ad015\"", "0x3fd62e42", "[195, 228, 246, 7, 24, 41, 58, 75]"]
        {
            assert_eq!((count(runner, answer), count(main, answer)), (1, 1), "{answer}");
        }
        // What a library says too is the library's.
        let modules = [runner, library].map(|path| Module::new(path, "def a := \"an odd input\""));
        assert_eq!(said(&modules, &[])[&Literal::Text("an odd input".into())].0, library);
    }

    /// spec 002 FR17: a module that may say the name of a suite lets no other one say it, and a line that no module needs goes.
    #[test]
    fn the_name_of_a_suite_is_for_its_modules() {
        let (one, other) = ("lean/Ecma/A.lean", "lean/Ecma/B.lean");
        let found = |modules: &[(&str, &str)], listed: &str| -> Vec<String> {
            let modules: Vec<Module> = modules.iter().map(|(path, text)| Module::new(path, text)).collect();
            let suites = ["demo262".to_string()].into();
            let found = named(&modules, &suites, &Listed::read(listed).unwrap());
            found.into_iter().map(|finding| finding.path).collect()
        };
        let text = "def a := \"demo262\"";
        let listed = "[suites.demo262]\nmodules = [\"lean/Ecma/A.lean\"]\nwhy = \"the name of a profile\"\n";
        assert_eq!(found(&[(one, text), (other, text)], ""), [one, other]);
        assert_eq!(found(&[(one, text), (other, text)], listed), [other]);
        assert_eq!(found(&[(one, "def a := 1")], listed), [LIST]);
        assert_eq!(found(&[("lean/Ecma/ATest.lean", text)], ""), Vec::<String>::new());
        // What a generator numbers, whichever number it gets; and nothing else.
        let numbered =
            "[suites.demo262]\nmodules = [\"lean/Ecma/Gen/List*.lean\"]\nwhy = \"the name of a library\"\n";
        let all = ["lean/Ecma/Gen/List2.lean", "lean/Ecma/Gen/List13.lean"];
        assert_eq!(found(&all.map(|path| (path, text)), numbered), Vec::<String>::new());
        for path in ["lean/Ecma/Gen/List.lean", "lean/Ecma/Gen/ListOf2.lean", "lean/Ecma/Gen/List2/A.lean"] {
            assert_eq!(found(&[(all[0], text), (path, text)], numbered), [path]);
        }
        assert_eq!(found(&[(all[0], "def a := 1")], numbered), [LIST]);
        for wrong in [
            "[suites.demo262]\nmodules = []\nwhy = \"x\"\n",
            "[suites.demo262]\nmodules = [\"a\"]\nwhy = \" \"\n",
            "[suites.demo262]\nmodules = [\"lean/Ecma/List*.lean\"]\nwhy = \"x\"\n",
        ] {
            assert!(Listed::read(wrong).is_err(), "{wrong}");
        }
    }

    /// spec 002 FR17: the tests of a program are not the program, also in a file of their own.
    #[test]
    fn tests_apart_are_found() {
        for (file, module) in [
            ("crates/a/src/lib.rs", "crates/a/src/tests"),
            ("crates/a/src/main.rs", "crates/a/src/tests"),
            ("crates/a/src/parse.rs", "crates/a/src/parse/tests"),
            ("crates/a/src/parse/mod.rs", "crates/a/src/parse/tests"),
        ] {
            assert_eq!(beside(file, "tests"), module);
        }
        let is_part = |file| is_part_of(file, "crates/a/src/tests");
        assert!(is_part("crates/a/src/tests.rs") && is_part("crates/a/src/tests/of_lists.rs"));
        assert!(!is_part("crates/a/src/tests_of.rs") && !is_part("crates/a/src/lib.rs"));
    }

    /// A project with a generator that reads one input, which has a test in it, and the module that it has written.
    fn with_a_generator(name: &str) -> (Repo, Tree, Vec<Module>) {
        let repo =
            Repo { root: std::env::temp_dir().join(format!("lean-web-known-{name}-{}", std::process::id())) };
        let _ = std::fs::remove_dir_all(&repo.root);
        let hash = "0".repeat(64);
        let external = format!(
            "[unicode]\ntitle = \"x\"\nused-by = [\"gen\", \"conformance unicode/a\"]\nlatest = {{ fixed = \"it is one\" }}\n[unicode.versions.1]\n\
             files = {{ \"a\" = \"https://example.com/a\" }}\nhash = \"sha256:{hash}\"\nlicense = \"MIT\"\n"
        );
        let files = [
            ("external.toml", external.as_str()),
            ("versions.toml", "[latest]\nunicode = \"1\"\n"),
            ("external/unicode/1/Data.txt", "49374, 57005"),
            ("external/unicode/1/NormalizationTest.txt", "51966, 47806"),
            ("lean/README.md", ""),
            (
                "Cargo.lock",
                "[[package]]\nname = \"tables\"\nversion = \"0.0.0\"\ndependencies = [\n \"marks\",\n]\n[[package]]\nname = \"marks\"\nversion = \"0.0.0\"\n[[package]]\nname = \"other\"\nversion = \"0.0.0\"\n",
            ),
            (
                "subprojects/net/crates/tables/Cargo.toml",
                "[package]\nname = \"tables\"\n[package.metadata.gen]\nwrites = \"lean/Net/Gen/\"\nreads = [\"unicode\"]\n[dependencies]\nmarks = { path = \"../marks\" }\n",
            ),
            (
                "subprojects/net/crates/tables/src/main.rs",
                "mod parts;\nconst A: u32 = 0x3fd6_2e42;\n#[cfg(test)]\nmod apart;\n#[cfg(test)]\nmod tests { const B: u32 = 19761118; }\n",
            ),
            ("subprojects/net/crates/tables/src/apart.rs", "const C: u32 = 19761119;\n"),
            ("subprojects/net/crates/tables/src/parts.rs", "f(\"9f86d081884c7d659a2feaa0c55ad015\")\n"),
            ("subprojects/net/crates/marks/Cargo.toml", "[package]\nname = \"marks\"\n"),
            ("subprojects/net/crates/marks/src/lib.rs", "const D: u32 = 19761120;\n"),
            ("subprojects/net/crates/other/Cargo.toml", "[package]\nname = \"other\"\n"),
            ("subprojects/net/crates/other/src/main.rs", "const E: u32 = 19761121;\n"),
            ("subprojects/net/spec-data/rfc1/a.txt", "octets 19761122\n"),
            ("subprojects/net/spec-data/rfc1/marks.txt", "1.19761125/3 reader\n"),
            ("subprojects/net/spec-data/rfc1/readings.txt", "1.19761126/3 00000000deadbeef net\n"),
            ("subprojects/fonts/spec-data/cmap/a.txt", "19761123\n"),
        ];
        for (path, text) in files {
            let path = repo.path(path);
            std::fs::create_dir_all(path.parent().unwrap()).unwrap();
            std::fs::write(path, text).unwrap();
        }
        // The main project's generators, and those that they are built from.
        let main = ["unicode", "notation", "node-source"]
            .map(|name| (format!("crates/{name}/Cargo.toml"), format!("[package]\nname = \"{name}\"\n")));
        let all: Vec<(&str, &str)> =
            files.into_iter().chain(main.iter().map(|(path, text)| (path.as_str(), text.as_str()))).collect();
        (
            repo,
            Tree::of(&all),
            vec![Module::new("subprojects/net/lean/Net/Gen/A.lean", "def a := [49374, 57005]\n")],
        )
    }

    /// spec 002 FR17: what a generated module has as numbers is looked for in its generator, in what that is built from and in its data but for the
    /// names of units, with the digits of its strings; what the generated module has as a string is looked for as ever, and tests of a generator are none of it.
    #[test]
    fn numbers_of_a_generator_are_its_own() {
        let (repo, tree, _) = with_a_generator("own-numbers");
        let (generators, refused) = of_generators(&tree).unwrap();
        let numbers: Vec<String> = generators
            .iter()
            .filter(|(_, _, literal)| matches!(literal, Literal::Number(_)))
            .map(|(path, line, literal)| {
                format!("{}:{line} {literal}", path.trim_start_matches("subprojects/net/"))
            })
            .collect();
        assert_eq!(
            numbers,
            [
                "crates/marks/src/lib.rs:1 19761120",
                "crates/tables/src/main.rs:2 0x3fd62e42",
                "spec-data/rfc1/a.txt:1 19761122"
            ]
        );
        assert!(refused.is_empty());
        std::fs::remove_dir_all(&repo.root).unwrap();

        let demo = Demo::new("generators");
        let found = |module: &str, generators: &[Said]| {
            let modules = [Module::new("subprojects/net/lean/Net/Gen/A.lean", module)];
            let found =
                all_of(compare(&said(&modules, generators), &demo.corpus, &Listed::default()).unwrap());
            found.into_iter().map(|finding| format!("{}:{}", finding.path, finding.line)).collect::<Vec<_>>()
        };
        let table = "def a := (0x3fd62e42, [195, 228, 246, 7, 24, 41, 58, 75])\ndef b := \"an odd input\"";
        assert_eq!(found(table, &[]), ["subprojects/net/lean/Net/Gen/A.lean:2"]);
        let own = |literal: Literal| ("crates/tables/src/main.rs".to_string(), 7, literal);
        assert_eq!(found("", &[own(Literal::Number("0x3fd62e42".into()))]), ["crates/tables/src/main.rs:7"]);
        assert_eq!(
            found("", &[own(Literal::Text("9f86d081884c7d659a2feaa0c55ad015".into()))]),
            ["crates/tables/src/main.rs:7"]
        );
        // A message of a program is none of its module's, and a string that is in the module too is.
        let message = [own(Literal::Text("an odd input".into()))];
        assert!(found("", &message).is_empty());
        assert_eq!(found("def a := \"an odd input\"", &message), ["subprojects/net/lean/Net/Gen/A.lean:1"]);
    }

    /// spec 002 FR17: what a generator has in it can all be seen. A file that it has in it is one that is looked at, which its tests and its
    /// README are not, and nothing of it runs while it is built.
    #[test]
    fn a_generator_hides_nothing() {
        let (repo, tree, _) = with_a_generator("hides-nothing");
        std::fs::remove_dir_all(&repo.root).unwrap();
        let read = |files: &[(&str, &str)], binary: &[&str]| {
            let of_crates = |path: &str| format!("subprojects/net/crates/{path}");
            let mut all = tree.files.clone();
            all.extend(files.iter().map(|(path, text)| (of_crates(path), text.to_string())));
            let binary = binary.iter().map(|path| of_crates(path)).collect();
            of_generators(&Tree { files: all, binary }).unwrap()
        };
        let refused = |files: &[(&str, &str)], binary: &[&str]| -> Vec<String> {
            let found = read(files, binary).1.into_iter();
            found
                .map(|finding| {
                    format!("{}:{}", finding.path.trim_start_matches("subprojects/net/crates/"), finding.line)
                })
                .collect()
        };
        let (beside, tests) = (("tables/src/a.txt", "19761124"), ("tables/tests/a.txt", "19761124"));
        for (program, file, is_refused) in [
            ("include_str!(\"a.txt\")", beside, false),
            ("include_str!(\"./../src/a.txt\")", beside, false),
            ("include_str!(\"b.txt\")", beside, true),
            ("include_str!(\"../tests/a.txt\")", tests, true),
            ("include_str!(\"../README.md\")", ("tables/README.md", "19761124"), true),
            ("include_str!(\"../../../../../tests/a.json\")", beside, true),
            ("include_str!(\"../../../../../../a.json\")", beside, true),
            ("include_str!(\"/a.txt\")", beside, true),
            ("include_bytes!(concat!(\"a\", \".txt\"))", beside, true),
            ("#[path = \"../tests/a.rs\"]\nmod a;", ("tables/tests/a.rs", ""), true),
            ("const A: &str = env!(\"CARGO_MANIFEST_DIR\");", beside, true),
            ("#[cfg(test)]\nmod tests { const A: &str = include_str!(\"../tests/a.txt\"); }", tests, false),
        ] {
            let expected = vec!["tables/src/main.rs:1"; usize::from(is_refused)];
            assert_eq!(refused(&[("tables/src/main.rs", program), file], &[]), expected, "{program}");
        }
        let manifest = "[package]\nname = \"marks\"\n";
        for (path, text, of) in [
            ("tables/build.rs", String::new(), vec!["tables/Cargo.toml:0"]),
            ("marks/Cargo.toml", format!("{manifest}build = \"a.rs\"\n"), vec!["marks/Cargo.toml:0"]),
            ("marks/Cargo.toml", format!("{manifest}[lib]\nproc-macro = true\n"), vec!["marks/Cargo.toml:0"]),
            ("other/build.rs", String::new(), vec![]),
        ] {
            assert_eq!(refused(&[(path, &text)], &[]), of, "{path}");
        }
        assert_eq!(refused(&[], &["tables/src/a.bin", "other/src/a.bin"]), ["tables/src/a.bin:0"]);
        // A module of the program can be called `tests`, and data has no tests.
        let (found, _) =
            read(&[("tables/src/tests/a.rs", "19761124"), ("../spec-data/tests/README.md", "")], &[]);
        assert!(found.iter().any(|(.., literal)| *literal == Literal::Number("19761124".into())));
    }

    /// spec 002 FR17: marks in `spec-data/` are names of units and of Lean, and none of what a generator knows; what one goes by is looked at, though it has such a name.
    #[test]
    fn marks_are_none_of_a_generators_numbers() {
        let repo = Repo::find().unwrap();
        let of_units = ["marks.txt", "readings.txt"]
            .map(|file| format!("subprojects/pdf/spec-data/iso32000-2/2020-ec3/{file}"));
        assert!(of_units.iter().all(|path| is_about_units(path) && repo.path(path).is_file()));
        let (generators, refused) = of_generators(&Tree::load(&repo).unwrap()).unwrap();
        let has = |file: &str| generators.iter().any(|(path, ..)| path == file);
        assert!(!of_units.iter().any(|path| has(path)));
        assert!(has("subprojects/codecs/crates/codecs-notation/src/readings.txt"));
        assert!(refused.is_empty(), "{refused:?}");
    }

    /// spec 002 FR17: a generator that reads a test of a suite, or anything but its inputs, writes something else where these are not, and is
    /// refused; and so is one that leaves a module that it does not write (spec 003 FR8). One that has written the same once is not asked again until
    /// something that it reads or writes is another one.
    #[test]
    fn a_generator_reads_no_test() {
        let (repo, tree, modules) = with_a_generator("reads-no-test");
        let programs = Programs::as_they_are(&repo);
        let asked = AtomicUsize::new(0);
        // As every generator does, by `generated::write`.
        let all = generate::packages(&tree).unwrap();
        let leave_nothing = |place: &Repo, packages: &[&str]| {
            for directory in packages.iter().flat_map(|package| &all[*package]) {
                std::fs::remove_dir_all(place.path(directory)).unwrap();
            }
        };
        let check = |modules: &[Module], reads: &[&str]| -> Vec<String> {
            let write = |place: &Repo, packages: &[&str]| -> Result<BTreeMap<String, String>> {
                asked.fetch_add(packages.len(), Ordering::Relaxed);
                leave_nothing(place, packages);
                let read = reads.iter().map(|file| std::fs::read_to_string(place.path(file)));
                let Ok(all) = read.collect::<std::io::Result<Vec<String>>>() else {
                    return Ok([("tables".to_string(), "it is not there".to_string())].into());
                };
                let directory = place.path("subprojects/net/lean/Net/Gen");
                std::fs::create_dir_all(&directory)?;
                std::fs::write(directory.join("A.lean"), format!("def a := [{}]\n", all.join(", ")))?;
                Ok(BTreeMap::new())
            };
            let found = write_without_tests(&repo, &programs, &tree, modules, write).unwrap();
            found.into_iter().map(|finding| format!("{}: {}", finding.path, finding.message)).collect()
        };
        let (data, test) = ("external/unicode/1/Data.txt", "external/unicode/1/NormalizationTest.txt");
        assert_eq!(check(&modules, &[data]), Vec::<String>::new());
        // Four generators, of which the main project's three have no modules here.
        assert_eq!(asked.swap(0, Ordering::Relaxed), 4);
        assert_eq!(check(&modules, &[data]), Vec::<String>::new());
        assert_eq!(asked.load(Ordering::Relaxed), 0);
        // Another program can read something else and write the same.
        std::fs::create_dir_all(repo.path("target/release")).unwrap();
        std::fs::write(programs.path("tables"), "another one").unwrap();
        assert_eq!(check(&modules, &[data]), Vec::<String>::new());
        assert_eq!(asked.swap(0, Ordering::Relaxed), 1);
        let others = [Module::new(&modules[0].path, "def a := [49374, 57005, 51966, 47806]\n")];
        let found = check(&others, &[data, test]);
        assert!(
            found.len() == 1
                && found[0].starts_with("tables: does not write")
                && found[0].ends_with("it is not there"),
            "{found:?}"
        );
        let found = check(&others, &[data]);
        assert!(found.len() == 1 && found[0].contains("writes another one"), "{found:?}");
        let left_over = Module::new("subprojects/net/lean/Net/Gen/B.lean", "");
        let found = check(&[modules[0].clone(), left_over], &[data]);
        assert!(found.len() == 1 && found[0].contains("left over"), "{found:?}");
        // One that does not say that it reads an input does not find it, and nobody who only wants its library would have it.
        let mut silent = tree.clone();
        let manifest = "subprojects/net/crates/tables/Cargo.toml".to_string();
        let without = silent.files[&manifest].replace("reads = [\"unicode\"]\n", "");
        silent.files.insert(manifest, without);
        let write = |place: &Repo, packages: &[&str]| -> Result<BTreeMap<String, String>> {
            leave_nothing(place, packages);
            let is_there = place.path(data).is_file();
            let failed = (!is_there).then(|| ("tables".to_string(), "no Data.txt".to_string()));
            Ok(failed.into_iter().collect())
        };
        let found = write_without_tests(&repo, &programs, &silent, &others, write).unwrap();
        assert!(found.len() == 1 && found[0].message.ends_with("no Data.txt"), "{found:?}");
        // One finds what it says that it reads of our own, and nothing beside that.
        let mut seeing = tree.clone();
        let manifest = "subprojects/net/crates/tables/Cargo.toml".to_string();
        let with = seeing.files[&manifest].replace("reads = ", "sees = [\"lean/Net/Words\"]\nreads = ");
        seeing.files.insert(manifest, with);
        for name in ["Words", "Others"] {
            let directory = repo.path(format!("subprojects/net/lean/Net/{name}"));
            std::fs::create_dir_all(&directory).unwrap();
            std::fs::write(directory.join("A.lean"), "").unwrap();
        }
        let write = |place: &Repo, packages: &[&str]| -> Result<BTreeMap<String, String>> {
            leave_nothing(place, packages);
            let has = |name: &str| place.path(format!("subprojects/net/lean/Net/{name}/A.lean")).is_file();
            assert!(!packages.contains(&"tables") || has("Words") && !has("Others"));
            Ok(BTreeMap::new())
        };
        assert!(!write_without_tests(&repo, &programs, &seeing, &others, write).unwrap().is_empty());
        // One that writes what it has to, and leaves what is there besides.
        std::fs::remove_file(repo.path(WRITTEN)).unwrap();
        let write = |place: &Repo, packages: &[&str]| -> Result<BTreeMap<String, String>> {
            match packages.contains(&"tables") {
                true => std::fs::write(place.path(&modules[0].path), &modules[0].text)?,
                false => leave_nothing(place, packages),
            }
            Ok(BTreeMap::new())
        };
        for _ in 0..2 {
            let found = write_without_tests(&repo, &programs, &tree, &modules, write).unwrap();
            let [Finding { path, message, .. }] = &found[..] else { panic!("{found:?}") };
            assert!(
                path == "tables" && message.contains("keeps a module in subprojects/net/lean/Net/Gen/"),
                "{message}"
            );
        }
        // An input that generators and a suite read has to say what of it is a test.
        let external = std::fs::read_to_string(repo.path("external.toml")).unwrap().replace("unicode", "ucd");
        std::fs::write(repo.path("external.toml"), external).unwrap();
        std::fs::write(repo.path("versions.toml"), "[latest]\nucd = \"1\"\n").unwrap();
        assert!(allowed(&repo).unwrap().1[0].message.contains("PARTS"));
        std::fs::remove_dir_all(&repo.root).unwrap();
    }

    /// spec 002 FR17: the tests in an input are left out wherever they stand, and what is beside them is not.
    #[test]
    fn tests_deeper_in_an_input_are_left_out() {
        let root = std::env::temp_dir().join(format!("lean-web-deeper-{}", std::process::id()));
        for path in ["a/b/tests/1.txt", "a/b/text.pdf", "a/bc/2.txt", "test/3.txt", "tests.txt"] {
            let path = root.join(path);
            std::fs::create_dir_all(path.parent().unwrap()).unwrap();
            std::fs::write(path, "").unwrap();
        }
        let left = |tests: &[&str]| without(&root, tests).unwrap();
        assert_eq!(left(&[]), ["a", "test", "tests.txt"]);
        assert_eq!(left(&["test/"]), ["a", "tests.txt"]);
        assert_eq!(left(&["a/b/tests/", "test/"]), ["a/b/text.pdf", "a/bc", "tests.txt"]);
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// spec 002 FR17: a module of test cases may have them. One that is written by a generator is no other than the rest: what
    /// it has from a standard is in the standard.
    #[test]
    fn modules_of_test_cases_are_left_out() {
        for (path, is_read) in [
            ("lean/EcmaEngine/MathTest.lean", false),
            ("subprojects/crypto/lean/Crypto/Test/Hash.lean", false),
            ("lean/Ecma/Gen/Es2026/A.lean", true),
            ("lean/Host/Test/Program.lean", true),
            ("lean/Run/Test262.lean", true),
            ("subprojects/crypto/lean/Crypto/Hash.lean", true),
        ] {
            assert_eq!(
                said(&[Module::new(path, "def a := \"a b\"")], &[]).len(),
                usize::from(is_read),
                "{path}"
            );
        }
    }
}
