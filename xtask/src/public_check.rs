//! `cargo xtask public-check`: nothing private goes into the public repository (spec 002 FR9,
//! spec 003 FR9). What is private is a list kept outside the repository; without it the check
//! refuses to run rather than pass.

use std::collections::BTreeMap;
use std::ops::Range;
use std::path::{Path, PathBuf};

use anyhow::{Context as _, Result, bail, ensure};

use crate::cli::{Args, Verdict};
use crate::diff;
use crate::repo::{self, Repo};
use crate::tree::{self, Finding};

/// The environment variable that names the list.
pub const LIST_VARIABLE: &str = "LEAN_WEB_PRIVATE_WORDS";

/// Its name before the project was renamed, which is taken until Dec 29 2026.
const OLD_LIST_VARIABLE: &str = "SLEAN_TS_PRIVATE_WORDS";

/// One entry of the list.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Entry {
    /// Lowercase.
    text: String,
    /// Written `<text>`: it matches only between characters that are not letters or digits.
    whole_word: bool,
    /// Its line in the list, which findings name instead of the entry itself.
    line: usize,
}

impl Entry {
    /// Where it matches in a lowercase text; matches can overlap.
    fn matches<'a>(&'a self, lowercase: &'a str) -> impl Iterator<Item = Range<usize>> + 'a {
        let mut from = 0;
        let all = std::iter::from_fn(move || {
            let at = from + lowercase[from..].find(&self.text)?;
            from = at + lowercase[at..].chars().next().map_or(1, char::len_utf8);
            Some(at..at + self.text.len())
        });
        all.filter(|place| {
            let before = lowercase[..place.start].chars().next_back();
            let after = lowercase[place.end..].chars().next();
            !self.whole_word || ![before, after].into_iter().flatten().any(char::is_alphanumeric)
        })
    }
}

/// The strings that are public although an entry matches in them, each with why. It is committed, so
/// everyone sees what it lets pass.
const PUBLIC: &str = "xtask/public.toml";

fn read_public(text: &str, entries: &[Entry]) -> Result<Vec<String>> {
    let strings: BTreeMap<String, String> = toml::from_str(text)?;
    for (string, why) in &strings {
        ensure!(!why.trim().is_empty(), "`{string}` has no reason");
        let lowercase = string.to_lowercase();
        for entry in entries {
            // Around the entry there has to be something that says which use of it is public.
            let mut rest = lowercase.clone();
            for place in entry.matches(&lowercase) {
                rest.replace_range(place.clone(), &" ".repeat(place.len()));
            }
            let more = rest.chars().any(char::is_alphanumeric);
            ensure!(more, "`{string}` is what line {} of the private list keeps out", entry.line);
        }
    }
    Ok(strings.into_keys().collect())
}

/// Where a public string stands by itself in a text, as places in the lowercase of the text. One that ends with `*` is how names begin,
/// and they go on from it.
fn places(public: &str, text: &str) -> Vec<Range<usize>> {
    let (public, goes_on) = public.strip_suffix('*').map_or((public, false), |beginning| (beginning, true));
    let alone = text.match_indices(public).filter(|(at, found)| {
        let end = at + found.len();
        begins_there(text, *at) && (goes_on || ends_there(text, end))
    });
    alone
        .map(|(at, found)| {
            let start = text[..at].to_lowercase().len();
            start..start + found.to_lowercase().len()
        })
        .collect()
}

/// Whether a character continues a name or an address.
fn continues(c: char) -> bool {
    c.is_alphanumeric() || matches!(c, '-' | '_' | '%')
}

/// Whether nothing in front of a place belongs to the name or the address in it: `a/b` does not begin in `x.a/b`.
fn begins_there(text: &str, start: usize) -> bool {
    !text[..start].chars().next_back().is_some_and(|c| continues(c) || c == '.')
}

/// Whether nothing behind a place belongs to the name or the address in it: `a/b` does not end in `a/b-c` or
/// `a/b/c`. It may end a sentence.
fn ends_there(text: &str, end: usize) -> bool {
    let mut after = text[end..].chars();
    let next = after.next().filter(|c| !matches!(c, '.' | '/')).or_else(|| after.next());
    !next.is_some_and(continues)
}

pub fn public_check(repo: &Repo, args: &Args) -> Result<Verdict> {
    match args.value("base") {
        _ if args.flag("history") => check_commits(repo, "HEAD"),
        Some(rev) => check_since(repo, rev),
        None => check_since(repo, &repo.merge_base()?),
    }
}

/// Check everything added since `base`.
pub fn check_since(repo: &Repo, base: &str) -> Result<Verdict> {
    check_commits(repo, &format!("{base}..HEAD"))
}

/// Check the commits of a range as git writes one, and what is not committed yet.
fn check_commits(repo: &Repo, range: &str) -> Result<Verdict> {
    let list = named_list(|name| std::env::var_os(name).map(PathBuf::from));
    let entries = read_list(repo, list.as_deref())?;
    let public = std::fs::read_to_string(repo.path(PUBLIC)).with_context(|| format!("reading {PUBLIC}"))?;
    let public = read_public(&public, &entries).with_context(|| format!("reading {PUBLIC}"))?;
    let texts = published(repo, range)?;
    let (mut findings, passed) = check(&entries, &public, &texts);
    let verdict = tree::report("public-check", &mut findings);
    for (string, count) in passed {
        println!("public-check: {count} matches are in `{string}`, which {PUBLIC} says is public");
    }
    println!(
        "public-check: {} added lines, names and messages of {range} against {} entries",
        texts.len(),
        entries.len()
    );
    Ok(verdict)
}

/// Where the list is, by the environment variables.
fn named_list(get: impl Fn(&str) -> Option<PathBuf>) -> Option<PathBuf> {
    get(LIST_VARIABLE).or_else(|| {
        let list = get(OLD_LIST_VARIABLE)?;
        println!(
            "public-check: {OLD_LIST_VARIABLE} is {LIST_VARIABLE} now; the old name goes on Dec 29 2026"
        );
        Some(list)
    })
}

/// The list: one entry per line, matched without regard to case; `<word>` matches only as a whole
/// word; blank lines and lines that start with `#` are skipped.
fn read_list(repo: &Repo, path: Option<&Path>) -> Result<Vec<Entry>> {
    let Some(path) = path else {
        bail!("no list of private words: {LIST_VARIABLE} names it (spec 003 FR9)");
    };
    let path = path.canonicalize().with_context(|| format!("{LIST_VARIABLE} names {}", path.display()))?;
    if path.starts_with(repo.root.canonicalize()?) {
        bail!("the list of private words is inside the repository; it stays outside (spec 003 FR9)");
    }
    let text = std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))?;
    let entries = parse_list(&text);
    if entries.is_empty() {
        bail!("the list of private words is empty");
    }
    Ok(entries)
}

fn parse_list(text: &str) -> Vec<Entry> {
    let lines = text.lines().enumerate().map(|(i, line)| (i + 1, line.trim()));
    let entries = lines.filter(|(_, line)| !line.is_empty() && !line.starts_with('#'));
    entries
        .filter_map(|(line, text)| {
            let word = text.strip_prefix('<').and_then(|t| t.strip_suffix('>'));
            let entry = Entry { text: word.unwrap_or(text).to_lowercase(), whole_word: word.is_some(), line };
            (!entry.text.is_empty()).then_some(entry)
        })
        .collect()
}

/// Everything that pushing the commits of `range` publishes, with where each piece is: messages with
/// their authors, the names of added and changed files, and added lines; and the same of what is about
/// to be committed. Each commit counts by itself, because the whole history is public: what one adds
/// and a later one removes is there to read.
fn published(repo: &Repo, range: &str) -> Result<Vec<(String, usize, String)>> {
    let mut texts = Vec::new();
    let git = |args: &[&str]| repo::output(repo.command("git").args(args));
    let names = |args: &[&str]| -> Result<Vec<String>> {
        let list = git(&[args, &["--name-only", "--no-renames", "-z", "--diff-filter=d"]].concat())?;
        Ok(list
            .split('\0')
            .map(|n| n.trim_start_matches('\n').to_string())
            .filter(|n| !n.is_empty())
            .collect())
    };
    let log = git(&["log", "--format=%h%x00%an <%ae>%n%cn <%ce>%n%B%x01", range])?;
    for commit in log.split('\u{1}').map(str::trim).filter(|c| !c.is_empty()) {
        let (hash, message) = commit.split_once('\0').context("reading the commit log")?;
        texts.extend(message.lines().map(|line| (format!("commit {hash}"), 0, line.to_string())));
        // `-m`: of a merge, what differs from each parent.
        let show = ["show", "--format=", "-m", hash];
        let place = |path: &str| format!("commit {hash}: {path}");
        texts.extend(names(&show)?.into_iter().map(|name| (place(&name), 0, name)));
        texts.extend(diff::added(repo, &show)?.into_iter().map(|a| (place(&a.path), a.line, a.text)));
    }
    texts.extend(names(&["diff", "HEAD"])?.into_iter().map(|name| (name.clone(), 0, name)));
    texts.extend(diff::added(repo, &["diff", "HEAD"])?.into_iter().map(|a| (a.path, a.line, a.text)));
    let new = git(&["ls-files", "-z", "--others", "--exclude-standard"])?;
    for name in new.split('\0').filter(|n| !n.is_empty()) {
        texts.push((name.to_string(), 0, name.to_string()));
        let bytes = std::fs::read(repo.path(name)).with_context(|| format!("reading {name}"))?;
        for (i, line) in String::from_utf8_lossy(&bytes).lines().enumerate() {
            texts.push((name.to_string(), i + 1, line.to_string()));
        }
    }
    Ok(texts)
}

/// The matches of the entries, and how many are inside each public string.
fn check<'a>(
    entries: &[Entry],
    public: &'a [String],
    texts: &[(String, usize, String)],
) -> (Vec<Finding>, BTreeMap<&'a str, usize>) {
    let mut findings = Vec::new();
    let mut passed: BTreeMap<&str, usize> = BTreeMap::new();
    for (path, line, text) in texts {
        let lowercase = text.to_lowercase();
        for entry in entries {
            for found in entry.matches(&lowercase) {
                let holds = |place: &Range<usize>| place.start <= found.start && found.end <= place.end;
                match public.iter().find(|string| places(string, text).iter().any(holds)) {
                    Some(string) => *passed.entry(string).or_default() += 1,
                    None => {
                        let message =
                            format!("contains the entry on line {} of the private list", entry.line);
                        findings.push(Finding::new(path, *line, message));
                    }
                }
            }
        }
    }
    (findings, passed)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::repo::Scratch;

    const LIST: &str = "# what must stay out\n\nSecret-Host\n<abc>\n";

    fn lines(text: &str) -> Vec<(String, usize, String)> {
        text.lines().enumerate().map(|(i, l)| ("file".to_string(), i + 1, l.to_string())).collect()
    }

    /// spec 003 FR9: the list is found by the variable's old name too, for a day, and the new name comes first.
    #[test]
    fn the_list_has_an_old_name() {
        let with = |set: &'static [(&str, &str)]| {
            named_list(|name| set.iter().find(|(set, _)| *set == name).map(|(_, path)| PathBuf::from(path)))
        };
        assert_eq!(with(&[]), None);
        assert_eq!(with(&[("SLEAN_TS_PRIVATE_WORDS", "a")]), Some(PathBuf::from("a")));
        let both = &[("SLEAN_TS_PRIVATE_WORDS", "a"), ("LEAN_WEB_PRIVATE_WORDS", "b")];
        assert_eq!(with(both), Some(PathBuf::from("b")));
    }

    /// spec 003 FR9: an entry of the list is refused wherever it is added, whatever its case, and
    /// the finding does not repeat it.
    #[test]
    fn public_check_refuses_listed_words() {
        let entries = parse_list(LIST);
        let (found, _) =
            check(&entries, &[], &lines("fine\nat secret-HOST-12.example\nabcd, xabc\nuse ABC.\n"));
        let found: Vec<String> = found.iter().map(Finding::to_string).collect();
        assert_eq!(
            found,
            [
                "file:2: contains the entry on line 3 of the private list",
                "file:4: contains the entry on line 4 of the private list",
            ]
        );
    }

    /// spec 003 FR9: a public string lets pass the matches inside it, when it is written exactly so and
    /// stands by itself. It hides nothing else: not what goes on from it, not what is beside it.
    #[test]
    fn public_strings_let_only_themselves_pass() {
        let entries = parse_list("acme\nacme/app-inner\n<lab>\n");
        let public = read_public("\"host.example/acme/app\" = \"the public app\"", &entries).unwrap();
        for (line, found, passed) in [
            ("git = \"https://host.example/acme/app\"", 0, 1),
            ("see host.example/acme/app.", 0, 1),
            ("(host.example/acme/app/)", 0, 1),
            ("İ host.example/acme/app, İ", 0, 1),
            // Another project, a file of it, another host, another way to write it.
            ("host.example/acme/app-inner", 2, 0),
            ("host.example/acme/app_2", 1, 0),
            ("host.example/acme/app/secret", 1, 0),
            ("host.example/acme/app.secret", 1, 0),
            ("host.example/acme/app%2Dinner", 1, 0),
            ("my.host.example/acme/app", 1, 0),
            ("host.example/Acme/app", 1, 0),
            // What is beside it.
            ("host.example/acme/app at acme", 1, 1),
            ("acme host.example/acme/app lab", 2, 1),
            ("nothing", 0, 0),
        ] {
            let (findings, through) = check(&entries, &public, &lines(line));
            assert_eq!((findings.len(), through.values().sum::<usize>()), (found, passed), "in `{line}`");
        }
    }

    /// spec 003 FR9: one that ends with `*` is how the names of something public begin. What goes on from it passes, but
    /// for what is private in that, and nothing else does: not the same word elsewhere, and no name that only ends so.
    #[test]
    fn the_beginning_of_public_names_lets_them_pass() {
        let entries = parse_list("acme\n<lab>\n");
        let public = read_public("\"json::acme*\" = \"a namespace of a public library\"", &entries).unwrap();
        for (line, found, passed) in [
            ("json::acme", 0, 1),
            ("result<json::acme::value>", 0, 1),
            ("json::acme_value and json::acme-2", 0, 2),
            // What is private in what goes on, or beside it.
            ("json::acme::acme", 1, 1),
            ("json::acme/lab", 1, 1),
            ("acme::value", 1, 0),
            // Another name that ends so, and another way to write it.
            ("my_json::acme::value", 1, 0),
            ("x.json::acme::value", 1, 0),
            ("json_acme_value", 1, 0),
            ("Json::acme::value", 1, 0),
        ] {
            let (findings, through) = check(&entries, &public, &lines(line));
            assert_eq!((findings.len(), through.values().sum::<usize>()), (found, passed), "in `{line}`");
        }
        // It says something beside the entry too.
        assert!(read_public("\"acme*\" = \"we like it\"", &entries).is_err());
    }

    /// spec 003 FR9, FR16: a public string has a reason, and cannot be an entry of the list itself, which it
    /// would switch off.
    #[test]
    fn public_strings_switch_no_entry_off() {
        let entries = parse_list("acme\n<lab>\nsecret-host\n");
        for (text, refused) in [
            ("\"host.example/acme/app\" = \"the public app\"", false),
            ("\"the lab book\" = \"a title\"", false),
            ("\"host.example/acme/app\" = \" \"", true),
            ("\"acme\" = \"we like it\"", true),
            ("\" (ACME)/ \" = \"we like it\"", true),
            ("\"acme-acme\" = \"we like it\"", true),
            ("\"Lab\" = \"we like it\"", true),
            ("\"secret-host\" = \"we like it\"", true),
            ("host.example/acme/app", true),
        ] {
            assert_eq!(read_public(text, &entries).is_err(), refused, "{text}");
        }
        let repo = Repo::find().unwrap();
        read_public(&std::fs::read_to_string(repo.path(PUBLIC)).unwrap(), &entries).unwrap();
    }

    fn found(scratch: &Scratch, range: &str) -> Vec<String> {
        let texts = published(&scratch.0, range).unwrap();
        let (findings, _) = check(&parse_list("secret-host"), &[], &texts);
        findings.iter().map(|f| format!("{}:{}", f.path, f.line)).collect()
    }

    /// spec 003 FR9: every commit counts by itself. What one adds is found in its lines, file names
    /// and message even when a later one takes it out, because both are published.
    #[test]
    fn public_check_reads_every_commit() {
        let scratch = Scratch::new("commits");
        let first = scratch.commit(&[("old", Some("at secret-host"))], "start");
        let line = scratch.commit(&[("a", Some("at secret-host"))], "add a");
        scratch.commit(&[("a", Some("at the server"))], "change a");
        let name = scratch.commit(&[("secret-host", Some("x"))], "add a file");
        scratch.commit(&[("secret-host", None), ("b", Some("x"))], "rename it");
        let message = scratch.commit(&[], "Ask secret-host");
        let expected = [
            format!("commit {message}:0"),
            format!("commit {name}: secret-host:0"),
            format!("commit {line}: a:1"),
        ];
        assert_eq!(found(&scratch, &format!("{first}..HEAD")), expected);
        // What the list did not know when it was published is found by reading the whole history.
        assert_eq!(found(&scratch, "HEAD")[3..], [format!("commit {first}: old:1")]);
    }

    /// spec 003 FR9: what is about to be committed is read too: changed files, and new ones.
    #[test]
    fn public_check_reads_the_working_tree() {
        let scratch = Scratch::new("tree");
        let base = scratch.commit(&[("a", Some("x"))], "start");
        let range = format!("{base}..HEAD");
        assert_eq!(found(&scratch, &range), Vec::<String>::new());
        std::fs::write(scratch.0.path("a"), "x\nat secret-host\n").unwrap();
        std::fs::write(scratch.0.path("new"), "at secret-host\n").unwrap();
        assert_eq!(found(&scratch, &range), ["a:2", "new:1"]);
        scratch.git(&["add", "a"]);
        assert_eq!(found(&scratch, &range), ["a:2", "new:1"]);
    }

    /// spec 003 FR9: without a list, with an empty one, or with one inside the repository, the
    /// check does not run.
    #[test]
    fn public_check_refuses_without_list() {
        let repo = Repo::find().unwrap();
        assert!(read_list(&repo, None).is_err());
        assert!(read_list(&repo, Some(&repo.path("no/such/list"))).is_err());
        assert!(read_list(&repo, Some(&repo.path("LICENSE"))).is_err());
        let empty = std::env::temp_dir().join(format!("lean-web-empty-list-{}", std::process::id()));
        std::fs::write(&empty, "# nothing\n").unwrap();
        let read = read_list(&repo, Some(&empty));
        std::fs::remove_file(&empty).unwrap();
        assert!(read.is_err());
    }
}
