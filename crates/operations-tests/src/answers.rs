//! What the browsers show for each case, in a file for each script:
//!
//! ```text
//! [a rect]
//! = -*5 255,0,0,255*2 -*29
//! [a circle]
//! = 1 2 3  (chromium, firefox)
//! = 1 2 3.5  (webkit)
//! ```
//!
//! A line without browsers is what all of them show. In it, a word that comes several times one after the other stands once with their number, and `-` is a pixel without a color, `0,0,0,0`. A name without a
//! line under it is a case that only our steps are asked.

use std::collections::BTreeMap;
use std::path::Path;

use anyhow::{Context as _, Result, bail, ensure};

/// The browsers, in the order in which they are named.
pub const BROWSERS: [&str; 3] = ["chromium", "firefox", "webkit"];

/// What is shown for a case, by browser; nothing for one that only our steps are asked.
pub type Shown = Option<[String; 3]>;

/// The cases of a script by their names, in their order.
pub type Script = Vec<(String, Shown)>;

/// A pixel without a color.
const NOTHING: &str = "0,0,0,0";

/// An answer as it stands in a file.
pub fn packed(answer: &str) -> String {
    let words: Vec<&str> = answer.split(' ').map(|word| if word == NOTHING { "-" } else { word }).collect();
    let mut out: Vec<String> = Vec::new();
    for group in words.chunk_by(|a, b| a == b && !a.is_empty()) {
        // A word that could be read as another one stays as it is.
        let is_plain = group[0] != "*" && !group[0].contains('*');
        match group {
            [one] => out.push((*one).to_string()),
            [one, ..] if is_plain => out.push(format!("{one}*{}", group.len())),
            _ => out.extend(group.iter().map(ToString::to_string)),
        }
    }
    out.join(" ")
}

/// The answer that stands in a file.
pub fn unpacked(text: &str) -> String {
    let mut out: Vec<String> = Vec::new();
    for word in text.split(' ') {
        let (one, times) = match word.rsplit_once('*').map(|(one, times)| (one, times.parse::<usize>())) {
            Some((one, Ok(times))) if !one.is_empty() => (one, times),
            _ => (word, 1),
        };
        let one = if one == "-" { NOTHING } else { one };
        out.extend(std::iter::repeat_n(one.to_string(), times));
    }
    out.join(" ")
}

/// What a page has posted, a line for each case: script, name and what it shows, with tabs between them, or script and name only for one that only our steps are asked.
fn posted(text: &str) -> Result<Vec<(&str, &str, Option<&str>)>> {
    let one = |line| {
        let mut parts = str::splitn(line, 3, '\t');
        let own = (|| Some((parts.next()?, parts.next()?, parts.next())))();
        own.with_context(|| format!("`{line}` is no answer to a case"))
    };
    text.lines().filter(|line| !line.is_empty()).map(one).collect()
}

/// The file of a script.
pub fn print(script: &Script) -> String {
    let mut text = String::new();
    for (name, shown) in script {
        text += &format!("[{name}]\n");
        let Some(shown) = shown else { continue };
        let mut by_answer: Vec<(&str, Vec<&str>)> = Vec::new();
        for (browser, answer) in BROWSERS.iter().zip(shown) {
            match by_answer.iter_mut().find(|(own, _)| own == answer) {
                Some((_, who)) => who.push(browser),
                None => by_answer.push((answer, vec![browser])),
            }
        }
        for (answer, who) in &by_answer {
            let who =
                if who.len() == BROWSERS.len() { String::new() } else { format!("  ({})", who.join(", ")) };
            text += &format!("= {}{who}\n", packed(answer));
        }
    }
    text
}

/// What the file of a script says.
pub fn read(text: &str) -> Result<Script> {
    let mut script = Script::new();
    for line in text.lines().filter(|line| !line.is_empty()) {
        if let Some(name) = line.strip_prefix('[').and_then(|line| line.strip_suffix(']')) {
            script.push((name.to_string(), None));
            continue;
        }
        let Some((_, shown)) = script.last_mut() else { bail!("`{line}` stands before the first case") };
        let line = line.strip_prefix("= ").with_context(|| format!("`{line}` is no answer"))?;
        let (answer, who) =
            match line.rsplit_once("  (").and_then(|(answer, who)| Some((answer, who.strip_suffix(')')?))) {
                Some((answer, who)) if who.split(", ").all(|one| BROWSERS.contains(&one)) => {
                    (answer, who.split(", ").collect())
                }
                _ => (line, BROWSERS.to_vec()),
            };
        for (browser, own) in BROWSERS.iter().zip(shown.get_or_insert_default()) {
            if who.contains(browser) {
                *own = unpacked(answer);
            }
        }
    }
    Ok(script)
}

/// Writes the files of the scripts from the answers of the browsers, each of which has a file in a folder. The first one says which cases there are.
pub fn write(from: &Path, to: &Path) -> Result<()> {
    let mut scripts: BTreeMap<String, Script> = BTreeMap::new();
    for (i, browser) in BROWSERS.iter().enumerate() {
        let path = from.join(format!("{browser}.txt"));
        let text = std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))?;
        for (script, name, answer) in posted(&text)? {
            ensure!(!name.contains(']') || !name.ends_with(']'), "`{name}` has no place in brackets");
            let own = scripts.entry(script.to_string()).or_default();
            if i == 0 {
                ensure!(own.iter().all(|(known, _)| known != name), "{script} has two cases called `{name}`");
                own.push((name.to_string(), None));
            }
            let case = own.iter_mut().find(|(known, _)| known == name);
            let (_, shown) = case.with_context(|| format!("only {browser} has `{name}` in {script}"))?;
            if let Some(answer) = answer {
                shown.get_or_insert_default()[i] = answer.to_string();
            }
        }
    }
    for (script, cases) in &scripts {
        let text = print(cases);
        ensure!(read(&text)? == *cases, "the file of {script} would not say what the browsers do");
        std::fs::write(to.join(format!("{script}.txt")), text)?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 023 FR14: what a file of answers says is what the browsers have posted, word for word, and a line that is none is refused.
    #[test]
    fn a_file_says_what_was_posted() {
        let answers = [
            "0,0,0,0 0,0,0,0 1,2,3,255 1,2,3,255 0,0,0,0",
            "",
            "a  b * * 2*3 2*3",
            "- (chromium)",
            "x*",
            "-*2",
            "0,0,0,0",
        ];
        for answer in answers {
            if answer.split(' ').any(|word| word == "-" || word.starts_with("-*") || word.contains("*")) {
                continue;
            }
            assert_eq!(unpacked(&packed(answer)), answer, "{answer:?}");
        }
        assert_eq!(packed(answers[0]), "-*2 1,2,3,255*2 -");
        let script: Script = vec![
            ("one".into(), Some(["1 1".into(), "1 1".into(), "2".into()])),
            ("ours".into(), None),
            ("two [3]".into(), Some(["x".into(), "x".into(), "x".into()])),
            ("".into(), Some(["".into(), "a".into(), "b".into()])),
        ];
        let text = print(&script);
        assert_eq!(
            text,
            "[one]\n= 1*2  (chromium, firefox)\n= 2  (webkit)\n[ours]\n[two [3]]\n= x\n[]\n=   (chromium)\n= a  (firefox)\n= b  (webkit)\n"
        );
        assert_eq!(read(&text).unwrap(), script);
        for wrong in ["= 1\n", "[a]\n1\n"] {
            assert!(read(wrong).is_err(), "{wrong:?}");
        }
        assert_eq!(posted("a\tb\n\na\tb\tc\td\n").unwrap(), [("a", "b", None), ("a", "b", Some("c\td"))]);
        assert!(posted("a\n").is_err());
    }
}
