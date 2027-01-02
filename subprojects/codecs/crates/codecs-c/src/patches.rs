//! The changes that RFC 8251 makes to the program of RFC 6716: blocks between `<CODE BEGINS>` and `<CODE ENDS>` with lines that go (`-`), lines that come (`+`) and
//! those around them. The sentence before a block names the file. A long line is folded, with `\` at the end of each part.

use anyhow::{Context as _, Result, ensure};
use rfc_text::pages::lines;

/// A block of changes.
pub struct Change {
    /// `silk/dec_API.c`
    pub file: String,
    /// The lines that are not empty, each with `-`, `+` or a space.
    lines: Vec<(char, String)>,
}

/// What a line says, whatever spaces are in it.
fn squeezed(line: &str) -> String {
    line.split_whitespace().collect()
}

/// The changes of the text in their order.
pub fn read(rfc: &str) -> Result<Vec<Change>> {
    let all = lines(rfc);
    let (mut changes, mut file) = (Vec::<Change>::new(), None);
    let mut at = 0;
    while at < all.len() {
        // The name of a file can go over the end of a line: `silk/` and `NLSF_stabilize.c`.
        let two = format!("{}{}", all[at].trim(), all.get(at + 1).map_or("", |line| line.trim()));
        for word in all[at].split_whitespace().chain(two.split_whitespace()) {
            let word = word.trim_end_matches([':', '.', ',']);
            if word.contains('/') && word.ends_with(".c") && !word.contains(':') {
                file = Some(word.to_string());
            }
        }
        let Some(margin) = all[at].find("<CODE BEGINS>") else {
            at += 1;
            continue;
        };
        let (mut own, mut goes_on) = (Vec::<(char, String)>::new(), false);
        at += 1;
        while !all.get(at).context("a block without an end")?.contains("<CODE ENDS>") {
            let line = all[at].get(margin..).unwrap_or_default();
            let (text, folds) = match line.strip_suffix('\\') {
                Some(text) => (text, true),
                None => (line, false),
            };
            match own.last_mut().filter(|_| goes_on) {
                Some(last) => last.1 += text,
                None if !text.trim().is_empty() => {
                    own.push((text.chars().next().unwrap_or(' '), text[1..].to_string()));
                }
                None => {}
            }
            goes_on = folds;
            at += 1;
        }
        ensure!(own.iter().all(|(sign, _)| [' ', '-', '+'].contains(sign)), "a line of another kind");
        // A second block goes on with the same file.
        changes.push(Change { file: file.clone().context("changes of no file")?, lines: own });
    }
    Ok(changes)
}

/// A file with its changes, which go out of the list. Each has to fit at one place.
pub fn apply(changes: &mut Vec<Change>, file: &str, text: String) -> Result<String> {
    let mut lines: Vec<String> = text.lines().map(str::to_string).collect();
    let (own, others) = std::mem::take(changes).into_iter().partition(|own: &Change| own.file == file);
    *changes = others;
    let own: Vec<Change> = own;
    if own.is_empty() {
        return Ok(text);
    }
    for change in own {
        let there: Vec<(usize, String)> = lines
            .iter()
            .enumerate()
            .map(|(at, line)| (at, squeezed(line)))
            .filter(|own| !own.1.is_empty())
            .collect();
        let before: Vec<String> =
            change.lines.iter().filter(|own| own.0 != '+').map(|own| squeezed(&own.1)).collect();
        let fits: Vec<usize> = (0..there.len().saturating_sub(before.len() - 1))
            .filter(|at| there[*at..].iter().map(|own| &own.1).zip(&before).all(|(a, b)| a == b))
            .collect();
        ensure!(fits.len() == 1, "a change of {file} fits at {} places: {}", fits.len(), before.join(" | "));
        let mut next = fits[0];
        let (mut out, mut from) = (Vec::new(), 0);
        for (sign, text) in &change.lines {
            if *sign == '+' {
                let to = if next == 0 { 0 } else { there[next - 1].0 + 1 };
                out.extend(lines[from..to.max(from)].iter().cloned());
                from = to.max(from);
                out.push(text.clone());
                continue;
            }
            let at = there[next].0;
            if *sign == '-' {
                out.extend(lines[from..at].iter().cloned());
                from = at + 1;
            }
            next += 1;
        }
        out.extend(lines[from..].iter().cloned());
        lines = out;
    }
    Ok(lines.join("\n") + "\n")
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 068 FR11: the changes of a text are put where the lines around them stand, and a change that fits nowhere or at two places stops it.
    #[test]
    fn changes_stand_between_their_lines() {
        let rfc = "1.  One\n\n   This is fixed by changing a/b.c around line 2:\n\n   <CODE BEGINS>\n        int a;\n   -    a = \\\n   1;\n   +    a = 2;\n   +    b();\n\n        return a;\n   <CODE ENDS>\n";
        let mut changes = read(rfc).unwrap();
        assert_eq!((changes.len(), &*changes[0].file), (1, "a/b.c"));
        let other = apply(&mut changes, "a/c.c", "int a;\n".to_string()).unwrap();
        assert_eq!((&*other, changes.len()), ("int a;\n", 1));
        let text = "f() {\n  int a;\n\n  a = 1;\n\n  return a;\n}\n";
        let after = apply(&mut changes, "a/b.c", text.to_string()).unwrap();
        assert_eq!(after, "f() {\n  int a;\n\n    a = 2;\n    b();\n\n  return a;\n}\n");
        assert!(changes.is_empty());
        for wrong in ["int b;\n".to_string(), text.repeat(2)] {
            assert!(apply(&mut read(rfc).unwrap(), "a/b.c", wrong).is_err());
        }
    }
}
