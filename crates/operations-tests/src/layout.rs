//! The suite `layout` (`tests/layout/README.md`): the pages that web-platform-tests has for the boxes of CSS 2, held against what three browsers show. A case is `floats/float-root`, a page by its folder and its name.
//!
//! **What is asked** is where the boxes of a page's elements are. Most of these pages are for a person who looks at them, or for a comparison of two pictures, and carry a text that says what has to be seen.
//! So each is taken without its texts, its comments and its scripts, and with one script at its end, which prints `x y width height` for each element. The pages stay in the input `wpt-css`; here are the answers.
//!
//! A case is right when it shows what one of the browsers does. What has no steps yet stops by its name, and counts as skipped.

use std::path::{Path, PathBuf};

use anyhow::{Context as _, Result, ensure};
use conformance::{Case, Inputs, Suite, Verdict};
use serde_json::{Value, json};

use crate::answers::{self, Script};
use crate::pages::{self, File, Page};

/// What the browsers show, from the project's `tests/`.
const ANSWERS: &str = "layout/answers";

/// The folders of WPT's `css/CSS2/` whose pages are asked.
const FOLDERS: [&str; 5] = ["box-display", "floats", "floats-clear", "margin-padding-clear", "normal-flow"];

/// One page in so many is in a landing's run; the cycle runs them all.
const ONE_IN: usize = 20;

/// Elements without an end tag, which `<br/>` doesn't need.
const VOID: [&str; 14] = [
    "area", "base", "br", "col", "embed", "hr", "img", "input", "link", "meta", "param", "source", "track",
    "wbr",
];

/// What prints the boxes.
const PRINT: &str = "<script>print([...document.querySelectorAll('html, body, body :not(script, style)')].map((e) => { const b = e.getBoundingClientRect(); return [b.x, b.y, b.width, b.height].join(' '); }).join(' | '))</script>";

/// Where a tag ends: behind the first `>` that is in no quotes.
fn end_of_a_tag(text: &str) -> usize {
    let mut quote = None;
    for (at, one) in text.char_indices() {
        match (quote, one) {
            (None, '>') => return at + 1,
            (None, '"' | '\'') => quote = Some(one),
            (Some(own), one) if own == one => quote = None,
            _ => {}
        }
    }
    text.len()
}

/// A page without its texts, its comments, its scripts, its links and what it says of itself. Of XML, an element that ends where it begins gets its end tag, for it is read as HTML.
fn without_text(text: &str, is_xml: bool) -> String {
    let mut out = String::new();
    let mut rest = text;
    while let Some(at) = rest.find('<') {
        rest = &rest[at..];
        if rest.starts_with("<!--") {
            rest = rest.find("-->").map_or("", |end| &rest[end + 3..]);
            continue;
        }
        if rest.starts_with("<?") {
            rest = rest.find("?>").map_or("", |end| &rest[end + 2..]);
            continue;
        }
        let (tag, behind) = rest.split_at(end_of_a_tag(rest));
        rest = behind;
        let is_end = tag.starts_with("</");
        let name = tag.trim_start_matches(['<', '/']);
        let name = name.split(|one: char| !one.is_ascii_alphanumeric()).next().unwrap_or_default();
        let name = name.to_ascii_lowercase();
        // What is in these elements is no markup.
        let mut inside = "";
        let is_raw = ["script", "style", "title", "textarea", "xmp"].contains(&&*name);
        if is_raw && !is_end && !tag.ends_with("/>") {
            let end = rest.to_ascii_lowercase().find(&format!("</{name}")).unwrap_or(rest.len());
            (inside, rest) = rest.split_at(end);
            rest = &rest[end_of_a_tag(rest)..];
        }
        match &*name {
            "script" | "link" | "meta" | "title" => {}
            "style" => {
                let css = inside.replace("<![CDATA[", "").replace("]]>", "");
                out += &format!("{tag}{}</style>\n", css.trim());
            }
            _ if is_xml && tag.ends_with("/>") && !VOID.contains(&&*name) => {
                out += &format!("{}></{name}>", tag[..tag.len() - 2].trim_end());
            }
            _ if is_raw && !is_end => out += &format!("{tag}</{name}>"),
            _ => out += tag,
        }
    }
    // The script is the last thing in the body, and no element of the page gets it as a child.
    let at = out.to_ascii_lowercase().rfind("</body>").unwrap_or(out.len());
    out.insert_str(at, PRINT);
    out
}

/// The pages of a folder by their names, in their order.
fn pages_of(folder: &Path) -> Result<Vec<Page>> {
    let mut all: Vec<PathBuf> = Vec::new();
    for entry in std::fs::read_dir(folder).with_context(|| format!("reading {}", folder.display()))? {
        let path = entry?.path();
        if path.extension().is_some_and(|end| end == "html" || end == "htm" || end == "xht") {
            all.push(path);
        }
    }
    all.sort();
    let page = |path: &PathBuf| {
        let name = path.file_name().and_then(|name| name.to_str()).context("a page has a name")?;
        let text = std::fs::read(path).with_context(|| format!("reading {}", path.display()))?;
        let text = without_text(&String::from_utf8_lossy(&text), name.ends_with(".xht"));
        Ok(Page { name: name.into(), files: vec![File::html(text)] })
    };
    all.iter().map(page).collect()
}

/// Every folder with its pages.
fn folders(input: &Path) -> Result<Vec<(String, Vec<Page>)>> {
    FOLDERS.iter().map(|one| Ok(((*one).to_string(), pages_of(&input.join("css/CSS2").join(one))?))).collect()
}

/// Ask three browsers for every page, and write the files of answers anew.
pub fn ask(folder: &Path, input: &Path, directories: &[&str]) -> Result<()> {
    let topics = folders(input)?;
    let asked = pages::asked(&topics, directories, |shown| shown.printed.join(" ⏎ "))?;
    for ((topic, _), script) in topics.iter().zip(&asked) {
        pages::write(&folder.join(ANSWERS).join(format!("{topic}.txt")), script)?;
    }
    Ok(())
}

pub struct Layout;

impl Suite for Layout {
    fn name(&self) -> &str {
        "layout"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let mut all = Vec::new();
        for (folder, pages) in folders(inputs.directory("wpt-css")?)? {
            let path = inputs.own().join(ANSWERS).join(format!("{folder}.txt"));
            let text = std::fs::read_to_string(&path)
                .with_context(|| format!("no browser was asked for {folder}: reading {}", path.display()))?;
            let answers: Script = answers::read(&text).with_context(|| format!("in {}", path.display()))?;
            ensure!(pages.len() == answers.len(), "the browsers were asked for other pages of {folder}");
            for (page, (name, shown)) in pages.into_iter().zip(answers) {
                ensure!(
                    page.name == name,
                    "a page of {folder} is `{}`, and the browsers have `{name}`",
                    page.name
                );
                all.push(Case {
                    id: format!("{folder}/{name}"),
                    request: json!({ "files": page.files }),
                    expected: json!({ "name": name, "shown": shown }),
                });
            }
        }
        Ok(all)
    }

    fn judge(&self, case: &Case, answer: &Value) -> Verdict {
        pages::judged(&case.expected, answer, |shown| shown.printed.join(" ⏎ "))
    }

    /// spec 022 FR8: a page takes seconds, and there are 2,752: the cycle runs each.
    fn of_a_landing<'a>(&self, cases: Vec<&'a Case>) -> Vec<&'a Case> {
        cases.into_iter().step_by(ONE_IN).collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 022 FR8: what a page says to its reader is gone, and everything that makes a box stays.
    #[test]
    fn a_page_keeps_its_boxes_and_loses_its_texts() {
        let page = "<!DOCTYPE html>\n<!-- a <b> -->\n<title>A > b</title><link rel=help href=x>\n<style type=\"text/css\"><![CDATA[\n p { margin: 1px }\n]]></style>\n<p title=\"a > b\">There is a <b>green</b> box.</p><script>go('<i>')</script>\n</BODY></html>";
        let made = without_text(page, false);
        assert_eq!(
            made.replace(PRINT, "PRINT"),
            "<!DOCTYPE html><style type=\"text/css\">p { margin: 1px }</style>\n<p title=\"a > b\"><b></b></p>PRINT</BODY></html>"
        );
    }

    /// spec 022 FR8: an element of XML without content is not open in HTML either, and one without an end tag gets none.
    #[test]
    fn a_page_of_xml_is_one_of_html() {
        let made = without_text(
            "<?xml version=\"1.0\"?><div class=\"a\" /><br /><textarea>a<b></textarea><p />",
            true,
        );
        assert_eq!(made, format!("<div class=\"a\"></div><br /><textarea></textarea><p></p>{PRINT}"));
    }
}
