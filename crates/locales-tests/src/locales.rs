//! The suite `locales`: every locale of the locale data, held to what ECMA-402 asks of the data of an implementation (spec 017 FR4). `lean-web-locales` makes the answers that a run is given, and says which of the text's
//! laws they break; that what passes keeps to the text is a theorem, `Intl.Implementation.is_lawful`.
//!
//! A case is a service and a document of the data, `NumberFormat/de_AT`, for all locales that have it, or a service and a locale without a document, `NumberFormat/ku-IQ`, for §9.1 asks for less narrow tags with those
//! that have one. One more, `all`, is about what is there for every locale, and is refused when the others leave a locale out (`Run.Locales.each_is_asked_about`); and `lists/v8` and its like are about the locales that
//! an implementation has, which are fewer, for ICU does not take all data (`Run.Locales.lists_of`). A version that the engines bring has the same cases once more, below `profiles/`, and a second one below `profiles-2/`.

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

use anyhow::{Context as _, Result, ensure};
use cldr::data;
use conformance::{Case, Cause, Inputs, Status, Suite, Verdict, excerpt};
use serde_json::{Value, json};

pub struct Locales;

/// Where the file goes that the Lean program reads, below the directory that the suite runs in.
const DIRECTORY: &str = "target/cldr";

/// The documents that are no locale of a List (§9.1), and why.
const LEFT_OUT: [(&str, &str); 2] = [
    ("root", "it is what every locale inherits from, and has no language"),
    (
        "en_US_POSIX",
        "its identifier has an extension, and none in a List of available locales has one (ECMA-402 §9.1)",
    ),
];

/// The service constructors with data (ECMA-402 §9.1), but Intl.Collator, which has other locales. The program refuses another list of them.
const SERVICES: [&str; 8] = [
    "DateTimeFormat",
    "DisplayNames",
    "DurationFormat",
    "ListFormat",
    "NumberFormat",
    "PluralRules",
    "RelativeTimeFormat",
    "Segmenter",
];

/// In how many cases the locales of Intl.Collator are asked about, each of which makes the collators of its own ones. Only the program knows which locales these are.
const PARTS: usize = 16;

/// The profiles that have a list of locales for each service (spec 017 FR5). The program refuses another name.
const PROFILES: [&str; 4] = ["v8", "spidermonkey", "javascriptcore", "test262"];

/// What has to be so of a release that is made for it, `held/<name>`: names of `Run.LocalesTest.held`. The program refuses one that isn't there.
/// spec 017 FR4, spec 005 FR13: the laws about dates notice a locale without formats; spec 010 FR10: clocks around each change of a zone.
const HELD: [&str; 2] = ["noticed_in_dates", "local_times_around_changes"];

impl Suite for Locales {
    fn name(&self) -> &str {
        "locales"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let mut cases: Vec<Case> = HELD
            .iter()
            .map(|name| Case {
                id: format!("held/{name}"),
                request: json!({ "held": name }),
                expected: json!(true),
            })
            .collect();
        for (i, (version, release)) in inputs.versions("cldr")?.into_iter().enumerate() {
            let below = below(i);
            let files = data::read(release).with_context(|| format!("version {version}"))?;
            let file = written(version, &data::write(version, &files)?)?;
            let mut add = |id: String, mut request: Value| {
                request["file"] = json!(file);
                cases.push(Case { id: format!("{below}{id}"), request, expected: Value::Null });
            };
            let documents: Vec<&str> = files
                .keys()
                .filter_map(|path| path.strip_prefix("main/"))
                .filter(|name| !LEFT_OUT.iter().any(|(own, _)| own == name))
                .collect();
            ensure!(!documents.is_empty(), "version {version} has no locales");
            let tags = without_documents(&documents);
            add(
                "all".to_string(),
                json!({ "ask": "all", "services": SERVICES, "documents": documents, "tags": tags }),
            );
            for profile in PROFILES {
                add(format!("lists/{profile}"), json!({ "ask": "lists", "profile": profile }));
            }
            for service in SERVICES {
                for document in &documents {
                    let request = json!({ "ask": "locale", "service": service, "document": document });
                    add(format!("{service}/{document}"), request);
                }
                for tag in &tags {
                    let request = json!({ "ask": "tag", "service": service, "tag": tag });
                    add(format!("{service}/{tag}"), request);
                }
            }
            for part in 0..PARTS {
                let request = json!({ "ask": "collators", "parts": PARTS, "part": part });
                add(format!("Collator/{part}"), request);
            }
        }
        Ok(cases)
    }

    fn left_out(&self, inputs: &Inputs) -> Result<Vec<(String, Cause)>> {
        let versions = inputs.versions("cldr")?;
        let all = (0..versions.len()).map(below).flat_map(|below| {
            LEFT_OUT.map(|(own, why)| (format!("{below}{own}"), Cause::left_out(why, Some("spec 017 FR4"))))
        });
        Ok(all.collect())
    }

    fn judge(&self, case: &Case, answer: &Value) -> Verdict {
        let said = |status: Status, why: String| Verdict { status, why };
        if case.id.starts_with("held/") {
            return match answer["holds"].as_bool() {
                Some(true) => said(Status::Pass, String::new()),
                Some(false) => said(Status::Fail, "it is not so".to_string()),
                None => said(Status::Crash, format!("no answer: {}", excerpt(&answer.to_string()))),
            };
        }
        match answer["wrong"].as_array() {
            None => said(Status::Crash, format!("no answer: {}", excerpt(&answer.to_string()))),
            Some(wrong) if wrong.is_empty() => said(Status::Pass, String::new()),
            Some(wrong) => {
                let laws: Vec<&str> = wrong.iter().filter_map(Value::as_str).collect();
                said(Status::Fail, format!("does not hold: {}", laws.join(", ")))
            }
        }
    }
}

/// What the names of the cases for each version begin with: nothing for that of the version set, `profiles/` for the first one that the engines bring, and `profiles-2/` for the next, where they bring different ones.
pub fn below(version: usize) -> String {
    match version {
        0 => String::new(),
        1 => "profiles/".to_string(),
        more => format!("profiles-{more}/"),
    }
}

/// The tags that §9.1 asks for with these documents, and that none of them is for: the language alone, and what is left without the script. The program knows which locales there are, and refuses a list without one of them.
fn without_documents(documents: &[&str]) -> BTreeSet<String> {
    let mut less_narrow = BTreeSet::new();
    for document in documents {
        let subtags: Vec<&str> = document.split('_').collect();
        less_narrow.insert(subtags[0].to_string());
        if let [language, script, more @ ..] = &subtags[..]
            && script.len() == 4
            && !more.is_empty()
        {
            less_narrow.insert(format!("{language}_{}", more.join("_")));
        }
    }
    less_narrow
        .iter()
        .filter(|name| !documents.contains(&name.as_str()))
        .map(|name| name.replace('_', "-"))
        .collect()
}

/// The file with the locale data of a version, written if it is not there as it is now.
pub fn written(version: &str, text: &str) -> Result<PathBuf> {
    let file = std::path::absolute(Path::new(DIRECTORY).join(format!("{version}.txt")))?;
    if std::fs::read_to_string(&file).ok().as_deref() != Some(text) {
        std::fs::create_dir_all(DIRECTORY).with_context(|| format!("creating {DIRECTORY}"))?;
        std::fs::write(&file, text).with_context(|| format!("writing {}", file.display()))?;
    }
    Ok(file)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 017 FR4: the locales that have no document are asked about by their tags: a language, and one in a region, of
    /// which only documents with a script are there.
    #[test]
    fn locales_without_a_document_have_cases() {
        let documents = ["en", "en_GB", "zh", "zh_Hans_HK", "zh_Hant_HK", "ku_Latn_IQ", "sr_Latn", "sr"];
        assert_eq!(without_documents(&documents).into_iter().collect::<Vec<_>>(), ["ku", "ku-IQ", "zh-HK"]);
    }

    /// spec 017 FR4, spec 003 FR12: the data of every version that an engine brings are held to the laws, and no two cases have one name.
    #[test]
    fn each_version_has_names_of_its_own() {
        assert_eq!([0, 1, 2, 3].map(below), ["", "profiles/", "profiles-2/", "profiles-3/"]);
    }
}
