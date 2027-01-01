//! NIST's Public Key Interoperability Test Suite (PKITS): the tests that `PKITS.pdf` describes in clause 4, with the certificates and lists of `data/`. Each names its objects, which are the certificates from the anchor to
//! the last one with the lists beside them, and says for which inputs the path is good, and some of them which policies hold then.

use std::collections::BTreeSet;
use std::path::Path;
use std::sync::OnceLock;

use anyhow::{Context as _, Result, bail, ensure};
use conformance::{Case, Cause, Inputs, NO_TEST};
use pdf_text::Names;
use pdf_text::document::{Document, Section};
use pdf_text::names::{ENCODINGS, GLYPHS, METRICS};
use serde_json::{Value, json};

use crate::judge::{another, no_result};
use crate::{cms, files};

/// The runs of the tests: 185 have the inputs of clause 3, and 39 are inputs that a test lists.
const RUNS: usize = 247;

/// The signed messages, one for each certificate that a test ends with.
const MESSAGES: usize = 224;

/// Noon of April 14, 2011, the day of the suite, in seconds from 1970 on: its certificates are for the time from 2010 on.
const NOW: i64 = 1_302_782_400;

/// The policies of the tests are this with their number behind it (3.1).
const POLICY: &str = "2.16.840.1.101.3.2.1.48.";
const ANY_POLICY: &str = "2.5.29.32.0";

/// The notices that an application should show, by the numbers with which they begin, for a test and the input of its list (4.8.15 to 4.8.18 and 4.10.12 to 4.10.14).
const NOTICES: [(&str, usize, &str); 9] = [
    ("4.8.15", 1, "q1:"),
    ("4.8.16", 1, "q1:"),
    ("4.8.17", 1, "q3:"),
    ("4.8.18", 1, "q4:"),
    ("4.8.18", 2, "q5:"),
    ("4.10.12", 1, "q7:"),
    ("4.10.12", 2, "q8:"),
    ("4.10.13", 1, "q9:"),
    ("4.10.14", 1, "q10:"),
];

/// The anchor of all tests (3).
const ANCHOR: &str = "Trust Anchor Root Certificate";

/// What a test says.
#[derive(Debug, Default)]
struct Test {
    /// `4.8.1`
    number: String,
    title: String,
    /// `Good CA Cert`, `Good CA CRL`, `Valid Certificate Path Test1 EE`
    objects: Vec<String>,
    /// Its numbered inputs, each with its result.
    inputs: Vec<String>,
    procedure: String,
    result: String,
}

/// The inputs of a run that are not those of clause 3.
#[derive(Debug, Default, PartialEq)]
struct Settings {
    /// The numbers of the policies of `initial-policy-set`: none for any-policy.
    policies: Option<Vec<u32>>,
    needs_policy: bool,
    inhibits_mapping: bool,
    inhibits_any_policy: bool,
}

/// Words in one line, without the breaks of words at the end of lines: `user-constrained-` and `policy-set`.
fn words(own: &str) -> String {
    let joined = own.replace('\u{fffd}', " ").split_whitespace().collect::<Vec<_>>().join(" ");
    let mut out = String::new();
    let mut rest = joined.as_str();
    while let Some(at) = rest.find("- ") {
        let is_break = rest[..at].ends_with(|c: char| c.is_ascii_alphanumeric());
        out.push_str(&rest[..=at]);
        if !is_break {
            out.push(' ');
        }
        rest = &rest[at + 2..];
    }
    out + rest
}

impl Test {
    fn read(section: &Section) -> Result<Test> {
        let mut test = Test { number: section.name.clone(), title: section.title.clone(), ..Test::default() };
        // What stands on the next page is a block of its own.
        let mut is_result = false;
        for block in &section.blocks {
            let text = words(&block.text());
            if let Some(own) = text.strip_prefix("• ") {
                test.objects.extend(own.split(',').map(|own| own.trim().to_string()));
                is_result = false;
            } else if let Some(own) = text.strip_prefix("Procedure:") {
                test.procedure = own.trim().to_string();
            } else if let Some(own) = text.strip_prefix("Expected Result:") {
                test.result = own.trim().to_string();
                is_result = true;
            } else if text.starts_with("Certification Path:") {
                is_result = false;
            } else if is_result {
                test.result = words(&format!("{} {text}", test.result));
            } else if let Some((number, own)) = text.split_once(". ")
                && number.bytes().all(|b| b.is_ascii_digit())
            {
                ensure!(number.parse() == Ok(test.inputs.len() + 1), "input {number} of {}", test.number);
                test.inputs.push(own.to_string());
            }
        }
        let is_whole = !test.objects.is_empty() && !test.procedure.is_empty() && !test.result.is_empty();
        ensure!(is_whole, "{} is not read whole", test.number);
        Ok(test)
    }

    /// The runs, each with its inputs and what it says of the result.
    fn runs(&self) -> Result<Vec<(Settings, bool)>> {
        let mut runs = Vec::new();
        for own in &self.inputs {
            let settings = Settings::read(own)?;
            runs.push((settings, says(own).with_context(|| format!("{}: `{own}`", self.number))?));
        }
        if runs.is_empty() {
            // One test is to be run with a policy that has to be there "if possible" (4.8.20).
            let needs_policy =
                self.procedure.contains("be run with the initial-explicit-policy indicator set");
            ensure!(self.procedure.contains("default settings"), "{}: `{}`", self.number, self.procedure);
            let settings = Settings { needs_policy, ..Settings::default() };
            let is_good = self.concludes(&settings)?;
            runs.push((settings, is_good));
        }
        for (_, is_good) in runs.iter().filter(|_| self.inputs.is_empty()) {
            let titled = self
                .title
                .starts_with("Valid")
                .then_some(true)
                .or(self.title.starts_with("Invalid").then_some(false));
            ensure!(
                titled.is_none_or(|own| own == *is_good),
                "{} {} says something else in its result",
                self.number,
                self.title
            );
        }
        Ok(runs)
    }

    /// What the paragraph of the result says for these inputs, sentence by sentence: one with a condition counts where that holds, and otherwise what it says for the other case.
    fn concludes(&self, settings: &Settings) -> Result<bool> {
        let mut found = Vec::new();
        for sentence in self.result.split(". ") {
            let (condition, then) = match sentence.strip_prefix("If ") {
                Some(own) => match own.split_once(", then ").or_else(|| own.split_once(" then ")) {
                    Some((condition, then)) => (Some(condition), then),
                    None => continue,
                },
                None => (None, sentence),
            };
            let (yes, no) = then.split_once(", otherwise ").map_or((then, ""), |(yes, no)| (yes, no));
            if says(yes).or(says(no)).is_none() {
                continue;
            }
            let part = match condition {
                Some(condition) => {
                    if settings.has(condition).with_context(|| format!("{}: `{condition}`", self.number))? {
                        yes
                    } else {
                        no
                    }
                }
                None => yes,
            };
            found.extend(says(part));
        }
        ensure!(
            !found.is_empty() && found.iter().all(|own| own == &found[0]),
            "{}: `{}` says nothing, or two things",
            self.number,
            self.result
        );
        Ok(found[0])
    }

    /// The authorities-constrained-policy-set: that of the sentence that has it, or that of the tests that have nothing to do with policies, where "each certificate in the path asserts the certificate policy
    /// 2.16.840.1.101.3.2.1.48.1" (3).
    fn authorities(&self) -> Option<Vec<String>> {
        let after = |start: &str| self.result.find(start).map(|at| &self.result[at + start.len()..]);
        if let Some(own) = after("authorities-constrained-policy-set will be {") {
            return Some(
                numbers(&own[..own.find('}')?]).iter().map(|own| format!("{POLICY}{own}")).collect(),
            );
        }
        if after("authorities-constrained-policy-set will be any-policy").is_some() {
            return Some(vec![ANY_POLICY.to_string()]);
        }
        let is_empty = after("authorities-constrained-policy-set and ")
            .is_some_and(|own| own.contains("policy-set will be empty"));
        let clause: u32 = self.number.split('.').nth(1)?.parse().ok()?;
        match clause {
            _ if is_empty => Some(Vec::new()),
            8..=12 => None,
            _ => Some(vec![format!("{POLICY}1")]),
        }
    }
}

/// The numbers of the policies that words name.
fn numbers(words: &str) -> Vec<u32> {
    words.split("NIST-test-policy-").skip(1).filter_map(|own| own[..1].parse().ok()).collect()
}

/// Whether words say that a path is good, or that it isn't.
fn says(words: &str) -> Option<bool> {
    let has = |own: &[&str]| own.iter().any(|own| words.contains(own));
    // "The path not should validate successfully" stands in three tests.
    if has(&["should not validate successfully", "not should validate successfully", "should be rejected"]) {
        return Some(false);
    }
    has(&["should validate successfully", "should successfully validate"]).then_some(true)
}

impl Settings {
    /// `default settings, but with initial-explicit-policy set and initial-policy-set = {NIST-test-policy-1}. …`
    fn read(own: &str) -> Result<Settings> {
        let rest = own.strip_prefix("default settings").with_context(|| format!("the inputs `{own}`"))?;
        let mut settings = Settings::default();
        let Some(rest) = rest.strip_prefix(", but with ") else { return Ok(settings) };
        let rest = rest.split(". ").next().unwrap_or(rest);
        for one in rest.split(" and ") {
            match one.trim() {
                "initial-explicit-policy set" => settings.needs_policy = true,
                "initial-policy-mapping-inhibit set" => settings.inhibits_mapping = true,
                "initial-inhibit-any-policy set" => settings.inhibits_any_policy = true,
                other => {
                    let own = other
                        .strip_prefix("initial-policy-set = ")
                        .with_context(|| format!("the inputs `{own}`"))?;
                    settings.policies = Some(numbers(own));
                }
            }
        }
        Ok(settings)
    }

    /// Whether a condition of the texts holds for these inputs, and for an application that knows every extension.
    fn has(&self, condition: &str) -> Result<bool> {
        let wants = |own: &str| {
            self.policies.as_ref().is_none_or(|all| numbers(own).iter().any(|one| all.contains(one)))
        };
        Ok(match condition {
            "the application can process the policyConstraints extension" => true,
            "the application can not process the policyConstraints extension" => false,
            own if own.starts_with("the initial-policy-set is any-policy or otherwise includes ") => {
                wants(own)
            }
            own if own.starts_with("the initial-policy-set does not include ") => !wants(own),
            // That a policy is needed, and that none of some is among those that are wanted.
            own if own.starts_with("the initial-explicit-policy indicator ")
                && own.contains(" does not include ") =>
            {
                self.needs_policy && !wants(own)
            }
            // The tests that say this have the policy of the sentence before in both sets.
            own if own.starts_with("the user-constrained-policy-set ")
                && own.contains(" empty ")
                && self.policies.is_none() =>
            {
                false
            }
            other => bail!("nobody has said what `{other}` is"),
        })
    }

    /// The user-constrained-policy-set: what the authorities allow of what the user wants.
    fn of(&self, authorities: &[String]) -> BTreeSet<String> {
        let wanted = self
            .policies
            .as_ref()
            .map(|all| all.iter().map(|own| format!("{POLICY}{own}")).collect::<BTreeSet<_>>());
        match wanted {
            None => authorities.iter().cloned().collect(),
            Some(wanted) if authorities.iter().any(|own| own == ANY_POLICY) => wanted,
            Some(wanted) => authorities.iter().filter(|own| wanted.contains(*own)).cloned().collect(),
        }
    }
}

/// The file of an object, `certs/GoodCACert.crt` or `crls/GoodCACRL.crl`: its name without what is no letter or digit.
fn file(name: &str) -> String {
    let bare: String = name.chars().filter(char::is_ascii_alphanumeric).collect();
    // Two lists have a number behind the word.
    let is_list = bare.trim_end_matches(|c: char| c.is_ascii_digit()).ends_with("CRL");
    if is_list { format!("crls/{bare}.crl") } else { format!("certs/{bare}.crt") }
}

/// The files of the suite below `data/`, each with its path there.
struct Data(Vec<(String, std::path::PathBuf)>);

impl Data {
    fn read(&self, object: &str) -> Result<String> {
        let wanted = file(object);
        let found: Vec<_> =
            self.0.iter().filter(|(name, _)| name.eq_ignore_ascii_case(&format!("data/{wanted}"))).collect();
        let [(_, path)] = found[..] else { bail!("{} files are `{object}`", found.len()) };
        Ok(std::fs::read(path)?.iter().map(|b| format!("{b:02x}")).collect())
    }
}

/// The tests of clause 4.
fn tests(inputs: &Inputs) -> Result<&'static [Test]> {
    // Its PDF is asked for twice, and read once.
    static READ: OnceLock<Vec<Test>> = OnceLock::new();
    if let Some(own) = READ.get() {
        return Ok(own);
    }
    let of = |name| inputs.directory(name);
    let names = Names::read(of(GLYPHS)?, of(METRICS)?, of(ENCODINGS)?)?;
    let document = Document::read(std::fs::read(of("pkits")?.join("PKITS.pdf"))?, &names)?;
    let is_test = |own: &&Section| own.name.starts_with("4.") && own.name.split('.').count() == 3;
    let own = document.sections.iter().filter(is_test).map(Test::read).collect::<Result<Vec<_>>>()?;
    Ok(READ.get_or_init(|| own))
}

fn data(root: &Path) -> Result<Data> {
    Ok(Data(files::below(root)?))
}

/// The cases: a test with a list of inputs has one for each.
pub fn cases(inputs: &Inputs) -> Result<Vec<Case>> {
    let data = data(inputs.directory("pkits")?)?;
    let mut cases = Vec::new();
    for test in tests(inputs)? {
        let (last, before) = test.objects.split_last().context("no objects")?;
        ensure!(
            before.first().is_some_and(|own| own == ANCHOR),
            "{} begins with another anchor",
            test.number
        );
        let read = |is_list: bool| {
            before[1..]
                .iter()
                .filter(|own| file(own).starts_with("crls/") == is_list)
                .map(|own| data.read(own))
                .collect::<Result<Vec<_>>>()
        };
        let runs = test.runs()?;
        for (at, (settings, is_good)) in runs.iter().enumerate() {
            let id = if runs.len() == 1 {
                format!("pkits/{}", test.number)
            } else {
                format!("pkits/{}/{}", test.number, at + 1)
            };
            let mut request = json!({
                "op": "certificate path",
                "certificate": data.read(last)?,
                "anchors": [data.read(ANCHOR)?],
                "others": read(false)?,
                "lists": read(true)?,
                "deltas": true,
                "now": NOW,
                "needs a policy": settings.needs_policy,
                "inhibits mapping": settings.inhibits_mapping,
                "inhibits any policy": settings.inhibits_any_policy,
            });
            if let Some(all) = &settings.policies {
                request["policies"] = all.iter().map(|own| format!("{POLICY}{own}")).collect();
            }
            let mut expected = if *is_good { json!({ "path": true }) } else { no_result() };
            if let Some(own) = test.authorities().filter(|_| *is_good) {
                expected["policies"] = settings.of(&own).into_iter().collect();
            }
            if let Some((_, _, notice)) =
                NOTICES.iter().find(|(own, input, _)| *own == test.number && *input == at + 1)
            {
                expected["notice"] = json!(notice);
            }
            cases.push(Case { id, request, expected });
        }
    }
    ensure!(cases.len() == RUNS, "{} runs of PKITS, and {RUNS} are expected", cases.len());
    Ok(cases)
}

/// Whether a file is a signed message.
fn is_message(name: &str) -> bool {
    name.starts_with("data/smime/") && name.ends_with(".eml")
}

/// The signed messages, one for the certificate of each test, and each a second time with another content, which its signature isn't for. Whether the certificate is good is asked by the other cases.
pub fn messages(inputs: &Inputs) -> Result<Vec<Case>> {
    let mut cases = Vec::new();
    for (name, path) in files::below(inputs.directory("pkits")?)?.iter().filter(|(name, _)| is_message(name))
    {
        let (content, message) = cms::signed_parts(&std::fs::read_to_string(path)?)?;
        let name = name.trim_start_matches("data/smime/").trim_end_matches(".eml");
        let serial = cms::signer(&message).with_context(|| format!("the signer of {name}"))?;
        let right = json!({ "signatures": [{ "signer": { "serial": serial }, "valid": true }] });
        for (id, content, expected) in [
            (format!("pkits/smime/{name}"), content.clone(), right.clone()),
            (format!("pkits/smime/{name}/changed"), format!("{content} "), another(right)),
        ] {
            let content: String = content.bytes().map(|octet| format!("{octet:02x}")).collect();
            let request = json!({ "op": "cms verify", "message": message, "content": content, "only": ["signer", "valid"] });
            cases.push(Case { id, request, expected });
        }
    }
    ensure!(cases.len() == 2 * MESSAGES, "{} messages of PKITS", cases.len() / 2);
    Ok(cases)
}

/// What is right of an answer that has a path: its policies and its notice, where the test says them.
pub fn wrong(expected: &Value, answer: &Value) -> Option<String> {
    let texts = |own: &Value| {
        own.as_array()
            .map(|all| all.iter().filter_map(Value::as_str).map(str::to_string).collect::<BTreeSet<_>>())
    };
    if let Some(wanted) = texts(&expected["policies"])
        && texts(&answer["policies"]) != Some(wanted)
    {
        return Some("other policies hold".to_string());
    }
    if let Some(wanted) = expected["notice"].as_str() {
        let notices = texts(&answer["notices"]).unwrap_or_default();
        if notices.len() != 1 || !notices.iter().all(|own| own.starts_with(wanted)) {
            return Some("another notice is to be shown".to_string());
        }
    }
    None
}

/// The files that no test names, each with why.
pub fn left_out(inputs: &Inputs) -> Result<Vec<(String, Cause)>> {
    let named: BTreeSet<String> = tests(inputs)?
        .iter()
        .flat_map(|own| &own.objects)
        .map(|own| format!("data/{}", file(own)).to_ascii_lowercase())
        .collect();
    let why = |name: &str| match name {
        "PKITS.pdf" => None,
        _ if named.contains(&name.to_ascii_lowercase()) => None,
        _ if name.starts_with("data/certpairs/") => {
            Some(("it has certificates of `certs/` as a directory keeps them", Some(NO_TEST)))
        }
        _ if name.starts_with("data/pkcs12/") => {
            Some(("the key of a certificate of `certs/`, for whoever makes messages", Some(NO_TEST)))
        }
        _ if is_message(name) => None,
        _ if name.starts_with("data/certs/") || name.starts_with("data/crls/") => {
            Some(("no test of clause 4 names it", Some(NO_TEST)))
        }
        _ => Some(("it says how a directory gets the files", Some(NO_TEST))),
    };
    let all = files::below(inputs.directory("pkits")?)?;
    Ok(all
        .into_iter()
        .filter_map(|(name, _)| why(&name).map(|(why, by)| (name, Cause::left_out(why, by))))
        .collect())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn test(title: &str, inputs: &[&str], result: &str) -> Test {
        Test {
            number: "4.8.1".into(),
            title: title.into(),
            inputs: inputs.iter().map(|own| own.to_string()).collect(),
            procedure: "Validate it using the default settings.".into(),
            result: result.into(),
            ..Test::default()
        }
    }

    /// spec 063 FR4, FR6: what a test of PKITS says for its inputs, also where that depends on what the application can do and on the policies that are asked for.
    #[test]
    fn results_are_read() {
        let runs = |own: &Test| {
            own.runs().map(|own| own.into_iter().map(|(_, is_good)| is_good).collect::<Vec<_>>())
        };
        assert_eq!(
            runs(&test(
                "Invalid Test1",
                &[],
                "The path not should validate successfully since it was revoked."
            ))
            .unwrap(),
            [false]
        );
        assert!(runs(&test("Valid Test1", &[], "The path should not validate successfully.")).is_err());
        let both = "If the application can process the policyConstraints extension, then the path should be rejected, otherwise it should validate successfully.";
        assert_eq!(runs(&test("Test1", &[], both)).unwrap(), [false]);
        let policy = "The authorities-constrained-policy-set will be {NIST-test-policy-1}. If the initial-policy-set does not include NIST-test-policy-1 (and more), then the path should be rejected, otherwise it should validate successfully.";
        assert_eq!(runs(&test("Test1", &[], policy)).unwrap(), [true]);
        assert!(
            runs(&test("Test1", &[], "If the moon is full, then the path should validate successfully."))
                .is_err()
        );
        let listed = [
            "default settings. The path should validate successfully.",
            "default settings, but with initial-explicit-policy set and initial-policy-set = {NIST-test-policy-2}. The path should not validate successfully.",
        ];
        let own = test("Test1", &listed, policy);
        assert_eq!(runs(&own).unwrap(), [true, false]);
        assert_eq!(
            own.runs().unwrap()[1].0,
            Settings { policies: Some(vec![2]), needs_policy: true, ..Settings::default() }
        );
        assert_eq!(own.authorities(), Some(vec![format!("{POLICY}1")]));
    }

    /// spec 063 FR6: words that a line breaks, and the names of files.
    #[test]
    fn words_and_files_are_read() {
        assert_eq!(
            words("the initial-explicit-\npolicy \u{fffd} is - as said -\nset"),
            "the initial-explicit-policy is - as said - set"
        );
        assert_eq!(file("Basic Self-Issued Old Key CA CRL"), "crls/BasicSelfIssuedOldKeyCACRL.crl");
        assert_eq!(file("onlySomeReasons CA2 CRL1"), "crls/onlySomeReasonsCA2CRL1.crl");
        assert_eq!(file("Valid IDP with indirectCRL Test22 EE"), "certs/ValidIDPwithindirectCRLTest22EE.crt");
    }
}
