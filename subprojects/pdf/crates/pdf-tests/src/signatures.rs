//! `pdf/signatures`: signatures that are made and then verified, which takes Lean's interpreter too long while it builds: `Pdf.Run.VerifierTest` has the tests by name, and the compiled program says
//! whether each holds (spec 003 FR2; spec 004 FR10).

use anyhow::Result;
use conformance::{Case, Inputs, Suite, Verdict};
use serde_json::{Value, json};

/// spec 070 FR16: each format of a signature with one thing in it otherwise, certificates at a time, and documents that are signed, stamped and changed.
const HELD: &[&str] = &["formats_of_signatures", "certificates_at_their_time", "signed_documents"];

pub struct Signatures;

impl Suite for Signatures {
    fn name(&self) -> &str {
        "signatures"
    }

    /// Each test, and whether these are all that the program has.
    fn cases(&self, _: &Inputs) -> Result<Vec<Case>> {
        let of = |name: &&str| Case {
            id: name.to_string(),
            request: json!({ "held": name }),
            expected: json!({ "holds": true }),
        };
        let all = Case {
            id: "all".into(),
            request: json!({ "held": Value::Null }),
            expected: json!({ "names": HELD }),
        };
        Ok(HELD.iter().map(of).chain([all]).collect())
    }

    fn judge(&self, case: &Case, answer: &Value) -> Verdict {
        match *answer == case.expected {
            true => Verdict::pass(),
            false if answer.get("holds").is_some() => Verdict::fail("it does not hold"),
            false => Verdict::fail("the program has other tests than these"),
        }
    }
}
