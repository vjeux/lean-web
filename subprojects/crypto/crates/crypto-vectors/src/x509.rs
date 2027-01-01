//! Certificates and the paths to them: C2SP's x509-limbo and NIST's PKITS (spec 063 FR4, FR10 to FR12). Each says of a certificate, with anchors and other certificates beside it, whether there is a path.

use anyhow::Result;
use conformance::{Case, Cause, Inputs, Suite, Verdict};
use serde_json::Value;

use crate::judge::{judge, no_result};
use crate::landing;
use crate::{limbo, ocsp, pkcs12, pkits};

pub struct X509;

impl Suite for X509 {
    fn name(&self) -> &str {
        "x509"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let mut cases = limbo::cases(inputs)?;
        cases.extend(pkits::cases(inputs)?);
        cases.extend(pkits::messages(inputs)?);
        cases.extend(ocsp::cases(inputs)?);
        cases.extend(pkcs12::cases(inputs)?);
        Ok(cases)
    }

    fn of_a_landing<'a>(&self, cases: Vec<&'a Case>) -> Vec<&'a Case> {
        landing::some(cases)
    }

    fn judge(&self, case: &Case, answer: &Value) -> Verdict {
        if case.request["op"] != "certificate path" {
            return judge(&case.expected, answer);
        }
        match (case.expected == no_result(), answer.get("error").and_then(Value::as_str)) {
            (true, Some(_)) => Verdict::pass(),
            (true, None) => Verdict::fail("there is a path, and there should be none"),
            (false, Some(why)) => Verdict::fail(format!("there is no path: {why}")),
            (false, None) if answer.get("path").is_none() => Verdict::fail("no `path`"),
            (false, None) => pkits::wrong(&case.expected, answer).map_or(Verdict::pass(), Verdict::fail),
        }
    }

    fn left_out(&self, inputs: &Inputs) -> Result<Vec<(String, Cause)>> {
        let mut all = limbo::left_out(inputs)?;
        all.extend(pkits::left_out(inputs)?);
        all.extend(ocsp::left_out(inputs)?);
        Ok(all)
    }
}
