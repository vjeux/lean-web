//! Which row of `docs/disagreements.md` says why a browser answers a call otherwise than our page, by how the two answers differ, by the method, and by what the call is about. A row covers nothing but what it says, so
//! that whatever else is different is found.

use serde_json::{Value, json};

use crate::calls::{Call, Program};

/// How two answers differ.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Shape<'a> {
    /// Ours has an error of the device, and the browser's is the same without it.
    OurError,
    /// The other way round.
    TheirError,
    /// Both have one, of two classes.
    OtherError(&'a str, &'a str),
    /// Both give a text, and not the same one.
    OtherText(&'a str, &'a str),
    /// Ours is an exception of this name, and the browser gives something, maybe with an error of the device.
    WeThrow(&'a str, bool),
    /// The browser's is an exception, and ours is none.
    TheyThrow(&'a str),
    /// Both throw, and not the same.
    BothThrow(&'a str, &'a str),
    Other,
}

impl Shape<'_> {
    fn of<'a>(ours: &'a Value, theirs: &'a Value) -> Shape<'a> {
        let (throws, error) =
            (|one: &'a Value| one["throws"].as_str(), |one: &'a Value| one["error"].as_str());
        let is_same = ours["gives"] == theirs["gives"] && ours["throws"] == theirs["throws"];
        match (error(ours), error(theirs)) {
            (Some(_), None) if is_same => Shape::OurError,
            (None, Some(_)) if is_same => Shape::TheirError,
            (Some(one), Some(other)) if is_same => Shape::OtherError(one, other),
            (_, their_error) => match (throws(ours), throws(theirs)) {
                (Some(name), None) => Shape::WeThrow(name, their_error.is_some()),
                (None, Some(name)) => Shape::TheyThrow(name),
                (Some(one), Some(other)) if one != other => Shape::BothThrow(one, other),
                _ => match (ours["gives"].as_str(), theirs["gives"].as_str()) {
                    (Some(one), Some(other)) if ours["error"] == theirs["error"] => {
                        Shape::OtherText(one, other)
                    }
                    _ => Shape::Other,
                },
            },
        }
    }
}

/// A call of a program, with what a browser has said of those before it.
pub struct Before<'a> {
    pub program: &'a Program,
    pub theirs: &'a [Value],
    /// The place of the call.
    pub at: usize,
}

/// The objects that a value names.
fn named(value: &Value) -> Vec<&str> {
    match value {
        Value::Object(own) => match own.get("$").and_then(Value::as_str) {
            Some(name) => vec![name],
            None => own.values().flat_map(named).collect(),
        },
        Value::Array(all) => all.iter().flat_map(named).collect(),
        _ => vec![],
    }
}

impl<'a> Before<'a> {
    fn earlier(&self) -> &'a [Call] {
        &self.program.calls[..self.at]
    }

    /// The call that gave something its name, with what the browser said of it.
    fn maker(&self, name: &str) -> Option<(&'a Call, &'a Value)> {
        let i = self.earlier().iter().rposition(|call| call.0 == name)?;
        Some((&self.program.calls[i], self.theirs.get(i)?))
    }

    fn is_made_by(&self, name: &str, method: &str) -> bool {
        self.maker(name).is_some_and(|(call, _)| call.2 == method)
    }

    fn calls_on(&self, name: &str) -> impl Iterator<Item = &'a Call> {
        self.earlier().iter().filter(move |call| call.1 == name)
    }

    /// Whether something of this kind was destroyed before.
    fn is_gone(&self, name: &str, method: &str) -> bool {
        let destroys = |Call(_, _, method, given): &Call| {
            method == "destroy" || method == "#mapping" && given.get(1).is_some_and(|then| then == "destroy")
        };
        self.is_made_by(name, method) && self.calls_on(name).any(destroys)
    }

    /// What the commands of an encoder use, with what its passes do.
    fn used_by(&self, encoder: &str) -> Vec<&'a str> {
        let passes =
            self.calls_on(encoder).filter(|call| call.2.starts_with("begin")).map(|call| call.0.as_str());
        let all = passes.chain(std::iter::once(encoder)).collect::<Vec<_>>();
        let calls = all.into_iter().flat_map(|name| self.calls_on(name).collect::<Vec<_>>());
        calls.flat_map(|call| call.3.iter().flat_map(named)).collect()
    }

    /// What the commands use that are submitted.
    fn submitted(&self, given: &[Value]) -> Vec<&'a str> {
        let makers = given.iter().flat_map(named).filter_map(|name| self.maker(name));
        makers.flat_map(|(call, _)| self.used_by(&call.1)).collect()
    }
}

/// Whether some text stands in a value, as a string or as the name of a member.
fn has_one_of(given: &[Value], texts: &[&str]) -> bool {
    let all = Value::from(given).to_string();
    texts.iter().any(|text| all.contains(&format!("\"{text}\"")))
}

/// Every list of numbers in a value. One that JSON has not, as −0, stands there as `{"#": "-0"}`.
fn lists_of_numbers(value: &Value) -> Vec<&Vec<Value>> {
    let is_number = |one: &Value| one.is_number() || one.is_string() || one.get("#").is_some();
    match value {
        Value::Array(all) if all.iter().all(is_number) => vec![all],
        Value::Array(all) => all.iter().flat_map(lists_of_numbers).collect(),
        Value::Object(own) => own.values().flat_map(lists_of_numbers).collect(),
        _ => vec![],
    }
}

/// The digits of texels without the sign of a zero, which an implementation may ignore (WGSL §15.7.2): of a format whose channels are numbers of `f16` or `f32`.
pub fn without_signs_of_zeros(before: &Before<'_>, answer: &Value) -> Option<String> {
    let Call(_, on, method, _) = &before.program.calls[before.at];
    let (call, _) = before.maker(on).filter(|_| method == "#texels")?;
    let format = first(&call.3, "format")?.as_str()?;
    let zero = match format {
        _ if format.ends_with("16float") => "0080",
        _ if format.ends_with("32float") => "00000080",
        _ => return None,
    };
    let digits: Vec<char> = answer["gives"].as_str()?.chars().collect();
    let channels = digits.chunks(zero.len()).map(|own| own.iter().collect::<String>());
    Some(channels.map(|own| if own == zero { own.replace('8', "0") } else { own }).collect())
}

/// The name of the row for a program that ends a browser. Firefox does at `finish()` where a pass resolves into a texture of three dimensions, or where a texture with a depth or a stencil stands behind its first color.
pub fn ending(browser: &str, program: &Program) -> Option<&'static str> {
    // What the texture of a view says of itself, or what the view says instead.
    let says = |view: &Value, member: &str, is_it: &dyn Fn(&str) -> bool| {
        let maker = program.calls.iter().rfind(|call| view["$"] == call.0.as_str());
        let texture = maker
            .filter(|call| call.2 == "createView")
            .and_then(|view| program.calls.iter().rfind(|call| call.0 == view.1));
        let all = [maker, texture].into_iter().flatten();
        all.filter_map(|call| first(&call.3, member)?.as_str()).any(is_it)
    };
    let passes = program.calls.iter().filter(|call| call.2 == "beginRenderPass");
    let colors: Vec<&Vec<Value>> =
        passes.filter_map(|call| first(&call.3, "colorAttachments")?.as_array()).collect();
    let resolves_into_three = colors
        .iter()
        .any(|all| all.iter().any(|one| says(&one["resolveTarget"], "dimension", &|own| own == "3d")));
    let is_of_depth = |own: &str| own.starts_with("depth") || own.starts_with("stencil");
    let has_one_behind =
        colors.iter().any(|all| all.iter().skip(1).any(|one| says(&one["view"], "format", &is_of_depth)));
    let finishes = program.calls.iter().any(|call| call.2 == "finish");
    match browser == "firefox" && finishes {
        true if resolves_into_three => Some("resolving-into-three-dimensions"),
        true if has_one_behind => Some("depths-behind-the-first-color"),
        _ => None,
    }
}

/// Whether what a program draws is for each browser to choose: an indexed or an indirect draw can ask for vertices beyond the part of a buffer that it gets, and WGSL's “invalid memory reference” allows several
/// values for them, those that are there among them (§23.2.2).
pub fn is_open(program: &Program) -> bool {
    let has = |what: &dyn Fn(&Call) -> bool| program.calls.iter().any(what);
    has(&|call| {
        call.2 == "setVertexBuffer"
            && call.3.get(2..).is_some_and(|more| more.iter().any(|one| one.is_number()))
    }) && has(&|call| ["drawIndexed", "drawIndirect", "drawIndexedIndirect"].contains(&call.2.as_str()))
}

/// The name of the row, without `webgpu-calls/`, where one covers the difference.
pub fn row(browser: &str, before: &Before<'_>, ours: &Value, theirs: &Value) -> Option<&'static str> {
    let Call(_, on, method, given) = &before.program.calls[before.at];
    let shape = Shape::of(ours, theirs);
    match browser {
        "chromium" => of_chromium(before, shape, (on, method, given)),
        _ if method == "finish" && is_the_label_alone(ours, theirs) => Some("labels-of-bundles"),
        _ => of_firefox(before, shape, (on, method, given)),
    }
}

/// Whether the two differ in nothing but the label, which the browser's has not.
fn is_the_label_alone(ours: &Value, theirs: &Value) -> bool {
    let mut without = ours.clone();
    without["gives"]["label"] = json!("");
    without == *theirs
}

fn first<'a>(given: &'a [Value], member: &str) -> Option<&'a Value> {
    given.first()?.get(member)
}

const TWO_SOURCES: [&str; 4] = ["src1", "one-minus-src1", "src1-alpha", "one-minus-src1-alpha"];

fn of_chromium(
    before: &Before<'_>,
    shape: Shape<'_>,
    (on, method, given): (&str, &str, &[Value]),
) -> Option<&'static str> {
    let is_of_a_pass = before.maker(on).is_some_and(|(call, _)| call.2.starts_with("begin"));
    let has_ended = before.calls_on(on).any(|call| call.2 == "end");
    match (shape, method) {
        (Shape::OurError, "end") if is_of_a_pass && !has_ended => Some("end-of-a-second-pass"),
        (Shape::OurError, _) if is_of_a_pass && has_ended && method != "end" => {
            Some("calls-on-an-ended-pass")
        }
        (Shape::OurError, "#mapping") if given.get(1).is_some_and(|then| then == "mapAsync") => {
            Some("second-request-to-map")
        }
        (Shape::OurError, "createBuffer") if first(given, "usage")?.as_u64()? & 0x400 != 0 => {
            Some("usages-of-chromium")
        }
        (Shape::OtherText(one, other), "#mapping")
            if one.replace("OperationError", "AbortError") == other =>
        {
            Some("requests-to-map-what-is-mapped")
        }
        (Shape::TheirError, "writeTexture" | "finish") if before.has_a_greatest_stride(on, given) => {
            Some("greatest-strides")
        }
        (Shape::OurError | Shape::TheirError, "createSampler")
            if first(given, "maxAnisotropy")
                .and_then(Value::as_f64)
                .is_some_and(|own| own.fract() != 0.0) =>
        {
            Some("anisotropies-with-a-fraction")
        }
        (Shape::TheyThrow("TypeError"), "getBindGroupLayout") => Some("groups-before-the-first"),
        (Shape::OurError, "createRenderPipeline")
        | (Shape::WeThrow("GPUPipelineError", _), "createRenderPipelineAsync")
            if has_no_target(given) =>
        {
            Some("targets-of-null")
        }
        (Shape::TheirError, "createRenderBundleEncoder")
            if first(given, "sampleCount").is_some_and(|count| ![json!(1), json!(4)].contains(count)) =>
        {
            Some("bundles-of-two-samples")
        }
        (Shape::TheyThrow("TypeError") | Shape::BothThrow("GPUPipelineError", "TypeError"), _)
            if method.starts_with("createRenderPipeline") && has_one_of(given, &TWO_SOURCES) =>
        {
            Some("blending-with-two-sources")
        }
        _ => None,
    }
}

fn of_firefox(
    before: &Before<'_>,
    shape: Shape<'_>,
    (on, method, given): (&str, &str, &[Value]),
) -> Option<&'static str> {
    let maker = before.maker(on);
    let is_of_a_pass = maker.is_some_and(|(call, _)| call.2.starts_with("begin"));
    match (shape, method) {
        (Shape::TheirError, "createQuerySet") if first(given, "count") == Some(&json!(0)) => {
            Some("query-sets-of-none")
        }
        (Shape::TheirError, "createView") if before.is_gone(on, "createTexture") => {
            Some("views-of-a-texture-that-is-gone")
        }
        (Shape::TheirError, "finish" | "executeBundles") if before.has_nulls_behind(on) => {
            Some("nulls-behind-the-last-target")
        }
        (Shape::TheirError, "finish") if before.used_with(on, "constant") => {
            Some("blend-constants-that-nobody-set")
        }
        (Shape::TheirError, _)
            if maker.is_some_and(|(call, said)| {
                call.2 == "createRenderBundleEncoder" && said.get("error").is_some()
            }) =>
        {
            Some("commands-of-an-invalid-bundle")
        }
        (Shape::WeThrow("RangeError", true), "createBuffer") => Some("sizes-of-mapped-buffers"),
        (Shape::WeThrow("TypeError", _), _) if takes_a_wrong_list(method, given) => Some(match method {
            "beginRenderPass" | "setBlendConstant" => "colors-of-three-numbers",
            _ => "extents-of-four-numbers",
        }),
        (Shape::WeThrow("TypeError", true), "createTexture") => Some("textures-without-their-feature"),
        (Shape::WeThrow("TypeError", false), "createTexture")
            if first(given, "textureBindingViewDimension").is_some() =>
        {
            Some("dimensions-that-nobody-has")
        }
        (Shape::WeThrow("TypeError", true), "createView") => Some("views-without-their-feature"),
        (Shape::WeThrow("TypeError", true), "createRenderPipeline")
        | (Shape::BothThrow("TypeError", "GPUPipelineError"), "createRenderPipelineAsync") => {
            Some("pipelines-without-their-feature")
        }
        (Shape::TheirError, _) if is_of_a_pass && before.calls_on(on).any(|call| call.2 == "end") => {
            Some("calls-behind-a-refused-end")
        }
        (Shape::TheyThrow("TypeError") | Shape::BothThrow("GPUPipelineError", "TypeError"), _)
            if method.starts_with("createRenderPipeline") && has_one_of(given, &["snorm10-10-10-2"]) =>
        {
            Some("vertices-of-ten-bits")
        }
        (Shape::WeThrow("TypeError", true), "createRenderBundleEncoder") => {
            Some("bundles-without-their-feature")
        }
        (Shape::WeThrow("TypeError", true), "createBindGroupLayout") => Some("layouts-without-their-feature"),
        (Shape::TheirError, "createBindGroupLayout") if has_one_of(given, &["externalTexture"]) => {
            Some("layouts-with-an-external-texture")
        }
        (Shape::WeThrow("TypeError", false), "createView") if first(given, "swizzle").is_some() => {
            Some("names-of-swizzles")
        }
        (Shape::OtherError("GPUValidationError", "GPUOutOfMemoryError"), "createTexture") => {
            Some("textures-of-great-size")
        }
        (Shape::OtherError("GPUValidationError", "GPUOutOfMemoryError"), "createBuffer") => {
            Some("buffers-of-great-size")
        }
        (Shape::OurError, "createPipelineLayout") if first(given, "immediateSize").is_some() => {
            Some("immediate-data-of-odd-size")
        }
        (Shape::OurError, "createRenderPipeline") if has_coverage(given) => Some("coverage-without-an-alpha"),
        (Shape::WeThrow("GPUPipelineError", false), "createRenderPipelineAsync") if has_coverage(given) => {
            Some("coverage-without-an-alpha")
        }
        (Shape::WeThrow("TypeError", _), "createPipelineLayout")
            if first(given, "immediateSize").is_some() =>
        {
            Some("immediate-data-of-odd-size")
        }
        (Shape::OurError, "createView") if first(given, "swizzle").is_some() => Some("names-of-swizzles"),
        (Shape::WeThrow("TypeError", _), "beginRenderPass") if first(given, "maxDrawCount").is_some() => {
            Some("more-draws-than-the-most")
        }
        (Shape::OurError, "finish")
            if before.calls_on(on).any(|call| first(&call.3, "maxDrawCount").is_some()) =>
        {
            Some("more-draws-than-the-most")
        }
        (Shape::OurError, "finish")
            if maker.is_some_and(|(call, _)| {
                call.2 == "createRenderBundleEncoder"
                    && ["depthReadOnly", "stencilReadOnly"]
                        .iter()
                        .any(|own| first(&call.3, own) == Some(&json!(true)))
            }) =>
        {
            Some("bundles-that-only-read")
        }
        (Shape::OurError, "submit") => {
            let used = before.submitted(given);
            if used.iter().any(|name| before.is_gone(name, "createQuerySet")) {
                Some("query-sets-that-are-gone")
            } else if used.iter().any(|name| before.is_made_by(name, "createBindGroup")) {
                Some("mapped-buffers-of-unused-groups")
            } else {
                None
            }
        }
        (Shape::OurError, "finish")
            if before.used_by(on).iter().any(|name| before.is_gone(name, "createBuffer")) =>
        {
            Some("ranges-of-a-buffer-that-is-gone")
        }
        (Shape::OurError, "finish")
            if before.used_by(on).iter().any(|name| before.is_gone(name, "createTexture")) =>
        {
            Some("wrong-copies-into-what-is-gone")
        }
        (Shape::OtherText(..), "#texels") if before.earlier().iter().any(|call| call.2 == "#pixel") => {
            Some("colors-divided-by-their-alpha")
        }
        (Shape::OtherText(..), "#texels" | "#bytes") if before.has_a_reference_for_a_bundle() => {
            Some("references-in-bundles")
        }
        (Shape::OurError, "writeBuffer")
            if given.iter().flat_map(named).any(|name| before.is_gone(name, "createBuffer")) =>
        {
            Some("nothing-into-a-buffer-that-is-gone")
        }
        _ => None,
    }
}

/// Whether a pipeline has targets, and each of them is `null`.
fn has_no_target(given: &[Value]) -> bool {
    let targets = first(given, "fragment").and_then(|own| own["targets"].as_array());
    targets.is_some_and(|all| !all.is_empty() && all.iter().all(Value::is_null))
}

/// Whether a pipeline makes its coverage of an alpha.
fn has_coverage(given: &[Value]) -> bool {
    first(given, "multisample").is_some_and(|own| own["alphaToCoverageEnabled"] == true)
}

/// Whether a list has not as many numbers as a color, which has four, or as an extent or a place, which have up to three.
fn takes_a_wrong_list(method: &str, given: &[Value]) -> bool {
    let all: Vec<&Vec<Value>> = given.iter().flat_map(lists_of_numbers).collect();
    match method {
        "beginRenderPass" | "setBlendConstant" => all.iter().any(|list| list.len() != 4),
        "createTexture" | "writeTexture" => all.iter().any(|list| list.len() > 3 || list.is_empty()),
        _ => method.starts_with("copy") && all.iter().any(|list| list.len() > 3 || list.is_empty()),
    }
}

impl Before<'_> {
    /// Whether a write, or a copy of an encoder, has the greatest number for a stride.
    fn has_a_greatest_stride(&self, on: &str, given: &[Value]) -> bool {
        let is_it =
            |one: &Value| ["bytesPerRow", "rowsPerImage"].iter().any(|own| one[own] == json!(u32::MAX));
        given.iter().any(is_it)
            || self.calls_on(on).any(|call| call.2.starts_with("copy") && call.3.iter().any(is_it))
    }

    /// Whether a pass got a stencil reference, and ran a bundle before it had a pipeline of its own.
    fn has_a_reference_for_a_bundle(&self) -> bool {
        self.earlier().iter().enumerate().any(|(i, call)| {
            let on_it =
                |method: &str| self.program.calls[..i].iter().any(|one| one.1 == call.1 && one.2 == method);
            call.2 == "executeBundles" && on_it("setStencilReference") && !on_it("setPipeline")
        })
    }

    /// Whether a pass of an encoder, a bundle or a pipeline that they use has a `null` behind its last target.
    fn has_nulls_behind(&self, encoder: &str) -> bool {
        fn ends_with_null(value: &Value) -> bool {
            match value {
                Value::Array(all) => all.last().is_some_and(Value::is_null) || all.iter().any(ends_with_null),
                Value::Object(own) => own.values().any(ends_with_null),
                _ => false,
            }
        }
        let used = self.used_by(encoder);
        let mut makers = used.iter().filter_map(|name| self.maker(name)).map(|(call, _)| call);
        let mut passes = self.calls_on(encoder).filter(|call| call.2 == "beginRenderPass");
        makers.any(|call| call.3.iter().any(ends_with_null))
            || passes.any(|call| call.3.iter().any(ends_with_null))
    }

    /// Whether a pipeline that the commands of an encoder use was made with this word in its descriptor.
    fn used_with(&self, encoder: &str, word: &str) -> bool {
        let used = self.used_by(encoder);
        let mut makers = used.iter().filter_map(|name| self.maker(name));
        makers.any(|(call, _)| {
            call.2.starts_with("createRenderPipeline")
                && has_one_of(&call.3, &[word, &format!("one-minus-{word}")])
        })
    }
}

#[cfg(test)]
mod tests {
    use std::path::Path;

    use super::*;
    use crate::profiles;

    /// spec 026 FR15, spec 004 FR6: a program of `tests/profiles/webgpu-calls/` is known by the name of its file for the browser that does otherwise, and that difference is known of no other browser. What is no difference has
    /// no row.
    #[test]
    fn each_row_is_found_by_its_own_case() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let read = |lines: &[String]| -> Value { serde_json::from_str(&lines[0]).unwrap() };
        let mut count = 0;
        for (name, given) in profiles::all(&root).unwrap() {
            let (program, ours) = (profiles::program(&given).unwrap(), read(&given.gives["standard"]));
            let at = program.calls.len() - 1;
            // The file has nothing of the calls before the last. One that made something may have had an error.
            let found = |browser: &str, theirs: &Value| -> Vec<&'static str> {
                if theirs.get("ends").is_some() {
                    return ending(browser, &program).into_iter().collect();
                }
                let earlier = [json!({ "gives": {} }), json!({ "gives": {}, "error": "GPUValidationError" })];
                let all = earlier.map(|one| vec![one; at]);
                all.iter()
                    .filter_map(|theirs_| {
                        row(browser, &Before { program: &program, theirs: theirs_, at }, &ours, theirs)
                    })
                    .collect()
            };
            for browser in ["chromium", "firefox"] {
                let theirs = read(&given.gives[browser]);
                let is_other = given.not_yet.iter().any(|one| one == browser);
                assert_eq!(found(browser, &theirs).contains(&name.as_str()), is_other, "{name}, {browser}");
                if is_other && given.not_yet.len() == 1 {
                    let other = if browser == "chromium" { "firefox" } else { "chromium" };
                    assert!(found(other, &theirs).is_empty(), "{name} is known of {other}, too");
                }
                count += usize::from(is_other);
            }
        }
        assert!(count > 30, "{count} rows");
    }
}
