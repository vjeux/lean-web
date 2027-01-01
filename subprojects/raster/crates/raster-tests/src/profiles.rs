//! `raster/skcms-profiles`: the ICC profiles that skcms publishes, each beside a text with all that its own tool prints of it: its tags, its curves and the functions that are nearest to them, its matrices and tables, and what becomes of some colors (spec 065 FR7, FR14).
//! The program answers with the numbers, and the text is printed here from them, in the words of `dump_profile` in skcms's `test_only.c`, and compared line by line.

use std::path::{Path, PathBuf};

use anyhow::{Context as _, Result, ensure};
use conformance::{Case, Inputs, Suite, Verdict};
use serde_json::{Value, json};

pub struct Profiles;

/// What stands beside a profile that skcms's C reads no file of.
const REFUSED: &str = "Unable to parse ICC profile";

impl Suite for Profiles {
    fn name(&self) -> &str {
        "skcms-profiles"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let root = inputs.directory("skcms-profiles")?.join("profiles");
        let mut cases = Vec::new();
        for path in below(&root)? {
            let name = path.strip_prefix(&root)?.display().to_string();
            let Some(id) = name.strip_suffix(".icc") else { continue };
            let text = PathBuf::from(format!("{}.txt", path.display()));
            // One has no text: a file whose table is larger than all that is there. Nobody reads it.
            let expected = match text.exists() {
                true => std::fs::read(&text).with_context(|| format!("reading {}", text.display()))?,
                false => REFUSED.as_bytes().to_vec(),
            };
            cases.push(Case {
                id: id.replace(' ', "_"),
                request: json!({ "skcms": path }),
                // Names of tags that are no characters stand there as the bytes that they are.
                expected: json!(expected.iter().map(|byte| char::from(*byte)).collect::<String>()),
            });
        }
        ensure!(!cases.is_empty(), "no profile in {}", root.display());
        Ok(cases)
    }

    fn judge(&self, case: &Case, answer: &Value) -> Verdict {
        let expected = case.expected.as_str().unwrap_or_default();
        let printed = match print(answer) {
            Ok(printed) => printed.iter().map(|byte| char::from(*byte)).collect::<String>(),
            Err(why) => return Verdict::fail(format!("the answer has not all that is printed: {why:#}")),
        };
        let (ours, theirs): (Vec<&str>, Vec<&str>) = (printed.lines().collect(), expected.lines().collect());
        match ours.iter().zip(&theirs).find(|(ours, theirs)| ours != theirs) {
            Some((ours, theirs)) => {
                Verdict::fail(format!("says `{}`, and not `{}`", short(ours), short(theirs)))
            }
            None if ours.len() != theirs.len() => {
                Verdict::fail(format!("has {} lines, and not {}", ours.len(), theirs.len()))
            }
            None => Verdict::pass(),
        }
    }
}

fn short(line: &str) -> String {
    line.trim().chars().take(120).collect()
}

/// The files below a directory, sorted.
fn below(root: &Path) -> Result<Vec<PathBuf>> {
    let (mut found, mut open) = (Vec::new(), vec![root.to_path_buf()]);
    while let Some(next) = open.pop() {
        for entry in std::fs::read_dir(&next).with_context(|| format!("reading {}", next.display()))? {
            let path = entry?.path();
            if path.is_dir() { open.push(path) } else { found.push(path) }
        }
    }
    found.sort();
    Ok(found)
}

/// The text of `dump_profile`, as bytes.
fn print(answer: &Value) -> Result<Vec<u8>> {
    if answer["read"] == json!(false) {
        return Ok(format!("{REFUSED}\n").into_bytes());
    }
    let mut out = Text::default();
    let size = whole(&answer["size"])?;
    out.line(&format!("{:>20} : 0x{size:08X} : {size}", "Size"));
    for (name, field) in [("Data color space", "space"), ("PCS", "connection")] {
        let value = whole(&answer[field])?;
        out.raw(format!("{name:>20} : 0x{value:08X} : '").as_bytes());
        out.signature(value);
        out.line("'");
    }
    out.line(&format!(
        "{:>20} :            : {}",
        "Input Channel Count",
        answer["inputs"].as_i64().context("no channels")?
    ));
    let tags = list(&answer["tags"])?;
    out.line(&format!("{:>20} : 0x{:08X} : {}", "Tag count", tags.len(), tags.len()));
    out.line("");
    out.line(" Tag    : Type   : Size   : Offset");
    out.line(" ------ : ------ : ------ : --------");
    for tag in tags {
        let numbers: Vec<u64> = list(tag)?.iter().map(whole).collect::<Result<_>>()?;
        let [name, kind, size, offset] = numbers[..] else { anyhow::bail!("a tag has four numbers") };
        out.raw(b" '");
        out.signature(name);
        out.raw(b"' : '");
        out.signature(kind);
        out.line(&format!("' : {size:>6} : {offset}"));
    }
    out.line("");
    if let Some(curves) = answer["curves"].as_array() {
        for (name, curve) in ["rTRC", "gTRC", "bTRC"].iter().zip(curves) {
            out.curve(name, curve)?;
        }
        if answer["areSrgb"] == json!(true) {
            out.line("TRCs ≈ sRGB");
        }
    }
    if !answer["best"].is_null() {
        out.function("Best", &answer["best"])?;
        if answer["inverse"].is_null() {
            out.line("*** could not invert Best ***");
        } else {
            out.function("Inv ", &answer["inverse"])?;
            let errors: Vec<String> =
                list(&answer["errors"])?.iter().map(|x| Ok(general(float(x)?, 6))).collect::<Result<_>>()?;
            out.line(&format!("Best Error: | {} |", errors.join(" ")));
        }
    }
    if let Some(matrix) = answer["matrix"].as_array() {
        out.matrix(" XYZ : | ", "       | ", matrix, 3)?;
        let values: Vec<f32> = matrix.iter().map(float).collect::<Result<_>>()?;
        let white: Vec<f32> = values.chunks(3).map(|row| row[0] + row[1] + row[2]).collect();
        if white.iter().zip([0.964f32, 1.0, 0.825]).any(|(a, b)| (a - b).abs() > 0.01) {
            let white: Vec<String> = white.iter().map(|x| general(*x, 6)).collect();
            out.line(&format!(
                " !!! This does not appear to use a D50 whitepoint, rather [{}]",
                white.join(" ")
            ));
        }
    }
    if !answer["forward"].is_null() {
        out.forward(&answer["forward"])?;
    }
    if !answer["backward"].is_null() {
        out.backward(&answer["backward"])?;
    }
    if let Some(matrix) = answer["chad"].as_array() {
        out.matrix("CHAD : | ", "       | ", matrix, 3)?;
    }
    if let Some(white) = answer["white"].as_array() {
        out.matrix("WTPT : | ", "", white, 3)?;
    }
    if let Some(codes) = answer["codes"].as_array() {
        let codes: Vec<u64> = codes.iter().map(whole).collect::<Result<_>>()?;
        let [primaries, transfer, matrix, range] = codes[..] else { anyhow::bail!("four numbers of H.273") };
        out.line(&format!("CICP : CP: {primaries} TF: {transfer} MC: {matrix} FR: {range}"));
    }
    if let Some(bytes) = answer["gains"].as_array() {
        out.raw(b"HAGC :");
        for (i, byte) in bytes.iter().enumerate() {
            if i % 8 == 0 && i != 0 {
                out.raw(b"\n      ");
            }
            out.raw(
                format!(" 0x{:02x}{}", whole(byte)?, if i + 1 < bytes.len() { "," } else { "" }).as_bytes(),
            );
        }
        out.line("");
    }
    out.colors(answer)?;
    Ok(out.0)
}

/// What is printed so far.
#[derive(Default)]
struct Text(Vec<u8>);

impl Text {
    fn raw(&mut self, bytes: &[u8]) {
        self.0.extend_from_slice(bytes);
    }

    fn line(&mut self, text: &str) {
        self.raw(text.as_bytes());
        self.raw(b"\n");
    }

    /// `signature_to_string`, which ends at a byte that is 0.
    fn signature(&mut self, value: u64) {
        let bytes: Vec<u8> = [24, 16, 8, 0].iter().map(|shift| (value >> shift & 255) as u8).collect();
        self.0.extend(bytes.iter().take_while(|byte| **byte != 0));
    }

    /// `dump_transfer_function`
    fn function(&mut self, name: &str, function: &Value) -> Result<()> {
        let numbers: Vec<String> =
            list(&function["numbers"])?.iter().map(|x| Ok(general(float(x)?, 7))).collect::<Result<_>>()?;
        self.raw(format!("{name:>4} : {}", numbers.join(", ")).as_bytes());
        for (field, name) in [("error", "Max error: "), ("gap", "D-gap: "), ("one", "f(1) = ")] {
            if !function[field].is_null() {
                self.raw(format!(" ({name}{})", general(float(&function[field])?, 6)).as_bytes());
            }
        }
        if let Some(like) = function["like"].as_str() {
            self.raw(format!(" (~{like})").as_bytes());
        }
        self.line("");
        Ok(())
    }

    /// `dump_curve`
    fn curve(&mut self, name: &str, curve: &Value) -> Result<()> {
        if curve["count"].is_null() {
            return self.function(name, curve);
        }
        let srgb = if curve["isSrgb"] == json!(true) { " (~sRGB)" } else { "" };
        self.line(&format!(
            "{name:>4} : {}-bit table with {} entries{srgb}",
            whole(&curve["bits"])?,
            whole(&curve["count"])?
        ));
        if curve["near"].is_null() { Ok(()) } else { self.function("~=", &curve["near"]) }
    }

    /// Curves with the names that a letter and their number give them.
    fn curves(&mut self, letter: char, all: &Value) -> Result<()> {
        list(all)?.iter().enumerate().try_for_each(|(i, curve)| self.curve(&format!("{letter}{i}"), curve))
    }

    fn matrix(&mut self, first: &str, next: &str, numbers: &[Value], columns: usize) -> Result<()> {
        for (i, row) in numbers.chunks(columns).enumerate() {
            let row: Vec<String> = row.iter().map(|x| Ok(shortest(float(x)?))).collect::<Result<_>>()?;
            self.line(&format!("{}{} |", if i == 0 { first } else { next }, row.join(" ")));
        }
        Ok(())
    }

    fn grid(&mut self, tables: &Value) -> Result<()> {
        let grid: Vec<String> =
            list(&tables["grid"])?.iter().map(|n| Ok(whole(n)?.to_string())).collect::<Result<_>>()?;
        self.line(&format!("{:>4} : {} ({} bpp)", "CLUT", grid.join(" x "), whole(&tables["bits"])?));
        Ok(())
    }

    /// The part about `A2B`.
    fn forward(&mut self, tables: &Value) -> Result<()> {
        let (device, middle) = (list(&tables["device"])?.len(), list(&tables["middle"])?.len());
        self.line(&format!(
            " A2B : {}{}\"B\"",
            if device > 0 { "\"A\", CLUT, " } else { "" },
            if middle > 0 { "\"M\", Matrix, " } else { "" }
        ));
        if device > 0 {
            self.line(&format!("{:>4} : {device} inputs", "\"A\""));
            self.curves('A', &tables["device"])?;
            self.grid(tables)?;
        }
        if middle > 0 {
            self.line(&format!("{:>4} : {middle} inputs", "\"M\""));
            self.curves('M', &tables["middle"])?;
            self.matrix("Mtrx : | ", "       | ", list(&tables["matrix"])?, 4)?;
        }
        self.line(&format!("{:>4} : 3 outputs", "\"B\""));
        self.curves('B', &tables["connected"])
    }

    /// The part about `B2A`.
    fn backward(&mut self, tables: &Value) -> Result<()> {
        let (device, middle) = (list(&tables["device"])?.len(), list(&tables["middle"])?.len());
        self.line(&format!(
            " B2A : \"B\"{}{}",
            if middle > 0 { ", Matrix, \"M\"" } else { "" },
            if device > 0 { ", CLUT, \"A\"" } else { "" }
        ));
        self.line(&format!("{:>4} : 3 inputs", "\"B\""));
        self.curves('B', &tables["connected"])?;
        if middle > 0 {
            self.matrix("Mtrx : | ", "       | ", list(&tables["matrix"])?, 4)?;
            self.line(&format!("{:>4} : {middle} inputs", "\"M\""));
            self.curves('M', &tables["middle"])?;
        }
        if device > 0 {
            self.grid(tables)?;
            self.line(&format!("{:>4} : {device} outputs", "\"A\""));
            self.curves('A', &tables["device"])?;
        }
        Ok(())
    }

    /// `dump_transform_to_XYZD50` and `dump_transform_to_sRGBA`
    fn colors(&mut self, answer: &Value) -> Result<()> {
        if let Some(light) = answer["light"].as_array() {
            let light: Vec<f32> = light.iter().map(float).collect::<Result<_>>()?;
            self.raw(
                format!("252 random bytes transformed to {} linear XYZD50 pixels:", light.len() / 3)
                    .as_bytes(),
            );
            for (i, color) in light.chunks(3).enumerate() {
                if i % 4 == 0 {
                    self.raw(b"\n");
                }
                for (k, x) in color.iter().enumerate() {
                    self.raw(format!("{}{}", if k == 0 { "    " } else { " " }, signed(*x)).as_bytes());
                }
            }
            self.line("");
            if let Some(back) = answer["back"].as_array() {
                let back: Vec<u64> = back.iter().map(whole).collect::<Result<_>>()?;
                self.raw(
                    format!(
                        "{} max error transforming back from XYZ:",
                        back.iter().max().copied().unwrap_or(0)
                    )
                    .as_bytes(),
                );
                for (i, error) in back.iter().enumerate() {
                    if i % 21 == 0 {
                        self.raw(b"\n   ");
                    }
                    self.raw(format!(" {error:>3}").as_bytes());
                }
                self.line("");
            }
        } else {
            self.line("We can parse this profile, but not transform it to XYZD50!");
        }
        if let Some(edges) = answer["edges"].as_array() {
            self.line("81 edge-case pixels transformed to sRGB 8888 (unpremul):");
            for row in edges.chunks(9) {
                let row: Vec<String> =
                    row.iter().map(|x| Ok(format!("{:08x}", whole(x)?))).collect::<Result<_>>()?;
                self.line(&format!(
                    "\t{}",
                    row.chunks(3).map(|three| three.join(" ")).collect::<Vec<_>>().join("  ")
                ));
            }
        } else {
            self.line("We can parse this profile, but not transform it to sRGB!");
        }
        if answer["isSrgb"] == json!(true) {
            self.line("This profile ≈ sRGB.");
        }
        Ok(())
    }
}

fn list(value: &Value) -> Result<&[Value]> {
    value.as_array().map(Vec::as_slice).context("a list is missing")
}

fn whole(value: &Value) -> Result<u64> {
    value.as_u64().with_context(|| format!("{value} is no whole number"))
}

/// A number of binary32 by its bits.
fn float(value: &Value) -> Result<f32> {
    Ok(f32::from_bits(u32::try_from(whole(value)?)?))
}

/// What C prints for a number that isn't finite.
fn odd(x: f32) -> Option<String> {
    let name = if x.is_nan() {
        "nan"
    } else if x.is_infinite() {
        "inf"
    } else {
        return None;
    };
    Some(format!("{}{name}", if x.is_sign_negative() { "-" } else { "" }))
}

/// `%.<digits>g`
fn general(x: f32, digits: usize) -> String {
    if let Some(name) = odd(x) {
        return name;
    }
    let x = f64::from(x);
    let scientific = format!("{x:.*e}", digits - 1);
    let (head, power) = scientific.split_once('e').unwrap_or((&scientific, "0"));
    let power: i32 = power.parse().unwrap_or(0);
    let trimmed = |text: &str| match text.contains('.') {
        true => text.trim_end_matches('0').trim_end_matches('.').to_string(),
        false => text.to_string(),
    };
    if power < -4 || power >= digits as i32 {
        return format!("{}e{}{:02}", trimmed(head), if power < 0 { "-" } else { "+" }, power.abs());
    }
    trimmed(&format!("{x:.*}", (digits as i32 - 1 - power).max(0) as usize))
}

/// `% .2f`
fn signed(x: f32) -> String {
    let text = odd(x).unwrap_or_else(|| format!("{:.2}", f64::from(x)));
    if text.starts_with('-') { text } else { format!(" {text}") }
}

/// `print_shortest_float`: with as few digits behind the point as give the number back, one more, and without the last one again.
fn shortest(x: f32) -> String {
    let back = |digits: &usize| format!("{:.*}", *digits, f64::from(x)).parse::<f32>().is_ok_and(|y| y == x);
    let digits = (0..12).find(back).unwrap_or(12);
    let text = format!("{:.*}", digits + 1, f64::from(x));
    text[..text.len() - 1].to_string()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 065 FR7: numbers are printed as C does it, so that a line is another one only where a number is.
    #[test]
    fn numbers_are_printed_as_c_prints_them() {
        let general: Vec<String> = [
            2.395543f32,
            1.0,
            -9.313226e-10,
            1e10,
            0.0001,
            0.00001,
            100_000.0,
            1_000_000.0,
            -0.0,
            f32::INFINITY,
        ]
        .iter()
        .map(|x| general(*x, 6))
        .collect();
        assert_eq!(
            general,
            ["2.39554", "1", "-9.31323e-10", "1e+10", "0.0001", "1e-05", "100000", "1e+06", "-0", "inf"]
        );
        let shortest: Vec<String> =
            [0.43606567f32, 1.0, 25241.0 / 65536.0, -0.05, 0.0].iter().map(|x| shortest(*x)).collect();
        assert_eq!(shortest, ["0.43606567", "1.", "0.3851470", "-0.05", "0."]);
        assert_eq!([signed(0.125), signed(-0.004), signed(0.375)], [" 0.12", "-0.00", " 0.38"]);
    }

    /// spec 065 FR7: a text with one other digit isn't what was printed.
    #[test]
    fn another_digit_is_noticed() {
        let refused = json!({ "read": false });
        let case = |text: &str| Case { id: "a".into(), request: json!({}), expected: json!(text) };
        assert_eq!(Profiles.judge(&case("Unable to parse ICC profile\n"), &refused), Verdict::pass());
        assert_ne!(Profiles.judge(&case("Unable to parse ICC profile2\n"), &refused), Verdict::pass());
        assert_ne!(Profiles.judge(&case("Unable to parse ICC profile\nx\n"), &refused), Verdict::pass());
        assert_ne!(Profiles.judge(&case("x\n"), &json!({ "read": true })), Verdict::pass());
    }
}
