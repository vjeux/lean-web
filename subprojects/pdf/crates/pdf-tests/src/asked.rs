//! The viewers of Chromium and Firefox, asked for the pages of examples (spec 006 FR17, spec 070 FR21): `cargo xtask examples iso32000-2 --ask`.
//!
//! What either shows is read at the middle of each unit of a page. In Chromium each file has a frame of one page, whose picture is read; Firefox's viewer is a page with pdf.js in it, which
//! draws each file as the viewer itself does.

use std::collections::BTreeMap;
use std::io::Read as _;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex, PoisonError};
use std::time::{Duration, Instant};

use anyhow::{Context as _, Result, bail, ensure};
use browsers::{Files, Kind, Remote};
use conformance::examples::Asks;
use serde_json::{Value, json};

use crate::made;
use crate::viewers::{hexadecimal, letter};

/// How many files a page of Chromium has at once.
const TOGETHER: usize = 48;
/// How many dots of Chromium's picture a unit of a page has, an odd number, so that one of them is in the middle; and the zoom that gives them.
const DOTS: usize = 5;
const ZOOM: usize = 375;
/// How many of them are around a page in its frame, at the least.
const AROUND: usize = 30;
/// The color of the page that says where pages are in their frames, which nothing else there has.
const MARK: [u8; 3] = [255, 0, 255];

/// What is at which path of the server.
type Shelf = Arc<Mutex<BTreeMap<String, (String, Vec<u8>)>>>;

pub struct Viewer {
    kind: Kind,
    version: String,
    directory: PathBuf,
    shelf: Shelf,
    files: Files,
    /// The browser, once one is needed.
    remote: Option<Remote>,
    /// What was asked already, by the request.
    answers: BTreeMap<String, Value>,
}

impl Viewer {
    /// From the directory of the input `chromium` or `firefox`.
    pub fn of(directory: &Path) -> Result<Viewer> {
        let name = |path: Option<&Path>| {
            path.and_then(Path::file_name).and_then(|name| name.to_str()).map(str::to_string)
        };
        let kind = name(directory.parent()).context("an input has a name")?;
        let shelf = Shelf::default();
        let own = Arc::clone(&shelf);
        Ok(Viewer {
            kind: Kind::named(&kind)?,
            version: name(Some(directory)).context("an input has a version")?,
            directory: directory.to_path_buf(),
            shelf,
            files: Files::start(move |path| {
                own.lock().unwrap_or_else(PoisonError::into_inner).get(path).cloned()
            })?,
            remote: None,
            answers: BTreeMap::new(),
        })
    }

    fn put(&self, path: &str, kind: &str, bytes: Vec<u8>) -> String {
        let mut shelf = self.shelf.lock().unwrap_or_else(PoisonError::into_inner);
        shelf.insert(path.to_string(), (kind.to_string(), bytes));
        format!("{}{path}", self.files.address())
    }

    fn remote(&mut self) -> Result<&mut Remote> {
        if self.remote.is_none() {
            self.remote = Some(Remote::start(self.kind, &self.directory)?);
        }
        self.remote.as_mut().context("a browser")
    }

    /// The pictures of some files, each with the size of its page, or what is wrong with one.
    fn shown(&mut self, files: &[(Vec<u8>, [usize; 2])]) -> Result<Vec<Value>> {
        match self.kind {
            Kind::Chromium => self.in_frames(files),
            _ => self.by_script(files),
        }
    }

    /// What the pages of some files say, without white space: both viewers make some of that from where glyphs stand.
    fn said(&mut self, files: &[(Vec<u8>, [usize; 2])]) -> Result<Vec<Value>> {
        let mut found = Vec::new();
        for (i, (file, _)) in files.iter().enumerate() {
            let said = if self.kind == Kind::Chromium {
                let address = self.put(&format!("/text-{i}.pdf"), "application/pdf", file.clone());
                let remote = self.remote()?;
                remote.open(&address, [400, 400])?;
                remote.evaluate_in_viewer(&address, include_str!("chromium.js"))?
            } else {
                if self.remote.is_none() {
                    let address = self.put("/first.pdf", "application/pdf", made::file(&json!({}))?);
                    self.remote()?.open(&address, [400, 400])?;
                }
                let digits = json!(hexadecimal(file));
                let script = format!(
                    "(async () => {{ const task = pdfjsLib.getDocument({{ ...PDFViewerApplicationOptions.getAll(4), data: Uint8Array.fromHex({digits}) }}); \
                     const {{ items }} = await (await (await task.promise).getPage(1)).getTextContent(); await task.destroy(); return items.map(({{ str }}) => str).join(\"\"); }})()"
                );
                self.remote()?.evaluate(&script)?
            };
            found.push(json!({ "text": without_space(&said) }));
        }
        Ok(found)
    }

    fn by_script(&mut self, files: &[(Vec<u8>, [usize; 2])]) -> Result<Vec<Value>> {
        if self.remote.is_none() {
            let address = self.put("/first.pdf", "application/pdf", made::file(&json!({}))?);
            self.remote()?.open(&address, [400, 400])?;
        }
        let all: Vec<Value> = files.iter().map(|(file, size)| json!([hexadecimal(file), size])).collect();
        let script = format!("({})({})", include_str!("firefox.js"), json!(all));
        let said: Vec<Value> = serde_json::from_str(&self.remote()?.evaluate(&script)?)?;
        let answer = |own: &Value| -> Result<Value> {
            let Some(colors) = own.get("colors") else { return Ok(own.clone()) };
            let colors: Vec<Vec<[u8; 3]>> = serde_json::from_value(colors.clone())?;
            Ok(
                json!({ "page": colors.iter().map(|row| row.iter().map(|own| letter(*own)).collect()).collect::<Vec<String>>() }),
            )
        };
        said.iter().map(answer).collect()
    }

    fn in_frames(&mut self, files: &[(Vec<u8>, [usize; 2])]) -> Result<Vec<Value>> {
        let mut found = Vec::new();
        let widest = files.iter().map(|(_, [width, _])| width * DOTS).max().unwrap_or_default() + AROUND;
        let highest = files.iter().map(|(_, [_, height])| height * DOTS).max().unwrap_or_default() + AROUND;
        let mut sizes: Vec<[usize; 2]> = files.iter().map(|(_, size)| *size).collect();
        sizes.sort_unstable();
        sizes.dedup();
        for some in files.chunks(TOGETHER) {
            // First a page of each size that is all of one color, which says where it stands in its frame.
            let marks = sizes.iter().map(|[width, height]| {
                let draws = format!("1 0 1 rg 0 0 {width} {height} re f");
                Ok((made::file(&json!({ "draws": draws, "size": [width, height] }))?, [*width, *height]))
            });
            let marks = marks.collect::<Result<Vec<_>>>()?;
            let all: Vec<&(Vec<u8>, [usize; 2])> = marks.iter().chain(some).collect();
            let across = (1200 / widest).max(1);
            let mut page = format!(
                "<!doctype html><style>body{{margin:0}}iframe{{border:0;width:{widest}px;height:{highest}px;position:absolute}}</style>"
            );
            let number = self.answers.len() + found.len();
            for (i, (file, _)) in all.iter().enumerate() {
                let address = self.put(&format!("/{number}-{i}.pdf"), "application/pdf", file.clone());
                let (left, top) = (i % across * widest, i / across * highest);
                page += &format!(
                    "<iframe style=\"left:{left}px;top:{top}px\" src=\"{address}#toolbar=0&navpanes=0&zoom={ZOOM}\"></iframe>"
                );
            }
            let address = self.put(&format!("/{number}"), "text/html", page.into_bytes());
            let size = [across * widest, all.len().div_ceil(across) * highest];
            let remote = self.remote()?;
            remote.open(&address, size)?;
            let frame = |i: usize| [i % across * widest, i / across * highest];
            // A frame is white until the viewer has painted what it has around a page.
            let is_painted = |picture: &Picture| {
                let white = [255; 3];
                (0..all.len()).all(|i| picture.at(frame(i)[0] + 1, frame(i)[1] + highest - 2) != white)
                    && (0..marks.len()).all(|i| {
                        (0..highest).any(|y| picture.at(frame(i)[0] + widest / 2, frame(i)[1] + y) == MARK)
                    })
            };
            let picture = rest(remote, &is_painted)?;
            ensure!(
                [picture.width, picture.height] == size,
                "the picture is {} by {}",
                picture.width,
                picture.height
            );
            let mut corners = BTreeMap::new();
            for (i, (_, [width, height])) in marks.iter().enumerate() {
                let [left, top] = frame(i);
                let places = (0..highest).flat_map(|y| (0..widest).map(move |x| [x, y]));
                let [x, y] = places
                    .into_iter()
                    .find(|[x, y]| picture.at(left + x, top + y) == MARK)
                    .context("Chromium shows no page where there is one")?;
                // It can have one row of dots less than it should, and then nothing else moves.
                let (right, below) = (left + x + width * DOTS, top + y + height * DOTS);
                let is_so = picture.at(right - 1, below - 2) == MARK
                    && picture.at(right, below - 2) != MARK
                    && picture.at(right - 1, below) != MARK;
                ensure!(is_so, "a page of {width} by {height} has another size in Chromium");
                corners.insert([*width, *height], [x, y]);
            }
            for (i, (_, size)) in some.iter().enumerate() {
                let ([left, top], [x, y]) = (frame(marks.len() + i), corners[size]);
                let color = |across: usize, down: usize| {
                    picture.at(left + x + across * DOTS + DOTS / 2, top + y + down * DOTS + DOTS / 2)
                };
                // Around a page is what the viewer has there, and where no page is that is in its place.
                let around = picture.at(left + 1, top + highest - 2);
                let is_there =
                    (0..size[1]).any(|down| (0..size[0]).any(|across| color(across, down) != around));
                let rows: Vec<String> = (0..size[1])
                    .map(|down| (0..size[0]).map(|across| letter(color(across, down))).collect())
                    .collect();
                found.push(if is_there && !rows.iter().all(|row| row.chars().all(|c| c == '?')) {
                    json!({ "page": rows })
                } else {
                    json!({ "error": "shows no page" })
                });
            }
        }
        Ok(found)
    }
}

impl Asks for Viewer {
    fn name(&self) -> &str {
        match self.kind {
            Kind::Chromium => "chromium",
            _ => "firefox",
        }
    }

    fn version(&mut self) -> Result<String> {
        Ok(self.version.clone())
    }

    fn all(&mut self, requests: &[Value]) -> Result<()> {
        let (texts, pages): (Vec<&Value>, Vec<&Value>) =
            requests.iter().partition(|own| made::asks_text(own));
        let of = |all: &[&Value]| -> Result<Vec<(Vec<u8>, [usize; 2])>> {
            all.iter()
                .map(|own| Ok((made::file(own).with_context(|| own.to_string())?, made::size(own)?)))
                .collect()
        };
        let shown = self.shown(&of(&pages)?)?;
        self.answers.extend(pages.iter().map(|own| own.to_string()).zip(shown));
        let said = self.said(&of(&texts)?)?;
        self.answers.extend(texts.iter().map(|own| own.to_string()).zip(said));
        Ok(())
    }

    fn ask(&mut self, request: &Value) -> Result<Option<Value>> {
        Ok(self.answers.get(&request.to_string()).cloned())
    }
}

/// A text without the white space in it.
pub fn without_space(text: &str) -> String {
    text.chars().filter(|c| !c.is_whitespace()).collect()
}

/// What a page looks like once all of it is painted and it stays so.
fn rest(remote: &mut Remote, is_painted: &dyn Fn(&Picture) -> bool) -> Result<Picture> {
    let end = Instant::now() + Duration::from_secs(60);
    let (mut before, mut same) = (String::new(), 0);
    loop {
        std::thread::sleep(Duration::from_millis(300));
        let now = remote.picture()?;
        same = if now == before { same + 1 } else { 0 };
        if same >= 4 {
            let picture = Picture::read(&from_base64(&now)?)?;
            if is_painted(&picture) {
                return Ok(picture);
            }
        }
        before = now;
        ensure!(Instant::now() < end, "a page of Chromium doesn't come to rest");
    }
}

/// A picture with red, green and blue of each dot.
struct Picture {
    width: usize,
    height: usize,
    dots: Vec<[u8; 3]>,
}

impl Picture {
    fn at(&self, x: usize, y: usize) -> [u8; 3] {
        self.dots.get(y * self.width + x).copied().unwrap_or_default()
    }

    /// A PNG file with eight bits for each of its three or four samples, as a browser writes one.
    fn read(file: &[u8]) -> Result<Picture> {
        let number = |at: usize| -> Result<usize> {
            let four: [u8; 4] = file.get(at..at + 4).context("a PNG file ends early")?.try_into()?;
            Ok(u32::from_be_bytes(four) as usize)
        };
        let (width, height) = (number(16)?, number(20)?);
        let samples = match file.get(24..29) {
            Some([8, 2, 0, 0, 0]) => 3,
            Some([8, 6, 0, 0, 0]) => 4,
            other => bail!("a picture of another kind: {other:?}"),
        };
        let (mut at, mut data) = (8, Vec::new());
        while at < file.len() {
            let size = number(at)?;
            let own = file.get(at + 4..at + 8 + size).context("a PNG file ends early")?;
            if let Some(own) = own.strip_prefix(b"IDAT") {
                data.extend(own);
            }
            at += size + 12;
        }
        let mut rows = Vec::new();
        flate2::read::ZlibDecoder::new(&data[..]).read_to_end(&mut rows)?;
        let size = width * samples;
        ensure!(rows.len() == (size + 1) * height, "a picture of another size");
        let mut above = vec![0; size];
        let mut dots = Vec::new();
        for row in rows.chunks(size + 1) {
            let mut own = vec![0u8; size];
            for i in 0..size {
                let of = |row: &[u8]| if i < samples { 0 } else { i16::from(row[i - samples]) };
                let (left, up, before) = (of(&own), i16::from(above[i]), of(&above));
                let guess = match row[0] {
                    0 => 0,
                    1 => left,
                    2 => up,
                    3 => (left + up) / 2,
                    4 => {
                        let near = |own: i16| (left + up - before - own).abs();
                        [left, up, before].into_iter().min_by_key(|own| near(*own)).unwrap_or_default()
                    }
                    other => bail!("no filter {other}"),
                };
                own[i] = row[i + 1].wrapping_add(guess as u8);
            }
            dots.extend(own.chunks(samples).map(|own| [own[0], own[1], own[2]]));
            above = own;
        }
        Ok(Picture { width, height, dots })
    }
}

/// What some digits in base64 stand for (RFC 4648 §4).
fn from_base64(text: &str) -> Result<Vec<u8>> {
    const DIGITS: &[u8] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let mut out = Vec::with_capacity(text.len() / 4 * 3);
    for group in text.trim_end_matches('=').as_bytes().chunks(4) {
        let mut number = 0;
        for i in 0..4 {
            let digit = group.get(i).map_or(Some(0), |c| DIGITS.iter().position(|own| own == c));
            number = number << 6 | digit.context("no base64")?;
        }
        out.extend(
            &[(number >> 16) as u8, (number >> 8) as u8, number as u8][..group.len().saturating_sub(1)],
        );
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 006 FR17: a picture of a browser is read with each of the filters that its rows can have (PNG, clause 9).
    #[test]
    fn pictures_are_read() {
        // Two dots in each of five rows, each row with another filter.
        let rows: [[u8; 7]; 5] = [
            [0, 1, 2, 3, 4, 5, 6],
            [1, 1, 2, 3, 3, 3, 3],
            [2, 0, 0, 0, 1, 1, 1],
            [3, 1, 1, 2, 2, 2, 1],
            [4, 0, 0, 0, 1, 1, 1],
        ];
        let mut data = Vec::new();
        flate2::read::ZlibEncoder::new(&rows.concat()[..], flate2::Compression::default())
            .read_to_end(&mut data)
            .unwrap();
        let chunk =
            |name: &[u8], data: &[u8]| [&(data.len() as u32).to_be_bytes()[..], name, data, &[0; 4]].concat();
        let file = [
            &[0; 8][..],
            &chunk(b"IHDR", &[0, 0, 0, 2, 0, 0, 0, 5, 8, 2, 0, 0, 0]),
            &chunk(b"IDAT", &data),
            &chunk(b"IEND", &[]),
        ]
        .concat();
        let picture = Picture::read(&file).unwrap();
        assert_eq!((picture.width, picture.height), (2, 5));
        assert_eq!(
            picture.dots[..8],
            [[1, 2, 3], [4, 5, 6], [1, 2, 3], [4, 5, 6], [1, 2, 3], [5, 6, 7], [1, 2, 3], [5, 6, 6]]
        );
        assert_eq!((picture.at(0, 4), picture.at(1, 4), picture.at(7, 7)), ([1, 2, 3], [6, 7, 7], [0, 0, 0]));
        assert!(Picture::read(&file[..40]).is_err());
        let read = |text: &str| String::from_utf8(from_base64(text).unwrap()).unwrap();
        assert_eq!(["", "Zg==", "Zm8=", "Zm9v", "Zm9vYg=="].map(read), ["", "f", "fo", "foo", "foob"]);
        assert!(from_base64("?").is_err());
    }

    /// spec 006 FR17: an input says by its directory which viewer it is.
    #[test]
    fn a_viewer_is_an_input() {
        let mut own = Viewer::of(Path::new("/no/firefox/162.0.2")).unwrap();
        assert_eq!(own.version().unwrap(), "162.0.2");
        assert_eq!(own.name(), "firefox");
        assert!(Viewer::of(Path::new("/no/lynx/1")).is_err());
    }
}
