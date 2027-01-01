//! A PDF as a file (ISO 32000-1, 7.5): where its objects are, and the streams among them.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::io::Read as _;
use std::rc::Rc;

use anyhow::{Context as _, Result, bail, ensure};

use crate::encryption::Key;
use crate::filter;
use crate::object::{Dictionary, Object, Reader, Stream};

/// Where an object is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Place {
    At(usize),
    /// In a stream of objects, which has that number, as the one with that index.
    In(u32, usize),
}

pub struct File {
    bytes: Vec<u8>,
    /// None for an object that is free.
    places: BTreeMap<u32, Option<Place>>,
    pub trailer: Dictionary,
    /// Where the file is encrypted: the key, and the number of the object that says how, where it is one.
    key: Option<(Key, Option<u32>)>,
    streams: RefCell<BTreeMap<u32, Rc<Vec<Object>>>>,
}

/// A page with what it inherits (7.7.3.4).
#[derive(Clone, Debug)]
pub struct Page {
    /// The number of its object.
    pub number: u32,
    pub entries: Dictionary,
    pub resources: Dictionary,
    /// Left, bottom, right and top.
    pub bounds: [f64; 4],
    /// How far it is turned clockwise when it is shown, in quarters.
    pub quarters: u8,
}

/// So deep are references to references, and trees of pages, at most.
const DEEPEST: usize = 64;

impl File {
    pub fn read(bytes: Vec<u8>) -> Result<File> {
        File::read_with(bytes, b"")
    }

    /// The same for whoever has the password of a user, by its bytes.
    pub(crate) fn read_with(bytes: Vec<u8>, password: &[u8]) -> Result<File> {
        let Some(start) = position(&bytes, b"startxref", true) else {
            return File::cut_off(bytes, password).context("no `startxref`: is it a PDF?");
        };
        let at = Reader::new(&bytes, start + 9).next()?.and_then(|n| n.integer());
        let mut file = File {
            places: BTreeMap::new(),
            trailer: Dictionary::new(),
            key: None,
            streams: RefCell::default(),
            bytes,
        };
        let mut next = vec![usize::try_from(at.context("no number behind `startxref`")?)?];
        let mut seen = BTreeSet::new();
        // The newest part comes first, and what it says of an object counts.
        while let Some(at) = next.pop() {
            if !seen.insert(at) {
                continue;
            }
            let trailer = file.part(at).with_context(|| format!("the cross references at {at}"))?;
            for key in ["Prev", "XRefStm"] {
                if let Some(at) = trailer.get(key).and_then(Object::integer) {
                    next.push(usize::try_from(at)?);
                }
            }
            for (key, value) in trailer {
                file.trailer.entry(key).or_insert(value);
            }
        }
        file.open(password)?;
        Ok(file)
    }

    /// A file whose end is missing, and with it the word that leads to its cross references (7.5.5), as in a copy that is cut off: its objects
    /// stand one behind the other from its beginning on. Its trailer is the last dictionary of a stream of cross references, which can be
    /// there though that stream has no end, and what there is of the stream has to say the same of where the objects are. A page behind the
    /// cut would be an error.
    fn cut_off(bytes: Vec<u8>, password: &[u8]) -> Result<File> {
        let mut file = File {
            places: BTreeMap::new(),
            trailer: Dictionary::new(),
            streams: RefCell::default(),
            bytes,
            key: None,
        };
        let mut places = BTreeMap::new();
        let (mut of_objects, mut of_places) = (Vec::new(), None);
        let mut at = 0;
        loop {
            let mut reader = Reader::new(&file.bytes, at);
            reader.space();
            at = reader.at;
            let Ok((number, object)) = file.object_at(at) else { break };
            places.insert(number, Some(Place::At(at)));
            if let Object::Stream(stream) = object {
                let end = file.end_of(&stream);
                match stream.dictionary.get("Type").and_then(Object::name) {
                    Some("XRef") => of_places = Some(stream),
                    Some("ObjStm") => of_objects.push(number),
                    _ => {}
                }
                let Ok(end) = end else { break };
                at = end;
            }
            let Some(end) = position(&file.bytes[at..], b"endobj", false) else { break };
            at += end + 6;
        }
        ensure!(!places.is_empty(), "it has no objects");
        let stream = of_places.context("its end is missing, and so are its cross references")?;
        file.places = places;
        file.trailer = stream.dictionary.clone();
        file.open(password)?;
        for number in of_objects {
            for (index, own) in file.in_stream(number)?.into_iter().map(|(own, _)| own).enumerate() {
                file.places.insert(own, Some(Place::In(number, index)));
            }
        }
        let is_plain = stream.dictionary.get("Filter").and_then(Object::name) == Some("FlateDecode")
            && !stream.dictionary.contains_key("DecodeParms");
        ensure!(is_plain, "its cross references are cut off, and packed in a way that is not read then");
        let mut packed = flate2::read::ZlibDecoder::new(&file.bytes[stream.at..]);
        let (mut data, mut some) = (Vec::new(), [0; 4096]);
        while let Ok(count @ 1..) = packed.read(&mut some) {
            data.extend(&some[..count]);
        }
        for (number, place) in places_in(&stream.dictionary, &data)? {
            let own = file.places.get(&number).copied().flatten();
            ensure!(
                own == place,
                "the object {number} is at {own:?}, and its cross references say {place:?}"
            );
        }
        Ok(file)
    }

    /// Get the key of a file that is encrypted.
    fn open(&mut self, password: &[u8]) -> Result<()> {
        if let Some(encryption) = self.trailer.get("Encrypt") {
            // The first identifier and what is in the encryption dictionary are as they are (7.6.2).
            let number = if let Object::Reference(number) = encryption { Some(*number) } else { None };
            let entries = self.resolve(encryption)?;
            let entries = entries.dictionary().context("`Encrypt` is no dictionary")?;
            let identifier = self.get(&self.trailer, "ID")?;
            let identifier =
                identifier.as_ref().and_then(Object::array).and_then(|all| all.first()?.string());
            let key = Key::of(entries, identifier.unwrap_or_default(), password)?;
            self.key = Some((key, number));
        }
        Ok(())
    }

    /// Read a table of cross references, or a stream of them, and give its trailer.
    fn part(&mut self, at: usize) -> Result<Dictionary> {
        let mut reader = Reader::new(&self.bytes, at);
        if !reader.eat("xref") {
            return self.stream_of_places(at);
        }
        let mut found: Vec<(u32, Option<Place>)> = Vec::new();
        while !reader.eat("trailer") {
            let number = |reader: &mut Reader| -> Result<usize> {
                let n = reader.next()?.and_then(|n| n.integer()).context("no number in the table")?;
                Ok(usize::try_from(n)?)
            };
            let (first, count) = (number(&mut reader)?, number(&mut reader)?);
            for n in first..first + count {
                let at = number(&mut reader)?;
                number(&mut reader)?;
                let place = if reader.eat("n") {
                    Some(Place::At(at))
                } else {
                    ensure!(reader.eat("f"), "the entry of the object {n} is none");
                    None
                };
                found.push((u32::try_from(n)?, place));
            }
        }
        let trailer = reader.next()?;
        for (n, place) in found {
            self.places.entry(n).or_insert(place);
        }
        match trailer {
            Some(Object::Dictionary(trailer)) => Ok(trailer),
            _ => bail!("no trailer"),
        }
    }

    /// A stream of cross references (7.5.8).
    fn stream_of_places(&mut self, at: usize) -> Result<Dictionary> {
        let (_, object) = self.object_at(at)?;
        let Object::Stream(stream) = object else { bail!("neither a table nor a stream") };
        let data = self.contents(&stream)?;
        let found = places_in(&stream.dictionary, &data)?;
        let count = found.len();
        for (number, place) in found {
            self.places.entry(number).or_insert(place);
        }
        let all = numbers_of(&stream.dictionary)?.count();
        ensure!(count == all, "{count} entries for {all} objects");
        Ok(stream.dictionary)
    }

    /// `12 0 obj … endobj`, with its number. Its strings are as they are without encryption, but for those that say how the file is encrypted.
    fn object_at(&self, at: usize) -> Result<(u32, Object)> {
        let mut reader = Reader::new(&self.bytes, at);
        let number = reader.next()?.and_then(|n| n.integer()).context("no number of an object")?;
        let number = u32::try_from(number)?;
        let generation = reader.next()?.and_then(|n| n.integer()).and_then(|n| u16::try_from(n).ok());
        ensure!(reader.eat("obj"), "no object at {at}");
        let object = reader.next()?.context("nothing in the object")?;
        let object = match &self.key {
            Some((key, own)) if *own != Some(number) => {
                key.plain_object(object, number, generation.unwrap_or(0))
            }
            _ => object,
        };
        let Object::Dictionary(dictionary) = object else { return Ok((number, object)) };
        if !reader.eat("stream") {
            return Ok((number, Object::Dictionary(dictionary)));
        }
        // An end of a line is behind it: both signs, or only the second.
        reader.at += usize::from(reader.peek() == Some(b'\r'));
        reader.at += usize::from(reader.peek() == Some(b'\n'));
        let of = (number, generation.unwrap_or(0));
        Ok((number, Object::Stream(Stream { dictionary, at: reader.at, of })))
    }

    /// The numbers of all objects, from the least on.
    pub fn numbers(&self) -> impl Iterator<Item = u32> {
        self.places.iter().filter(|(_, place)| place.is_some()).map(|(number, _)| *number)
    }

    pub fn object(&self, number: u32) -> Result<Object> {
        match self.places.get(&number).copied().flatten() {
            // What leads to an object that is not there leads to nothing, and is no mistake (7.3.10).
            None => Ok(Object::Null),
            Some(Place::At(at)) => {
                let (own, object) =
                    self.object_at(at).with_context(|| format!("the object {number}, at {at}"))?;
                ensure!(own == number, "the object {own} is where {number} should be");
                Ok(object)
            }
            Some(Place::In(stream, index)) => {
                let objects = self.objects_in(stream).with_context(|| format!("the objects in {stream}"))?;
                Ok(objects.get(index).cloned().unwrap_or(Object::Null))
            }
        }
    }

    /// What a stream of objects has (7.5.7).
    fn objects_in(&self, number: u32) -> Result<Rc<Vec<Object>>> {
        if let Some(all) = self.streams.borrow().get(&number) {
            return Ok(all.clone());
        }
        let all = Rc::new(self.in_stream(number)?.into_iter().map(|(_, object)| object).collect::<Vec<_>>());
        self.streams.borrow_mut().insert(number, all.clone());
        Ok(all)
    }

    /// The same, each with its number.
    fn in_stream(&self, number: u32) -> Result<Vec<(u32, Object)>> {
        ensure!(
            matches!(self.places.get(&number), Some(Some(Place::At(_)))),
            "a stream of objects in another one"
        );
        let Object::Stream(stream) = self.object(number)? else { bail!("no stream") };
        let data = self.contents(&stream)?;
        let entry = |key: &str| -> Result<usize> {
            let n = self.get(&stream.dictionary, key)?.and_then(|n| n.integer());
            Ok(usize::try_from(n.with_context(|| format!("no `{key}`"))?)?)
        };
        let (count, first) = (entry("N")?, entry("First")?);
        let mut head = Reader::new(&data, 0);
        let mut all = Vec::with_capacity(count);
        for _ in 0..count {
            let own = head.next()?.and_then(|n| n.integer()).context("no number of an object")?;
            let at = head.next()?.and_then(|n| n.integer()).context("no place of an object")?;
            let object = Reader::new(&data, first + usize::try_from(at)?).next()?;
            all.push((u32::try_from(own)?, object.unwrap_or(Object::Null)));
        }
        Ok(all)
    }

    /// The object itself, where it can be a reference to one.
    pub fn resolve(&self, object: &Object) -> Result<Object> {
        let mut object = object.clone();
        for _ in 0..DEEPEST {
            let Object::Reference(number) = object else { return Ok(object) };
            object = self.object(number)?;
        }
        bail!("references without an end")
    }

    /// An entry of a dictionary, if it is there.
    pub fn get(&self, dictionary: &Dictionary, key: &str) -> Result<Option<Object>> {
        let Some(value) = dictionary.get(key) else { return Ok(None) };
        Ok(Some(self.resolve(value)?).filter(|value| *value != Object::Null))
    }

    /// An entry that is a dictionary; an empty one where there is none.
    pub fn dictionary(&self, of: &Dictionary, key: &str) -> Result<Dictionary> {
        Ok(self.get(of, key)?.and_then(|value| value.dictionary().cloned()).unwrap_or_default())
    }

    /// Where the bytes of a stream end.
    fn end_of(&self, stream: &Stream) -> Result<usize> {
        let length = self.get(&stream.dictionary, "Length")?.and_then(|n| n.integer());
        let end = length.and_then(|n| stream.at.checked_add(usize::try_from(n).ok()?));
        let is_end =
            |end: &usize| *end <= self.bytes.len() && Reader::new(&self.bytes, *end).eat("endstream");
        // A length can be wrong, and then the stream goes up to the word that ends it.
        Ok(match end.filter(is_end) {
            Some(end) => end,
            None => {
                let rest = position(&self.bytes[stream.at..], b"endstream", false);
                stream.at + rest.context("a stream without an end")?
            }
        })
    }

    /// The bytes of a stream, without its filters.
    pub fn contents(&self, stream: &Stream) -> Result<Vec<u8>> {
        let (data, left) = self.unpacked(stream)?;
        ensure!(left.is_empty(), "the filter {} is not read", left.join(", "));
        Ok(data)
    }

    /// The bytes of a stream as they are in front of the first filter of pictures, and the names of that one and of those behind it.
    pub fn unpacked(&self, stream: &Stream) -> Result<(Vec<u8>, Vec<String>)> {
        let end = self.end_of(stream)?;
        let list = |object: Option<Object>| -> Result<Vec<Object>> {
            match object {
                None => Ok(vec![]),
                Some(Object::Array(all)) => all.iter().map(|one| self.resolve(one)).collect(),
                Some(one) => Ok(vec![one]),
            }
        };
        let filters = list(self.get(&stream.dictionary, "Filter")?)?;
        let parameters = list(self.get(&stream.dictionary, "DecodeParms")?)?;
        let mut data = self.bytes[stream.at..end].to_vec();
        // A stream of cross references is never encrypted (7.5.8.2), and it is read before the key is there.
        let is_of_places = stream.dictionary.get("Type").and_then(Object::name) == Some("XRef");
        if let Some((key, _)) = self.key.as_ref().filter(|_| !is_of_places) {
            data = key.plain(&data, stream.of.0, stream.of.1);
        }
        let names =
            filters.iter().map(|filter| Ok(filter.name().context("a filter without a name")?.to_string()));
        let names: Vec<String> = names.collect::<Result<_>>()?;
        let end = names.iter().position(|name| filter::is_of_pictures(name)).unwrap_or(names.len());
        for (i, name) in names[..end].iter().enumerate() {
            let parameters = parameters.get(i).and_then(Object::dictionary).cloned().unwrap_or_default();
            data = filter::apply(name, &parameters, &data)?;
        }
        Ok((data, names[end..].to_vec()))
    }

    pub fn pages(&self) -> Result<Vec<Page>> {
        let root = self.dictionary(&self.trailer, "Root")?;
        let mut pages = Vec::new();
        let tree = root.get("Pages").context("no pages")?;
        self.pages_below(tree, &Dictionary::new(), 0, &mut pages)?;
        Ok(pages)
    }

    fn pages_below(
        &self,
        node: &Object,
        inherited: &Dictionary,
        depth: usize,
        found: &mut Vec<Page>,
    ) -> Result<()> {
        ensure!(depth < DEEPEST, "pages below pages without an end");
        let Object::Reference(number) = *node else { bail!("a page that is no reference") };
        let node = self.object(number)?;
        let entries = node.dictionary().context("a page that is no dictionary")?;
        let mut own = inherited.clone();
        for key in ["Resources", "MediaBox", "CropBox", "Rotate"] {
            if let Some(value) = entries.get(key) {
                own.insert(key.to_string(), value.clone());
            }
        }
        if let Some(kids) = self.get(entries, "Kids")? {
            for kid in kids.array().context("kids that are no array")? {
                self.pages_below(kid, &own, depth + 1, found)?;
            }
            return Ok(());
        }
        let bounds = self.get(&own, "CropBox")?.or(self.get(&own, "MediaBox")?);
        let bounds = bounds.context("a page without bounds")?;
        let bounds: Vec<f64> = bounds
            .array()
            .unwrap_or_default()
            .iter()
            .map(|n| self.resolve(n).ok().and_then(|n| n.number()).context("a bound that is no number"))
            .collect::<Result<_>>()?;
        let [a, b, c, d] = bounds[..] else { bail!("{} bounds of a page", bounds.len()) };
        let angle = self.get(&own, "Rotate")?.and_then(|n| n.integer()).unwrap_or(0).rem_euclid(360);
        found.push(Page {
            number,
            entries: entries.clone(),
            resources: self.dictionary(&own, "Resources")?,
            bounds: [a.min(c), b.min(d), a.max(c), b.max(d)],
            quarters: (angle / 90) as u8,
        });
        Ok(())
    }

    /// The operators of a page: its streams one after the other, with a space between them (7.8.2).
    pub fn contents_of(&self, page: &Page) -> Result<Vec<u8>> {
        let mut all = Vec::new();
        let parts = match self.get(&page.entries, "Contents")? {
            None => vec![],
            Some(Object::Array(parts)) => parts,
            Some(one) => vec![one],
        };
        for part in &parts {
            if let Object::Stream(stream) = self.resolve(part)? {
                all.extend(self.contents(&stream)?);
                all.push(b'\n');
            }
        }
        Ok(all)
    }
}

/// The numbers, each not negative, that an entry of a dictionary lists.
fn list_of(entries: &Dictionary, key: &str) -> Option<Vec<usize>> {
    let all = entries.get(key)?.array()?.iter();
    all.map(|n| n.integer().and_then(|n| usize::try_from(n).ok())).collect()
}

/// The numbers of the objects that a stream of cross references is about, in their order (7.5.8.2).
fn numbers_of(entries: &Dictionary) -> Result<impl Iterator<Item = usize>> {
    let size = entries.get("Size").and_then(Object::integer).context("no size")?;
    let index = list_of(entries, "Index").unwrap_or_else(|| vec![0, usize::try_from(size).unwrap_or(0)]);
    Ok(index.as_chunks().0.to_vec().into_iter().flat_map(|[first, count]| first..first + count))
}

/// What the rows of such a stream say, as far as there are some: where each object is, or that it is free.
fn places_in(entries: &Dictionary, data: &[u8]) -> Result<Vec<(u32, Option<Place>)>> {
    let widths = list_of(entries, "W").filter(|widths| widths.len() == 3);
    let widths = widths.context("no widths of the fields")?;
    let rows = data.chunks_exact(widths.iter().sum::<usize>().max(1));
    let place = |(number, row): (usize, &[u8])| -> Result<(u32, Option<Place>)> {
        let field = |i: usize| {
            let from: usize = widths[..i].iter().sum();
            row[from..from + widths[i]].iter().fold(0_usize, |value, b| value << 8 | usize::from(*b))
        };
        // With no width for its kind, an entry has none, and is of the kind 1 (7.5.8.2, table 17).
        let kind = if widths[0] == 0 { 1 } else { field(0) };
        let place = match kind {
            0 => None,
            1 => Some(Place::At(field(1))),
            2 => Some(Place::In(u32::try_from(field(1))?, field(2))),
            // A kind that is not known yet is as if there were nothing (7.5.8.3).
            _ => None,
        };
        Ok((u32::try_from(number)?, place))
    };
    numbers_of(entries)?.zip(rows).map(place).collect()
}

/// Where `word` is: the first place, or the last.
fn position(bytes: &[u8], word: &[u8], is_last: bool) -> Option<usize> {
    let mut places = 0..bytes.len().checked_sub(word.len())? + 1;
    let is_here = |at: &usize| bytes[*at..].starts_with(word);
    if is_last { places.rev().find(is_here) } else { places.find(is_here) }
}

#[cfg(test)]
mod tests {
    use std::io::Write as _;

    use super::*;

    fn packed(data: &[u8]) -> Vec<u8> {
        let mut packed = flate2::write::ZlibEncoder::new(Vec::new(), flate2::Compression::default());
        packed.write_all(data).unwrap();
        packed.finish().unwrap()
    }

    /// A file of three objects, one of them in a stream of objects, with a stream of cross references; and how long it is up to the bytes of that.
    fn file() -> (Vec<u8>, usize) {
        let mut file = b"%PDF-1.5\n".to_vec();
        let mut places = Vec::new();
        let mut add = |file: &mut Vec<u8>, number: u32, dictionary: &str, data: Option<&[u8]>| {
            places.push((number, file.len()));
            file.extend(format!("{number} 0 obj\n{dictionary}\n").bytes());
            if let Some(data) = data {
                file.extend(b"stream\n");
                file.extend(data);
                file.extend(b"\nendstream\n");
            }
            file.extend(b"endobj\n");
        };
        add(&mut file, 1, "<< /Type /Catalog /Lid 3 0 R >>", None);
        let own = packed(b"3 0 (blue)");
        let dictionary =
            format!("<< /Type /ObjStm /N 1 /First 4 /Filter /FlateDecode /Length {} >>", own.len());
        add(&mut file, 2, &dictionary, Some(&own));
        let at = file.len();
        let mut entries = vec![0, 0, 0, 0];
        for (_, place) in &places {
            entries.extend([1, (place >> 8) as u8, *place as u8, 0]);
        }
        entries.extend([2, 0, 2, 0, 1, (at >> 8) as u8, at as u8, 0]);
        let own = packed(&entries);
        let dictionary = format!(
            "<< /Type /XRef /Size 5 /W [1 2 1] /Root 1 0 R /Filter /FlateDecode /Length {} >>",
            own.len()
        );
        file.extend(format!("4 0 obj\n{dictionary}\nstream\n").bytes());
        let start = file.len();
        file.extend(own);
        file.extend(format!("\nendstream\nendobj\nstartxref\n{at}\n%%EOF").bytes());
        (file, start)
    }

    /// spec 072 FR2: a copy whose end is missing, in the middle of its cross references, has the objects that are there, and one without any is refused.
    #[test]
    fn a_file_that_is_cut_off_is_read() {
        let (whole, start) = file();
        let lid = |bytes: &[u8]| -> Result<Object> {
            let file = File::read(bytes.to_vec())?;
            let root = file.dictionary(&file.trailer, "Root")?;
            file.get(&root, "Lid")?.context("no lid")
        };
        let expected = lid(&whole).unwrap();
        assert_eq!(expected, Object::String(b"blue".to_vec()));
        for end in [start + 3, start + 20] {
            assert_eq!(lid(&whole[..end]).unwrap(), expected, "up to {end}");
        }
        assert!(lid(&whole[..start - 60]).is_err() && lid(b"%PDF-1.5\n").is_err());
        // What is left of the cross references has to say where the objects are.
        let mut other = whole[..start + 20].to_vec();
        other.splice(9..9, *b"% one more\n");
        assert!(lid(&other).is_err());
    }
}
