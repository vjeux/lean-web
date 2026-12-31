# Plan: image formats

Lane: images. The order of work is that of the texts, each taken whole (spec 002 FR18): first everything that it says formally, by a reader for all of it at once, then its sentences in the order of its sections, then what browsers do beside it. Suites and browsers measure at the end of a format, and choose nothing. `cargo xtask coverage Images` has the counts at any time; those here are of Dec 30 2026.

**Where it is.** All of PNG 3 is there but what browsers do beside it: of its 1,107 units (tables, pieces of code, paragraphs, drawings) 608 are done and 499 are left out, each with its reason, by `images-texts left-out`; none is open. 9,784 of 9,784 changes of what is read are noticed. Compared once with libpng 1.6.40, as a look at it and not as a suite: of the 361 PNG files that the inputs of this project have (Skia's, WPT's, and those of other standards) 356 have the same pixels, one has a distance beyond its window, which libpng refuses and browsers take, and four are none for both.

1. **PNG** (FR1, FR17, FR18), PNG 3 by its sections: done from the text. What is left of it: PngSuite, WPT's `png` and `apng`, and Chromium's decoder, once decoders of other formats need the same tools (step 9); profiles of color as bitmaps, when `Raster` has them; and a compressor, which is `Compression`'s (spec 062 FR3).
2. **JPEG** (FR3): T.81 with T.871 and T.872, which may only be cited by their numbers (DEC-9): all of their 1,757 units are written, and nearly all are read a second time. Its flow charts, segments and tables are read by a program, its sentences are a decoder and an encoder for all processes, sequential, progressive, lossless and hierarchical, with both entropy coders. The inverse transform is exact by the text; libjpeg-turbo's is the profile's, with its way through damaged data (`Images.Jpeg.Libjpeg`), written from its source. What is left comes when all texts are written: the suites of FR10, two files that take too long, and what each browser does beyond libjpeg-turbo (step 9).
3. **WebP** (FR4): RFC 9649, all of whose 725 units are written. The drawings of its chunks and its tables are read by a program, and its code and sentences are a decoder, an encoder for the lossless format, and the assembly of animations. VP8's key frames are media's (DEC-7), and their colors libwebp's. What is left comes when all texts are written: the suite, what browsers refuse that the text does not, and libwebp's arithmetic for blending (step 9).
4. **GIF** (FR2): GIF89a, cited by its numbers: all of its 291 units are written. Its blocks are lists of fields with bits in bytes, read from its drawings by a program, and a whole file is one layout. `Compression` has its LZW.
5. **BMP, ICO and CUR** (FR6), from Microsoft's pages: all of their units are written. The pages name the members of the structures and their values, and leave the types and the numbers to the header `wingdi.h`, which `windows-rs` has in a form that a program reads. What no page has comes from the browsers' readers when all texts are written: the headers of 16, 52, 56 and 64 bytes, RLE24, OS/2's Huffman, bitmap arrays, and which entry of an icon file is taken (step 9).
6. **AVIF and HEIF** (FR5): their boxes and properties by the classes of their texts, which a program reads (DEC-7), the items and how they are put together from the sentences; AV1's frames are media's. `Mp4` has the boxes, the items and the tracks with their samples, times and edits. `Heif` has the still image: coded items, `grid`, `iovl`, `iden` and `sato`, the properties that turn, mirror and cut, layers and operating points, transparency, the group of alternatives, and the short form of the second amendment; and the sequence: a track with its transparency, its timeline, how often it is played, and which picture or track a file shows. What three browsers do with 426 files that a program wrote is in `tests/profiles/heif/`, and what is left out follows from it (DEC-10); where they do otherwise than the texts is in `docs/disagreements.md`. Still to be written: AV1's name in a media type, and a profile for each browser (step 9).
7. **Metadata and color** (FR7, FR13): gain maps are there for AVIF (`Heif.Gain`, from ISO 21496-1 and the first amendment of HEIF), with the primaries, functions and matrices of ITU-T H.273 (`Raster.CodePoints`). Still to be written: how a JPEG file has them (ISO 21496-1, C.4, which asks for CIPA DC-007), images whose colors an ICC profile says, Exif, XMP, and where each format has them.
8. **JPEG XL** (FR16), from ISO/IEC 18181, in a library of its own (DEC-6).
9. **Browsers** (FR8 to FR12, FR14, FR15), format by format as they are complete: what each does beside its text, from its source and from runs, in the project's one list of departures; the decoders that Blink has of its own; partial data, limits, animation in time, and the files that a canvas writes. Shown by the suites of FR10 and `xtask differential chromium --images`.

## Decisions

- **A page is read from its HTML, and not from the text that a browser shows of it.** Which paragraph is a note, a title, a definition or a cell is what the elements say. The reader knows every element that the page has, and refuses others; it prints the page back byte for byte, and every letter of it is in a paragraph or is listed as standing apart.
- **From there on a page is read like an RFC.** Sections, corrections, quotations, and the check that every change of a word is noticed are those of `rfc-text`, which `Compression` began.
- **Tables are printed back in the reader's own notation,** with `||` for a cell over two columns and `^^` for one that goes on in the next row.
- **Names in Lean are the text's:** chunks by their four letters, fields by the words of the table.
- **A sentence counts as done where it is read or quoted by what does it.** A quotation in a comment beside a definition that does less than the sentence says is wrong, and the reader of a hand-off looks for that.

## What this needs from others

- raster-images: the types for pixels, a space with a white point, three primaries and a gamma (spec 065 FR5, FR11).
- media: AV1, VP8's key frames, tracks and samples of films.
- tooling: a way for texts that each buyer has a copy of their own of (DEC-6).

## Not yet

- The drawings of PNG 3 are left out, since the text says that they ask for nothing. Somebody looked at them beside table 7 ([png-color-chunks-in-diagrams](../../../../docs/spec-issues/png-color-chunks-in-diagrams.md)).
- The names of suggested palettes are compared with each other, so a file with a hundred thousand of them takes long. Everything else takes as long as the file is.
