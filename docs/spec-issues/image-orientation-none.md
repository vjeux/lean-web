# `imageOrientation: "none"` is a *TypeError*

**Section**: HTML (Review Draft of July 2026) §8.11.2 The `ImageBitmap` interface, the enumeration `ImageOrientation` of the dictionary `ImageBitmapOptions`.

**What the text says.**

```
enum ImageOrientation { "from-image", "flipY" };
```

**The problem.** The list once began with `"none"`, and the value got the name `"from-image"`. By the text, a program that gives the old name gets a *TypeError* from `createImageBitmap` now.

**A program.**

```js
for (const imageOrientation of ["none", "from-image", "flipY", "other"]) {
  createImageBitmap(new ImageData(2, 2), { imageOrientation }).then((bitmap) => console.log(imageOrientation, bitmap.width), (error) => console.log(imageOrientation, error.name));
}
```

**What browsers do.** Chromium 159.0.8154.112 and Firefox 162.0.2 log `2` for the first three and `TypeError` for the last one. For a JPEG whose metadata turns it (Exif's orientations 2, 3 and 6) `"none"` gives the same pixels as
`"from-image"` in both. They were run on Jan 1 2027. WebGPU's conformance suite asks for `"none"` in most tests with an `ImageBitmap` (`web_platform/copyToTexture/ImageBitmap.spec.ts`), and
web-platform-tests in `html/canvas/element/manual/imagebitmap/createImageBitmap-exif-orientation_none.html`, of Dec 28 2026.

**What the transcription does.** The IDL has `"none"` in front of the others (`spec-data/html/2026-07/corrections-idl.txt`, `image-orientation-none`). No step asks for it, so it does what `"from-image"` does; [DIFFERENCES.md](../../DIFFERENCES.md)
lists it.

**Known elsewhere.** Firefox took the new name in beside the old one with [bug 1809740](https://bugzilla.mozilla.org/show_bug.cgi?id=1809740), whose title calls it a renaming (read on Jan 1 2027).
