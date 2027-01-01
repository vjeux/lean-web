import Images.Exif

/-!
# Which segments of a JPEG file have Exif and XMP, for browsers (spec 066 FR7, FR15)

A segment APP1 that begins with `Exif` and two bytes has a TIFF file in it, and one that begins with an address of Adobe's has XMP. What the first one says to a page is for `Images.Exif`. Here is which of them counts, by the sources of the pinned browsers:

* Chromium 159.0.8154.112: `SkJpegMetadataDecoderImpl.cpp` of Skia. The first one that begins like this, with a zero and any byte behind the name;
* Firefox 162.0.2: `nsJPEGDecoder.cpp`. The first one of all, if it begins like this with two zeros;
* WebKit at 89ba57fa: `JPEGImageDecoder.cpp`. The first one that says which way up the picture is.
-/

namespace Images.Jpeg.Exif

/-- A segment for an application: its number, and its data. -/
abbrev Segment := Nat × ByteArray

/-- The data behind the first `skip` bytes of the first segment that begins like this. -/
def behind? (segments : List Segment) (begins : List UInt8) (skip : Nat) : Option ByteArray :=
  (segments.find? fun (n, data) => n = 1 && skip < data.size && data.extract 0 begins.length = ⟨begins.toArray⟩).map fun (_, data) => data.extract skip data.size

/-- What stands in front of a packet of XMP, with a zero behind it. -/
def xmp : String := "http://ns.adobe.com/xap/1.0/\x00"

/-- `Exif` with a zero. -/
def name : List UInt8 := [0x45, 0x78, 0x69, 0x66, 0]

-- From https://github.com/google/skia/blob/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/codec/SkJpegMetadataDecoderImpl.cpp#L292-L414
/-- Of a picture with this width and height. -/
def inChromium (segments : List Segment) (width height : Nat) : Images.Exif.Said :=
  ((behind? segments name 6).map fun data => Images.Exif.inChromium data width height).getD {}

-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/image/decoders/nsJPEGDecoder.cpp#L685-L703
def inFirefox (segments : List Segment) (width height : Nat) : Images.Exif.Said :=
  match segments.find? (·.1 = 1) with
  | some (_, data) => if data.extract 0 6 = ⟨(name ++ [0]).toArray⟩ then Images.Exif.inFirefox (data.extract 6 data.size) width height else {}
  | none => {}

-- From https://github.com/WebKit/WebKit/blob/89ba57fa07876230a8da067603e79e30281af544/Source/WebCore/platform/image-decoders/jpeg/JPEGImageDecoder.cpp#L158-L199
def inWebkit (segments : List Segment) : Images.Exif.Said :=
  (segments.findSome? fun (n, data) =>
    if n = 1 && 14 ≤ data.size && data.extract 0 5 = ⟨name.toArray⟩ then Images.Exif.inWebkit? (data.extract 6 data.size) else none).getD {}

end Images.Jpeg.Exif
