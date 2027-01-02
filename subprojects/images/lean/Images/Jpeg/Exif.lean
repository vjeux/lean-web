import Images.Exif.Structure

/-!
# Exif in a JPEG file (CIPA DC-008, 4.5.4 and 4.7.2; spec 066 FR7)

Exif has a segment of the kind `APP1`, as other applications do, and the name in front tells them apart. The sentences are called by their numbers, as in `Images.Exif.Structure`.
-/

namespace Images.Jpeg.Exif

/-- What the first `APP1` with this name in front has behind it, of segments for applications, each with the number of its kind. -/
def behind? (name : ByteArray) (segments : List (Nat × ByteArray)) : Option ByteArray := segments.findSome? fun (kind, data) =>
  if kind = 1 && data.extract 0 name.size = name then some (data.extract name.size data.size) else none

/-- The name in front of Exif's segment: `Exif` and two bytes that are 0. [CIPA DC-008: 4.5.4/8; 4.7.2.2/1; 4.7.2.3/1, 2] -/
def name : ByteArray := "Exif".toUTF8 ++ ⟨#[0, 0]⟩

/-- The structure in the first of these segments that is Exif's. Those of other applications are passed over. It stands right behind the beginning of a file, and a reader takes one further behind, too.
[CIPA DC-008: 4.5.4/2, 6, 8; 4.7.2/2; 4.7.2.1/1; 4.7.2.2/1; 4.7.2.3/1 to 3] -/
def structure? (segments : List (Nat × ByteArray)) : Option ByteArray := behind? name segments

/-- The packet of XMP in the first of these segments that has one, behind the name that Adobe's XMP Specification, part 3, gives it. -/
def xmp? (segments : List (Nat × ByteArray)) : Option ByteArray := behind? "http://ns.adobe.com/xap/1.0/\x00".toUTF8 segments

/-- What the segments in front of the image data say of a picture with this width and height. "User agents should ignore any layout-impacting metadata (such as orientation or resolution) that occurs after the image data begins in the
file." (CSS Images 3 §2.1.2), so that whoever calls this gives only those in front. -/
def said (segments : List (Nat × ByteArray)) (width height : Nat) : Images.Exif.Said :=
  ((structure? segments >>= Images.Exif.attributes?).getD {}).said width height

end Images.Jpeg.Exif
