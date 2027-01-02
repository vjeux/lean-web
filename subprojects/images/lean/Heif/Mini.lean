import Heif.Property

/-!
# The short form of a file with one image (ISO/IEC 23008-12, second amendment, Annex O)

A reader makes a `MetaBox` and a `MediaDataBox` of it (O.1), and then everything else is as for any file. `expand` writes these two boxes, as O.4 lists what is in them.
-/

namespace Heif.Mini

open Raster Raster.Sdl Mp4 Gen.Iso23008_12 Mp4.Gen.Iso14496_12

/-- What stands in this box of six others is their body, under these names (O.3.3). -/
def bodies : List (String × String × Class) := [
  ("clli", "ContentLightLevel", ContentLightLevelBox), ("mdcv", "MasteringDisplayColourVolume", MasteringDisplayColourVolumeBox), ("cclv", "ContentColourVolume", ContentColourVolumeBox),
  ("amve", "AmbientViewingEnvironment", AmbientViewingEnvironmentBox), ("reve", "ReferenceViewingEnvironment", ReferenceViewingEnvironmentBox), ("ndwt", "NominalDiffuseWhite", NominalDiffuseWhiteBox)]

def bodyClasses : List Class := bodies.map fun (_, name, own) => { own with name, parent := none }

def language : Language := .of (MinimizedImageBox :: bodyClasses)

-- From https://github.com/webmproject/CrabbyAvif/blob/c6cd4481e0da25645fdaa5cfa8c76ebfbd7c3b66/src/parser/mp4box.rs#L656-L685
/-- The types of the coded items and of the property that configures their decoder, by the brand in `minor_version` (O.3.3). AVIF 1.2.0 does not say them; libavif and CrabbyAvif take these (`spec-data/crabbyavif/c6cd448/LICENSE.md`). -/
def typesOf (brand : Nat) : Option (Nat × Nat) := if brand = code "avif" then some (code "av01", code "av1C") else none

private def u16 (n : Nat) : ByteArray := bigEndianBytes 2 n
private def u32 (n : Nat) : ByteArray := bigEndianBytes 4 n
private def join (all : List ByteArray) : ByteArray := all.foldl (· ++ ·) .empty
/-- A `FullBox`. -/
private def full (type : String) (version flags : Nat) (body : ByteArray) : ByteArray := boxBytes type (u32 (version * 2 ^ 24 + flags) ++ body)
private def text (own : String) : ByteArray := own.toUTF8.push 0

/-- What `PixelInformationProperty` says of an image (O.4.7.1): of its transparency first, and then of its colors. -/
def pixels (components : Nat) (hasAlpha : Bool) (subsampling : Nat) (isCenteredAcross isCenteredDown isFloat : Bool) (bits : Nat) : ByteArray :=
  let entry (channel type place : Nat) : ByteArray := ⟨#[(channel * 32 + (if isFloat then 4 else 0) + 2).toUInt8, (type * 16 + place).toUInt8]⟩
  let type := if subsampling = 1 then 2 else if subsampling = 2 then 1 else 0
  let place := match isCenteredAcross, isCenteredDown with
    | true, true => 1
    | true, false => 3
    | false, true => 0
    | false, false => 2
  let all := (if hasAlpha then [entry 5 0 0] else []) ++ (if 0 < components then [entry 2 0 0] else []) ++ if 1 < components then [entry 3 type place, entry 4 type place] else []
  full "pixi" 0 1 (join (⟨#[all.length.toUInt8]⟩ :: ⟨(List.replicate all.length bits.toUInt8).toArray⟩ :: all))

/-- The bits of a sample: "2^(bit_depth_log2_minus4 + 4) if float_flag is 1, or 8 if high_bit_depth_flag is 0, or bit_depth_minus9 + 9 otherwise". -/
def bitsOf (isFloat : Bool) (log high more : Nat) : Nat := if isFloat then 2 ^ (log + 4) else if high = 0 then 8 else more + 9

def nclx (primaries transfer matrix range : Nat) : ByteArray := boxBytes "colr" (join [u32 (code "nclx"), u16 primaries, u16 transfer, u16 «matrix», ⟨#[(range * 128).toUInt8]⟩])

/-- `irot` and `imir` for an orientation of Exif less 1 (entries 9 and 10). -/
def turn (orientation : Nat) : Option Nat := [(2, 2), (4, 1), (5, 3), (6, 1), (7, 1)].lookup orientation
def flip (orientation : Nat) : Option Nat := [(1, 1), (3, 0), (4, 0), (6, 1)].lookup orientation

/-- The file that one with this box stands for: its brands (O.2.1.2), the equivalent `MetaBox` and the `MediaDataBox` behind it (O.4). None if the box cannot be read, or nothing says of which types its items are. -/
def expand (file : ByteArray) (brands : FileType) (box : Box) : Option ByteArray := do
  let own ← MinimizedImageBox.read language file box.payload box.stop
  let on (name : Name Nat) : Bool := own.get name = 1
  let bytesOf (name : Name ByteArray) : ByteArray := own.get name
  let isShort := brands.major = code "mif3"
  let (itemType, configType) ← if on MinimizedImageBox.explicit_codec_types_flag
    then some (own.get MinimizedImageBox.infe_type, own.get MinimizedImageBox.codec_config_type)
    else if isShort then typesOf brands.minor else none
  let hasGain := on MinimizedImageBox.hdr_flag && on MinimizedImageBox.gainmap_flag
  let isFloat := on MinimizedImageBox.float_flag
  let hasAlpha := on MinimizedImageBox.alpha_flag
  -- What each item has as its data, and what configures its decoder: without its own that of the main item.
  let main := bytesOf MinimizedImageBox.main_item_data
  let alpha := bytesOf MinimizedImageBox.alpha_item_data
  let gain := bytesOf MinimizedImageBox.gainmap_item_data
  let mainConfig := bytesOf MinimizedImageBox.main_item_codec_config
  let configOf (data given : ByteArray) : ByteArray := if data.isEmpty then .empty else if given.isEmpty then mainConfig else given
  let alphaConfig := configOf alpha (bytesOf MinimizedImageBox.alpha_item_explicit_codec_config)
  let gainConfig := configOf gain (bytesOf MinimizedImageBox.gainmap_item_explicit_codec_config)
  let tone : ByteArray := if hasGain then ByteArray.mk #[0] ++ bytesOf MinimizedImageBox.gainmap_metadata else .empty
  let exif := bytesOf MinimizedImageBox.exif_data
  let xmp := bytesOf MinimizedImageBox.xmp_data
  let isCompressed := on MinimizedImageBox.exif_xmp_compressed_flag
  -- Sizes, colors and depths.
  let width := own.get MinimizedImageBox.width_minus1 + 1
  let height := own.get MinimizedImageBox.height_minus1 + 1
  let subsampling := own.get MinimizedImageBox.chroma_subsampling
  let hasProfile := on MinimizedImageBox.icc_flag
  -- (Table O.3)
  let isSaid := on MinimizedImageBox.explicit_cicp_flag
  let primaries := if isSaid then own.get MinimizedImageBox.colour_primaries else if hasProfile then 2 else 1
  let transfer := if isSaid then own.get MinimizedImageBox.transfer_characteristics else if hasProfile then 2 else 13
  let matrix_ := if isSaid then own.get MinimizedImageBox.matrix_coefficients else if subsampling = 0 then 2 else 6
  let bits := bitsOf isFloat (own.get MinimizedImageBox.bit_depth_log2_minus4) (own.get MinimizedImageBox.high_bit_depth_flag) (own.get MinimizedImageBox.bit_depth_minus9)
  let orientation := own.get MinimizedImageBox.orientation_minus1
  let gainSubsampling := own.get MinimizedImageBox.gainmap_chroma_subsampling
  let isSame := on MinimizedImageBox.gainmap_dimension_same_as_main_item_flag
  let gainIsFloat := on MinimizedImageBox.gainmap_float_flag
  -- (Table O.5)
  let isToneSaid := on MinimizedImageBox.tmap_explicit_cicp_flag
  let hasToneProfile := on MinimizedImageBox.tmap_icc_flag
  let extents (w h : Nat) : ByteArray := full "ispe" 0 0 (u32 w ++ u32 h)
  let profile (icc : ByteArray) : ByteArray := boxBytes "colr" (u32 (code "prof") ++ icc)
  -- A body of another box, where its flag says that it is there; two of them have a version and flags before them.
  let body (name : String) (i : Nat) : Option ByteArray := do
    let (type, class_, _) ← bodies[i]?
    let value ← own.get? (⟨name⟩ : Name Value)
    let class_ ← language.class? class_
    let body ← class_.write language value.fields
    return if type == "reve" || type == "ndwt" then full type 0 0 body else boxBytes type body
  let when (is : Bool) (own : ByteArray) : Option ByteArray := if is then some own else none
  -- The 32 entries of the `ItemPropertyContainerBox` (O.4.6).
  let entries : List (Option ByteArray) := [
    when (!mainConfig.isEmpty) (boxBytes (characters configType) mainConfig),
    some (extents width height),
    some (pixels (if subsampling = 0 then 1 else 3) (hasAlpha && alpha.isEmpty) subsampling (on MinimizedImageBox.chroma_is_horizontally_centered) (on MinimizedImageBox.chroma_is_vertically_centered) isFloat bits),
    some (nclx primaries transfer matrix_ (own.get MinimizedImageBox.full_range_flag)),
    when hasProfile (profile (bytesOf MinimizedImageBox.icc_data)),
    when (!alphaConfig.isEmpty) (boxBytes (characters configType) alphaConfig),
    when (!alpha.isEmpty) (full "auxC" 0 0 (text "urn:mpeg:mpegB:cicp:systems:auxiliary:alpha")),
    when (!alpha.isEmpty) (pixels 0 true 0 false false isFloat bits),
    (turn orientation).map fun angle => boxBytes "irot" ⟨#[angle.toUInt8]⟩,
    (flip orientation).map fun axis => boxBytes "imir" ⟨#[axis.toUInt8]⟩,
    body "clli" 0, body "mdcv" 1, body "cclv" 2, body "amve" 3, body "reve" 4, body "ndwt" 5,
    when (!gainConfig.isEmpty) (boxBytes (characters configType) gainConfig),
    when (!gain.isEmpty) (if isSame then extents width height else extents (own.get MinimizedImageBox.gainmap_width_minus1 + 1) (own.get MinimizedImageBox.gainmap_height_minus1 + 1)),
    when (!gain.isEmpty) (pixels (if gainSubsampling = 0 then 1 else 3) false gainSubsampling (on MinimizedImageBox.gainmap_chroma_is_horizontally_centered) (on MinimizedImageBox.gainmap_chroma_is_vertically_centered) gainIsFloat
      (bitsOf gainIsFloat (own.get MinimizedImageBox.gainmap_bit_depth_log2_minus4) (own.get MinimizedImageBox.gainmap_high_bit_depth_flag) (own.get MinimizedImageBox.gainmap_bit_depth_minus9))),
    when (!gain.isEmpty) (nclx 2 2 (own.get MinimizedImageBox.gainmap_matrix_coefficients) (own.get MinimizedImageBox.gainmap_full_range_flag)),
    when hasGain (if orientation < 4 then extents width height else extents height width),
    when (hasGain && (isToneSaid || !hasToneProfile)) (if isToneSaid
      then nclx (own.get MinimizedImageBox.tmap_colour_primaries) (own.get MinimizedImageBox.tmap_transfer_characteristics) (own.get MinimizedImageBox.tmap_matrix_coefficients) (own.get MinimizedImageBox.tmap_full_range_flag)
      else nclx 1 13 6 1),
    when (hasGain && hasToneProfile) (profile (bytesOf MinimizedImageBox.tmap_icc_data)),
    body "tmap_clli" 0, body "tmap_mdcv" 1, body "tmap_cclv" 2, body "tmap_amve" 3, body "tmap_reve" 4, body "tmap_ndwt" 5,
    -- `AlphaInformationProperty` is for codecs that code the transparency with the colors, and the amendment has no class for it: a box that whoever needs it does not know.
    when (hasAlpha && alpha.isEmpty) (boxBytes "alpi" .empty),
    none, none]
  -- Which item has which of them, each with whether it is essential.
  let associated (own : List (Nat × Bool)) : List Nat := own.filterMap fun (i, isEssential) =>
    if ((entries[i - 1]?).bind id).isSome then some (i + if isEssential then 128 else 0) else none
  let ofItem (id : Nat) (all : List (Nat × Bool)) : ByteArray := let all := associated all; u16 id ++ ⟨(all.length :: all).toArray.map (·.toUInt8)⟩
  let items : List (Nat × Bool × ByteArray) := [
    (1, true, ofItem 1 ([(1, true), (2, false), (3, false), (4, true), (5, true), (30, true)] ++ (if on MinimizedImageBox.hdr_flag then [11, 12, 13, 14, 15, 16].map (·, false) else []) ++ [(9, true), (10, true)])),
    (2, !alpha.isEmpty, ofItem 2 [(6, true), (2, false), (7, true), (8, false), (9, true), (10, true)]),
    (3, hasGain, ofItem 3 ([(21, false), (22, true), (23, true)] ++ [24, 25, 26, 27, 28, 29].map (·, false))),
    (4, !gain.isEmpty, ofItem 4 [(17, true), (18, false), (19, false), (20, true), (9, true), (10, true)])]
  let there := items.filterMap fun (_, is, own) => if is then some own else none
  -- What each item is (O.4.3).
  let info (id flags type : Nat) (more : ByteArray := .empty) : ByteArray := full "infe" 2 flags (join [u16 id, u16 0, u32 type, text "", more])
  let infos := ([(true, info 1 0 itemType), (!alpha.isEmpty, info 2 1 itemType), (hasGain, info 3 0 (code "tmap")), (!gain.isEmpty, info 4 1 itemType),
    (!exif.isEmpty, info 6 1 (code (if isCompressed then "dExf" else "Exif"))),
    (!xmp.isEmpty, info 7 1 (code "mime") (text "application/rdf+xml" ++ if isCompressed then text "deflate" else .empty))].filter (·.1)).map (·.2)
  -- What refers to what (O.4.4).
  let refers (type : String) (from_ : Nat) (to : List Nat) : ByteArray := boxBytes type (join (u16 from_ :: u16 to.length :: to.map u16))
  let references := ([(!alpha.isEmpty, refers "auxl" 2 [1]), (!alpha.isEmpty && on MinimizedImageBox.alpha_is_premultiplied, refers "prem" 1 [2]),
    (hasGain, refers "dimg" 3 (if gain.isEmpty then [1] else [1, 4])), (!exif.isEmpty, refers "cdsc" 6 [1]), (!xmp.isEmpty, refers "cdsc" 7 [1])].filter (·.1)).map (·.2)
  let blocks := [(2, alpha), (3, tone), (4, gain), (1, main), (6, exif), (7, xmp)].filter fun (_, data) => !data.isEmpty
  -- Where the data are depends on how long the `MetaBox` is, which does not depend on where they are.
  let metaAt (start : Nat) : ByteArray :=
    let (_, places) := blocks.foldl (init := (start, [])) fun (at_, all) (id, data) => (at_ + data.size, all ++ [join [u16 id, u16 0, u16 0, u16 1, u32 at_, u32 data.size]])
    full "meta" 0 0 (join ([
      full "hdlr" 0 0 (join [u32 0, u32 (code "pict"), u32 0, u32 0, u32 0, text ""]),
      full "pitm" 0 0 (u16 1),
      full "iloc" 1 0 (join (⟨#[0x44, 0]⟩ :: u16 places.length :: places)),
      full "iinf" 0 0 (join (u16 infos.length :: infos))] ++
      (if references.isEmpty then [] else [full "iref" 0 0 (join references)]) ++
      [boxBytes "iprp" (boxBytes "ipco" (join (entries.map fun own => own.getD (boxBytes "free" .empty))) ++ full "ipma" 0 0 (join (u32 there.length :: there)))] ++
      if hasGain then [boxBytes "grpl" (full "altr" 0 0 (join [u32 5, u32 2, u32 3, u32 1]))] else []))
  let major := if isShort && brands.minor != 0 then brands.minor else brands.major
  let ftyp := boxBytes "ftyp" (join ((major :: 0 :: brands.compatible ++ [brands.major, code "mif1"] ++ if hasGain then [code "tmap"] else []).map u32))
  let start := ftyp.size + (metaAt 0).size + 8
  return ftyp ++ metaAt start ++ boxBytes "mdat" (join (blocks.map (·.2)))

end Heif.Mini
