import Raster.Sdl

/-!
# ISO 21496-1, gain maps, whose metadata is no box

The classes of its boxes, by the section in which each stands. A program writes this from the text.
-/

namespace Heif.Gen.Iso21496_1

open Raster.Sdl

/-- C.2.2 -/
def GainMapChannel : Class where
  name := "GainMapChannel"
  body := [
    .field { kind := (.signed (.number 32)), name := "gain_map_min_numerator" },
    .field { kind := (.unsigned (.number 32)), name := "gain_map_min_denominator" },
    .field { kind := (.signed (.number 32)), name := "gain_map_max_numerator" },
    .field { kind := (.unsigned (.number 32)), name := "gain_map_max_denominator" },
    .field { kind := (.unsigned (.number 32)), name := "gamma_numerator" },
    .field { kind := (.unsigned (.number 32)), name := "gamma_denominator" },
    .field { kind := (.signed (.number 32)), name := "base_offset_numerator" },
    .field { kind := (.unsigned (.number 32)), name := "base_offset_denominator" },
    .field { kind := (.signed (.number 32)), name := "alternate_offset_numerator" },
    .field { kind := (.unsigned (.number 32)), name := "alternate_offset_denominator" }]

/-- `gain_map_min_numerator` -/
def GainMapChannel.gain_map_min_numerator : Name Int := ⟨"gain_map_min_numerator"⟩

/-- `gain_map_min_denominator` -/
def GainMapChannel.gain_map_min_denominator : Name Nat := ⟨"gain_map_min_denominator"⟩

/-- `gain_map_max_numerator` -/
def GainMapChannel.gain_map_max_numerator : Name Int := ⟨"gain_map_max_numerator"⟩

/-- `gain_map_max_denominator` -/
def GainMapChannel.gain_map_max_denominator : Name Nat := ⟨"gain_map_max_denominator"⟩

/-- `gamma_numerator` -/
def GainMapChannel.gamma_numerator : Name Nat := ⟨"gamma_numerator"⟩

/-- `gamma_denominator` -/
def GainMapChannel.gamma_denominator : Name Nat := ⟨"gamma_denominator"⟩

/-- `base_offset_numerator` -/
def GainMapChannel.base_offset_numerator : Name Int := ⟨"base_offset_numerator"⟩

/-- `base_offset_denominator` -/
def GainMapChannel.base_offset_denominator : Name Nat := ⟨"base_offset_denominator"⟩

/-- `alternate_offset_numerator` -/
def GainMapChannel.alternate_offset_numerator : Name Int := ⟨"alternate_offset_numerator"⟩

/-- `alternate_offset_denominator` -/
def GainMapChannel.alternate_offset_denominator : Name Nat := ⟨"alternate_offset_denominator"⟩

/-- C.2.2 -/
def GainMapVersion : Class where
  name := "GainMapVersion"
  body := [
    .field { kind := (.unsigned (.number 16)), name := "minimum_version" },
    .field { kind := (.unsigned (.number 16)), name := "writer_version" }]

/-- `minimum_version` -/
def GainMapVersion.minimum_version : Name Nat := ⟨"minimum_version"⟩

/-- `writer_version` -/
def GainMapVersion.writer_version : Name Nat := ⟨"writer_version"⟩

/-- C.2.2 -/
def GainMapMetadata : Class where
  name := "GainMapMetadata"
  body := [
    .field { kind := (.class_ ⟨"GainMapVersion", []⟩), name := "version" },
    .if_ (.two .equal (.name "version.minimum_version") (.number 0)) [
      .field { kind := (.unsigned (.number 1)), name := "is_multichannel" },
      .field { kind := (.unsigned (.number 1)), name := "use_base_colour_space" },
      .field { kind := (.unsigned (.number 6)), name := "reserved" },
      .set "channel_count" (.two .plus (.two .times (.name "is_multichannel") (.number 2)) (.number 1)),
      .field { kind := (.unsigned (.number 32)), name := "base_hdr_headroom_numerator" },
      .field { kind := (.unsigned (.number 32)), name := "base_hdr_headroom_denominator" },
      .field { kind := (.unsigned (.number 32)), name := "alternate_hdr_headroom_numerator" },
      .field { kind := (.unsigned (.number 32)), name := "alternate_hdr_headroom_denominator" },
      .field { kind := (.class_ ⟨"GainMapChannel", []⟩), name := "channels", size := some (some (.name "channel_count")) }] []]

/-- `version` -/
def GainMapMetadata.version : Name Value := ⟨"version"⟩

/-- `is_multichannel` -/
def GainMapMetadata.is_multichannel : Name Nat := ⟨"is_multichannel"⟩

/-- `use_base_colour_space` -/
def GainMapMetadata.use_base_colour_space : Name Nat := ⟨"use_base_colour_space"⟩

/-- `reserved` -/
def GainMapMetadata.reserved : Name Nat := ⟨"reserved"⟩

/-- `base_hdr_headroom_numerator` -/
def GainMapMetadata.base_hdr_headroom_numerator : Name Nat := ⟨"base_hdr_headroom_numerator"⟩

/-- `base_hdr_headroom_denominator` -/
def GainMapMetadata.base_hdr_headroom_denominator : Name Nat := ⟨"base_hdr_headroom_denominator"⟩

/-- `alternate_hdr_headroom_numerator` -/
def GainMapMetadata.alternate_hdr_headroom_numerator : Name Nat := ⟨"alternate_hdr_headroom_numerator"⟩

/-- `alternate_hdr_headroom_denominator` -/
def GainMapMetadata.alternate_hdr_headroom_denominator : Name Nat := ⟨"alternate_hdr_headroom_denominator"⟩

/-- `channels` -/
def GainMapMetadata.channels : Name (List Value) := ⟨"channels"⟩

/-- All classes of the text. -/
def classes : List Class := [
  GainMapChannel, GainMapVersion, GainMapMetadata]

/-- The functions that they call. -/
def functions : List (String × (List Int → Option Int)) := []

end Heif.Gen.Iso21496_1
