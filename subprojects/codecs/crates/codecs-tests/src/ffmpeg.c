/* What FFmpeg says of streams (spec 068 FR19): a line of JSON for each line, a string of JSON that needs no escape. It is linked with
   FFmpeg's own libraries by `ffmpeg.rs`.

   `headers h264 <hexadecimal digits> <names>`, the names with commas between them: what these elements of the headers of a byte stream are behind
   its last unit, also where the text infers them; `null` for one that is not there. `{"error": …}` when a unit is outside of what the text allows,
   and `{"unasked": …}` for a name that nothing here answers.

   `pictures h264 <hexadecimal digits>`: how many pictures the stream shows, and MD5 of all of their samples, each picture plane by plane and row by row, a sample
   of more than 8 bits in two bytes, the lower one first; or `{"error": …}`. */

#include <errno.h>
#include <stdarg.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "libavcodec/avcodec.h"
#include "libavcodec/cbs.h"
#include "libavcodec/cbs_h264.h"
#include "libavcodec/cbs_internal.h"
#include "libavcodec/get_bits.h"
#include "libavcodec/h264_parse.h"
#include "libavcodec/h264_ps.h"
#include "libavcodec/h264dec.h"
#include "libavcodec/h264data.h"
#include "libavcodec/mathops.h"
#include "libavcodec/mpegutils.h"
#include "libavutil/buffer.h"
#include "libavutil/md5.h"
#include "libavutil/mem.h"
#include "libavutil/pixdesc.h"

/* What is between the words of a question, which is a string of JSON. */
#define BETWEEN " \"\n"

static void fail(const char* why) {
  fprintf(stderr, "ffmpeg.c: %s\n", why);
  exit(2);
}

/* The last thing that FFmpeg said was wrong. */
static char wrong[512];

static void hear(void* from, int level, const char* format, va_list all) {
  (void)from;
  if (level > AV_LOG_ERROR) return;
  vsnprintf(wrong, sizeof wrong, format, all);
}

static void error(const char* why) {
  const char* c;
  printf("{\"error\": \"");
  for (c = *wrong ? wrong : why; *c; c++)
    if (*c != '\n' && *c != '"' && *c != '\\') putchar(*c);
  printf("\"}\n");
}

static int digit(char c) {
  if (c >= '0' && c <= '9') return c - '0';
  if (c >= 'a' && c <= 'f') return c - 'a' + 10;
  fail("no hexadecimal digit");
  return 0;
}

static char* word(void) {
  char* found = strtok(NULL, BETWEEN);
  if (!found) fail("a word is missing");
  return found;
}

/* The bytes of a word, with the zeros behind them that FFmpeg reads. */
static AVBufferRef* bytes(size_t* size) {
  char* digits = word();
  AVBufferRef* found;
  size_t i;
  *size = strlen(digits) / 2;
  found = av_buffer_allocz(*size + AV_INPUT_BUFFER_PADDING_SIZE);
  if (!found) fail("no memory");
  for (i = 0; i < *size; i++) found->data[i] = (uint8_t)(digit(digits[2 * i]) * 16 + digit(digits[2 * i + 1]));
  return found;
}

/* An element of a header: its name in the text, and where its structure has it. */
typedef struct {
  const char* name;
  size_t at, size, step;
  int is_signed, count;
} Field;

#define TYPE(of, path) __typeof__(((of*)0)->path)
#define FIELD(of, name, path) \
  { name, offsetof(of, path), sizeof(TYPE(of, path)), 0, (TYPE(of, path))-1 < (TYPE(of, path))1, 0 }
#define FIELDS(of, name, path, more) \
  { name, offsetof(of, path[0] more), sizeof(TYPE(of, path[0] more)), sizeof(TYPE(of, path[0])), \
    (TYPE(of, path[0] more))-1 < (TYPE(of, path[0] more))1, sizeof(TYPE(of, path)) / sizeof(TYPE(of, path[0])) }

#define S(name) FIELD(H264RawSPS, #name, name)
#define SV(name) FIELD(H264RawSPS, #name, vui.name)
#define SH(name) FIELD(H264RawSPS, #name, vui.nal_hrd_parameters.name)
static const Field SEQUENCE[] = {
  S(profile_idc), S(level_idc), S(reserved_zero_2bits), S(seq_parameter_set_id), S(chroma_format_idc), S(separate_colour_plane_flag),
  S(bit_depth_luma_minus8), S(bit_depth_chroma_minus8), S(qpprime_y_zero_transform_bypass_flag), S(seq_scaling_matrix_present_flag),
  S(log2_max_frame_num_minus4), S(pic_order_cnt_type), S(log2_max_pic_order_cnt_lsb_minus4), S(delta_pic_order_always_zero_flag),
  S(offset_for_non_ref_pic), S(offset_for_top_to_bottom_field), S(num_ref_frames_in_pic_order_cnt_cycle), S(max_num_ref_frames),
  S(pic_width_in_mbs_minus1), S(pic_height_in_map_units_minus1), S(frame_mbs_only_flag), S(mb_adaptive_frame_field_flag),
  S(direct_8x8_inference_flag), S(frame_cropping_flag), S(frame_crop_left_offset), S(frame_crop_right_offset), S(frame_crop_top_offset),
  S(frame_crop_bottom_offset), S(vui_parameters_present_flag),
  FIELDS(H264RawSPS, "offset_for_ref_frame", offset_for_ref_frame, ),
  FIELDS(H264RawSPS, "seq_scaling_list_present_flag", seq_scaling_list_present_flag, ),
  SV(aspect_ratio_idc), SV(video_format), SV(video_full_range_flag), SV(colour_primaries), SV(transfer_characteristics), SV(matrix_coefficients),
  SV(chroma_sample_loc_type_top_field), SV(chroma_sample_loc_type_bottom_field), SV(num_units_in_tick), SV(time_scale), SV(fixed_frame_rate_flag),
  SV(low_delay_hrd_flag), SV(pic_struct_present_flag), SV(bitstream_restriction_flag), SV(motion_vectors_over_pic_boundaries_flag),
  SV(max_bytes_per_pic_denom), SV(max_bits_per_mb_denom), SV(log2_max_mv_length_horizontal), SV(log2_max_mv_length_vertical),
  SV(max_num_reorder_frames), SV(max_dec_frame_buffering), SH(cpb_cnt_minus1), SH(time_offset_length),
  SH(initial_cpb_removal_delay_length_minus1), SH(cpb_removal_delay_length_minus1), SH(dpb_output_delay_length_minus1), {0}
};

#define E(name) FIELD(H264RawSPSExtension, #name, name)
static const Field EXTENSION[] = {
  E(seq_parameter_set_id), E(aux_format_idc), E(bit_depth_aux_minus8), E(alpha_incr_flag), E(alpha_opaque_value), E(alpha_transparent_value),
  E(additional_extension_flag), {0}
};

#define P(name) FIELD(H264RawPPS, #name, name)
static const Field PICTURE[] = {
  P(pic_parameter_set_id), P(seq_parameter_set_id), P(entropy_coding_mode_flag), P(bottom_field_pic_order_in_frame_present_flag),
  P(num_slice_groups_minus1), P(slice_group_map_type), P(slice_group_change_direction_flag), P(slice_group_change_rate_minus1),
  P(pic_size_in_map_units_minus1), P(num_ref_idx_l0_default_active_minus1), P(num_ref_idx_l1_default_active_minus1), P(weighted_pred_flag),
  P(weighted_bipred_idc), P(pic_init_qp_minus26), P(pic_init_qs_minus26), P(chroma_qp_index_offset), P(deblocking_filter_control_present_flag),
  P(constrained_intra_pred_flag), P(redundant_pic_cnt_present_flag), P(transform_8x8_mode_flag), P(pic_scaling_matrix_present_flag),
  P(second_chroma_qp_index_offset),
  FIELDS(H264RawPPS, "run_length_minus1", run_length_minus1, ), FIELDS(H264RawPPS, "top_left", top_left, ),
  FIELDS(H264RawPPS, "bottom_right", bottom_right, ),
  FIELDS(H264RawPPS, "pic_scaling_list_present_flag", pic_scaling_list_present_flag, ), {0}
};

#define L(name) FIELD(H264RawSliceHeader, #name, name)
#define LS(name) FIELDS(H264RawSliceHeader, #name, name, )

static const Field SLICE[] = {
  L(first_mb_in_slice), L(slice_type), L(pic_parameter_set_id), L(colour_plane_id), L(frame_num), L(field_pic_flag), L(bottom_field_flag),
  L(idr_pic_id), L(pic_order_cnt_lsb), L(delta_pic_order_cnt_bottom), L(redundant_pic_cnt), L(direct_spatial_mv_pred_flag),
  L(num_ref_idx_active_override_flag), L(num_ref_idx_l0_active_minus1), L(num_ref_idx_l1_active_minus1), L(ref_pic_list_modification_flag_l0),
  L(ref_pic_list_modification_flag_l1), L(luma_log2_weight_denom), L(chroma_log2_weight_denom), L(no_output_of_prior_pics_flag),
  L(long_term_reference_flag), L(adaptive_ref_pic_marking_mode_flag), L(cabac_init_idc), L(slice_qp_delta), L(sp_for_switch_flag),
  L(slice_qs_delta), L(disable_deblocking_filter_idc), L(slice_alpha_c0_offset_div2), L(slice_beta_offset_div2), L(slice_group_change_cycle),
  LS(delta_pic_order_cnt), LS(luma_weight_l0_flag), LS(chroma_weight_l0_flag), LS(luma_weight_l1_flag), LS(chroma_weight_l1_flag), {0}
};

#define N(name) FIELD(H264RawNALUnitHeader, #name, name)
static const Field UNIT[] = {N(nal_ref_idc), N(nal_unit_type), {0}};

/* The messages of a unit, by their types; those whose numbers FFmpeg keeps in other names have the text's here. */
#define T(name) FIELD(H264RawSEIPicTiming, #name, name)
#define TT(name) {#name, offsetof(H264RawSEIPicTiming, timestamp[0].name), sizeof(((H264RawSEIPicTiming*)0)->timestamp[0].name), 0, 0, 0}
#define R(name) FIELD(H264RawSEIRecoveryPoint, #name, name)
#define G(name) FIELD(H264RawFilmGrainCharacteristics, #name, name)
#define GS(name) FIELDS(H264RawFilmGrainCharacteristics, #name, name, )
#define M(name) FIELD(SEIRawMasteringDisplayColourVolume, #name, name)
#define C(name) FIELD(SEIRawContentLightLevelInfo, #name, name)
static const Field PERIOD[] = {FIELD(H264RawSEIBufferingPeriod, "seq_parameter_set_id", seq_parameter_set_id), {0}};
static const Field TIMING[] = {T(cpb_removal_delay), T(dpb_output_delay), T(pic_struct), FIELDS(H264RawSEIPicTiming, "clock_timestamp_flag", clock_timestamp_flag, ),
  TT(ct_type), TT(nuit_field_based_flag), TT(counting_type), TT(full_timestamp_flag), TT(discontinuity_flag), TT(cnt_dropped_flag), TT(n_frames), TT(seconds_flag),
  TT(seconds_value), TT(minutes_flag), TT(minutes_value), TT(hours_flag), TT(hours_value), {0}};
static const Field REGISTERED[] = {FIELD(SEIRawUserDataRegistered, "itu_t_t35_country_code", itu_t_t35_country_code),
  FIELD(SEIRawUserDataRegistered, "itu_t_t35_country_code_extension_byte", itu_t_t35_country_code_extension_byte), {0}};
static const Field RECOVERY[] = {R(recovery_frame_cnt), R(exact_match_flag), R(broken_link_flag), R(changing_slice_group_idc), {0}};
static const Field GRAIN[] = {G(film_grain_characteristics_cancel_flag), G(film_grain_model_id), G(separate_colour_description_present_flag), G(film_grain_bit_depth_luma_minus8),
  G(film_grain_bit_depth_chroma_minus8), G(film_grain_full_range_flag), G(film_grain_colour_primaries), G(film_grain_transfer_characteristics),
  G(film_grain_matrix_coefficients), G(blending_mode_id), G(log2_scale_factor), GS(comp_model_present_flag), GS(num_intensity_intervals_minus1), GS(num_model_values_minus1),
  G(film_grain_characteristics_repetition_period), {0}};
static const Field MASTERING[] = {FIELDS(SEIRawMasteringDisplayColourVolume, "display_primaries_x", display_primaries_x, ),
  FIELDS(SEIRawMasteringDisplayColourVolume, "display_primaries_y", display_primaries_y, ), M(white_point_x), M(white_point_y), M(max_display_mastering_luminance),
  M(min_display_mastering_luminance), {0}};
static const Field LIGHT[] = {C(max_content_light_level), C(max_pic_average_light_level), {0}};
static const Field TRANSFER[] = {FIELD(SEIRawAlternativeTransferCharacteristics, "preferred_transfer_characteristics", preferred_transfer_characteristics), {0}};

static const Field* fields_of_message(uint32_t type) {
  static const Field NONE[] = {{0}};
  switch (type) {
    case SEI_TYPE_BUFFERING_PERIOD: return PERIOD;
    case SEI_TYPE_PIC_TIMING: return TIMING;
    case SEI_TYPE_USER_DATA_REGISTERED_ITU_T_T35: return REGISTERED;
    case SEI_TYPE_RECOVERY_POINT: return RECOVERY;
    case SEI_TYPE_FILM_GRAIN_CHARACTERISTICS: return GRAIN;
    case SEI_TYPE_MASTERING_DISPLAY_COLOUR_VOLUME: return MASTERING;
    case SEI_TYPE_CONTENT_LIGHT_LEVEL_INFO: return LIGHT;
    case SEI_TYPE_ALTERNATIVE_TRANSFER_CHARACTERISTICS: return TRANSFER;
    default: return NONE;
  }
}

static const Field* fields_of(uint32_t type) {
  switch (type) {
    case H264_NAL_SPS: return SEQUENCE;
    case H264_NAL_SPS_EXT: return EXTENSION;
    case H264_NAL_PPS: return PICTURE;
    case H264_NAL_SLICE: case H264_NAL_IDR_SLICE: case H264_NAL_AUXILIARY_SLICE: return SLICE;
    default: return UNIT;
  }
}

static int64_t number(const uint8_t* at, const Field* of) {
  switch (of->size) {
    case 1: return of->is_signed ? *(const int8_t*)at : *at;
    case 2: return of->is_signed ? *(const int16_t*)at : *(const uint16_t*)at;
    default: return of->is_signed ? *(const int32_t*)at : (int64_t)*(const uint32_t*)at;
  }
}

/* The scaling lists that hold behind the parameter sets, in the order of the lists: `ScalingList4x4[ 1 ][ 15 ]`. FFmpeg has them by their place in a block, and
   those of 8x8 with the three of intra first. */
static int listed(const H264ParamSets* sets, int sequence, int picture, int is_large, int list, int at) {
  static const int LARGE[] = {0, 3, 1, 4, 2, 5};
  const PPS* own = picture >= 0 ? sets->pps_list[picture] : NULL;
  const SPS* of = sequence >= 0 ? sets->sps_list[sequence] : NULL;
  if (is_large) return own ? own->scaling_matrix8[LARGE[list]][ff_zigzag_direct[at]] : of->scaling_matrix8[LARGE[list]][ff_zigzag_direct[at]];
  return own ? own->scaling_matrix4[list][ff_zigzag_scan[at]] : of->scaling_matrix4[list][ff_zigzag_scan[at]];
}

/* The weights of a slice as the decoder has them, with those that the text infers: `luma_weight_l0[ 1 ]`, `chroma_offset_l1[ 0 ][ 1 ]`. */
static int weighted(const char* name, size_t length, int count, int index, int second, const H264PredWeightTable* own, int64_t* value) {
  static const char* const NAMES[] = {"luma_weight_l0", "luma_offset_l0", "luma_weight_l1", "luma_offset_l1", "chroma_weight_l0", "chroma_offset_l0", "chroma_weight_l1", "chroma_offset_l1"};
  int i;
  for (i = 0; i < 8; i++) {
    if (strlen(NAMES[i]) != length || strncmp(NAMES[i], name, length)) continue;
    if (count != (i < 4 ? 1 : 2) || index < 0 || index > 31 || second < 0 || second > 1) return 0;
    *value = i < 4 ? own->luma_weight[index][i / 2][i % 2] : own->chroma_weight[index][(i - 4) / 2][second][i % 2];
    return 1;
  }
  return 0;
}

/* How long the first picture of a period waits, by the message that was read last: where both sets of parameters have such times, those of the second one, which come later. */
static int waited(const char* name, size_t length, int count, int index, const CodedBitstreamH264Context* known, const H264RawSEIBufferingPeriod* own, int64_t* value) {
  const H264RawSPS* of = own->seq_parameter_set_id < H264_MAX_SPS_COUNT ? known->sps[own->seq_parameter_set_id] : NULL;
  int is_second, last;
  if (count != 1 || index < 0 || !of) return 0;
  is_second = of->vui.vcl_hrd_parameters_present_flag;
  last = is_second ? of->vui.vcl_hrd_parameters.cpb_cnt_minus1 : of->vui.nal_hrd_parameters.cpb_cnt_minus1;
  if (index > last) return 0;
  if (length == 25 && !strncmp(name, "initial_cpb_removal_delay", length)) return *value = (is_second ? own->vcl : own->nal).initial_cpb_removal_delay[index], 1;
  if (length == 32 && !strncmp(name, "initial_cpb_removal_delay_offset", length)) return *value = (is_second ? own->vcl : own->nal).initial_cpb_removal_delay_offset[index], 1;
  return 0;
}

/* What a name stands for behind the last unit; 0 when nothing here answers it. */
static int find(const char* name, const CodedBitstreamUnit* last, const CodedBitstreamH264Context* known, const H264ParamSets* sets, int sequence, int picture,
                const H264PredWeightTable* weights, int64_t* value) {
  size_t length = strcspn(name, "[");
  int index = 0, second = 0, count = sscanf(name + length, "[%d][%d]", &index, &second);
  if (weights && weighted(name, length, count, index, second, weights, value)) return 1;
  const Field* own;
  if (count == 2 && !strncmp(name, "ScalingList", 11)) {
    int is_large = name[11] == '8';
    if (index < 0 || index > 5 || second < 0 || second >= (is_large ? 64 : 16)) return 0;
    if (picture >= 0 ? !sets->pps_list[picture] : sequence < 0 || !sets->sps_list[sequence]) return 0;
    *value = listed(sets, sequence, picture, is_large, index, second);
    return 1;
  }
  /* How wide and how high a sample is, which the decoder gives with each picture: 0 and 0 where nobody says it. */
  if (last->type == H264_NAL_SPS && sets->sps_list[sequence] && !strcmp(name, "SampleWidth")) return *value = sets->sps_list[sequence]->vui.sar.num, 1;
  if (last->type == H264_NAL_SPS && sets->sps_list[sequence] && !strcmp(name, "SampleHeight"))
    return *value = sets->sps_list[sequence]->vui.sar.num ? sets->sps_list[sequence]->vui.sar.den : 0, 1;
  if (!last->content) return 0;
  if (last->type == H264_NAL_SEI) {
    const SEIRawMessageList* all = &((const H264RawSEI*)last->content)->message_list;
    const SEIRawMessage* one = all->nb_messages ? &all->messages[all->nb_messages - 1] : NULL;
    if (one && !strcmp(name, "last_payload_type_byte")) return *value = one->payload_type % 255, 1;
    if (one && !strcmp(name, "last_payload_size_byte")) return *value = one->payload_size % 255, 1;
    /* What is not read has no values: FFmpeg passes over it. */
    if (!one || !one->payload) return 0;
    if (one->payload_type == SEI_TYPE_BUFFERING_PERIOD && waited(name, length, count, index, known, one->payload, value)) return 1;
    /* The text has one name for all bytes behind the first sixteen: it stands for the one that was read last. */
    if (one->payload_type == SEI_TYPE_USER_DATA_UNREGISTERED && !strcmp(name, "user_data_payload_byte")) {
      const SEIRawUserDataUnregistered* user = one->payload;
      return user->data_length > 0 ? (*value = user->data[user->data_length - 1], 1) : 0;
    }
    for (own = fields_of_message(one->payload_type); own->name; own++) {
      if (strlen(own->name) != length || strncmp(own->name, name, length) || (count == 1) != (own->count > 0) || (count == 1 && (index < 0 || index >= own->count))) continue;
      *value = number((const uint8_t*)one->payload + own->at + index * own->step, own);
      return 1;
    }
    if (count == 2 && one->payload_type == SEI_TYPE_FILM_GRAIN_CHARACTERISTICS && index >= 0 && index < 3 && second >= 0 && second < 256) {
      const H264RawFilmGrainCharacteristics* grain = one->payload;
      if (!strncmp(name, "intensity_interval_lower_bound", length)) return *value = grain->intensity_interval_lower_bound[index][second], 1;
      if (!strncmp(name, "intensity_interval_upper_bound", length)) return *value = grain->intensity_interval_upper_bound[index][second], 1;
    }
    return 0;
  }
  for (own = UNIT; own->name; own++)
    if (strlen(own->name) == length && !strncmp(own->name, name, length)) {
      *value = number((const uint8_t*)last->content + own->at, own);
      return 1;
    }
  for (own = fields_of(last->type); own->name; own++) {
    if (strlen(own->name) != length || strncmp(own->name, name, length) || (count == 1) != (own->count > 0)) continue;
    /* FFmpeg infers nothing of a buffer that no header tells of. */
    if (last->type == H264_NAL_SPS && own->at >= offsetof(H264RawSPS, vui.nal_hrd_parameters) && own->at < offsetof(H264RawSPS, vui.vcl_hrd_parameters) &&
        !((const H264RawSPS*)last->content)->vui.nal_hrd_parameters_present_flag)
      return 0;
    if (count == 1 && (index < 0 || index >= own->count)) return 0;
    *value = number((const uint8_t*)last->content + own->at + index * own->step, own);
    return 1;
  }
  return 0;
}

/* The parameter sets of a unit once more, by the reader of the decoder: that has what the scaling lists are in the end. It gets the bits before the one that stops. */
static void put(AVCodecContext* context, H264ParamSets* sets, const CodedBitstreamUnit* unit) {
  GetBitContext bits;
  int length = 8 * (int)unit->data_size;
  while (length > 8 && !(unit->data[(length - 1) / 8] >> (7 - (length - 1) % 8) & 1)) length--;
  if (init_get_bits(&bits, unit->data, length - 1) < 0) return;
  skip_bits(&bits, 8);
  if (unit->type == H264_NAL_SPS) ff_h264_decode_seq_parameter_set(&bits, context, sets, 1);
  if (unit->type == H264_NAL_PPS) ff_h264_decode_picture_parameter_set(&bits, context, sets, length - 1);
}

/* Where the weights of the last slice begin, if it has any. */
static GetBitContext table;
static int has_table;

static void trace(void* from, GetBitContext* at, int length, const char* name, const int* subscripts, int64_t value) {
  (void)from, (void)length, (void)subscripts, (void)value;
  if (!strcmp(name, "luma_log2_weight_denom")) table = *at, has_table = 1;
}

/* The weights of a slice, read by the decoder. */
static int weigh(const H264RawSliceHeader* own, const H264ParamSets* sets, H264PredWeightTable* weights) {
  const PPS* picture = sets->pps_list[own->pic_parameter_set_id];
  const int counts[] = {own->num_ref_idx_l0_active_minus1 + 1, own->num_ref_idx_l1_active_minus1 + 1};
  int type = own->slice_type % 5 == 1 ? AV_PICTURE_TYPE_B : AV_PICTURE_TYPE_P;
  return has_table && picture && ff_h264_pred_weight_table(&table, picture->sps, counts, type, weights, PICT_FRAME, NULL) >= 0;
}

static void headers(void) {
  CodedBitstreamContext* reader;
  CodedBitstreamFragment units = {0};
  AVCodecContext* context = avcodec_alloc_context3(NULL);
  H264ParamSets sets = {{0}};
  H264PredWeightTable weights;
  char *names, *name, *rest;
  int i, count = 0, sequence = -1, picture = -1, has_weights = 0;
  const CodedBitstreamUnit* last = NULL;
  if (strcmp(word(), "h264")) fail("no such codec");
  if (!context || ff_cbs_init(&reader, AV_CODEC_ID_H264, NULL) < 0) fail("no memory");
  reader->trace_enable = 1;
  reader->trace_read_callback = trace;
  units.data_ref = bytes(&units.data_size);
  units.data = units.data_ref->data;
  names = word();
  *wrong = 0;
  if (reader->codec->split_fragment(reader, &units, 0) < 0) {
    error("no units");
    goto end;
  }
  for (i = 0; i < units.nb_units; i++) {
    int found;
    /* The decoder passes over these. */
    if (units.units[i].type == H264_NAL_SPS_EXT || units.units[i].type == H264_NAL_AUXILIARY_SLICE) continue;
    *wrong = 0;
    has_table = 0;
    found = reader->codec->read_unit(reader, &units.units[i]);
    if (found == AVERROR(ENOSYS) || found == AVERROR(EAGAIN)) continue;
    if (found < 0) {
      error("a unit is refused");
      goto end;
    }
    last = &units.units[i];
    put(context, &sets, last);
    if (last->type == H264_NAL_SPS) sequence = ((const H264RawSPS*)last->content)->seq_parameter_set_id, picture = -1;
    if (last->type == H264_NAL_PPS) picture = ((const H264RawPPS*)last->content)->pic_parameter_set_id;
    if (last->type == H264_NAL_SLICE || last->type == H264_NAL_IDR_SLICE) {
      const H264RawSliceHeader* own = &((const H264RawSlice*)last->content)->header;
      picture = own->pic_parameter_set_id;
      has_weights = weigh(own, &sets, &weights);
    }
  }
  if (!last) {
    error("no unit is read");
    goto end;
  }
  rest = names;
  while ((name = strsep(&rest, ","))) {
    int64_t value = 0;
    if (!find(name, last, reader->priv_data, &sets, sequence, picture, has_weights ? &weights : NULL, &value)) {
      printf("%s\"unasked\": \"%s\"}\n", count ? ", " : "{", name);
      goto end;
    }
    printf("%s\"%s\": %lld", count++ ? ", " : "{", name, (long long)value);
  }
  printf("}\n");
end:
  ff_h264_ps_uninit(&sets);
  ff_cbs_fragment_free(&units);
  ff_cbs_close(&reader);
  avcodec_free_context(&context);
}

/* The samples of a frame, as they are shown. */
/* A stream without color has one plane; FFmpeg puts two gray ones behind it, which are not of the stream. */
static void add(struct AVMD5* sum, const AVFrame* frame, int is_gray) {
  const AVPixFmtDescriptor* format = av_pix_fmt_desc_get(frame->format);
  int p, y;
  for (p = 0; p < (is_gray ? 1 : format->nb_components); p++) {
    int width = p ? AV_CEIL_RSHIFT(frame->width, format->log2_chroma_w) : frame->width;
    int height = p ? AV_CEIL_RSHIFT(frame->height, format->log2_chroma_h) : frame->height;
    for (y = 0; y < height; y++)
      av_md5_update(sum, frame->data[p] + y * frame->linesize[p], width * (format->comp[p].depth > 8 ? 2 : 1));
  }
}

static void pictures(void) {
  const char* codec = strtok(NULL, BETWEEN);
  const char* digits = strtok(NULL, BETWEEN);
  AVCodecContext* context;
  AVCodecParserContext* parser;
  AVPacket* packet = av_packet_alloc();
  AVFrame* frame = av_frame_alloc();
  struct AVMD5* sum = av_md5_alloc();
  uint8_t *data, *rest, digest[16];
  size_t size, i;
  int count = 0, is_wrong = 0, is_last = 0, is_over = 0;
  if (!codec || strcmp(codec, "h264") || !digits) fail("no such question");
  size = strlen(digits) / 2;
  data = av_mallocz(size + AV_INPUT_BUFFER_PADDING_SIZE);
  for (i = 0; i < size; i++) data[i] = digit(digits[2 * i]) << 4 | digit(digits[2 * i + 1]);
  *wrong = 0;
  context = avcodec_alloc_context3(avcodec_find_decoder(AV_CODEC_ID_H264));
  context->thread_count = 1;
  /* It waits with a picture for as many as the level allows, as the text does, and doesn't guess how many are out of order. */
  context->strict_std_compliance = FF_COMPLIANCE_STRICT;
  context->err_recognition = AV_EF_EXPLODE | AV_EF_BITSTREAM | AV_EF_BUFFER | AV_EF_CAREFUL;
  /* What is cut off at the left begins at any sample. */
  context->flags |= AV_CODEC_FLAG_BITEXACT | AV_CODEC_FLAG_UNALIGNED;
  if (avcodec_open2(context, NULL, NULL) < 0) fail("the decoder does not open");
  parser = av_parser_init(AV_CODEC_ID_H264);
  av_md5_init(sum);
  for (rest = data; !is_over;) {
    int used = av_parser_parse2(parser, context, &packet->data, &packet->size, rest, size, AV_NOPTS_VALUE, AV_NOPTS_VALUE, 0);
    /* The parser gives its last unit when it is asked with nothing. */
    is_over = is_last && !packet->size;
    is_last = !size;
    rest += used, size -= used;
    if (!packet->size && !is_over) continue;
    is_wrong |= avcodec_send_packet(context, is_over ? NULL : packet) < 0;
    while (!avcodec_receive_frame(context, frame)) {
      const H264Context* own = context->priv_data;
      count++, is_wrong |= !!frame->decode_error_flags;
      add(sum, frame, own->ps.sps && !own->ps.sps->chroma_format_idc);
    }
  }
  av_md5_final(sum, digest);
  if (is_wrong || *wrong || !count) error("no picture");
  else {
    printf("{\"frames\": %d, \"md5\": \"", count);
    for (i = 0; i < 16; i++) printf("%02x", digest[i]);
    printf("\"}\n");
  }
  av_free(data);
  av_free(sum);
  av_parser_close(parser);
  av_packet_free(&packet);
  av_frame_free(&frame);
  avcodec_free_context(&context);
}

int main(void) {
  char* line = NULL;
  size_t size = 0;
  av_log_set_callback(hear);
  while (getline(&line, &size, stdin) > 0) {
    char* what = strtok(line, BETWEEN);
    if (!what) continue;
    if (!strcmp(what, "version")) printf("{\"version\": \"%s\"}\n", av_version_info());
    else if (!strcmp(what, "headers")) headers();
    else if (!strcmp(what, "pictures")) pictures();
    else fail("no such question");
    fflush(stdout);
  }
  free(line);
  return 0;
}
