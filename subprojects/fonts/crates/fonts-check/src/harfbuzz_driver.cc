/* What HarfBuzz makes of a font's `MATH` and of its color glyphs (spec 064 FR18, FR5), for `fonts-check compare mathematics` and `compare colors`: compiled by `harfbuzz.rs` with the pinned sources of
 * HarfBuzz, whose file `harfbuzz.cc` has all others. Each line that it reads is a string of JSON:
 *
 * `"math|<path>|<pixels per em, or 0>|<glyph>|<heights, with commas>"`: a line with the constants in the order of the table, and for the glyph its corrections, its kerning at the heights in the order of
 * the corners, and for both directions its variants and parts; or null for a font without the table.
 *
 * `"paint|<path>|<glyph>|<places on the axes in 1/16384, with commas>"`: what the glyph's paints are, one behind the other, with the transform that each is under put together from all around it; or null
 * for a glyph without colors.
 *
 * `"outlines|<path>|<the first glyph>|<how many>|<places on the axes in 65536ths, with commas>|<the normalized place in 1/16384>"`: the normalized place that HarfBuzz has, and at the one that was given
 * for each glyph its advance and its path in units of the font: for
 * each contour its first point and the points of each line and curve. Null for a glyph that it doesn't draw. Without a normalized place it has its own.
 *
 * `"lines|<path>|<places>"`: its ascender, its descender and the gap between two lines, in units of the font.
 *
 * `"picture|<path>|<glyph>|<pixels per em>"`: the size of the PNG of a glyph, of `sbix` or of `CBDT`, and where it is in units of the font: its left edge, its upper edge, its width and its height; or null.
 *
 * `"color|<path>|<glyph>|<x>|<y>"`: the color of a color glyph at a point by HarfBuzz's own rasterizer, in 255ths and multiplied by alpha; or null.
 *
 * `"shape|<path>|<which font of a collection>|<before>|<text>|<after>|<direction>|<script>|<language>|<features>|<axes>|<cluster level>|<flags>|<pixels per em>|<65536ths of a point>|<width>|<height>"`: what
 * becomes of a text: its direction, and for each glyph its number, its name, its cluster, how far it is moved across and up, and how far the pen goes across and up, for an em as large as the last two
 * numbers, or as the font has it where they are 0. Characters are numbers with commas, a feature is `<tag>:<value>:<first>:<last, or -1>`, an axis `<tag>:<65536ths>`; what is empty HarfBuzz guesses. */

#include "hb-ot.h"
#include "hb.h"

#include "hb-raster.h"

#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>

static std::vector<std::string> split(const std::string &s, char at) {
  std::vector<std::string> all(1);
  for (char c : s)
    if (c == at) all.emplace_back();
    else all.back() += c;
  return all;
}

struct Font {
  hb_blob_t *blob;
  hb_face_t *face;
  hb_font_t *font;
  explicit Font(const std::string &path) : blob(hb_blob_create_from_file(path.c_str())), face(hb_face_create(blob, 0)), font(hb_font_create(face)) {}
  ~Font() {
    hb_font_destroy(font);
    hb_face_destroy(face);
    hb_blob_destroy(blob);
  }
};

static std::string numbers(const std::vector<long> &all) {
  std::string out = "[";
  for (size_t i = 0; i < all.size(); i++) out += (i ? "," : "") + std::to_string(all[i]);
  return out + "]";
}

/* What a glyph has for growing in a direction. */
static std::string growing(hb_font_t *font, hb_codepoint_t glyph, hb_direction_t direction) {
  std::string out = "{\"variants\":[";
  unsigned total = hb_ot_math_get_glyph_variants(font, glyph, direction, 0, nullptr, nullptr);
  for (unsigned i = 0; i < total; i++) {
    unsigned one = 1;
    hb_ot_math_glyph_variant_t v;
    hb_ot_math_get_glyph_variants(font, glyph, direction, i, &one, &v);
    out += (i ? "," : "") + numbers({(long)v.glyph, v.advance});
  }
  out += "],\"parts\":[";
  hb_position_t correction = 0;
  total = hb_ot_math_get_glyph_assembly(font, glyph, direction, 0, nullptr, nullptr, &correction);
  for (unsigned i = 0; i < total; i++) {
    unsigned one = 1;
    hb_ot_math_glyph_part_t p;
    hb_ot_math_get_glyph_assembly(font, glyph, direction, i, &one, &p, nullptr);
    out += (i ? "," : "") + numbers({(long)p.glyph, p.start_connector_length, p.end_connector_length, p.full_advance, (long)p.flags});
  }
  return out + "],\"correction\":" + std::to_string(correction) + ",\"least\":" + std::to_string(hb_ot_math_get_min_connector_overlap(font, direction)) + "}";
}

static std::string math(const std::vector<std::string> &asked) {
  Font f(asked[1]);
  if (!hb_ot_math_has_data(f.face)) return "null";
  unsigned ppem = (unsigned)atoi(asked[2].c_str());
  hb_font_set_ppem(f.font, ppem, ppem);
  hb_codepoint_t glyph = (hb_codepoint_t)atoi(asked[3].c_str());
  std::vector<long> constants;
  for (int c = HB_OT_MATH_CONSTANT_SCRIPT_PERCENT_SCALE_DOWN; c <= HB_OT_MATH_CONSTANT_RADICAL_DEGREE_BOTTOM_RAISE_PERCENT; c++)
    constants.push_back(hb_ot_math_get_constant(f.font, (hb_ot_math_constant_t)c));
  std::string out = "{\"constants\":" + numbers(constants) + ",\"italics\":" + std::to_string(hb_ot_math_get_glyph_italics_correction(f.font, glyph)) +
                    ",\"accent\":" + std::to_string(hb_ot_math_get_glyph_top_accent_attachment(f.font, glyph)) +
                    ",\"extended\":" + (hb_ot_math_is_glyph_extended_shape(f.face, glyph) ? "true" : "false") + ",\"kerns\":[";
  for (int corner = 0; corner < 4; corner++) {
    std::vector<long> kerns;
    for (const std::string &h : split(asked[4], ',')) kerns.push_back(hb_ot_math_get_glyph_kerning(f.font, glyph, (hb_ot_math_kern_t)corner, atoi(h.c_str())));
    out += (corner ? "," : "") + numbers(kerns);
  }
  return out + "],\"up\":" + growing(f.font, glyph, HB_DIRECTION_TTB) + ",\"along\":" + growing(f.font, glyph, HB_DIRECTION_LTR) + "}";
}

/* Transforms: where (x, y) goes is (xx x + xy y + dx, yx x + yy y + dy). */
struct Matrix {
  double xx = 1, yx = 0, xy = 0, yy = 1, dx = 0, dy = 0;
};

struct Painting {
  std::vector<Matrix> transforms = {Matrix()};
  std::string out;
  void add(const std::string &kind, const std::string &rest) {
    const Matrix &m = transforms.back();
    char buffer[400];
    snprintf(buffer, sizeof buffer, "%s[\"%s\",[%.9g,%.9g,%.9g,%.9g,%.9g,%.9g]", out.empty() ? "" : ",", kind.c_str(), m.xx, m.yx, m.xy, m.yy, m.dx, m.dy);
    out += buffer + rest + "]";
  }
};

static std::string floats(const std::vector<double> &all) {
  std::string out = ",[";
  char buffer[64];
  for (size_t i = 0; i < all.size(); i++) {
    snprintf(buffer, sizeof buffer, "%s%.9g", i ? "," : "", all[i]);
    out += buffer;
  }
  return out + "]";
}

static std::string color(bool is_foreground, hb_color_t c) {
  return floats({is_foreground ? 1.0 : 0.0, (double)hb_color_get_red(c), (double)hb_color_get_green(c), (double)hb_color_get_blue(c), (double)hb_color_get_alpha(c)});
}

static std::string line(hb_color_line_t *l) {
  unsigned count = hb_color_line_get_color_stops(l, 0, nullptr, nullptr);
  std::vector<hb_color_stop_t> stops(count);
  hb_color_line_get_color_stops(l, 0, &count, stops.data());
  std::string out = "," + std::to_string((int)hb_color_line_get_extend(l)) + ",[";
  for (unsigned i = 0; i < count; i++) {
    std::string stop = floats({(double)stops[i].offset}) + color(stops[i].is_foreground, stops[i].color);
    out += (i ? ",[" : "[") + stop.substr(1) + "]";
  }
  return out + "]";
}

static Painting *of(void *data) { return static_cast<Painting *>(data); }

static hb_paint_funcs_t *paint_funcs() {
  hb_paint_funcs_t *f = hb_paint_funcs_create();
  hb_paint_funcs_set_push_transform_func(
      f,
      [](hb_paint_funcs_t *, void *data, float xx, float yx, float xy, float yy, float dx, float dy, void *) {
        const Matrix m = of(data)->transforms.back();
        Matrix n;
        n.xx = m.xx * xx + m.xy * yx;
        n.yx = m.yx * xx + m.yy * yx;
        n.xy = m.xx * xy + m.xy * yy;
        n.yy = m.yx * xy + m.yy * yy;
        n.dx = m.xx * dx + m.xy * dy + m.dx;
        n.dy = m.yx * dx + m.yy * dy + m.dy;
        of(data)->transforms.push_back(n);
      },
      nullptr, nullptr);
  hb_paint_funcs_set_pop_transform_func(f, [](hb_paint_funcs_t *, void *data, void *) { of(data)->transforms.pop_back(); }, nullptr, nullptr);
  hb_paint_funcs_set_push_clip_glyph_func(
      f, [](hb_paint_funcs_t *, void *data, hb_codepoint_t glyph, hb_font_t *, void *) { of(data)->add("glyph", "," + std::to_string(glyph)); }, nullptr, nullptr);
  hb_paint_funcs_set_push_clip_rectangle_func(
      f, [](hb_paint_funcs_t *, void *data, float xmin, float ymin, float xmax, float ymax, void *) { of(data)->add("box", floats({xmin, ymin, xmax, ymax})); }, nullptr, nullptr);
  hb_paint_funcs_set_pop_clip_func(f, [](hb_paint_funcs_t *, void *data, void *) { of(data)->add("end", ""); }, nullptr, nullptr);
  hb_paint_funcs_set_color_func(f, [](hb_paint_funcs_t *, void *data, hb_bool_t is_foreground, hb_color_t c, void *) { of(data)->add("solid", color(is_foreground, c)); }, nullptr, nullptr);
  hb_paint_funcs_set_linear_gradient_func(
      f,
      [](hb_paint_funcs_t *, void *data, hb_color_line_t *l, float x0, float y0, float x1, float y1, float x2, float y2, void *) {
        of(data)->add("linear", floats({x0, y0, x1, y1, x2, y2}) + line(l));
      },
      nullptr, nullptr);
  hb_paint_funcs_set_radial_gradient_func(
      f,
      [](hb_paint_funcs_t *, void *data, hb_color_line_t *l, float x0, float y0, float r0, float x1, float y1, float r1, void *) {
        of(data)->add("radial", floats({x0, y0, r0, x1, y1, r1}) + line(l));
      },
      nullptr, nullptr);
  /* angles in half turns, as the font has them */
  hb_paint_funcs_set_sweep_gradient_func(
      f,
      [](hb_paint_funcs_t *, void *data, hb_color_line_t *l, float x0, float y0, float start, float end, void *) {
        of(data)->add("sweep", floats({x0, y0, start / M_PI, end / M_PI}) + line(l));
      },
      nullptr, nullptr);
  hb_paint_funcs_set_push_group_func(f, [](hb_paint_funcs_t *, void *data, void *) { of(data)->add("group", ""); }, nullptr, nullptr);
  hb_paint_funcs_set_pop_group_func(
      f, [](hb_paint_funcs_t *, void *data, hb_paint_composite_mode_t mode, void *) { of(data)->add("mode", "," + std::to_string((int)mode)); }, nullptr, nullptr);
  return f;
}

static std::string paint(const std::vector<std::string> &asked, hb_paint_funcs_t *funcs) {
  Font f(asked[1]);
  std::vector<int> places;
  if (!asked[3].empty())
    for (const std::string &p : split(asked[3], ',')) places.push_back(atoi(p.c_str()));
  if (!places.empty()) hb_font_set_var_coords_normalized(f.font, places.data(), (unsigned)places.size());
  hb_codepoint_t glyph = (hb_codepoint_t)atoi(asked[2].c_str());
  Painting painting;
  /* a color that no palette of a test has, for the color of the text */
  if (!hb_font_paint_glyph_or_fail(f.font, glyph, funcs, &painting, 0, HB_COLOR(0, 0, 0, 255))) return "null";
  return "[" + painting.out + "]";
}

/* As many steps as HarfBuzz is asked for in a unit of the font, so that its whole numbers are no coarser than that. */
static const int STEPS = 64;

/* The contours of a path, each as a list whose first element is its first point. */
struct Contours {
  std::string out;
  void add(std::vector<double> numbers, bool begins) {
    if (begins) out += out.empty() ? "[" : "],[";
    else out += ",";
    for (double &n : numbers) n /= STEPS;
    out += floats(numbers).substr(1);
  }
};

static Contours *path_of(void *data) { return static_cast<Contours *>(data); }

static hb_draw_funcs_t *draw_funcs() {
  hb_draw_funcs_t *f = hb_draw_funcs_create();
  hb_draw_funcs_set_move_to_func(
      f, [](hb_draw_funcs_t *, void *data, hb_draw_state_t *, float x, float y, void *) { path_of(data)->add({x, y}, true); }, nullptr, nullptr);
  hb_draw_funcs_set_line_to_func(
      f, [](hb_draw_funcs_t *, void *data, hb_draw_state_t *, float x, float y, void *) { path_of(data)->add({x, y}, false); }, nullptr, nullptr);
  hb_draw_funcs_set_quadratic_to_func(
      f, [](hb_draw_funcs_t *, void *data, hb_draw_state_t *, float a, float b, float x, float y, void *) { path_of(data)->add({a, b, x, y}, false); }, nullptr, nullptr);
  hb_draw_funcs_set_cubic_to_func(
      f, [](hb_draw_funcs_t *, void *data, hb_draw_state_t *, float a, float b, float c, float d, float x, float y, void *) { path_of(data)->add({a, b, c, d, x, y}, false); },
      nullptr, nullptr);
  return f;
}

static std::string outlines(const std::vector<std::string> &asked, hb_draw_funcs_t *funcs) {
  Font f(asked[1]);
  std::vector<float> places;
  if (!asked[4].empty())
    for (const std::string &p : split(asked[4], ',')) places.push_back((float)(atof(p.c_str()) / 65536));
  if (!places.empty()) hb_font_set_var_coords_design(f.font, places.data(), (unsigned)places.size());
  unsigned first = (unsigned)atoi(asked[2].c_str()), count = (unsigned)atoi(asked[3].c_str());
  unsigned axes = 0;
  const int *own = hb_font_get_var_coords_normalized(f.font, &axes);
  std::string out = "{\"place\":" + numbers(std::vector<long>(own, own + axes)) + ",\"glyphs\":[";
  const int scale = STEPS * (int)hb_face_get_upem(f.face);
  hb_font_set_scale(f.font, scale, scale);
  std::vector<int> normalized;
  if (!asked[5].empty())
    for (const std::string &p : split(asked[5], ',')) normalized.push_back(atoi(p.c_str()));
  if (!normalized.empty()) hb_font_set_var_coords_normalized(f.font, normalized.data(), (unsigned)normalized.size());
  for (unsigned g = first; g < first + count; g++) {
    Contours contours;
    if (g > first) out += ",";
    if (!hb_font_draw_glyph_or_fail(f.font, g, funcs, &contours)) {
      out += "null";
      continue;
    }
    char advance[64];
    snprintf(advance, sizeof advance, "%.9g", hb_font_get_glyph_h_advance(f.font, g) / (double)STEPS);
    out += std::string("{\"advance\":") + advance + ",\"path\":[" + contours.out + (contours.out.empty() ? "" : "]") + "]}";
  }
  return out + "]}";
}

static std::string lines(const std::vector<std::string> &asked) {
  Font f(asked[1]);
  std::vector<float> places;
  if (!asked[2].empty())
    for (const std::string &p : split(asked[2], ',')) places.push_back((float)(atof(p.c_str()) / 65536));
  if (!places.empty()) hb_font_set_var_coords_design(f.font, places.data(), (unsigned)places.size());
  hb_font_extents_t e;
  hb_font_get_extents_for_direction(f.font, HB_DIRECTION_LTR, &e);
  return numbers({e.ascender, e.descender, e.line_gap});
}

static std::string picture(const std::vector<std::string> &asked) {
  Font f(asked[1]);
  hb_codepoint_t glyph = (hb_codepoint_t)atoi(asked[2].c_str());
  unsigned ppem = (unsigned)atoi(asked[3].c_str());
  hb_font_set_ppem(f.font, ppem, ppem);
  hb_blob_t *png = hb_ot_color_glyph_reference_png(f.font, glyph);
  unsigned length;
  const unsigned char *data = (const unsigned char *)hb_blob_get_data(png, &length);
  auto number = [&](unsigned at) { return length < at + 4 ? 0 : (long)data[at] << 24 | data[at + 1] << 16 | data[at + 2] << 8 | data[at + 3]; };
  const long wide = number(16), high = number(20);
  hb_blob_destroy(png);
  hb_glyph_extents_t box;
  if (!length || !hb_font_get_glyph_extents(f.font, glyph, &box)) return "null";
  return numbers({wide, high, box.x_bearing, box.y_bearing, box.width, box.height});
}

/* A pixel of ten units, whose middle is the point. */
static std::string color_at(const std::vector<std::string> &asked) {
  Font f(asked[1]);
  hb_raster_paint_t *paint = hb_raster_paint_create_or_fail();
  hb_raster_extents_t extents = {(int)floor(atof(asked[3].c_str()) / 10) - 1, (int)floor(atof(asked[4].c_str()) / 10) - 1, 3, 3, 0};
  hb_raster_paint_set_extents(paint, &extents);
  hb_raster_paint_set_transform(paint, 0.1f, 0, 0, 0.1f, 0, 0);
  std::string out = "null";
  if (hb_raster_paint_glyph_or_fail(paint, f.font, (hb_codepoint_t)atoi(asked[2].c_str()))) {
    hb_raster_image_t *image = hb_raster_paint_render(paint);
    hb_raster_image_get_extents(image, &extents);
    const unsigned char *pixel = hb_raster_image_get_buffer(image) + extents.stride + 4;
    out = numbers({pixel[2], pixel[1], pixel[0], pixel[3]});
    hb_raster_image_destroy(image);
  }
  hb_raster_paint_destroy(paint);
  return out;
}

static std::vector<hb_codepoint_t> characters(const std::string &s) {
  std::vector<hb_codepoint_t> all;
  if (s.empty()) return all;
  for (const std::string &one : split(s, ',')) all.push_back((hb_codepoint_t)strtoul(one.c_str(), nullptr, 10));
  return all;
}

static std::string shaped(const std::vector<std::string> &asked) {
  hb_blob_t *blob = hb_blob_create_from_file(asked[1].c_str());
  hb_face_t *face = hb_face_create(blob, (unsigned)atoi(asked[2].c_str()));
  hb_font_t *font = hb_font_create(face);
  int width = atoi(asked[15].c_str()), height = atoi(asked[16].c_str());
  if (width && height) hb_font_set_scale(font, width, height);
  unsigned ppem = (unsigned)atoi(asked[13].c_str());
  hb_font_set_ppem(font, ppem, ppem);
  hb_font_set_ptem(font, (float)(atof(asked[14].c_str()) / 65536));
  std::vector<hb_variation_t> axes;
  for (const std::string &one : split(asked[10], ',')) {
    if (one.empty()) continue;
    std::vector<std::string> own = split(one, ':');
    axes.push_back({hb_tag_from_string(own[0].c_str(), -1), (float)(atof(own[1].c_str()) / 65536)});
  }
  hb_font_set_variations(font, axes.data(), (unsigned)axes.size());
  std::vector<hb_feature_t> features;
  for (const std::string &one : split(asked[9], ',')) {
    if (one.empty()) continue;
    std::vector<std::string> own = split(one, ':');
    // characters have their numbers from the first one before the text on
    unsigned more = (unsigned)characters(asked[3]).size(), start = (unsigned)atoi(own[2].c_str());
    unsigned end = own[3] == "-1" ? HB_FEATURE_GLOBAL_END : (unsigned)atoi(own[3].c_str()) + more;
    features.push_back({hb_tag_from_string(own[0].c_str(), -1), (uint32_t)atoi(own[1].c_str()), start || end != HB_FEATURE_GLOBAL_END ? start + more : 0, end});
  }
  std::vector<hb_codepoint_t> before = characters(asked[3]), text = characters(asked[4]), after = characters(asked[5]), all = before;
  all.insert(all.end(), text.begin(), text.end());
  all.insert(all.end(), after.begin(), after.end());
  hb_buffer_t *buffer = hb_buffer_create();
  hb_buffer_set_cluster_level(buffer, (hb_buffer_cluster_level_t)atoi(asked[11].c_str()));
  hb_buffer_set_flags(buffer, (hb_buffer_flags_t)atoi(asked[12].c_str()));
  hb_buffer_add_codepoints(buffer, all.data(), (int)all.size(), (unsigned)before.size(), (int)text.size());
  if (!asked[6].empty()) hb_buffer_set_direction(buffer, hb_direction_from_string(asked[6].c_str(), -1));
  if (!asked[7].empty()) hb_buffer_set_script(buffer, hb_script_from_string(asked[7].c_str(), -1));
  if (!asked[8].empty()) hb_buffer_set_language(buffer, hb_language_from_string(asked[8].c_str(), -1));
  hb_buffer_guess_segment_properties(buffer);
  const char *shapers[] = {"ot", nullptr};
  std::string out = "null";
  if (hb_shape_full(font, buffer, features.data(), (unsigned)features.size(), shapers)) {
    unsigned count = 0;
    const hb_glyph_info_t *infos = hb_buffer_get_glyph_infos(buffer, &count);
    const hb_glyph_position_t *places = hb_buffer_get_glyph_positions(buffer, &count);
    out = std::string("{\"direction\":\"") + hb_direction_to_string(hb_buffer_get_direction(buffer)) + "\",\"unitsPerEm\":" + std::to_string(hb_face_get_upem(face)) + ",\"glyphs\":[";
    for (unsigned i = 0; i < count; i++) {
      char name[128];
      hb_font_glyph_to_string(font, infos[i].codepoint, name, sizeof name);
      std::string own;
      for (const char *c = name; *c; c++) own += *c == '"' || *c == '\\' ? std::string("\\") + *c : std::string(1, *c);
      out += std::string(i ? "," : "") + "[" + std::to_string(infos[i].codepoint) + ",\"" + own + "\"," + std::to_string((long)infos[i].cluster - (long)before.size()) + "," + std::to_string(places[i].x_offset) + "," +
             std::to_string(places[i].y_offset) + "," + std::to_string(places[i].x_advance) + "," + std::to_string(places[i].y_advance) + "]";
    }
    out += "]}";
  }
  hb_buffer_destroy(buffer);
  hb_font_destroy(font);
  hb_face_destroy(face);
  hb_blob_destroy(blob);
  return out;
}

int main() {
  hb_paint_funcs_t *funcs = paint_funcs();
  hb_draw_funcs_t *drawn = draw_funcs();
  std::string line;
  for (int c; (c = getchar()) != EOF;) {
    if (c != '\n') {
      if (c != '"') line += (char)c;
      continue;
    }
    std::vector<std::string> asked = split(line, '|');
    line.clear();
    std::string answer;
    if (asked[0] == "math" && asked.size() == 5) answer = math(asked);
    else if (asked[0] == "paint" && asked.size() == 4) answer = paint(asked, funcs);
    else if (asked[0] == "outlines" && asked.size() == 6) answer = outlines(asked, drawn);
    else if (asked[0] == "lines" && asked.size() == 3) answer = lines(asked);
    else if (asked[0] == "picture" && asked.size() == 4) answer = picture(asked);
    else if (asked[0] == "color" && asked.size() == 5) answer = color_at(asked);
    else if (asked[0] == "shape" && asked.size() == 17) answer = shaped(asked);
    else return 2;
    puts(answer.c_str());
    fflush(stdout);
  }
  return 0;
}
