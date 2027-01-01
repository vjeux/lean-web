/* What FreeType makes of the embedded bitmaps and of the outlines of a font (spec 064 FR2, FR3, FR21), for `fonts-check compare bitmaps` and `compare outlines`: compiled with the pinned sources of
 * FreeType by `engines.rs`, with the modules of `modules.h`. Each line that it reads is a string of JSON:
 *
 * `"<path>|<pixels per em>|<glyphs>|<1 for colors>"`: a line with a value for each glyph from 0 on: null where FreeType has no bitmap, or its size, where it is for text across and down, and its pixels
 * from the top, each as the strike has it: 0 or 1, of 4 or of 16 grays, of 256, or red, green, blue and alpha in one number. FreeType's own way of choosing a strike is what it is compared as: the size of
 * the strike itself.
 *
 * `"outlines|<path>|<the first glyph>|<how many>|<places on the axes in 65536ths, with commas>|<the normalized place in 1/16384>"`: what FreeType has for the normalized place, and at the one that was given
 * for each glyph its advance, its points, each with what it is, 1 on the
 * curve, 0 for a curve of three points and 2 for one of four, and the last point of each contour; in 64ths of a pixel, at as many pixels per em as the font has units, and not fitted to the grid. Null for
 * a glyph that it doesn't load. FreeType has 16 bits behind the point for a normalized number, and here 14, as the page asks for. Without a normalized place it has its own.
 *
 * `"hinted|<path>|<the first glyph>|<how many>|<64ths of a pixel for an em, across>|<and up>|<the interpreter's version>|<the number of the target>|<places>|<the normalized place>"`: the same for glyphs
 * that their instructions have fitted to the grid, in 64ths of a pixel at that size, with the advance that they have then.
 *
 * `"lines|<path>|<places>"`: its ascender, its descender and the gap between two lines, in units of the font. `"gasp|<path>|<pixels per em>"`: the flags that it has for a size, or -1. Both are null for a font
 * that it doesn't open.
 *
 * `"picture|<path>|<glyph>|<pixels per em>"`: the picture of a glyph in `sbix` or `CBDT`: its strike, its size, where its lower left corner is in pixels of the strike, and the number of its first pixel, which is another one than 0 when the
 * picture is turned around (`png_stand_in.h`).
 *
 * `"paint|<path>|<glyph>|<places on the axes in 1/16384, with commas>"`: what the glyph's paints are, in the form of `harfbuzz_driver.cc`. FreeType gives one paint after the other, and who draws them
 * walks over them, which is done here as Skia does it (`SkFontHost_FreeType_common.cpp`). It walks over a glyph without a clip box once to find its bounds, and draws nothing of one that has none (`has_bounds`), which is an error here. Then a paint
 * inside of itself is left out, and a `stop` is where Skia draws nothing more, and keeps what it has drawn before: where FreeType gives no paint, a color is not in the palette, or a line has no stop. */

#include <ft2build.h>
#include FT_COLOR_H
#include FT_FREETYPE_H
#include FT_GASP_H
#include FT_MODULE_H
#include FT_MULTIPLE_MASTERS_H

#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static unsigned long pixel(const FT_Bitmap *b, unsigned row, unsigned column) {
  const unsigned char *line = b->buffer + (long)row * b->pitch;
  switch (b->pixel_mode) {
  case FT_PIXEL_MODE_MONO: return (line[column / 8] >> (7 - column % 8)) & 1;
  case FT_PIXEL_MODE_GRAY2: return (line[column / 4] >> (6 - 2 * (column % 4))) & 3;
  case FT_PIXEL_MODE_GRAY4: return (line[column / 2] >> (4 - 4 * (column % 2))) & 15;
  case FT_PIXEL_MODE_BGRA: {
    const unsigned char *p = line + 4 * column;
    return ((unsigned long)p[2] << 24) | ((unsigned long)p[1] << 16) | ((unsigned long)p[0] << 8) | p[3];
  }
  default: return line[column];
  }
}

static unsigned numbers(char *text, FT_Fixed *all) {
  unsigned count = 0;
  for (char *p = text ? strtok(text, ",") : NULL; p && count < 64; p = strtok(NULL, ",")) all[count++] = atol(p);
  return count;
}

static void outlines(FT_Library library, const char *path, unsigned first, unsigned count, char *places, char *normalized) {
  FT_Face face;
  FT_Fixed all[64], own[64];
  unsigned axes = numbers(places, all), given = numbers(normalized, own);
  int is_there = FT_New_Face(library, path, 0, &face) == 0;
  int is_ready = is_there && !FT_Set_Pixel_Sizes(face, face->units_per_EM, face->units_per_EM);
  printf("{\"place\":[");
  if (is_ready && axes) {
    is_ready = !FT_Set_Var_Design_Coordinates(face, axes, all) && !FT_Get_Var_Blend_Coordinates(face, axes, all);
    for (unsigned i = 0; i < axes; i++) {
      if (is_ready) printf("%s%ld", i ? "," : "", (all[i] + 2) >> 2);
      own[i] *= 4;
    }
    is_ready = is_ready && (!given || !FT_Set_Var_Blend_Coordinates(face, axes, own));
  }
  printf("],\"glyphs\":[");
  for (unsigned g = first; g < first + count; g++) {
    if (g > first) putchar(',');
    if (!is_ready || FT_Load_Glyph(face, g, FT_LOAD_NO_HINTING | FT_LOAD_NO_BITMAP) || face->glyph->format != FT_GLYPH_FORMAT_OUTLINE) {
      printf("null");
      continue;
    }
    const FT_Outline *o = &face->glyph->outline;
    printf("{\"advance\":%.4f,\"points\":[", (double)face->glyph->linearHoriAdvance / 65536);
    for (int i = 0; i < o->n_points; i++) printf("%s[%ld,%ld,%d]", i ? "," : "", o->points[i].x, o->points[i].y, o->tags[i] & 3);
    printf("],\"ends\":[");
    for (int i = 0; i < o->n_contours; i++) printf("%s%d", i ? "," : "", (int)o->contours[i]);
    printf("]}");
  }
  printf("]}\n");
  fflush(stdout);
  if (is_there) FT_Done_Face(face);
}

/* The version of the interpreter is one of the module, for every font that is opened then. */
static void hinted(FT_Library library, const char *path, unsigned first, unsigned count, int width, int height, unsigned version, int target, char *places, char *normalized) {
  FT_Face face;
  FT_Fixed all[64], own[64];
  unsigned axes = numbers(places, all);
  numbers(normalized, own);
  FT_UInt interpreter = version;
  int is_there = !FT_Property_Set(library, "truetype", "interpreter-version", &interpreter) && FT_New_Face(library, path, 0, &face) == 0;
  int is_ready = is_there && !FT_Set_Char_Size(face, width, height, 0, 0);
  if (is_ready && axes) {
    for (unsigned i = 0; i < axes; i++) own[i] *= 4;
    is_ready = !FT_Set_Var_Design_Coordinates(face, axes, all) && !FT_Set_Var_Blend_Coordinates(face, axes, own);
  }
  printf("{\"glyphs\":[");
  for (unsigned g = first; g < first + count; g++) {
    if (g > first) putchar(',');
    if (!is_ready || FT_Load_Glyph(face, g, FT_LOAD_NO_BITMAP | FT_LOAD_NO_AUTOHINT | FT_LOAD_TARGET_(target)) || face->glyph->format != FT_GLYPH_FORMAT_OUTLINE) {
      printf("null");
      continue;
    }
    const FT_Outline *o = &face->glyph->outline;
    printf("{\"advance\":%ld,\"points\":[", face->glyph->metrics.horiAdvance);
    for (int i = 0; i < o->n_points; i++) printf("%s[%ld,%ld,%d]", i ? "," : "", o->points[i].x, o->points[i].y, o->tags[i] & 1);
    printf("],\"ends\":[");
    for (int i = 0; i < o->n_contours; i++) printf("%s%d", i ? "," : "", (int)o->contours[i]);
    printf("]}");
  }
  printf("]}\n");
  fflush(stdout);
  if (is_there) FT_Done_Face(face);
}

/* Transforms: where (x, y) goes is (xx x + xy y + dx, yx x + yy y + dy). */
typedef struct {
  double xx, yx, xy, yy, dx, dy;
} Matrix;

/* Nobody says how deep paints can be in each other; no font here has so many. */
#define DEEPEST 1000

typedef struct {
  FT_Face face;
  const FT_Color *palette;
  unsigned entries;
  int count, is_wrong;
  /* The paints that are not at their end yet, the outermost one first. */
  const FT_Byte *open[DEEPEST];
  int depth;
} Painting;

/* What is under `n` is under `m` as well, which comes after it. */
static Matrix under(Matrix m, Matrix n) {
  Matrix all = {m.xx * n.xx + m.xy * n.yx, m.yx * n.xx + m.yy * n.yx, m.xx * n.xy + m.xy * n.yy, m.yx * n.xy + m.yy * n.yy, m.xx * n.dx + m.xy * n.dy + m.dx, m.yx * n.dx + m.yy * n.dy + m.dy};
  return all;
}

/* The same around a place. */
static Matrix around(Matrix m, Matrix n, double x, double y) {
  Matrix there = {1, 0, 0, 1, x, y}, back = {1, 0, 0, 1, -x, -y};
  return under(under(under(m, there), n), back);
}

static void begins(Painting *p, const char *kind, Matrix m) {
  printf("%s[\"%s\",[%.12g,%.12g,%.12g,%.12g,%.12g,%.12g]", p->count++ ? "," : "", kind, m.xx, m.yx, m.xy, m.yy, m.dx, m.dy);
}

static void alone(Painting *p, const char *kind, Matrix m) {
  begins(p, kind, m);
  putchar(']');
}

/* Nothing of the glyph is drawn, or nothing more of it: what is open then still has its end. */
static void wrong(Painting *p, const char *kind, const char *why) {
  printf("%s[\"%s\",\"%s\"]", p->count++ ? "," : "", kind, why);
  p->is_wrong = 1;
}

static int is_there(const Painting *p, FT_ColorIndex c) { return c.palette_index == 0xFFFF || c.palette_index < p->entries; }

/* Whether Skia can draw a solid color or a gradient: it has to have a color for each stop, and a stop. */
static int has_colors(const Painting *p, const FT_COLR_Paint *own) {
  const FT_ColorLine *l;
  FT_ColorStop stop;
  switch (own->format) {
  case FT_COLR_PAINTFORMAT_SOLID: return is_there(p, own->u.solid.color);
  case FT_COLR_PAINTFORMAT_LINEAR_GRADIENT: l = &own->u.linear_gradient.colorline; break;
  case FT_COLR_PAINTFORMAT_RADIAL_GRADIENT: l = &own->u.radial_gradient.colorline; break;
  case FT_COLR_PAINTFORMAT_SWEEP_GRADIENT: l = &own->u.sweep_gradient.colorline; break;
  default: return 1;
  }
  FT_ColorStopIterator i = l->color_stop_iterator;
  if (!i.num_color_stops) return 0;
  while (FT_Get_Colorline_Stops(p->face, &stop, &i))
    if (!is_there(p, stop.color)) return 0;
  return 1;
}

static int has_outline(const Painting *p, FT_UInt glyph) { return !FT_Load_Glyph(p->face, glyph, FT_LOAD_NO_BITMAP | FT_LOAD_NO_HINTING); }

static void color(const Painting *p, FT_ColorIndex c) {
  double alpha = c.alpha < 0 ? 0 : c.alpha > 16384 ? 1 : c.alpha / 16384.0;
  if (c.palette_index == 0xFFFF) printf("[1,0,0,0,%.12g]", 255 * alpha);
  else {
    FT_Color own = p->palette[c.palette_index];
    printf("[0,%d,%d,%d,%.12g]", own.red, own.green, own.blue, own.alpha * alpha);
  }
}

static void line(const Painting *p, FT_ColorLine *l) {
  FT_ColorStop stop;
  printf(",%d,[", (int)l->extend);
  for (int is_first = 1; FT_Get_Colorline_Stops(p->face, &stop, &l->color_stop_iterator); is_first = 0) {
    printf("%s[[%.12g],", is_first ? "" : ",", stop.stop_offset / 65536.0);
    color(p, stop.color);
    putchar(']');
  }
  printf("]]");
}

static double of(FT_Fixed n) { return n / 65536.0; }

static void painted(Painting *p, FT_OpaquePaint opaque, Matrix m);

/* Whether Skia finds the bounds of a paint: those of the outlines in it, and nothing of what is inside of these. A paint inside of itself has none. */
static int has_bounds(Painting *p, FT_OpaquePaint opaque) {
  FT_COLR_Paint own;
  FT_OpaquePaint next = {NULL, 0};
  int is_good = 1;
  for (int i = 0; i < p->depth; i++)
    if (p->open[i] == opaque.p) return 0;
  if (p->depth == DEEPEST || !FT_Get_Paint(p->face, opaque, &own)) return 0;
  p->open[p->depth++] = opaque.p;
  switch (own.format) {
  case FT_COLR_PAINTFORMAT_COLR_LAYERS:
    while (is_good && FT_Get_Paint_Layers(p->face, &own.u.colr_layers.layer_iterator, &next)) is_good = has_bounds(p, next);
    break;
  case FT_COLR_PAINTFORMAT_GLYPH: is_good = has_outline(p, own.u.glyph.glyphID); break;
  case FT_COLR_PAINTFORMAT_COLR_GLYPH: is_good = FT_Get_Color_Glyph_Paint(p->face, own.u.colr_glyph.glyphID, FT_COLOR_NO_ROOT_TRANSFORM, &next) && has_bounds(p, next); break;
  case FT_COLR_PAINTFORMAT_TRANSFORM: is_good = has_bounds(p, own.u.transform.paint); break;
  case FT_COLR_PAINTFORMAT_TRANSLATE: is_good = has_bounds(p, own.u.translate.paint); break;
  case FT_COLR_PAINTFORMAT_SCALE: is_good = has_bounds(p, own.u.scale.paint); break;
  case FT_COLR_PAINTFORMAT_ROTATE: is_good = has_bounds(p, own.u.rotate.paint); break;
  case FT_COLR_PAINTFORMAT_SKEW: is_good = has_bounds(p, own.u.skew.paint); break;
  case FT_COLR_PAINTFORMAT_COMPOSITE: is_good = has_bounds(p, own.u.composite.backdrop_paint) && has_bounds(p, own.u.composite.source_paint); break;
  default: break;
  }
  p->depth--;
  return is_good;
}

/* A color glyph, with its clip box if it has one. Its box has 64ths of a pixel, for as many pixels per em as the font has units. */
static void glyph_painted(Painting *p, FT_UInt glyph, Matrix m) {
  FT_OpaquePaint opaque = {NULL, 0};
  FT_ClipBox b;
  if (!FT_Get_Color_Glyph_Paint(p->face, glyph, FT_COLOR_NO_ROOT_TRANSFORM, &opaque)) {
    wrong(p, "stop", "a glyph without colors");
    return;
  }
  int is_boxed = FT_Get_Color_Glyph_ClipBox(p->face, glyph, &b);
  if (is_boxed) {
    begins(p, "box", m);
    printf(",[%.12g,%.12g,%.12g,%.12g]]", b.bottom_left.x / 64.0, b.bottom_left.y / 64.0, b.top_right.x / 64.0, b.top_right.y / 64.0);
  }
  painted(p, opaque, m);
  if (is_boxed) alone(p, "end", m);
}

static void painted(Painting *p, FT_OpaquePaint opaque, Matrix m) {
  const double turn = 3.14159265358979323846;
  FT_COLR_Paint own;
  if (p->is_wrong) return;
  /* a paint that is open is not painted inside of itself, and the rest is */
  for (int i = 0; i < p->depth; i++)
    if (p->open[i] == opaque.p) return;
  if (p->depth == DEEPEST || !FT_Get_Paint(p->face, opaque, &own)) {
    wrong(p, "stop", "no paint");
    return;
  }
  /* an outline and the color in it are one thing, which is there or not */
  FT_COLR_Paint inside = own;
  if ((own.format == FT_COLR_PAINTFORMAT_GLYPH && (!FT_Get_Paint(p->face, own.u.glyph.paint, &inside) || !has_outline(p, own.u.glyph.glyphID))) || !has_colors(p, &inside)) {
    wrong(p, "stop", "no color or no outline");
    return;
  }
  p->open[p->depth++] = opaque.p;
  switch (own.format) {
  case FT_COLR_PAINTFORMAT_COLR_LAYERS: {
    FT_OpaquePaint layer = {NULL, 0};
    while (!p->is_wrong && FT_Get_Paint_Layers(p->face, &own.u.colr_layers.layer_iterator, &layer)) painted(p, layer, m);
    break;
  }
  case FT_COLR_PAINTFORMAT_SOLID:
    begins(p, "solid", m);
    putchar(',');
    color(p, own.u.solid.color);
    putchar(']');
    break;
  case FT_COLR_PAINTFORMAT_LINEAR_GRADIENT: {
    FT_PaintLinearGradient *g = &own.u.linear_gradient;
    begins(p, "linear", m);
    printf(",[%.12g,%.12g,%.12g,%.12g,%.12g,%.12g]", of(g->p0.x), of(g->p0.y), of(g->p1.x), of(g->p1.y), of(g->p2.x), of(g->p2.y));
    line(p, &g->colorline);
    break;
  }
  case FT_COLR_PAINTFORMAT_RADIAL_GRADIENT: {
    FT_PaintRadialGradient *g = &own.u.radial_gradient;
    begins(p, "radial", m);
    printf(",[%.12g,%.12g,%.12g,%.12g,%.12g,%.12g]", of(g->c0.x), of(g->c0.y), of(g->r0), of(g->c1.x), of(g->c1.y), of(g->r1));
    line(p, &g->colorline);
    break;
  }
  case FT_COLR_PAINTFORMAT_SWEEP_GRADIENT: {
    FT_PaintSweepGradient *g = &own.u.sweep_gradient;
    begins(p, "sweep", m);
    printf(",[%.12g,%.12g,%.12g,%.12g]", of(g->center.x), of(g->center.y), of(g->start_angle), of(g->end_angle));
    line(p, &g->colorline);
    break;
  }
  case FT_COLR_PAINTFORMAT_GLYPH:
    begins(p, "glyph", m);
    printf(",%u]", own.u.glyph.glyphID);
    painted(p, own.u.glyph.paint, m);
    alone(p, "end", m);
    break;
  case FT_COLR_PAINTFORMAT_COLR_GLYPH: glyph_painted(p, own.u.colr_glyph.glyphID, m); break;
  case FT_COLR_PAINTFORMAT_TRANSFORM: {
    FT_Affine23 a = own.u.transform.affine;
    Matrix n = {of(a.xx), of(a.yx), of(a.xy), of(a.yy), of(a.dx), of(a.dy)};
    painted(p, own.u.transform.paint, under(m, n));
    break;
  }
  case FT_COLR_PAINTFORMAT_TRANSLATE: {
    Matrix n = {1, 0, 0, 1, of(own.u.translate.dx), of(own.u.translate.dy)};
    painted(p, own.u.translate.paint, under(m, n));
    break;
  }
  case FT_COLR_PAINTFORMAT_SCALE: {
    Matrix n = {of(own.u.scale.scale_x), 0, 0, of(own.u.scale.scale_y), 0, 0};
    painted(p, own.u.scale.paint, around(m, n, of(own.u.scale.center_x), of(own.u.scale.center_y)));
    break;
  }
  case FT_COLR_PAINTFORMAT_ROTATE: {
    double angle = of(own.u.rotate.angle) * turn;
    Matrix n = {cos(angle), sin(angle), -sin(angle), cos(angle), 0, 0};
    painted(p, own.u.rotate.paint, around(m, n, of(own.u.rotate.center_x), of(own.u.rotate.center_y)));
    break;
  }
  case FT_COLR_PAINTFORMAT_SKEW: {
    Matrix n = {1, tan(of(own.u.skew.y_skew_angle) * turn), -tan(of(own.u.skew.x_skew_angle) * turn), 1, 0, 0};
    painted(p, own.u.skew.paint, around(m, n, of(own.u.skew.center_x), of(own.u.skew.center_y)));
    break;
  }
  case FT_COLR_PAINTFORMAT_COMPOSITE:
    alone(p, "group", m);
    painted(p, own.u.composite.backdrop_paint, m);
    if (!p->is_wrong) {
      alone(p, "group", m);
      painted(p, own.u.composite.source_paint, m);
      begins(p, "mode", m);
      printf(",%d]", (int)own.u.composite.composite_mode);
    }
    begins(p, "mode", m);
    printf(",3]");
    break;
  default: wrong(p, "stop", "a format that nobody knows");
  }
  p->depth--;
}

/* The layers of version 0 are for a glyph that has no paints of version 1. */
static void paints(FT_Library library, const char *path, FT_UInt glyph, char *normalized) {
  const Matrix unit = {1, 0, 0, 1, 0, 0};
  FT_Fixed own[64];
  FT_Palette_Data data;
  FT_Color *palette;
  FT_OpaquePaint opaque = {NULL, 0};
  Painting p = {0};
  unsigned axes = numbers(normalized, own);
  for (unsigned i = 0; i < axes; i++) own[i] *= 4;
  if (FT_New_Face(library, path, 0, &p.face)) {
    printf("null\n");
    fflush(stdout);
    return;
  }
  if (!FT_Palette_Data_Get(p.face, &data) && !FT_Palette_Select(p.face, 0, &palette)) {
    p.palette = palette;
    p.entries = data.num_palette_entries;
  }
  if (FT_Set_Pixel_Sizes(p.face, p.face->units_per_EM, p.face->units_per_EM) || (axes && FT_Set_Var_Blend_Coordinates(p.face, axes, own))) {
    printf("null\n");
  } else if (FT_Get_Color_Glyph_Paint(p.face, glyph, FT_COLOR_NO_ROOT_TRANSFORM, &opaque)) {
    FT_ClipBox box;
    putchar('[');
    if (FT_Get_Color_Glyph_ClipBox(p.face, glyph, &box) || has_bounds(&p, opaque)) glyph_painted(&p, glyph, unit);
    else wrong(&p, "error", "no bounds");
    printf("]\n");
  } else {
    FT_LayerIterator iterator = {0};
    FT_UInt layer, index;
    while (FT_Get_Color_Glyph_Layer(p.face, glyph, &layer, &index, &iterator)) {
      FT_ColorIndex c = {(FT_UInt16)index, 16384};
      if (!p.count) putchar('[');
      begins(&p, "glyph", unit);
      printf(",%u]", layer);
      begins(&p, "solid", unit);
      putchar(',');
      color(&p, c);
      putchar(']');
      alone(&p, "end", unit);
    }
    printf(p.count ? "]\n" : "null\n");
  }
  fflush(stdout);
  FT_Done_Face(p.face);
}

/* The picture of a glyph, from the strike that fits a size best, as Skia chooses it before it asks FreeType: the smallest that is as large, or else the largest. */
static void picture(FT_Library library, const char *path, FT_UInt glyph, int ppem) {
  FT_Face face;
  int best = -1;
  if (FT_New_Face(library, path, 0, &face)) {
    printf("null\n");
    fflush(stdout);
    return;
  }
  for (int i = 0; i < face->num_fixed_sizes; i++) {
    int now = (int)(face->available_sizes[i].y_ppem >> 6), own = best < 0 ? 0 : (int)(face->available_sizes[best].y_ppem >> 6);
    if (best < 0 || (now >= ppem ? own < ppem || now < own : own < ppem && now > own)) best = i;
  }
  if (best < 0 || FT_Select_Size(face, best) || FT_Load_Glyph(face, glyph, FT_LOAD_COLOR) || face->glyph->format != FT_GLYPH_FORMAT_BITMAP || !face->glyph->bitmap.rows) {
    printf("null\n");
  } else {
    const FT_GlyphSlot g = face->glyph;
    printf("{\"strike\":%ld,\"size\":[%u,%u],\"place\":[%d,%d],\"first\":%d}\n", face->available_sizes[best].y_ppem >> 6, g->bitmap.width, g->bitmap.rows, g->bitmap_left, g->bitmap_top - (int)g->bitmap.rows,
           g->bitmap.buffer[2] | g->bitmap.buffer[1] << 8);
  }
  fflush(stdout);
  FT_Done_Face(face);
}

/* What it says of a font, `lines` or `gasp`. */
static void said(FT_Library library, const char *what, const char *path, char *more) {
  FT_Face face;
  FT_Fixed all[64];
  if (FT_New_Face(library, path, 0, &face)) {
    printf("null\n");
  } else {
    if (!strcmp(what, "gasp")) {
      printf("%d\n", FT_Get_Gasp(face, (FT_UInt)atoi(more)));
    } else {
      unsigned axes = numbers(more, all);
      if (axes && FT_Set_Var_Design_Coordinates(face, axes, all)) printf("null\n");
      else printf("[%d,%d,%d]\n", face->ascender, face->descender, face->height - face->ascender + face->descender);
    }
    FT_Done_Face(face);
  }
  fflush(stdout);
}

int main(void) {
  FT_Library library;
  if (FT_Init_FreeType(&library)) return 2;
  static char line[1 << 16];
  while (fgets(line, sizeof line, stdin)) {
    char *start = strchr(line, '"'), *end = strrchr(line, '"');
    if (!start || end == start) return 2;
    *end = 0;
    char *path = strtok(start + 1, "|");
    if (path && !strcmp(path, "outlines")) {
      char *of = strtok(NULL, "|"), *first = strtok(NULL, "|"), *many = strtok(NULL, "|"), *places = strtok(NULL, "|"), *normalized = strtok(NULL, "|");
      if (!of || !first || !many) return 2;
      outlines(library, of, (unsigned)atoi(first), (unsigned)atoi(many), places, normalized);
      continue;
    }
    if (path && !strcmp(path, "hinted")) {
      char *all[9];
      for (int i = 0; i < 9; i++) all[i] = strtok(NULL, "|");
      if (!all[6]) return 2;
      hinted(library, all[0], (unsigned)atoi(all[1]), (unsigned)atoi(all[2]), atoi(all[3]), atoi(all[4]), (unsigned)atoi(all[5]), atoi(all[6]), all[7], all[8]);
      continue;
    }
    if (path && !strcmp(path, "paint")) {
      char *of_font = strtok(NULL, "|"), *glyph = strtok(NULL, "|"), *places = strtok(NULL, "|");
      if (!of_font || !glyph) return 2;
      paints(library, of_font, (FT_UInt)atoi(glyph), places);
      continue;
    }
    if (path && !strcmp(path, "picture")) {
      char *of_font = strtok(NULL, "|"), *glyph = strtok(NULL, "|"), *size = strtok(NULL, "|");
      if (!of_font || !glyph || !size) return 2;
      picture(library, of_font, (FT_UInt)atoi(glyph), atoi(size));
      continue;
    }
    if (path && (!strcmp(path, "lines") || !strcmp(path, "gasp"))) {
      char *of = strtok(NULL, "|"), *more = strtok(NULL, "|");
      if (!of || (!more && !strcmp(path, "gasp"))) return 2;
      said(library, path, of, more);
      continue;
    }
    char *size = strtok(NULL, "|"), *count = strtok(NULL, "|"), *color = strtok(NULL, "|");
    if (!path || !size || !count || !color) return 2;
    unsigned glyphs = (unsigned)atoi(count);
    FT_Face face;
    int is_there = FT_New_Face(library, path, 0, &face) == 0;
    if (is_there && FT_Set_Pixel_Sizes(face, (FT_UInt)atoi(size), (FT_UInt)atoi(size))) {
      FT_Done_Face(face);
      is_there = 0;
    }
    putchar('[');
    for (unsigned g = 0; g < glyphs; g++) {
      if (g) putchar(',');
      if (!is_there || FT_Load_Glyph(face, g, atoi(color) ? FT_LOAD_COLOR : FT_LOAD_DEFAULT) || face->glyph->format != FT_GLYPH_FORMAT_BITMAP) {
        printf("null");
        continue;
      }
      const FT_Bitmap *b = &face->glyph->bitmap;
      const FT_Glyph_Metrics *m = &face->glyph->metrics;
      printf("{\"size\":[%u,%u],\"across\":[%ld,%ld,%ld],\"down\":[%ld,%ld,%ld],\"pixels\":[", b->width, b->rows, m->horiBearingX / 64, m->horiBearingY / 64,
             m->horiAdvance / 64, m->vertBearingX / 64, m->vertBearingY / 64, m->vertAdvance / 64);
      for (unsigned row = 0; row < b->rows; row++)
        for (unsigned column = 0; column < b->width; column++) printf(row || column ? ",%lu" : "%lu", pixel(b, row, column));
      printf("]}");
    }
    printf("]\n");
    fflush(stdout);
    if (is_there) FT_Done_Face(face);
  }
  FT_Done_FreeType(library);
  return 0;
}
