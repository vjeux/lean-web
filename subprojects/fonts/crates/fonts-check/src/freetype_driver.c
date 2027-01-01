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
 * a glyph that it doesn't load. FreeType has 16 bits behind the point for a normalized number, and here 14, as the page asks for.
 *
 * `"hinted|<path>|<the first glyph>|<how many>|<64ths of a pixel for an em, across>|<and up>|<the interpreter's version>|<the number of the target>|<places>|<the normalized place>"`: the same for glyphs
 * that their instructions have fitted to the grid, in 64ths of a pixel at that size, with the advance that they have then. */

#include <ft2build.h>
#include FT_FREETYPE_H
#include FT_MODULE_H
#include FT_MULTIPLE_MASTERS_H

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
  unsigned axes = numbers(places, all);
  numbers(normalized, own);
  int is_there = FT_New_Face(library, path, 0, &face) == 0;
  int is_ready = is_there && !FT_Set_Pixel_Sizes(face, face->units_per_EM, face->units_per_EM);
  printf("{\"place\":[");
  if (is_ready && axes) {
    is_ready = !FT_Set_Var_Design_Coordinates(face, axes, all) && !FT_Get_Var_Blend_Coordinates(face, axes, all);
    for (unsigned i = 0; i < axes; i++) {
      printf("%s%ld", i ? "," : "", (all[i] + 2) >> 2);
      own[i] *= 4;
    }
    is_ready = is_ready && !FT_Set_Var_Blend_Coordinates(face, axes, own);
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
