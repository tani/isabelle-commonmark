#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "cmark.h"

typedef struct { char *data; size_t len; } doc;

static uint32_t be32(const unsigned char *p) {
  return ((uint32_t)p[0] << 24) | ((uint32_t)p[1] << 16) |
         ((uint32_t)p[2] << 8) | (uint32_t)p[3];
}

static int read_docs(const char *path, doc **out, size_t *count) {
  FILE *f = fopen(path, "rb");
  if (!f) return 0;
  unsigned char hdr[4];
  if (fread(hdr, 1, 4, f) != 4) { fclose(f); return 0; }
  uint32_t n = be32(hdr);
  doc *docs = calloc(n ? n : 1, sizeof(doc));
  for (uint32_t i = 0; i < n; i++) {
    if (fread(hdr, 1, 4, f) != 4) { fclose(f); return 0; }
    uint32_t len = be32(hdr);
    docs[i].data = malloc((size_t)len + 1);
    if (len && fread(docs[i].data, 1, len, f) != len) { fclose(f); return 0; }
    docs[i].data[len] = 0;
    docs[i].len = len;
  }
  fclose(f);
  *out = docs; *count = n; return 1;
}

static long long ns(const clockid_t clk) {
  struct timespec t;
  clock_gettime(clk, &t);
  return (long long)t.tv_sec * 1000000000LL + t.tv_nsec;
}

int main(int argc, char **argv) {
  if (argc >= 2 && strcmp(argv[1], "--startup") == 0) return 0;
  if (argc < 2) return 2;
  int repeats = argc > 2 ? atoi(argv[2]) : 5;
  doc *docs = NULL; size_t n = 0;
  if (!read_docs(argv[1], &docs, &n)) return 3;
  // Warm up once.
  for (size_t i = 0; i < n; i++) {
    char *s = cmark_markdown_to_html(docs[i].data, docs[i].len, CMARK_OPT_DEFAULT);
    free(s);
  }
  for (int r = 0; r < repeats; r++) {
    long long c0 = ns(CLOCK_PROCESS_CPUTIME_ID);
    long long w0 = ns(CLOCK_MONOTONIC);
    for (size_t i = 0; i < n; i++) {
      char *s = cmark_markdown_to_html(docs[i].data, docs[i].len, CMARK_OPT_DEFAULT);
      free(s);
    }
    long long w1 = ns(CLOCK_MONOTONIC);
    long long c1 = ns(CLOCK_PROCESS_CPUTIME_ID);
    printf("%d,%lld,%lld\n", r, c1 - c0, w1 - w0);
  }
  return 0;
}
