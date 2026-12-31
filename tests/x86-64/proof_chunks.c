#define _GNU_SOURCE
#include "nyx_woof.h"
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

_Static_assert(sizeof(nyx_woof_context_v1) == 256, "context layout");
_Static_assert(_Alignof(nyx_woof_context_v1) == 8, "context alignment");
_Static_assert(sizeof(nyx_woof_span_v1) == 16, "span layout");

extern uint64_t nyx_woof_test_abi(nyx_woof_context_v1 *context);
static unsigned char input[NYX_WOOF_MAX_PROOF_BYTES];
static uint64_t checks;

#define CHECK(condition) do { \
    if (!(condition)) { \
        fprintf(stderr, "check failed at line %d: %s\n", __LINE__, #condition); \
        exit(1); \
    } \
} while (0)

static nyx_woof_context_v1 context(uint64_t n, nyx_woof_span_v1 *out) {
    nyx_woof_context_v1 ctx = {{0}};
    ctx.x[0] = NYX_WOOF_ABI_VERSION;
    ctx.x[10] = (uintptr_t)input;
    ctx.x[11] = n;
    ctx.x[12] = (uintptr_t)out;
    ctx.x[13] = NYX_WOOF_LAYOUT_BYTES;
    return ctx;
}

static void invoke(nyx_woof_context_v1 *ctx, nyx_woof_span_v1 *out, uint64_t status) {
    const nyx_woof_context_v1 before = *ctx;
    unsigned char saved[1024];
    memcpy(saved, out, sizeof(saved));
    CHECK(nyx_woof_test_abi(ctx) == status);
    CHECK(ctx->x[10] == status);
    CHECK(ctx->x[11] == (status ? 0 : 64));
    CHECK(ctx->x[12] == (status ? 0 : (before.x[11] + 63) / 64));
    for (unsigned i = 0; i < 32; ++i) {
        if (i < 10 || i > 12) CHECK(ctx->x[i] == before.x[i]);
    }
    if (status) CHECK(memcmp(saved, out, sizeof(saved)) == 0);
    ++checks;
}

static void exhaustive_lengths(nyx_woof_span_v1 *out) {
    for (uint64_t n = 0; n <= NYX_WOOF_MAX_PROOF_BYTES; ++n) {
        nyx_woof_context_v1 ctx = context(n, out);
        invoke(&ctx, out, NYX_WOOF_OK);
        const uint64_t width = (n + 63) / 64;
        for (uint64_t j = 0; j < 64; ++j) {
            const uint64_t offset = j * width < n ? j * width : n;
            const uint64_t length = n - offset < width ? n - offset : width;
            CHECK(out[j].offset == offset);
            CHECK(out[j].length == length);
        }
    }
}

static unsigned lean_vectors(nyx_woof_span_v1 *out, const char *path) {
    FILE *vectors = fopen(path, "r");
    CHECK(vectors != NULL);
    uint64_t n;
    unsigned count = 0;
    while (fscanf(vectors, "%" SCNu64, &n) == 1) {
        nyx_woof_context_v1 ctx = context(n, out);
        invoke(&ctx, out, NYX_WOOF_OK);
        for (unsigned j = 0; j < 64; ++j) {
            uint64_t offset, length;
            CHECK(fscanf(vectors, "%" SCNu64 " %" SCNu64, &offset, &length) == 2);
            CHECK(out[j].offset == offset && out[j].length == length);
        }
        ++count;
    }
    CHECK(feof(vectors));
    CHECK(fclose(vectors) == 0);
    CHECK(count == 5007);
    return count;
}

static void header_errors(nyx_woof_span_v1 *out) {
    const uint64_t values[] = {1, UINT64_C(1) << 63, UINT64_MAX};
    for (unsigned slot = 0; slot < 32; ++slot) {
        if (slot >= 10 && slot <= 13) continue;
        for (unsigned i = 0; i < 3; ++i) {
            nyx_woof_context_v1 ctx = context(65, out);
            ctx.x[slot] ^= values[i];
            invoke(&ctx, out, NYX_WOOF_VALUE);
        }
    }
    nyx_woof_context_v1 ctx = context(UINT64_MAX, out);
    ctx.x[0] = 0;
    ctx.x[13] = 0;
    invoke(&ctx, out, NYX_WOOF_VALUE);
}

static void reject_field(nyx_woof_span_v1 *out, unsigned field, uint64_t value,
                         uint64_t status) {
    nyx_woof_context_v1 ctx = context(65, out);
    ctx.x[field] = value;
    invoke(&ctx, out, status);
}

static void range_errors(nyx_woof_span_v1 *out) {
    reject_field(out, 11, 1048577, NYX_WOOF_LENGTH);
    reject_field(out, 11, UINT64_MAX, NYX_WOOF_LENGTH);
    reject_field(out, 13, 0, NYX_WOOF_CAPACITY);
    reject_field(out, 13, 1023, NYX_WOOF_CAPACITY);
    reject_field(out, 10, UINT64_MAX - 64, NYX_WOOF_GEOMETRY);
    reject_field(out, 10, UINT64_MAX, NYX_WOOF_GEOMETRY);
    reject_field(out, 12, UINT64_MAX - 1023, NYX_WOOF_GEOMETRY);
    for (unsigned i = 1; i < 8; ++i) {
        reject_field(out, 12, (uintptr_t)out + i, NYX_WOOF_GEOMETRY);
    }
    reject_field(out, 10, (uintptr_t)out, NYX_WOOF_GEOMETRY);
    reject_field(out, 10, (uintptr_t)out - 64, NYX_WOOF_GEOMETRY);
    reject_field(out, 10, (uintptr_t)out + 1023, NYX_WOOF_GEOMETRY);
    nyx_woof_context_v1 ctx = context(1048577, out);
    ctx.x[13] = 0;
    invoke(&ctx, out, NYX_WOOF_LENGTH);
    ctx = context(65, out);
    ctx.x[12] = 1;
    ctx.x[13] = 0;
    invoke(&ctx, out, NYX_WOOF_CAPACITY);
}

static void geometry_boundaries(nyx_woof_span_v1 *out) {
    const uint64_t starts[] = {(uintptr_t)out - 65, (uintptr_t)out + 1024,
                               UINT64_MAX - 65};
    for (unsigned i = 0; i < 3; ++i) {
        nyx_woof_context_v1 ctx = context(65, out);
        ctx.x[10] = starts[i];
        ctx.x[13] = UINT64_MAX;
        invoke(&ctx, out, NYX_WOOF_OK);
    }
    nyx_woof_context_v1 ctx = context(0, out);
    ctx.x[10] = (uintptr_t)out;
    invoke(&ctx, out, NYX_WOOF_OK);
    ctx = context(0, out);
    ctx.x[10] = UINT64_MAX;
    invoke(&ctx, out, NYX_WOOF_OK);
}

int main(int argc, char **argv) {
    CHECK(argc == 2);
    const long page = sysconf(_SC_PAGESIZE);
    CHECK(page >= 4096);
    unsigned char *map = mmap(NULL, (size_t)page * 3, PROT_NONE,
                              MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    CHECK(map != MAP_FAILED);
    CHECK(mprotect(map + page, (size_t)page, PROT_READ | PROT_WRITE) == 0);
    memset(map + page, 0x5a, (size_t)page);
    nyx_woof_span_v1 *out = (void *)(map + page * 2 - 1024);
    exhaustive_lengths(out);
    const unsigned vectors = lean_vectors(out, argv[1]);
    header_errors(out);
    range_errors(out);
    geometry_boundaries(out);
    for (long i = 0; i < page - 1024; ++i) CHECK(map[page + i] == 0x5a);
    for (size_t i = 0; i < sizeof(input); ++i) CHECK(input[i] == 0);
    CHECK(munmap(map, (size_t)page * 3) == 0);
    printf("{\"calls\":%" PRIu64 ",\"all_valid_lengths\":1048577,"
           "\"lean_vectors\":%u,\"abi_and_guard_pages\":true}\n", checks, vectors);
    return 0;
}
