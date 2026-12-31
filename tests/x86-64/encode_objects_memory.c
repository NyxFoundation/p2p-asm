#define _GNU_SOURCE
#include "nyx_woof.h"
#include <assert.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

static unsigned char *guarded(size_t page) {
    unsigned char *map = mmap(NULL, page * 3, PROT_NONE,
                             MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    assert(map != MAP_FAILED);
    assert(mprotect(map + page, page, PROT_READ | PROT_WRITE) == 0);
    return map;
}

static size_t prefix(unsigned char *out, unsigned tag, size_t n) {
    size_t count = 0;
    out[count++] = (unsigned char)tag;
    do {
        out[count++] = (unsigned char)((n & 127) | (n >= 128 ? 128 : 0));
        n >>= 7;
    } while (n);
    return count;
}

static void exact_extent(size_t page, size_t n, unsigned mask, int at_front) {
    unsigned char expected[4096], head[16];
    size_t size = 0;
    for (unsigned j = 0; j < 3; ++j) {
        if (j && !(mask & j)) continue;
        const size_t h = prefix(head, 18 + 8 * j, n);
        assert(size + h + n <= sizeof(expected));
        memcpy(expected + size, head, h);
        memset(expected + size + h, 0xA5, n);
        size += h + n;
    }
    unsigned char *input_map = guarded(page), *output_map = guarded(page);
    unsigned char *input = input_map + (at_front ? page : 2 * page - n);
    unsigned char *output = output_map + 2 * page - size;
    memset(input, 0xA5, n);
    memset(output_map + page, 0xCC, page);
    assert(mprotect(input_map + page, page, PROT_READ) == 0);
    nyx_woof_context_v1 context = {{0}};
    context.x[0] = 1;
    for (unsigned j = 0; j < 3; ++j) {
        context.x[10 + 2 * j] = (uintptr_t)input;
        context.x[11 + 2 * j] = n;
    }
    context.x[16] = mask;
    context.x[17] = (uintptr_t)output;
    context.x[18] = size;
    assert(nyx_woof_v1_encode_object_pieces(&context) == NYX_WOOF_OK);
    assert(context.x[10] == 0 && context.x[11] == size && context.x[12] == mask);
    assert(memcmp(output, expected, size) == 0);
    for (size_t i = 0; i < page - size; ++i) assert(output_map[page + i] == 0xCC);
    assert(munmap(input_map, page * 3) == 0);
    assert(munmap(output_map, page * 3) == 0);
}

static nyx_woof_context_v1 blocked_context(void *unmapped) {
    nyx_woof_context_v1 context = {{0}};
    context.x[0] = 1;
    for (unsigned j = 0; j < 3; ++j) {
        context.x[10 + 2 * j] = (uintptr_t)unmapped;
        context.x[11 + 2 * j] = 4;
    }
    context.x[16] = 3;
    context.x[17] = (uintptr_t)unmapped;
    context.x[18] = 18;
    return context;
}

static void reject(nyx_woof_context_v1 context, uint64_t status) {
    const nyx_woof_context_v1 before = context;
    assert(nyx_woof_v1_encode_object_pieces(&context) == status);
    assert(context.x[10] == status && context.x[11] == 0 && context.x[12] == 0);
    for (unsigned j = 0; j < 32; ++j) {
        if (j < 10 || j > 12) assert(context.x[j] == before.x[j]);
    }
}

static unsigned inaccessible_rejection(size_t page) {
    void *unmapped = mmap(NULL, page, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    assert(unmapped != MAP_FAILED);
    const nyx_woof_context_v1 base = blocked_context(unmapped);
    nyx_woof_context_v1 context = base;
    context.x[0] = 0;
    reject(context, NYX_WOOF_VALUE);
    context = base; context.x[16] = 4;
    reject(context, NYX_WOOF_VALUE);
    context = base; context.x[11] = UINT64_MAX;
    reject(context, NYX_WOOF_LENGTH);
    context = base; context.x[11] = 2147483640; context.x[13] = 0; context.x[16] = 1;
    reject(context, NYX_WOOF_LENGTH);
    context = base; context.x[18] = 17;
    reject(context, NYX_WOOF_CAPACITY);
    reject(base, NYX_WOOF_GEOMETRY);
    context = base; context.x[17] = UINT64_MAX - 17;
    reject(context, NYX_WOOF_GEOMETRY);
    for (unsigned j = 0; j < 3; ++j) {
        context = base;
        context.x[10] = 0x1000; context.x[12] = 0x2000; context.x[14] = 0x3000;
        context.x[10 + 2 * j] = UINT64_MAX - 3;
        reject(context, NYX_WOOF_GEOMETRY);
    }
    unsigned count = 10;
    const size_t lengths[] = {127, 128, 16383, 16384, 2097151, 2097152, 268435455, 268435456, 2147483641};
    for (unsigned j = 0; j < sizeof(lengths) / sizeof(lengths[0]); ++j) {
        unsigned char head[16];
        const size_t size = lengths[j] + prefix(head, 18, lengths[j]);
        context = base; context.x[16] = 0; context.x[11] = lengths[j]; context.x[18] = size - 1;
        reject(context, NYX_WOOF_CAPACITY);
        context.x[18] = size;
        reject(context, NYX_WOOF_GEOMETRY);
        count += 2;
    }
    assert(munmap(unmapped, page) == 0);
    return count;
}

int main(void) {
    const long raw_page = sysconf(_SC_PAGESIZE);
    assert(raw_page >= 4096);
    const size_t page = (size_t)raw_page;
    const size_t lengths[] = {0, 1, 2, 15, 16, 17, 31, 32, 33, 111, 112, 113, 126, 127, 128, 129, 143, 144, 145, 255, 256, 257, 1024, 1362};
    unsigned count = 0;
    for (unsigned i = 0; i < sizeof(lengths) / sizeof(lengths[0]); ++i) {
        for (unsigned mask = 0; mask < 4; ++mask) {
            exact_extent(page, lengths[i], mask, 0);
            exact_extent(page, lengths[i], mask, 1);
            count += 2;
        }
    }
    printf("{\"guarded_success_cases\":%u,\"inaccessible_rejection_cases\":%u}\n",
           count, inaccessible_rejection(page));
    return 0;
}
