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

static size_t prefix(unsigned char *out, size_t n) {
    size_t count = 0;
    out[count++] = 10;
    do {
        out[count++] = (unsigned char)((n & 127) | (n >= 128 ? 128 : 0));
        n >>= 7;
    } while (n);
    return count;
}

static void exact_extent(size_t page, size_t n) {
    unsigned char head[16];
    const size_t size = prefix(head, n) + n;
    unsigned char *input_map = guarded(page), *output_map = guarded(page);
    unsigned char *input = input_map + 2 * page - n;
    unsigned char *output = output_map + 2 * page - size;
    memset(input, 0xA5, n);
    memset(output_map + page, 0xCC, page);
    assert(mprotect(input_map + page, page, PROT_READ) == 0);
    nyx_woof_context_v1 context = {{0}};
    context.x[0] = 1;
    context.x[10] = (uintptr_t)input;
    context.x[11] = n;
    context.x[12] = (uintptr_t)output;
    context.x[13] = size;
    assert(nyx_woof_v1_encode_topic_subscription(&context) == NYX_WOOF_OK);
    assert(context.x[10] == 0 && context.x[11] == size && context.x[12] == n);
    assert(memcmp(output, head, size - n) == 0);
    assert(memcmp(output + size - n, input, n) == 0);
    for (size_t i = 0; i < page - size; ++i) assert(output_map[page + i] == 0xCC);
    assert(munmap(input_map, page * 3) == 0);
    assert(munmap(output_map, page * 3) == 0);
}

static void inaccessible_rejection(size_t page) {
    void *unmapped = mmap(NULL, page, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    assert(unmapped != MAP_FAILED);
    nyx_woof_context_v1 context = {{0}};
    context.x[0] = 1;
    context.x[10] = (uintptr_t)unmapped;
    context.x[11] = 2;
    context.x[12] = (uintptr_t)unmapped;
    context.x[13] = 3;
    assert(nyx_woof_v1_encode_topic_subscription(&context) == NYX_WOOF_CAPACITY);
    assert(context.x[11] == 0 && context.x[12] == 0);
    context.x[10] = (uintptr_t)unmapped;
    context.x[11] = 2;
    context.x[12] = (uintptr_t)unmapped;
    context.x[13] = 4;
    assert(nyx_woof_v1_encode_topic_subscription(&context) == NYX_WOOF_GEOMETRY);
    assert(context.x[11] == 0 && context.x[12] == 0);
    assert(munmap(unmapped, page) == 0);
}

int main(void) {
    const long raw_page = sysconf(_SC_PAGESIZE);
    assert(raw_page >= 4096);
    const size_t page = (size_t)raw_page;
    const size_t lengths[] = {0, 1, 2, 15, 16, 17, 31, 32, 33, 111, 112, 113, 126, 127, 128, 129, 143, 144, 145, 255, 256, 257, 1024, 4093};
    for (size_t i = 0; i < sizeof(lengths) / sizeof(lengths[0]); ++i)
        exact_extent(page, lengths[i]);
    inaccessible_rejection(page);
    printf("{\"guarded_success_cases\":%zu,\"inaccessible_rejection_cases\":2}\n",
           sizeof(lengths) / sizeof(lengths[0]));
    return 0;
}
