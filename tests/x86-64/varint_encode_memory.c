#define _GNU_SOURCE
#include "nyx_p2p.h"
#include <assert.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

extern uint64_t nyx_p2p_test_encode_abi(nyx_p2p_context_v1 *);

static size_t reference(uint64_t value, unsigned char output[10]) {
    size_t count = 0;
    do {
        const unsigned char digit = value & 127;
        value >>= 7;
        output[count++] = digit | (value ? 128 : 0);
    } while (value);
    return count;
}

static void check_span(nyx_p2p_context_v1 *context, unsigned char output[10], uint64_t value) {
    unsigned char expected[10];
    memset(output, 0x96, 10);
    memset(expected, 0x96, sizeof(expected));
    const size_t count = reference(value, expected);
    for (size_t i = 0; i < 32; ++i) context->x[i] = UINT64_C(0xa5a5000000000000) + i;
    context->x[10] = value;
    context->x[11] = (uintptr_t)output;
    assert(nyx_p2p_test_encode_abi(context) == 0);
    assert(context->x[10] == 0 && context->x[11] == count && context->x[12] == 0);
    assert(memcmp(output, expected, sizeof(expected)) == 0);
    for (size_t i = 0; i < 32; ++i) {
        if (i < 10 || i > 12) assert(context->x[i] == UINT64_C(0xa5a5000000000000) + i);
    }
}

static size_t check_guarded_outputs(void) {
    const size_t page = (size_t)sysconf(_SC_PAGESIZE);
    unsigned char *memory = mmap(NULL, page * 3, PROT_NONE,
                                 MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    assert(memory != MAP_FAILED);
    assert(mprotect(memory + page, page, PROT_READ | PROT_WRITE) == 0);
    nyx_p2p_context_v1 context;
    size_t count = 0;
    for (size_t side = 0; side < 2; ++side) {
        unsigned char *output = memory + page + (side ? page - 10 : 0);
        check_span(&context, output, 0);
        check_span(&context, output, UINT64_MAX);
        count += 2;
        for (size_t bit = 0; bit < 64; ++bit) {
            const uint64_t value = UINT64_C(1) << bit;
            check_span(&context, output, value - 1);
            check_span(&context, output, value);
            check_span(&context, output, value + 1);
            count += 3;
        }
    }
    assert(munmap(memory, page * 3) == 0);
    return count;
}

static size_t check_guarded_context(void) {
    const size_t page = (size_t)sysconf(_SC_PAGESIZE);
    unsigned char *memory = mmap(NULL, page * 3, PROT_NONE,
                                 MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    assert(memory != MAP_FAILED);
    assert(mprotect(memory + page, page, PROT_READ | PROT_WRITE) == 0);
    unsigned char output[10];
    for (size_t side = 0; side < 2; ++side) {
        nyx_p2p_context_v1 *context = (void *)(memory + page + (side ? page - 256 : 0));
        check_span(context, output, 0);
        check_span(context, output, UINT64_MAX);
    }
    assert(munmap(memory, page * 3) == 0);
    return 4;
}

int main(void) {
    printf("%zu\n", check_guarded_outputs() + check_guarded_context());
    return 0;
}
