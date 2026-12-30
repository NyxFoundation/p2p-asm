#define _GNU_SOURCE
#include "nyx_p2p.h"
#include <assert.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

extern uint64_t nyx_p2p_test_abi(nyx_p2p_context_v1 *);

static void check_span(const unsigned char *data, size_t length, uint64_t code,
                       uint64_t value, uint64_t consumed) {
    nyx_p2p_context_v1 context;
    for (size_t i = 0; i < 32; ++i) context.x[i] = UINT64_C(0xa5a5000000000000) + i;
    context.x[10] = (uintptr_t)data;
    context.x[11] = length;
    assert(nyx_p2p_test_abi(&context) == code);
    assert(context.x[10] == code && context.x[11] == value && context.x[12] == consumed);
    for (size_t i = 0; i < 32; ++i) {
        if (i < 10 || i > 12) assert(context.x[i] == UINT64_C(0xa5a5000000000000) + i);
    }
}

static size_t check_guarded_inputs(void) {
    const size_t page = (size_t)sysconf(_SC_PAGESIZE);
    unsigned char *memory = mmap(NULL, page * 3, PROT_NONE,
                                 MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    assert(memory != MAP_FAILED);
    size_t count = 0;
    for (size_t side = 0; side < 2; ++side) {
        for (size_t length = 0; length <= 10; ++length) {
            unsigned char *input = memory + page + (side ? page - length : 0);
            assert(mprotect(memory + page, page, PROT_READ | PROT_WRITE) == 0);
            memset(input, 0x80, length);
            assert(mprotect(memory + page, page, PROT_READ) == 0);
            check_span(input, length, 1, 0, 0);
            ++count;
            if (length == 0) continue;
            assert(mprotect(memory + page, page, PROT_READ | PROT_WRITE) == 0);
            input[length - 1] = 1;
            assert(mprotect(memory + page, page, PROT_READ) == 0);
            check_span(input, length, 0, UINT64_C(1) << (7 * (length - 1)), length);
            ++count;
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
    const unsigned char input[] = {0xff, 0x01};
    for (size_t side = 0; side < 2; ++side) {
        nyx_p2p_context_v1 *context = (void *)(memory + page + (side ? page - 256 : 0));
        memset(context, 0x55, sizeof(*context));
        context->x[10] = (uintptr_t)input;
        context->x[11] = sizeof(input);
        assert(nyx_p2p_test_abi(context) == 0);
        assert(context->x[11] == 255 && context->x[12] == 2);
    }
    assert(munmap(memory, page * 3) == 0);
    return 2;
}

int main(void) {
    const size_t count = check_guarded_inputs() + check_guarded_context();
    printf("%zu\n", count);
    return 0;
}
