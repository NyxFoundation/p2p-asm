#define _GNU_SOURCE
#include "nyx_woof.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

#define CHECK(condition) do { if (!(condition)) { \
    fprintf(stderr, "check failed at line %d: %s\n", __LINE__, #condition); \
    exit(1); } } while (0)

struct region { unsigned char *mapping; unsigned char *data; size_t page; };

static struct region guarded(void) {
    const long size = sysconf(_SC_PAGESIZE);
    CHECK(size >= 1024);
    const size_t page = (size_t)size;
    unsigned char *const mapping = mmap(NULL, 3 * page, PROT_NONE,
        MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    CHECK(mapping != MAP_FAILED);
    CHECK(mprotect(mapping + page, page, PROT_READ | PROT_WRITE) == 0);
    memset(mapping + page, 0xA5, page);
    return (struct region){mapping, mapping + page, page};
}

static void release(struct region region) {
    CHECK(munmap(region.mapping, 3 * region.page) == 0);
}

static void unchanged(const unsigned char *data, size_t length) {
    for (size_t i = 0; i < length; ++i) CHECK(data[i] == 0xA5);
}

static void check_case(const unsigned char *bytes, size_t length,
                       uint64_t status, int at_start) {
    const struct region input = guarded(), output = guarded(), scratch = guarded();
    CHECK(length <= input.page);
    unsigned char *const source = input.data + (at_start ? 0 : input.page - length);
    memcpy(source, bytes, length);
    CHECK(mprotect(input.data, input.page, PROT_READ) == 0);
    if (status != NYX_WOOF_OK) CHECK(mprotect(output.data, output.page, PROT_READ) == 0);
    nyx_woof_context_v1 context = {{0}};
    context.x[0] = NYX_WOOF_ABI_VERSION;
    context.x[2] = (uintptr_t)(scratch.data + scratch.page - 816);
    context.x[3] = 816;
    context.x[10] = (uintptr_t)source;
    context.x[11] = length;
    context.x[12] = (uintptr_t)(output.data + output.page - 16);
    context.x[13] = 16;
    CHECK(nyx_woof_v1_decode_topic_subscription(&context) == status);
    CHECK(context.x[10] == status);
    CHECK(memcmp(source, bytes, length) == 0);
    unchanged(output.data, output.page - (status == NYX_WOOF_OK ? 16 : 0));
    unchanged(scratch.data, scratch.page - 816);
    if (status != NYX_WOOF_OK) CHECK(context.x[11] == 0 && context.x[12] == 0);
    release(input);
    release(output);
    release(scratch);
}

static size_t check_both(const unsigned char *bytes, size_t length, uint64_t status) {
    check_case(bytes, length, status, 0);
    check_case(bytes, length, status, 1);
    return 2;
}

int main(void) {
    const unsigned char empty_topic[] = {10, 0};
    const unsigned char bad_suffix[] = {10, 0, 0x80};
    unsigned char nested[204];
    size_t count = check_both(empty_topic, 2, NYX_WOOF_OK);
    count += check_both(empty_topic, 0, NYX_WOOF_MISSING);
    count += check_both(empty_topic, 1, NYX_WOOF_MALFORMED);
    count += check_both(bad_suffix, 3, NYX_WOOF_MALFORMED);
    nested[0] = 10; nested[1] = 0;
    memset(nested + 2, 19, 100);
    memset(nested + 102, 20, 100);
    count += check_both(nested, 202, NYX_WOOF_OK);
    count += check_both(nested, 201, NYX_WOOF_MALFORMED);
    nested[102] = 19;
    count += check_both(nested, 103, NYX_WOOF_RESOURCE);
    for (size_t length = 1; length <= 10; ++length) {
        memset(nested, 0x80, length);
        count += check_both(nested, length, NYX_WOOF_MALFORMED);
    }
    printf("{\"guard_page_cases\": %zu}\n", count);
    return 0;
}
