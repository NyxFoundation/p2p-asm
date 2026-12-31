---
title: WOOF x86-64 bulk-copy refinement
last_updated: 2026-12-31
tags:
  - woof
  - performance
  - formal-verification
---

# WOOF x86-64 bulk-copy refinement

TopicSubscription and ObjectPieces encoders share a proved payload loop: eight
unaligned SSE2 16-byte loads/stores per 128-byte block, then 16-byte blocks and
at most 15 scalar bytes. Only complete blocks are accessed; no padding, input
alignment, speculative read-ahead or additional CPU feature is required. SSE2
is part of the existing x86-64 baseline. Input aliasing between ObjectPieces
fields remains permitted; writable output remains disjoint from every input.
The unchanged guards reject invalid geometry/capacity before touching payloads.

`BulkCopy.exec` proves termination for every input length below 2^64, exact output,
source/frame preservation and the existing `Kept` ABI obligations. Both existing
`copy_exec` theorems instantiate this generic result with kernel-checked Program
layouts. Their public final theorem types, rejection guarantees and round trips
are unchanged. The caller-saved XMM0 register
is used as the transfer temporary. Empty inputs perform no payload access.

The generic vector memory lemmas are imported from the pinned dependency
[snappy-asm e743c977](https://github.com/NyxFoundation/snappy-asm/tree/e743c97777e6dfa56a061135bc050a959fed3a10),
`SnappyAsm.X64.Block.VectorMemory`. The vector pair/unrolling proof structure is
adapted from its literal-copy proof, with attribution in the sources and its MIT
license in `LICENSES/snappy-asm-MIT.txt`. Both repositories use Lean 4.35.0 and
Kraken 58b530af; no semantics or toolchain upgrade is involved. The dependency is
fetched by Lake; no Snappy assembly is linked into these codecs.

Kraken at that pin also models `rep movsb` (including DF and RCX). It is not used
here: the existing SSE2 memory lemmas permit a direct refinement while retaining
the internal arbitrary-DF preservation statement. The emitter still obtains all
instructions from the same proved Program, with deterministic bytes checked by
CI. Assemblers, linker, executable semantics correspondence and actual hardware
remain the same trusted boundary as the existing encoder contracts.

Native differential/ABI tests cover all short lengths, 128-byte boundaries,
unaligned data, aliased read-only ObjectPieces fields, exact page-end buffers,
empty inputs, and every existing rejection class. Guard-page cases explicitly
include 15/16/17, 111/112/113 and 127/128/129 byte boundaries.

The decoder nonvacuity audits now apply each final theorem to an ABI-rejected
caller and a parser-rejected caller as well as a successful caller. The parser
rejection keeps the caller's output in the preserved frame. A negative control
changes only the ABI-rejection branch of `dataFrame` to `False`: the unchanged
theorem-type pins still accept it, but the concrete rejected caller fails.
These examples guard against empty preconditions; they are not substitutes for
the all-input correctness theorems or a proof that every helper definition is
immune to arbitrary edits.
