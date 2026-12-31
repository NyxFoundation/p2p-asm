---
title: WOOF x86-64 proof-chunk contract
last_updated: 2026-12-30
tags:
  - woof
  - x86-64
  - abi
  - formal-verification
---

# WOOF x86-64 proof-chunk contract

This unit computes descriptors only. It neither reads proof bytes nor computes
hashes, roots, inclusion proofs, signatures, or consensus validation results.
Its reference structure is goldilocks-asm at
`bc925c1a35a77a0c6babf1a7dde0df4e81d3f900`. The copied common proof helpers retain
that project's MIT license in `LICENSES/goldilocks-asm-MIT.txt`.

## Fixed specification and implementation baselines

- [EIP-8529, Chunking](https://github.com/ethereum/EIPs/blob/2d8a59636040eec42fc417f58a6c55fddbb81d02/EIPS/eip-8529.md#chunking).
- [Consensus PQ specification](https://github.com/ethereum/consensus-specs/blob/4aa9b2e5dcb4062f6314ec48a780c80ff5673287/specs/_features/pq/beacon-chain.md):
  the commit is authoritative; the deleted `pq` branch is not a dependency.
- [Waggle](https://github.com/libp2p/specs/blob/9328b68f8375c54dbe197e1814014a9c916ca5a4/pubsub/waggle.md).
- [Verity Rust](https://github.com/NyxFoundation/verity/blob/abdf7597eac67712b98f88bcd137b9b5def43d9b/crates/verity-chain/src/beacon/woof.rs).
- [p2p-asm abstract model](https://github.com/NyxFoundation/p2p-asm/blob/4a9a3af04e957fbc1027ce0f543056e350fac2b6/Libp2pAsm/Woof/Chunking.lean)
  and the RV64 `asm/rv64/Libp2pAsm/Asm/Woof/Chunking.lean` at the same commit.

## Contract comparison

| Property | Verity Rust and abstract Lean | ABI v1 decision and basis |
| --- | --- | --- |
| Number of chunks | Both always construct 64 slices | Exactly 64, as EIP `TOTAL_PROOF_CHUNKS` requires |
| Width | Both compute `ceil(length / 64)` | Same; no padding, per EIP Chunking |
| Remainder | Last nonempty slice is shorter | Same; descriptor length is `min(width, length - offset)` |
| Empty tail | Rust clamps start to length; Lean `drop` beyond the end gives `[]` | Canonical empty descriptor is `(length, 0)`; equivalent bytes |
| Empty input | Both yield 64 empty slices | Success; 64 `(0, 0)` descriptors, width 0 |
| Maximum input | Neither helper checks length; the consensus `AttestationProof` type is bounded | Reject above 1,048,576 bytes, preserving the typed consensus domain and RV64 status 1 |
| Oversize Rust chunks | `chunks` silently discards unrepresentable chunks through `filter_map` | Explicit error is required; partial chunk vectors are not a valid EIP result |
| Value-level errors | Abstract Lean is total over unbounded lists; Rust slices are infallible | A checked executable model adds the domain restriction, without changing the abstract function |
| Pointer and capacity errors | Not present in the list/slice abstraction | ABI-specific status values below; these are not EIP wire errors |
| Signature and key sizes | Verity and current p2p-asm use 2264 and 40 bytes | PQ commit wins over the EIP's old 2404-byte signature; these sizes do not affect chunk layout |

For length 65 the first 32 descriptors have length 2, descriptor 32 has
length 1, and the remaining 31 have `(offset, length) = (65, 0)`.
The maximum accepted chunk width is 16,384 bytes.

## C ABI v1

The supported target is `x86_64-unknown-linux-gnu`, ELF, baseline x86-64,
System V AMD64. BMI2, POPCNT, a Lean runtime, and mutable globals are unnecessary.

```c
typedef struct { uint64_t x[32]; } nyx_woof_context_v1;
uint64_t nyx_woof_v1_compute_proof_chunks(nyx_woof_context_v1 *ctx);
```

The context is 256 bytes, aligned to 8 bytes. The sole C argument arrives
in RDI. On entry `x[0] = 1`; `x[1..9]` and `x[14..31]` are zero.
The scratch slots `x[2..3]` are zero because this leaf needs no scratch.
`x[10..13]` hold input pointer, input length, output pointer, and output
capacity in bytes. The routine writes only `x[10..12]` and, on success,
exactly 1024 output bytes: 64 pairs of little-endian u64 offset and length.
The actual CPU stack pointer is independent of `x[2]`.

RAX and `x[10]` both return the status. On success `x[11] = 64` and
`x[12] = ceil(length / 64)`. On any rejection both auxiliary results are
zero and the output is unchanged. All other context words are preserved.

Validation order is deterministic:

| Status | Meaning |
| --- | --- |
| 0 | Success |
| 2 | Version is not 1, or a zero-required slot is nonzero |
| 1 | Length exceeds 1,048,576 |
| 5 | Output capacity is less than 1024 |
| 4 | Input end or output end is not representable in u64, output is not 8-aligned, or the nonempty input overlaps the 1024-byte output |

The input end is `input + length`, and the output end is `output + 1024`;
both must be strictly less than `2^64`, so one-past-end remains representable.
Only the written prefix of a larger output allocation participates in geometry.
Input alignment is unrestricted, including for an empty input.

## Caller obligations and proof boundary

The context must always be mapped, writable, nonwrapping, 8-aligned, and
disjoint from the input, output, live return address, and executable code.
The context cannot overlap output even on rejection: publishing a status
into an aliased context would contradict output preservation.
The return address must be readable under SysV; successful calls require
the 1024-byte output prefix to be mapped and writable. Read-only proof bytes
must remain alive for any views made from returned descriptors.
Integer geometry checks do not establish OS mapping or memory ownership.

The `computeProofChunks_spec` theorem boundary is Kraken's `Program` semantics, including
all accepted lengths and specified rejection cases, termination, preserved
callee-saved registers, RSP restoration, direction flag, and memory outside
the context results and successful output. The printer, assembler, linker,
physical CPU, OS memory permissions, and Rust caller are trusted components
checked separately by native differential and consumer tests.
The theorem assumes Kraken's `WellFormedLayout` for code placement and the
SysV entry/ownership preconditions. These are hypotheses, not new axioms.
Kraken does not model MXCSR or the x87 control word. This integer-only program
does not contain floating-point instructions; the native ABI probe additionally
checks those two control registers. Caller-saved flags have no promised value.

`output_refines` connects the exact bytes in the procedure's postcondition to
the abstract `computeProofChunks` list function. `resultContext_preserved`
proves all context words other than 10–12 unchanged. Rejected calls require no
ownership of the invalid output address; their arbitrary memory frame is retained.
The axiom audit permits only `propext`, `Classical.choice`, and `Quot.sound`.
It audits every x86-64 declaration, including private declarations, definitions,
and instances. Negative controls check unused private theorems and axioms, and
definitions and instances containing proof holes. `end_to_end` connects the
machine postcondition, executable `compute` result, and abstract chunks in one
procedure specification.

## Reproduce the producer checks

```sh
lake build WoofX64 emit-woof woof-x64-vectors
python3 tests/x86-64/check_axiom_audit.py
python3 tests/x86-64/check.py
```

The native runner compares two independent emissions with the tracked `.s`,
checks SHA-256, compiles with GCC and Clang, and tests all 1,048,577 accepted
lengths, 5,007 Lean-generated descriptor vectors, reserved-word failures,
boundary and overlapping geometries, and validation precedence. Each call
checks result words, preserved context words, callee-saved registers, RSP,
DF, MXCSR, and the x87 control word. Guard pages bound the output allocation.
Three deliberately mutated binaries must fail the oracle: a wrong chunk
count, wrong length bound, and clobbered callee-saved register. The workflow
uploads the actual assembly, checksum, and JSON native report.

## Next unit

`decodeTopicSubscription` can reuse the context, return, and instruction-step
proof helpers. It needs a separate wire-decoding contract (malformed protobuf,
unknown fields, duplicate fields, canonical integer handling, and output
ownership) before code generation; this descriptor-only proof does not cover it.
