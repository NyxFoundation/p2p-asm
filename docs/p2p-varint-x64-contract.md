---
title: Non-PQ u64 varint x86-64 contract
last_updated: 2026-12-31
tags:
  - networking
  - x86-64
  - abi
  - formal-verification
---

# Non-PQ u64 varint x86-64 contract

`nyx_p2p_v1_decode_varint` is the first non-PQ leaf used by Verity's
`orb-devnet-1` communication paths. It decodes a single unsigned LEB128
prefix. It implements neither WOOF nor Waggle nor gossipsub. Both lean and
beacon req/resp streams use this prefix before their framed Snappy payloads.

## Sources and architecture

The existing specification is
[`CodecAsm.Spec.Codec.ProtobufVarint.decode`](https://github.com/NyxFoundation/codec-asm/blob/60bbd9a3fc2943774c654fd00e481e5b284c2387/lean/CodecAsm/Spec/Codec/ProtobufVarint.lean).
The consumer contract is
[`verity-p2p/src/wire/varint.rs`](https://github.com/NyxFoundation/verity/blob/ea4a3b72bb5a5f93a458f156935a8a557e2d615c/crates/verity-p2p/src/wire/varint.rs).
The codec's multiformats `UnsignedVarint` instead enforces canonical
63-bit values and is deliberately not used for this u64 wire format.

Only goldilocks-asm supplies the reference architecture, at
`bc925c1a35a77a0c6babf1a7dde0df4e81d3f900`: executable specification,
Kraken `Program`, total procedure proof, deterministic assembly emission,
and hardware comparison. Common machine helpers retain the reference's
MIT license in `LICENSES/goldilocks-asm-MIT.txt`.

This change stacks on p2p-asm #16 (`70e867c5`). Its internal uint64 loop and
proof techniques are adapted into the independent `Libp2pAsm.X64.Varint`
namespace; this module's import graph contains no WOOF/Waggle module.
The parent implementations, artifacts and audit allowlist remain intact.
Kraken is pinned at `58b530af382b0739e72531ff0a153f284b792873`, Lean at 4.35.0.

## Wire semantics

The first byte with bit 7 clear terminates the prefix. The value is the sum
of its seven-bit digits multiplied by their positional powers of 128.
Nonminimal encodings are accepted: `80 00` means zero. At most ten bytes
are inspected, and byte ten must be exactly `00` or `01`; any other byte
there is invalid. A suffix after the first terminator is ignored. Empty
or unterminated input and overflow return an error with zero result words.
All successful values from zero through `2^64 - 1` are representable.

The ABI projects codec errors to one malformed status. The consumer can
preserve its existing `UnexpectedEof`/`InvalidData` distinction because
failure with fewer than ten supplied bytes is truncation, and failure
with ten or more supplied bytes is overflow/overlong encoding. Async I/O
errors are propagated by the Rust byte collector before a complete prefix
is handed to this decoder. Payload limits remain in the consumer and are
checked before allocation or decompression.

## C ABI and memory ownership

The target is Linux GNU x86-64, ELF, System V AMD64, with no optional ISA
extensions, allocation, globals or Lean runtime.

```c
typedef struct { uint64_t x[32]; } nyx_p2p_context_v1;
uint64_t nyx_p2p_v1_decode_varint(nyx_p2p_context_v1 *context);
```

RDI points to the 256-byte, 8-aligned context. Input words are `x[10]`
(borrowed byte pointer) and `x[11]` (available byte length). The function
writes only `x[10..12]` and returns `x[10]` in RAX:

| Result | x[10] / RAX | x[11] | x[12] |
| --- | --- | --- | --- |
| Success | 0 | decoded u64 | consumed length, 1 through 10 |
| Malformed prefix | 1 | 0 | 0 |

The symbol versions this ABI. No context header, flags or scratch fields
are interpreted; every other word is opaque and preserved. This is not
the WOOF ABI, despite sharing its one-pointer, 32-word storage convention.
No unverified pointer received from a peer may be passed to this function.

The caller owns the writable context, readable input bytes and live return
address, with disjoint context/input/stack/code and valid nonwrapping host
allocations. Empty input needs no readable byte at its pointer. These are
ownership preconditions, not runtime pointer validation. The routine uses
no stack scratch and retains no pointers. The input may be read-only and
remains unchanged, including unread suffix bytes.

## Proof and trust boundary

`decodeVarint_spec` is a total Kraken procedure statement from entry to
the caller's return address. Its hypotheses are `WellFormedLayout`, the
SysV calling convention and separation ownership, a 256-byte context, and
an input list whose length equals `x[11]`. Its postcondition includes the
exact context result bytes computed from the pinned codec specification,
input/frame preservation and SysV register/stack/direction-flag guarantees.
`context_preserved` states that all non-result words are unchanged.
`varint_loop` supplies termination through a decreasing ten-byte bound.
No theorem assumes that this decoder already produces the desired answer.

The proof covers the shared `Program` executed in Kraken. Lean's kernel,
the three standard logical axioms (`propext`, `Classical.choice`,
`Quot.sound`), pinned machine semantics and well-formed code placement
are trusted. The printer, GAS, linker, CPU/OS and Rust FFI are separate
tested boundaries. MXCSR/x87 control preservation is tested on hardware,
since those controls are outside Kraken's current SysV model. This parser
does not claim constant time; network prefix lengths and bytes are public.

## Reproduction and CI

With the pinned Lean toolchain, GCC, Clang and Python 3 on Linux x86-64:

```sh
lake build P2pX64 emit-p2p p2p-varint-oracle
python3 tests/x86-64/check_varint_audit.py
python3 tests/x86-64/check_varint_kernel.py
python3 tests/x86-64/check_p2p_inventory.py
python3 tests/x86-64/check_varint.py
```

`emit-p2p` emits every instruction from the same `Program` that the theorem
uses. `P2P_SHA256SUMS` checks the committed artifact independently of the
unchanged WOOF checksum file. The expected assembly list comes from the
`Varint.Exports.entries` registry shared by both emitters. Inventory checks
reject missing/unregistered artifacts and assembly sources outside the release
or explicit test/WOOF list, including `.S` and `.asm`; five controls cover
these cases. `p2p-varint-oracle` directly evaluates the
codec specification, with no assembly implementation in its import graph.

The audit includes private declarations, definitions and instances in
`Libp2pAsm.X64`, the imported `CodecAsm.Spec.Codec` and `CodecAsm.Refinement.Codec`;
sixteen admission controls cover decoder, encoder, specification and refinement
namespaces, and four additional controls delete or weaken the two final machine
theorems. The audit independently spells out both complete expected types;
an added validity/success assumption is rejected. Two more controls empty the
shared SysV call and caller-frame predicates. Both final theorems are applied
to concrete nonempty calls with fully constructed memory/register/layout
premises; the empty-predicate controls recompile those witnesses against the
changed definitions. The registry must equal the ordered list of exact
Program certificates, and an unproved entry must fail the audit. A separate
`leanchecker` replay catches a false theorem inserted with kernel checking
disabled; these make 24 audit controls in total. See the
[encoder audit contract](p2p-varint-encode-x64-contract.md) for replay scope
and its bounded-memory configuration. Native comparison
checks every one- and two-byte input, each possible byte at each width,
truncated and nonminimal prefixes, power-of-two boundaries, maximum u64,
suffixes and seeded random mutations. Both compilers check results,
all context words, input canaries and SysV preservation for every case.
Read-only input pages and guarded input/context boundaries detect stray
reads/writes; three deliberately corrupted binaries must be rejected.

Evidence is written to `.lake/build/native/p2p-varint/report.json` and
uploaded by `.github/workflows/p2p-x64.yml`. Existing repository and WOOF
workflows remain active. No consensus-spec vectors or policy exclusions
are added. Verity vendors only the assembly and header with this producer
commit and their SHA-256 values, using a `cc` build with no Lean dependency.

The [encoder leaf](p2p-varint-encode-x64-contract.md) shares this audit and checksum
manifest. It has its own specification oracle, native corpus and procedure proof.
