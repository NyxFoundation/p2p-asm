---
title: Non-PQ u64 varint encoder x86-64 contract
last_updated: 2026-12-31
tags:
  - assembly
  - formal-verification
  - networking
  - x86-64
---

# Non-PQ u64 varint encoder x86-64 contract

`nyx_p2p_v1_encode_varint` is the second non-PQ leaf for Verity
`orb-devnet-1`, stacked on the decoder in PR #17. It replaces the Rust
u64 length-prefix encoder shared by lean and beacon request/response.
WOOF/Waggle are outside its import graph. Goldilocks-asm remains the sole
architecture reference: executable specification, Kraken program, total
machine refinement, deterministic assembly and native differential tests.

## Wire contract

Every input from zero through `2^64 - 1` has one shortest unsigned LEB128
encoding, of one through ten bytes. Zero is `00`; 128 is `80 01`; the
maximum value is nine `ff` bytes followed by `01`. Each nonterminal byte
sets bit 7, and each byte carries the next seven low-order value bits.
There is no signed encoding or 63-bit restriction.

The executable specification reuses the pinned codec-asm
`UnsignedVarint.encodeLoop` with ten bytes of fuel. It does **not** call
the public multiformats `encode`, which caps values at 63 bits and fuel
at nine. `encode_total` proves that no u64 input reaches the loop's error
case; `encode_minimal` proves the shortest positive base-128 width.
`encode_value` proves exact value recovery and suffix preservation through
the existing generic base-128 decoder with ten bytes of fuel. This is a
codec-value theorem, separate from the native machine theorem.
`native_specs_round_trip` additionally proves the exact production decoder
specification, `ProtobufVarint.decode`, recovers every encoded u64 and stops
before any suffix. Together with both machine refinements, this connects
the native directions without substituting the generic decoder.

## ABI and ownership

The function uses Linux GNU x86-64 System V, with one pointer in RDI:

```c
uint64_t nyx_p2p_v1_encode_varint(nyx_p2p_context_v1 *context);
```

The context is the existing 256-byte, 8-byte-aligned structure of 32 u64
words. All context bytes must be mapped and writable; no ABI header is
interpreted. The exported symbol versions the layout.

| Word | Before | After |
| --- | --- | --- |
| `x[10]` | Any u64 value | Status zero |
| `x[11]` | Pointer to ten writable bytes | Number of bytes written, 1–10 |
| `x[12]` | Opaque | Zero |
| All other words | Opaque | Unchanged |

RAX returns zero. Exactly the encoded prefix is written at the original
`x[11]` pointer. The remaining bytes of the ten-byte region are unchanged.
The output pointer has no alignment requirement. The context, output,
live return address and code must be disjoint; data spans must be valid
and nonwrapping. The fixed ten-byte capacity and pointer validity are
caller preconditions, not runtime checks. Every u64 value is valid, so
there is no value-error path. No allocation, scratch space or pointer
retention is performed by the assembly.

## Proof and trust boundary

`Encode.encodeVarint_spec` is a total Kraken `ProcSpec` from the entry
label through the caller's return. It establishes exact output bytes
from the existing codec loop, exact length, zero status, preservation of
unused output bytes and caller memory, and System V register, stack and
direction-flag obligations. `Encode.context_preserved` covers every
non-result context word. Termination follows the specification's bounded
fuel, whose successful result exists for every u64 input.

The proof assumes well-formed instruction placement, valid SysV entry,
separation ownership, a 256-byte context and a ten-byte output list.
It does not assume that the encoder already returns the correct result.
Lean's kernel, its three standard axioms, pinned Kraken semantics and
these ownership/layout assumptions remain trusted. Printer, assembler,
linker, CPU/OS and the Rust FFI are tested boundaries. MXCSR/x87 control
preservation is tested on hardware. No constant-time claim is made;
network length prefixes are public and encoding length is value-dependent.

The declaration-wide audit covers private declarations, definitions,
instances and the imported codec specification/refinement helpers.
Twenty-four negative controls must reject private axioms and proof holes
hidden behind theorem, definition and instance mutations, plus deletion and
weakening of both public machine contracts and empty SysV call/caller-frame
predicates, an unproved emitter entry and a theorem inserted with kernel
checking disabled. The audit independently spells
out each complete expected theorem type, including total execution on every
input, exact result/context bytes, memory preservation and SysV return.
The existing `#print axioms` already detected a missing final theorem;
the type witnesses additionally detect an impossible added assumption.
Mutated theorem modules must compile in isolated artifact overlays before
the unchanged audit is required to reject them. Concrete nonempty decoder and
encoder calls construct actual memory, layout, return cell and register states,
then apply both final theorems. Empty-predicate controls recompile those
constructions against changed definitions rather than trusting cached witnesses.
The synthetic layout witnesses model satisfiability; native layout evidence
remains the separate toolchain and hardware tests.
No `sorry` or new axioms are accepted.

The ordered export registry equals the list of independently typed machine
certificates; each certificate's contract is applied to its exact registered
Program. CI replays the built x86-64 modules in the non-PQ import graph, the imported codec specification
and refinement helpers, both emitters/oracles, and the complete audit with
Lean 4.35.0's `leanchecker`. This checks private and exported declarations using
the same kernel, not an independent kernel implementation. The false-theorem
control passes the axiom audit but fails replay. One worker thread bounds peak
memory; only build artifacts with current source files enter the isolated
project cache, leaving the developer's original cache untouched.
The local positive replay took 68.1 seconds, including already built WOOF
modules in the shared x86-64 namespace. It runs on every PR in the existing
P2P proof job before native checks; a clean non-PQ build checks its own graph.

## Native checks and CI

On Linux x86-64 with the pinned Lean toolchain, GCC, Clang and Python 3:

```sh
lake build P2pX64 emit-p2p emit-p2p-encode p2p-varint-encode-oracle
python3 tests/x86-64/check_varint_audit.py
python3 tests/x86-64/check_varint_kernel.py
python3 tests/x86-64/check_p2p_inventory.py
python3 tests/x86-64/check_varint_encode.py
```

`emit-p2p-encode` prints the same `Program` proved by `encodeVarint_spec`.
The committed assembly is checked against deterministic emission and
`P2P_SHA256SUMS`. The expected artifact list comes from the shared
`Varint.Exports.entries` registry used by both emitters, not from generated
files. The git source inventory accepts only those releases and explicitly
listed existing WOOF/test assembly. Missing/unregistered releases, uppercase
`.S`, hand-directory `.s` and `.asm` sources are rejected in five inventory
negative controls. The independent Python oracle computes width first;
the Lean oracle evaluates the pinned codec loop without assembly imports.
GCC and Clang each pass 103,725 value cases, covering all 16-bit values,
every bit/width boundary, high-bit patterns, maximum u64 and seeded random
values. Every call checks all context words, all unused output bytes,
surrounding canaries and SysV preservation. Each compiler passes 392
guard-page cases around the output and context. Five corrupted binaries
(payload mask, continuation bit, shift count, termination boundary and
overwide store) must be rejected.

The existing P2P workflow runs decoder and encoder checks and uploads
`.lake/build/native/p2p-varint-encode/report.json`. Decoder assembly and
WOOF artifacts are unchanged. Coverage/audit thresholds and exclusions
are not relaxed, and no consensus-spec vectors are added.

## Consumer boundary

Verity vendors the exact producer commit, both assembly leaves and the
header, with source paths and SHA-256 checks. `cc` assembles them without
Lean. A safe Rust API provides the ten-byte output array and validates
returned status and length before the encoded prefix is appended to a
Vec. Rust retains allocation and async I/O; it does not compute varint
digits in production. The original Rust encoder is retained only as an
independent test oracle. Kani cannot execute native assembly, so its old
encoder harness is replaced by the total machine, length and minimality
theorems; no Rust fallback or symbolic substitute is supplied.
The Rust result validator remains a separate obligation: Verity's
`every_canonical_encoding_is_accepted` Kani harness proves it accepts every
canonical producer result, for all u64 values and arbitrary unused bytes.
