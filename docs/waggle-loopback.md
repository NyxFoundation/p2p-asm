---
title: Waggle QUIC loopback
last_updated: 2026-12-15
tags:
  - waggle
  - quic
  - integration-testing
---
# Waggle QUIC loopback

`Tests.Waggle.Loopback` exchanges a complete 64-chunk aggregate between two
Waggle nodes over the existing deterministic QUIC connection loopback. Both
endpoints perform TLS 1.3 mutual libp2p authentication. The test adapter binds
bidirectional stream 4 to Waggle and exchanges protobuf TopicSubscription frames
before publishing. The dependency's built-in multistream dispatcher selects ping
only, so Waggle protocol negotiation is an explicit adapter boundary in this test.
The subscription, framing, stream fragmentation, packet encryption, ACKs, and
retransmission all execute; this is an in-process loopback, without UDP sockets.

The test config limits the aggregator to one push per peer and delays requests
60 ms to expose an independent 50 ms announcement. It then requests and serves
the other 63 chunks, verifies every inclusion proof, reconstructs the original
proof, and reaches `processed`. The reliable stream must acknowledge all queued
bytes before success. Consensus adapters use the deterministic test header and
proof from `Tests.Waggle.Fixtures`; production XMSS and leanVM execution are not
claimed. Goldilocks integration remains outside scope.

The lossy scenario drops every receiver-to-aggregator datagram for 650 ms after
the first request. This exceeds the 500 ms + 16 microseconds/byte request timeout
for the one-byte chunks. The trace must contain a retry of chunk 1 after its
deadline, QUIC must recover the missing byte ranges, and the application must
still deliver every emitted frame exactly once. Both scenarios require exactly
one attached header and no repeated application chunk transmissions.

The connection profile reserves 1024 sent-packet history entries for this bounded
exchange, instead of the ping profile's 128. Both applications retain the S-5
peer, stream, aggregate, and queue limits. The adapter checks declared frame size
before copying a complete message and retains incomplete frames in QUIC's bounded
receive buffer.

This unit pins [quic-asm PR #5](https://github.com/NyxFoundation/quic-asm/pull/5)
at `4703e430ec84b53b88e2485581d1fae4eb76f63f`. Integration exposed masked key-phase
selection, cross-stream ACK release, overwritten ACK state, and ACK-only records
starving stream retransmission. That dependency change includes independent
regressions for each failure and keeps the reusable loopback module importable.

## Reproduction

```sh
lake build waggle-loopback-tests
lake exe waggle-loopback-tests /tmp/waggle-loopback.json
python3 tests/waggle/loopback.py --trace /tmp/waggle-loopback.json
```

Omit `--trace` to run both scenarios and native replay in one command. Go, QEMU
RV64, and `riscv64-unknown-elf-*` must be on PATH. Reports and exact emitted
frames are retained under `.lake/build/native/waggle-loopback/`.

Replay deduplicates actual emitted frames and executes their protobuf encoders
and decoders in the RV64 model and both GNU/direct-encoding QEMU paths. Actual
decoded descriptors select compressed piece bytes for the native Snappy decoder;
its output feeds native SSZ decoding, and the resulting chunk spans feed native
inclusion verification. All 64 native-decoded chunks reconstruct the proof for
native root computation. Snappy and SSZ encoders also run on those actual values.
Every stage compares guarded memory and register snapshots, GNU instruction
bytes, and pinned Go protobuf, Snappy, generic SSZ, and SHA-256 oracles. QEMU
executes these wire/proof leaves; connection and Waggle state transitions execute
as compiled Lean specifications.
