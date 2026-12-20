---
title: Waggle state machine
last_updated: 2026-12-20
tags:
  - waggle
  - woof
  - state-machine
---
# Waggle state machine

The opt-in `Waggle` Lean library provides bounded topic membership, WOOF
validation, and Push/Announce/Request/Serve scheduling. `Libp2pAsm.Waggle.Node`
is the public entry point. It remains separate from default build targets.
The protocol ID is `/waggle/1.0`, matching
[libp2p/specs#732 at 9328b68](https://github.com/libp2p/specs/blob/9328b68f8375c54dbe197e1814014a9c916ca5a4/pubsub/waggle.md).
Fork topics use exactly four digest bytes and lowercase hexadecimal in
`/eth2/{digest}/beacon_aggregate_and_proof/ssz_snappy`.

## Integration contract

Create a node with `initNode`, connect each peer with `connectPeer`, and register
one dedicated stream per peer/topic with `subscribeStream`. Deliver complete
bounded frames through `receiveFrame`; its result is an updated node and
`accept`, `ignore`, or `reject`. Close a subscription with `closeTopicStream`;
`disconnectPeer` removes all of that peer's subscriptions. Supply monotonic
microseconds to `advance`. Peer IDs, stream IDs, tokens, and clock inputs are
bounded to unsigned 64-bit values.

`publish` validates a local signed header and proof, then schedules dissemination.
`emit` reserves one pending message and returns its token, destination, and wire
bytes. After a reliable stream accepts those bytes, call `settle token true`.
This records peer knowledge and starts a request's timeout. `settle token false`
releases the reservation without changing knowledge or timers. A second emit
cannot overtake a reserved message. After settling, call `advance` at the current
time to resume work stopped by queue backpressure. Stream closure, aggregate
expiry, or a fulfilled request can cancel a reservation; its later token is stale
and the adapter must discard the cancelled emission. QUIC retransmissions remain
the responsibility of the transport, below the application chunk policy.

Callers must provide every `Woof.Consensus` callback: fork topic selection,
aggregator eligibility, committee size, signature verification, and complete
proof verification. There are no production acceptance defaults. Test adapters
in `Tests.Waggle.Fixtures` deliberately use deterministic fixtures instead of
XMSS or leanVM; cryptographic integration is outside this unit.

## Scheduling and validation

Defaults are two push peers, a 50 ms announcement interval, one outstanding
request per peer/aggregate, and a timeout of 500 ms plus 16 microseconds per
expected chunk byte. The zero push phase and zero request delay are provisional
pending devnet-3/4 results. `maxPushChunksPerPeer` defaults to 64 and allows a
smaller local push budget. Unknown chunk lengths use the maximum chunk size for
timeouts; after chunk zero arrives its canonical length is used conservatively.
Missing chunks are requested rarest first. A timeout prefers another announcing
peer when available. The node never sends the same application chunk twice to
one peer and serves at most the configured request budget at a time.

Limits bound peers, streams, tracked candidates, queued emissions, and topic
bytes. Queue saturation applies backpressure. Metadata is refreshed at emission,
and a header is attached until the peer has received one or announced possession
of a chunk. Sorted possession sets avoid spurious repeated announcements.

An unvalidated sender can retain only its latest root per `(slot, aggregator)`;
other senders' candidates remain separate. The first header accompanied by a
valid inclusion proof wins that producer's slot. Headers without a valid chunk
are never retained. A repeated chunk index from one sender is rejected, while
the same valid chunk from another sender is allowed. Advertised possession is
monotonic, and requests cannot contradict chunks that sender has advertised or
sent. Malformed metadata rejects the entire message transactionally.

The tracking interval ends at the end of slot `slot + 2`, including configured
clock disparity. Header checks cover the SSZ root, slot and aggregator identity,
committee selection and size, aggregation bits, target epoch, data index, and
signature callback. Reconstructing all 64 chunks checks canonical chunk shape,
root, and proof callback before setting `processed`. Invalid complete proofs stop
further requests without assigning a peer penalty.

## Wire bounds and verification

Frames use canonical unsigned-varint lengths, protobuf ObjectPieces, SSZ IDs
and metadata, and Snappy block compressed SSZ AggregatePiece. The adapter must
cap a frame before allocating its input buffer. The complete frame limit is
`maxCompressedLen(23136) + 1024 = 28048` bytes, including the length prefix
(the pq-devnet-5 size derivation and pinned EIP divergence are recorded in
[WOOF SSZ and proof leaves](woof-leaves.md#size-derivation-and-specification-audit)).
Before decompression, the decoder checks the advertised uncompressed size is at
most 23136 and compressed size is at most `maxCompressedLen(advertised size)`.
Snappy copy forms and Go-compatible nonminimal uint32 length preambles are
supported; trailing or malformed data is rejected.

```sh
lake build
lake exe libp2p-asm-tests
lake build Waggle WaggleAsm Tests.Axioms waggle-tests
lake exe waggle-tests
python3 tests/waggle/framing.py
python3 tests/waggle/check.py
```

Go, QEMU RV64, and `riscv64-unknown-elf-*` must be on PATH. The framing driver
builds the pinned Go Snappy, protobuf, and generic SSZ oracles; tests Lean Snappy
and complete framing in both directions; and executes the new full-piece
protobuf cases through the RV64 model, GNU QEMU, and directly encoded QEMU.
Its report is `.lake/build/native/waggle-framing/report.json`. These native
cases exercise the wire leaves; the state machine itself is the Lean spec.
The existing wire ABI and SSZ/proof native reproduction are documented in
[Waggle wire leaves](waggle-wire.md) and [WOOF leaves](woof-leaves.md).
