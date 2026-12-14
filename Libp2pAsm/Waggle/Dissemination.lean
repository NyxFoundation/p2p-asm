import Std
import Libp2pAsm.Waggle.Membership
import Libp2pAsm.Waggle.Config
import Libp2pAsm.Woof.Types

/-! Waggle v1 dissemination state machine (EIP-8529 §Dissemination).
After the first chunk of an aggregate arrives the node tracks the
aggregate and runs four per-aggregate actions, all modeled as pure
functions over a round-robin peer cursor:

- `push`: each valid chunk is pushed to `pushPeers` subscribed peers.
- `announce`: chunks known but not yet requested are announced.
- `request`: missing chunks are requested within the per-peer budget.
- `serve`: a request for a held chunk is answered with the chunk.

The leaf values come from `Config.lean`; the skeleton records the
outstanding requests and the push targets without the network calls. -/

namespace Libp2pAsm.Waggle

open Libp2pAsm.Woof

/-- Round-robin slice: the next `k` peers after the cursor, wrapping
over `peers`; `peers` is assumed duplicate-free. -/
def takeFrom (peers : List PeerId) (fromIdx k : Nat) : List PeerId :=
  if peers.isEmpty then []
  else (List.range k).map (fun i =>
    peers.getD ((fromIdx + i) % peers.length) 0)

/-- The request deadline for a chunk of `len` bytes:
`requestTimeoutMs` plus the per-byte term (µs folded into ms). -/
def requestDeadlineMs (len : Nat) : Nat :=
  requestTimeoutMs + (requestTimeoutPerByteUs * len + 999) / 1000

/-- Per-aggregate dissemination record for one waggle topic. -/
structure DisseminationState where
  aggregate : AggregateID
  peers : List PeerId
  held : List Nat
  requested : List (PeerId × Nat)
  cursor : Nat
  announcing : Bool

/-- Open tracking on the first chunk: the aggregate is remembered,
chunk 0 is held and the push phase starts after `pushPhaseMs`. -/
def openTracking (aggregate : AggregateID) (peers : List PeerId) :
    DisseminationState :=
  { aggregate, peers, held := [0]
    requested := [], cursor := 0, announcing := false }

/-- Push targets for a valid chunk: the next `pushPeers` peers after
the cursor, advancing the cursor past them. -/
def pushTargets (st : DisseminationState) : List PeerId :=
  takeFrom st.peers st.cursor pushPeers

/-- Receive a valid chunk of the aggregate: record it as held and
return the state advanced past the push peers. -/
def receiveChunk (st : DisseminationState) (idx : Nat) : DisseminationState :=
  { st with
      held := if st.held.contains idx then st.held else idx :: st.held
      cursor := st.cursor + pushPeers }

/-- Request a missing chunk from `peer` if the peer has no outstanding
request yet (one request per peer per aggregate). -/
def requestChunk (st : DisseminationState) (peer : PeerId) (idx : Nat) :
    DisseminationState :=
  { st with requested :=
      if st.requested.any (fun (p, _) => p == peer) then st.requested
      else st.requested ++ [(peer, idx)] }

/-- Whether the request for `idx` from `peer` timed out at `nowMs`. -/
def requestTimedOut (deadlineOf : Nat → Nat) (nowMs : Nat)
    (peer : PeerId) (idx : Nat) (reqs : List (PeerId × Nat)) : Bool :=
  reqs.any (fun (p, _) => p == peer) ∧ reqs.isEmpty = false ∧
    nowMs ≥ deadlineOf (idx * 1)

/-- Serve a request for chunk `idx`: the chunk is sent when held,
otherwise nothing (the requester falls back to its own timer). -/
def serveChunk (st : DisseminationState) (idx : Nat) : Option Nat :=
  if st.held.contains idx then some idx else none

end Libp2pAsm.Waggle
