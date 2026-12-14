import Libp2pAsm.Woof.Constants

namespace Libp2pAsm.Waggle

/-- All local limits and timings are explicit; consensus sizes stay in Woof.Constants.
Zero push phase and request delay are provisional pending devnet-3/4 tuning. -/
structure Config where
  pushPeers : Nat := Woof.PUSH_PEERS
  maxPushChunksPerPeer : Nat := 64
  pushPhaseUs : Nat := Woof.PUSH_PHASE_MS * 1000
  announceIntervalUs : Nat := Woof.ANNOUNCE_INTERVAL_MS * 1000
  maxRequestsPerPeer : Nat := Woof.MAX_REQUESTS_PER_PEER
  requestDelayUs : Nat := Woof.REQUEST_DELAY_MS * 1000
  requestTimeoutUs : Nat := Woof.REQUEST_TIMEOUT_MS * 1000
  requestTimeoutPerByteUs : Nat := Woof.REQUEST_TIMEOUT_PER_BYTE_US
  slotUs : Nat := 12000000
  clockDisparityUs : Nat := 500000
  slotsPerEpoch : Nat := 32
  maxPeers : Nat := 64
  maxStreams : Nat := 128
  maxTracked : Nat := 128
  maxPending : Nat := 256
  maxTopicBytes : Nat := 128
  deriving BEq, DecidableEq

def Config.valid (c : Config) : Bool :=
  c.pushPeers > 0 && c.maxRequestsPerPeer > 0 && c.maxRequestsPerPeer ≤ 64 &&
  c.maxPushChunksPerPeer > 0 && c.maxPushChunksPerPeer ≤ 64 &&
  c.slotUs > 0 && c.slotsPerEpoch > 0 && c.announceIntervalUs > 0 &&
  c.requestTimeoutUs > 0 && c.maxPeers > 0 && c.maxStreams > 0 &&
  c.maxTracked > 0 && c.maxPending > 0 && c.maxTopicBytes > 0 &&
  [c.slotUs, c.clockDisparityUs, c.requestTimeoutUs, c.requestTimeoutPerByteUs,
    c.pushPhaseUs, c.requestDelayUs, c.announceIntervalUs].all (· < 2^64)

def requestWaitUs (c : Config) (bytes : Nat) : Nat :=
  c.requestTimeoutUs + c.requestTimeoutPerByteUs * bytes

end Libp2pAsm.Waggle
