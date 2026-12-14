import Libp2pAsm.Waggle.Types
import Std

/-! Waggle v1 dissemination parameters, per EIP-8529 and the owner-instructed
devnet-3/4 tuning. `pushPhase` and `requestDelay` stay at 0 pending the
devnet-3/4 results — the leaf values are constants and may be re-tuned
without touching the call sites. -/

namespace Libp2pAsm.Waggle

/-- Number of peers each valid chunk is pushed to. -/
def pushPeers : Nat := 2

/-- Milliseconds after a chunk becomes valid before it is announced. -/
def announceIntervalMs : Nat := 50

/-- Maximum outstanding chunk requests per peer per aggregate. -/
def maxRequestsPerPeer : Nat := 1

/-- Milliseconds after which a requested chunk may be re-requested. -/
def requestTimeoutMs : Nat := 500

/-- Microseconds added per byte of the chunk. -/
def requestTimeoutPerByteUs : Nat := 16

/-- Push phase after the first chunk arrives; 0 pending devnet-3/4. -/
def pushPhaseMs : Nat := 0

/-- Request delay after tracking an aggregate; 0 pending devnet-3/4. -/
def requestDelayMs : Nat := 0

/-- The maximum piece length on the wire. -/
def maxPieceLength : Nat := 23276

end Libp2pAsm.Waggle
