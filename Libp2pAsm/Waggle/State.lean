import Libp2pAsm.Waggle.Membership
import Libp2pAsm.Woof.Framing
import Libp2pAsm.Woof.Merkle

namespace Libp2pAsm.Waggle
open Libp2pAsm.Woof

structure PeerView where
  peer : PeerId
  announced : List Nat := []
  sent : List Nat := []
  received : List Nat := []
  headerKnown : Bool := false
  lastTold : List Nat := []
  deriving BEq, DecidableEq

def PeerView.known (p : PeerView) : List Nat := (p.announced ++ p.sent ++ p.received).eraseDups

structure Request where
  peer : PeerId
  index : Nat
  deadline : Option Nat := none
  deriving BEq, DecidableEq

structure AggregateState where
  id : AggregateID
  topic : TopicID
  startedAt : Nat
  header : Option SignedAggregateHeader := none
  chunks : List ChunkWithProof := []
  peers : List PeerView := []
  requests : List Request := []
  retryPeer : List (Nat × PeerId) := []
  firstChunkAt : Option Nat := none
  changedAt : Nat := 0
  originator : Bool := false
  invalid : Bool := false
  processed : Bool := false
  deriving BEq, DecidableEq

def AggregateState.held (a : AggregateState) : List Nat :=
  (a.chunks.map (·.index)).mergeSort (· ≤ ·)
def AggregateState.expectedChunkBytes (a : AggregateState) : Nat :=
  (a.chunks.find? (·.index == 0)).map (·.chunk.length) |>.getD MAX_PROOF_CHUNK_SIZE
def AggregateState.view (a : AggregateState) (peer : PeerId) : PeerView :=
  (a.peers.find? (·.peer == peer)).getD {peer := peer}
def AggregateState.putView (a : AggregateState) (view : PeerView) : AggregateState :=
  {a with peers := view :: a.peers.filter (·.peer != view.peer)}

inductive SendKind where
  | push | announce | request | serve
  deriving BEq, DecidableEq, Repr

structure Outgoing where
  token : Nat
  peer : PeerId
  stream : StreamId
  topic : TopicID
  message : Message
  kind : SendKind
  index : Option Nat := none
  reserved : Bool := false
  deriving BEq, DecidableEq

structure Node where
  config : Config := {}
  membership : MembershipState := {}
  tracked : List AggregateState := []
  pending : List Outgoing := []
  nextToken : Nat := 1
  nowUs : Nat := 0
  deriving BEq, DecidableEq

def sameProducer (a b : AggregateID) : Bool :=
  a.slot == b.slot && a.aggregatorIndex == b.aggregatorIndex

def Node.find (n : Node) (id : AggregateID) : Option AggregateState :=
  n.tracked.find? (·.id == id)

def Node.put (n : Node) (a : AggregateState) : Node :=
  {n with tracked := a :: n.tracked.filter (·.id != a.id)}

def indices (bits : List Bool) : List Nat :=
  bits.zipIdx.filterMap fun (present, i) => if present then some i else none

def mask (indices : List Nat) : List Bool :=
  (List.range TOTAL_PROOF_CHUNKS).map indices.contains

def metadata (a : AggregateState) (requests : List Nat := []) : ProofChunkMetadata :=
  ⟨mask a.held, mask requests⟩

def expiresAt (cfg : Config) (id : AggregateID) : Nat :=
  (id.slot + MIN_ATTESTATION_INCLUSION_DELAY_PQ + 1) * cfg.slotUs + cfg.clockDisparityUs

end Libp2pAsm.Waggle
