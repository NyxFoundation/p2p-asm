import Std

/-! Waggle v1 transport types (libp2p/specs #732 draft). Skeleton only:
no theorem proofs, structures and wire-shape definitions per the family plan. -/

namespace Libp2pAsm.Waggle

abbrev TopicID := List UInt8
abbrev ObjectID := List UInt8
abbrev PieceMetadata := List UInt8
abbrev Pieces := List UInt8

/-- Protocol identifier from libp2p/specs#732 at 9328b68. -/
def protocolId : List UInt8 := "/waggle/1.0".toUTF8.data.toList

/-- `TopicSubscription` protobuf wire shape (field 1, length-delimited bytes). -/
structure TopicSubscription where
  topicID : TopicID
  deriving BEq, DecidableEq

/-- `ObjectPieces` protobuf wire shape (fields 2..4, length-delimited). -/
structure ObjectPieces where
  objectID : ObjectID
  piecesMetadata : Option PieceMetadata := none
  pieces : Option Pieces := none
  deriving BEq, DecidableEq

/-- Subscription state of one connected peer on the fork-digest topic set. -/
structure PeerSubscription where
  peer : Nat
  topics : List TopicID

@[reducible]
def forkTopic (forkDigest : List UInt8) : TopicID :=
  forkDigest  -- skeleton: topic id derivation is the caller's contract

end Libp2pAsm.Waggle
