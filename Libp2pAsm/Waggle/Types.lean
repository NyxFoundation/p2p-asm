import Std

/-! Waggle v1 transport types (libp2p/specs #732 draft). Opaque application fields and protobuf containers; membership is defined
in Membership.lean. No theorem claims. -/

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

/-- EIP-8529 topic, with the four-byte fork digest rendered as lowercase hex. -/
def forkTopic (forkDigest : List UInt8) : Option TopicID := do
  if forkDigest.length != 4 then none else
  let digits := "0123456789abcdef".toList.toArray
  let hex := String.ofList (forkDigest.flatMap fun b =>
    [digits[b.toNat / 16]!, digits[b.toNat % 16]!])
  some (s!"/eth2/{hex}/beacon_aggregate_and_proof/ssz_snappy".toUTF8.data.toList)

end Libp2pAsm.Waggle
