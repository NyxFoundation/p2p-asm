import Std
import Libp2pAsm.Waggle.Types
import Libp2pAsm.Waggle.Subscription
import Libp2pAsm.Waggle.Objects
import CodecAsm.Spec.Codec.ProtobufVarint

/-! Waggle v1 protobuf wire format (libp2p/specs #732 draft):

```protobuf
message TopicSubscription {
  required bytes topicID = 1;
}

message ObjectPieces {
  required bytes objectID = 2;
  optional bytes piecesMetadata = 3;
  optional bytes pieces = 4;
}
```

Known fields have wire type 2 (length-delimited) and int31 lengths; senders emit
fields in number order. Both decoders validate complete protobuf messages, skip
well-formed unknown fields, and select the last top-level value. -/

namespace Libp2pAsm.Waggle

-- Varint ------------------------------------------------------------------

def putVarint (n : Nat) (acc : List UInt8) : List UInt8 :=
  if n < 128 then acc ++ [UInt8.ofNat n]
  else putVarint (n / 128) (acc ++ [UInt8.ofNat (128 + n % 128)])

-- Field framing -------------------------------------------------------------

def field (number : Nat) (payload : List UInt8) : List UInt8 :=
  putVarint (number * 8 + 2) [] ++ putVarint payload.length [] ++ payload

-- TopicSubscription ---------------------------------------------------------

def encodeTopicSubscription (s : TopicSubscription) : List UInt8 :=
  field 1 s.topicID

def decodeTopicSubscription (bytes : List UInt8) : Option TopicSubscription :=
  (Subscription.decode bytes).toOption.map fun span => { topicID := span.read bytes }

-- ObjectPieces ----------------------------------------------------------------

def appendOptional (number : Nat) (payload : Option (List UInt8)) (acc : List UInt8) : List UInt8 :=
  (acc ++ (payload.map (field number) |>.getD []))

def encodeObjectPieces (p : ObjectPieces) : List UInt8 :=
  appendOptional 4 p.pieces (appendOptional 3 p.piecesMetadata (field 2 p.objectID))

/-- `ObjectPieces` with everything set; pieces content stays opaque. -/
def fullObjectPieces (objectID metadata pieces : List UInt8) : ObjectPieces :=
  { objectID := objectID, piecesMetadata := some metadata, pieces := some pieces }

def Objects.Projection.read (projection : Objects.Projection) (bytes : List UInt8) : ObjectPieces :=
  { objectID := projection.objectID.read bytes
    piecesMetadata := projection.metadata.map (·.read bytes)
    pieces := projection.pieces.map (·.read bytes) }

def decodeObjectPieces (bytes : List UInt8) : Option ObjectPieces :=
  (Objects.decode bytes).toOption.map (·.read bytes)

-- Roundtrips ------------------------------------------------------------------

def subscriptionRoundtrip (s : TopicSubscription) : Bool :=
  decodeTopicSubscription (encodeTopicSubscription s) == some s

def piecesRoundtrip (p : ObjectPieces) : Bool :=
  decodeObjectPieces (encodeObjectPieces p) == some p

end Libp2pAsm.Waggle
