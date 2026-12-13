import Std
import Libp2pAsm.Waggle.Types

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

Field numbers with wire type 2 (length-delimited); uint32 varint lengths;
fields encoded in field order on the send side. The decoder accepts one
occurrence of each present field in any order, rejects unknown or
duplicated fields, and requires the `required` field. -/

namespace Libp2pAsm.Waggle

-- Varint ------------------------------------------------------------------

def putVarint (n : Nat) (acc : List UInt8) : List UInt8 :=
  if n < 128 then acc ++ [UInt8.ofNat n]
  else putVarint (n / 128) (acc ++ [UInt8.ofNat (128 + n % 128)])

/-- LEB128 varint, at most 5 bytes (uint32). -/
private def getVarintFuel : Nat → List UInt8 → Option (Nat × List UInt8)
  | 0, _ => none
  | _ + 1, [] => none
  | fuel + 1, b :: rest =>
    if b.toNat < 128 then some (b.toNat, rest)
    else (getVarintFuel fuel rest).map (fun (value, rest2) =>
      (b.toNat % 128 + 128 * value, rest2))

def getVarint (bytes : List UInt8) : Option (Nat × List UInt8) :=
  getVarintFuel 5 bytes

-- Field framing -------------------------------------------------------------

def field (number : Nat) (payload : List UInt8) : List UInt8 :=
  putVarint (number * 8 + 2) [] ++ putVarint payload.length [] ++ payload

/-- Split the message bytes into `(fieldNumber, payload)` records. -/
private def splitFieldsAux (bytes : List UInt8) (fuel : Nat) : List (Nat × List UInt8) :=
  match fuel, bytes with
  | _, [] => []
  | 0, _ => [(0, [])]
  | fuel + 1, bytes =>
    match getVarint bytes with
    | none => [(0, [])]  -- field 0 marks malformed bytes
    | some (tag, rest) =>
      let number := tag / 8
      if tag % 8 != 2 then [(0, [])] else
      match getVarint rest with
      | some (len, payload) =>
        if payload.length < len then [(0, [])]
        else (number, payload.take len) :: splitFieldsAux (payload.drop len) fuel
      | none => [(0, [])]
termination_by fuel
decreasing_by omega

def splitFields (bytes : List UInt8) : List (Nat × List UInt8) :=
  splitFieldsAux bytes (bytes.length + 1)

/-- One record: field `number` with `payload`; field 0 marks malformed bytes. -/
def isMalformed : List (Nat × List UInt8) → Bool
  | fields => fields.any (fun f => f.1 == 0)

def fieldOf (fields : List (Nat × List UInt8)) (number : Nat) : List (List UInt8) :=
  (fields.filter (fun f => f.1 == number)).map Prod.snd

-- TopicSubscription ---------------------------------------------------------

def encodeTopicSubscription (s : TopicSubscription) : List UInt8 :=
  field 1 s.topicID

def decodeTopicSubscription (bytes : List UInt8) : Option TopicSubscription := do
  let fields := splitFields bytes
  if isMalformed fields || fields.any (fun f => f.1 != 1) then none else
  let topics := fieldOf fields 1
  match topics with
  | [topicID] => some { topicID := topicID }
  | _ => none

-- ObjectPieces ----------------------------------------------------------------

def appendOptional (number : Nat) (payload : Option (List UInt8)) (acc : List UInt8) : List UInt8 :=
  (acc ++ (payload.map (field number) |>.getD []))

def encodeObjectPieces (p : ObjectPieces) : List UInt8 :=
  appendOptional 4 p.pieces (appendOptional 3 p.piecesMetadata (field 2 p.objectID))

/-- `ObjectPieces` with everything set; pieces content stays opaque. -/
def fullObjectPieces (objectID metadata pieces : List UInt8) : ObjectPieces :=
  { objectID := objectID, piecesMetadata := some metadata, pieces := some pieces }

def decodeObjectPieces (bytes : List UInt8) : Option ObjectPieces := do
  let fields := splitFields bytes
  if isMalformed fields || fields.any (fun f => f.1 != 2 && f.1 != 3 && f.1 != 4) then none else
  let objects := fieldOf fields 2
  let metaBytes := fieldOf fields 3
  let piecesBytes := fieldOf fields 4
  match objects with
  | [objectID] =>
    if metaBytes.length > 1 || piecesBytes.length > 1 then none else
    some { objectID := objectID, piecesMetadata := metaBytes.head?, pieces := piecesBytes.head? }
  | _ => none

-- Roundtrips ------------------------------------------------------------------

def subscriptionRoundtrip (s : TopicSubscription) : Bool :=
  decodeTopicSubscription (encodeTopicSubscription s) == some s

def piecesRoundtrip (p : ObjectPieces) : Bool :=
  decodeObjectPieces (encodeObjectPieces p) == some p

end Libp2pAsm.Waggle
