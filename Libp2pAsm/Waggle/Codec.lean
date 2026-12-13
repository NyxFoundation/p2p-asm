import Std
import CodecAsm.Spec.Codec.ProtobufVarint
import CodecAsm.Spec.Codec.UnsignedVarint
import Libp2pAsm.Waggle.Types

/-! TopicSubscription and ObjectPieces protobuf wire codec (waggle v1 draft,
libp2p/specs #732). Fields are length-delimited bytes (wire type 2) only, so
the codec is a local implementation of length-delimited bytes fields and is
kept in Libp2pAsm rather than promoted to codec-asm (the promotion path is
recorded in docs/implementation-status.md). Length varints reuse codec-asm:
encode is the minimal multiformats unsigned LEB128 (byte-identical to a
protobuf encoder's minimal output), decode is the protobuf uint64 rule
(at most ten bytes, tenth byte zero or one, non-minimal accepted). -/

namespace Libp2pAsm.Waggle

/- ## Errors -/

/-- Well-formedness failures of the two waggle v1 messages. -/
inductive DecodeError where
  | truncated
  | varint
  | wireType
  | fieldUnknown
  | fieldMissing
  | fieldDuplicate

deriving instance BEq, DecidableEq, Repr for DecodeError

/- ## Encoding -/

/-- protobuf tag for a length-delimited bytes field: `(field * 8) | 2`. -/
def fieldTag (field : Nat) : UInt8 := (field * 8 + 2).toUInt8

/-- Length prefix: minimal unsigned LEB128, as a protobuf encoder emits. -/
def lengthPrefix (bytes : List UInt8) : Except DecodeError (List UInt8) :=
  match CodecAsm.Spec.Codec.UnsignedVarint.encode bytes.length with
  | .ok encoded => .ok encoded
  | .error _ => .error .varint

/-- One length-delimited field: tag, length varint, payload. -/
def appendField (field : Nat) (payload : List UInt8) (out : List UInt8) :
    Except DecodeError (List UInt8) := do
  let fieldLength ← lengthPrefix payload
  return out ++ [fieldTag field] ++ fieldLength ++ payload

def encodeTopicSubscription (subscription : TopicSubscription) :
    Except DecodeError (List UInt8) :=
  appendField 1 subscription.topicID []

/-- Optional fields are emitted after the required field, in field-number
order, only when present. -/
def encodeObjectPieces (object : ObjectPieces) :
    Except DecodeError (List UInt8) := do
  let base ← appendField 2 object.objectID []
  let withMetadata ←
    match object.piecesMetadata with
    | .none => .ok base
    | .some metadata => appendField 3 metadata base
  match object.pieces with
  | .none => .ok withMetadata
  | .some data => appendField 4 data withMetadata

/- ## Decoding -/

/-- ProtobufVarint errors map to waggle errors: overflow and non-minimal
inputs are rejected, truncation at the end of the message is truncation. -/
private def varintError : CodecAsm.Spec.Codec.Error → DecodeError
  | .truncated => .truncated
  | .overflow => .varint
  | .nonMinimal => .varint

/-- Fields of one message: field number and payload, in stream order.
Wire types other than length-delimited (2) are rejected; the draft defines
bytes fields only. -/
private def fieldList (bytes : List UInt8) :
    Except DecodeError (List (Nat × List UInt8)) :=
  go bytes []
where
  go : List UInt8 → List (Nat × List UInt8) →
      Except DecodeError (List (Nat × List UInt8))
    | [], acc => .ok acc.reverse
    | tag :: rest, acc =>
      if tag.toNat % 8 != 2 then .error .wireType
      else
        let field := tag.toNat / 8
        match CodecAsm.Spec.Codec.ProtobufVarint.decode rest with
        | .error error => .error (varintError error)
        | .ok decoded =>
          let payloadRegion := rest.drop decoded.consumed
          if decoded.value > payloadRegion.length then .error .truncated
          else
            let payload := payloadRegion.take decoded.value
            go (payloadRegion.drop decoded.value) ((field, payload) :: acc)
  termination_by remaining _ => remaining.length

private def fieldPayload (field : Nat) (fields : List (Nat × List UInt8)) :
    List (List UInt8) :=
  (fields.filter (fun (number, _) => number == field)).map (fun (_, payload) => payload)

/-- A field that may appear at most once: absent or exactly one payload. -/
private def atMostOne (field : Nat) (fields : List (Nat × List UInt8)) :
    Except DecodeError (Option (List UInt8)) :=
  match fieldPayload field fields with
  | [] => .ok .none
  | [payload] => .ok (.some payload)
  | _ => .error .fieldDuplicate

/-- A required field: exactly one payload. -/
private def exactlyOne (field : Nat) (fields : List (Nat × List UInt8)) :
    Except DecodeError (List UInt8) :=
  match fieldPayload field fields with
  | [payload] => .ok payload
  | [] => .error .fieldMissing
  | _ => .error .fieldDuplicate

def decodeTopicSubscription (bytes : List UInt8) :
    Except DecodeError TopicSubscription := do
  let fields ← fieldList bytes
  if fields.any (fun (number, _) => number != 1) then .error .fieldUnknown
  let topicID ← exactlyOne 1 fields
  return ⟨topicID⟩

/-- The draft uses proto2 syntax: `required` objectID, optional metadata and
pieces. Duplicates and fields outside {2, 3, 4} are rejected; field order on
the stream is free per protobuf. -/
def decodeObjectPieces (bytes : List UInt8) :
    Except DecodeError ObjectPieces := do
  let fields ← fieldList bytes
  if fields.any (fun (number, _) => number < 2 || number > 4) then
    .error .fieldUnknown
  let objectID ← exactlyOne 2 fields
  let piecesMetadata ← atMostOne 3 fields
  let pieces ← atMostOne 4 fields
  return ⟨objectID, piecesMetadata, pieces⟩

end Libp2pAsm.Waggle
