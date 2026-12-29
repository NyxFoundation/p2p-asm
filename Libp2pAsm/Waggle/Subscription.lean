import Std
import CodecAsm.Spec.Codec.ProtobufVarint

/-! The protobuf projection used by the x86-64 subscription decoder.
Unknown records are checked structurally; only top-level field 1/LEN sets the topic.
The depth limit is a local resource policy, not a Waggle wire-format requirement. -/

namespace Libp2pAsm.Waggle.Subscription

def maxDepth : Nat := 100
def maxMessage : Nat := 2 ^ 31 - 1

inductive Error where
  | length
  | malformed
  | missing
  | resource
  deriving BEq, Repr

def Error.status : Error → Nat
  | .length => 1
  | .malformed => 6
  | .missing => 7
  | .resource => 8

structure Span where
  offset : Nat
  length : Nat
  deriving BEq, Repr

def Span.read (span : Span) (bytes : List UInt8) : List UInt8 :=
  (bytes.drop span.offset).take span.length

structure Cursor where
  offset : Nat
  groups : List Nat
  topic : Option Span
  deriving BEq, Repr

/-- The framing domains are checked by callers; unknown varint values remain u64. -/
def readVarint (bytes : List UInt8) (offset : Nat) : Except Error (Nat × Nat) :=
  match CodecAsm.Spec.Codec.ProtobufVarint.decode (bytes.drop offset) with
  | .error _ => .error .malformed
  | .ok decoded => .ok (decoded.value, offset + decoded.consumed)

def advance (bytes : List UInt8) (cursor : Cursor) (length : Nat) : Except Error Cursor :=
  if cursor.offset + length ≤ bytes.length then
    .ok { cursor with offset := cursor.offset + length }
  else .error .malformed

def payload (bytes : List UInt8) (cursor : Cursor) (number length : Nat) : Except Error Cursor :=
  if length > maxMessage then .error .malformed
  else
    let topic := if number = 1 && cursor.groups.isEmpty then some ⟨cursor.offset, length⟩
      else cursor.topic
    advance bytes { cursor with topic } length

def lengthDelimited (bytes : List UInt8) (cursor : Cursor) (number : Nat) :
    Except Error Cursor := do
  let (length, offset) ← readVarint bytes cursor.offset
  payload bytes { cursor with offset } number length

def groupStart (cursor : Cursor) (number : Nat) : Except Error Cursor :=
  if cursor.groups.length ≥ maxDepth then .error .resource
  else .ok { cursor with groups := number :: cursor.groups }

def groupEnd (cursor : Cursor) (number : Nat) : Except Error Cursor :=
  match cursor.groups with
  | first :: rest =>
    if first = number then .ok { cursor with groups := rest } else .error .malformed
  | [] => .error .malformed

def wire (bytes : List UInt8) (cursor : Cursor) (tag : Nat) : Except Error Cursor := do
  match tag % 8 with
  | 0 =>
    let (_, offset) ← readVarint bytes cursor.offset
    pure { cursor with offset }
  | 1 => advance bytes cursor 8
  | 2 => lengthDelimited bytes cursor (tag / 8)
  | 3 => groupStart cursor (tag / 8)
  | 4 => groupEnd cursor (tag / 8)
  | 5 => advance bytes cursor 4
  | _ => throw .malformed

/-- Consume one complete record boundary (group starts and ends are individual records). -/
def field (bytes : List UInt8) (cursor : Cursor) : Except Error Cursor := do
  let (tag, offset) ← readVarint bytes cursor.offset
  if tag ≥ 2 ^ 32 || tag / 8 = 0 then throw .malformed
  wire bytes { cursor with offset } tag

def finish (cursor : Cursor) : Except Error Span :=
  if !cursor.groups.isEmpty then .error .malformed
  else match cursor.topic with
    | none => .error .missing
    | some span => .ok span

/-- Each record consumes a tag, so input length bounds the number of turns. -/
def scan (bytes : List UInt8) : Nat → Cursor → Except Error Span
  | 0, _ => .error .malformed
  | fuel + 1, cursor =>
    if cursor.offset = bytes.length then finish cursor
    else if cursor.offset > bytes.length then .error .malformed
    else do
      let next ← field bytes cursor
      scan bytes fuel next

def decode (bytes : List UInt8) : Except Error Span :=
  if bytes.length > maxMessage then .error .length
  else scan bytes (bytes.length + 1) ⟨0, [], none⟩

end Libp2pAsm.Waggle.Subscription
