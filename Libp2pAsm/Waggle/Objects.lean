import Libp2pAsm.Waggle.Subscription

/-! ObjectPieces projection with the same structural protobuf rules as subscriptions.
Compression and SSZ are not interpreted by this codec. -/

namespace Libp2pAsm.Waggle.Objects

abbrev Error := Subscription.Error
abbrev Span := Subscription.Span
abbrev maxDepth := Subscription.maxDepth
abbrev maxMessage := Subscription.maxMessage
abbrev readVarint := Subscription.readVarint

structure Selection where
  objectID : Option Span
  metadata : Option Span
  pieces : Option Span
  deriving BEq, Repr

def Selection.get (selected : Selection) (index : Nat) : Option Span :=
  match index with
  | 0 => selected.objectID
  | 1 => selected.metadata
  | _ => selected.pieces

def Selection.set (selected : Selection) (index : Nat) (span : Span) : Selection :=
  match index with
  | 0 => { selected with objectID := some span }
  | 1 => { selected with metadata := some span }
  | _ => { selected with pieces := some span }

structure Projection where
  objectID : Span
  metadata : Option Span
  pieces : Option Span
  deriving BEq, Repr

structure Cursor where
  offset : Nat
  groups : List Nat
  selected : Selection
  deriving BEq, Repr

def advance (bytes : List UInt8) (cursor : Cursor) (length : Nat) : Except Error Cursor :=
  if cursor.offset + length ≤ bytes.length then
    .ok { cursor with offset := cursor.offset + length }
  else .error .malformed

def payload (bytes : List UInt8) (cursor : Cursor) (number length : Nat) : Except Error Cursor :=
  if length > maxMessage then .error .malformed
  else
    let selected := if 2 ≤ number && number ≤ 4 && cursor.groups.isEmpty then
      cursor.selected.set (number - 2) ⟨cursor.offset, length⟩ else cursor.selected
    advance bytes { cursor with selected } length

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

def field (bytes : List UInt8) (cursor : Cursor) : Except Error Cursor := do
  let (tag, offset) ← readVarint bytes cursor.offset
  if tag ≥ 2^32 || tag / 8 = 0 then throw .malformed
  wire bytes { cursor with offset } tag

def finish (cursor : Cursor) : Except Error Projection :=
  if !cursor.groups.isEmpty then .error .malformed
  else match cursor.selected.objectID with
    | none => .error .missing
    | some objectID => .ok ⟨objectID, cursor.selected.metadata, cursor.selected.pieces⟩

/-- Every record consumes a tag; fuel never limits a well-formed traversal. -/
def scan (bytes : List UInt8) : Nat → Cursor → Except Error Projection
  | 0, _ => .error .malformed
  | fuel + 1, cursor =>
    if cursor.offset = bytes.length then finish cursor
    else if cursor.offset > bytes.length then .error .malformed
    else do
      let next ← field bytes cursor
      scan bytes fuel next

def initial : Cursor := ⟨0, [], ⟨none, none, none⟩⟩

def decode (bytes : List UInt8) : Except Error Projection :=
  if bytes.length > maxMessage then .error .length
  else scan bytes (bytes.length + 1) initial

end Libp2pAsm.Waggle.Objects
