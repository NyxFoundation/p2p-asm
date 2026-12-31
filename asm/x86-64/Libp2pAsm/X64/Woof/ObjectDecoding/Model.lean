import Libp2pAsm.X64.Woof.ObjectDecoding.Program
import Libp2pAsm.Waggle.ObjectsBounds
import Libp2pAsm.X64.Common.Machine.Qwords

namespace Libp2pAsm.X64.Woof.ObjectDecoding
open Libp2pAsm.Waggle.Objects (Span Cursor Selection Projection)

def headerWord (context : List UInt8) : BitVec 64 :=
  zeroSlots.foldl (fun acc j => acc ||| qwordAt context j) (qwordAt context 0 ^^^ 1#64)

def separated (a size b length : Nat) : Bool :=
  decide (size = 0 ∨ length = 0 ∨ a + size ≤ b ∨ b + length ≤ a)

def StackMatches (scratch : List UInt8) (groups : List Nat) : Prop :=
  groups.length ≤ 100 ∧ ∀ (index : Nat) (hi : index < groups.length),
    qwordAt scratch index = BitVec.ofNat 64 (groups.reverse[index]'(by simpa using hi))

def geometryValid (context : List UInt8) : Bool :=
  let input := (qwordAt context 10).toNat
  let length := (qwordAt context 11).toNat
  let output := (qwordAt context 12).toNat
  let scratch := (qwordAt context 2).toNat
  decide (input + length < 2^64) &&
    (qwordAt context 12 &&& 7#64 == 0#64) && decide (output + 48 < 2^64) &&
    (qwordAt context 2 &&& 7#64 == 0#64) && decide (scratch + 848 < 2^64) &&
    separated input length output 48 && separated input length scratch 848 &&
    separated output 48 scratch 848

def guardStatus (context : List UInt8) : Nat :=
  if headerWord context != 0#64 then 2
  else if 2147483647 < (qwordAt context 11).toNat then 1
  else if (qwordAt context 13).toNat < 48 then 5
  else if (qwordAt context 3).toNat < 848 then 5
  else if !geometryValid context then 4
  else 0

def compute (context input : List UInt8) : Except Nat Projection :=
  if guardStatus context ≠ 0 then .error (guardStatus context)
  else (Libp2pAsm.Waggle.Objects.decode input).mapError (·.status)

def code : Except Nat Projection → Nat
  | .error status => status
  | .ok _ => 0

def presence (projection : Projection) : Nat :=
  (if projection.metadata.isSome then 1 else 0) + (if projection.pieces.isSome then 2 else 0)

def resultContext (context : List UInt8) (result : Except Nat Projection) : List UInt8 :=
  let mask := match result with | .error _ => 0 | .ok p => presence p
  let consumed := match result with | .error _ => 0#64 | .ok _ => qwordAt context 11
  setQword (setQword (setQword context 10 (.ofNat 64 (code result))) 11 (.ofNat 64 mask)) 12 consumed

def spanOffset : Option Span → BitVec 64
  | none => BitVec.ofInt 64 (-1)
  | some span => BitVec.ofNat 64 span.offset

def spanLength : Option Span → BitVec 64
  | none => 0#64
  | some span => BitVec.ofNat 64 span.length

def FieldMatches (scratch : List UInt8) (index : Nat) (value : Option Span) : Prop :=
  qwordAt scratch (100 + 2 * index) = spanOffset value ∧
    qwordAt scratch (101 + 2 * index) = spanLength value

def SelectionMatches (scratch : List UInt8) (selected : Selection) : Prop :=
  ∀ index, index < 3 → FieldMatches scratch index (selected.get index)

def outputWords (projection : Projection) : List (BitVec 64) :=
  [spanOffset (some projection.objectID), spanLength (some projection.objectID),
   spanOffset projection.metadata, spanLength projection.metadata,
   spanOffset projection.pieces, spanLength projection.pieces]

def outputSpans (output : List UInt8) (projection : Projection) : List UInt8 :=
  writes output (((List.range 6).zip (outputWords projection)).reverse)

end Libp2pAsm.X64.Woof.ObjectDecoding
