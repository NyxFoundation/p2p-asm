import CodecAsm.Spec.Codec.ProtobufVarint
import CodecAsm.Spec.Codec.UnsignedVarint

/-! Bounded Snappy block specification. The varint rules reuse codec-asm;
literal/copy parsing follows the existing WOOF wire codec, using an array
for overlapping copies. The runtime RV64 implementation remains in codec-asm. -/
namespace Libp2pAsm.Woof

inductive SnappyError where
  | truncated | offset | length
  deriving BEq, DecidableEq, Repr

def snappyLengthPreamble (bytes : List UInt8) : Except SnappyError (Nat × Nat) := do
  let .ok result := CodecAsm.Spec.Codec.ProtobufVarint.decode bytes | throw .truncated
  if result.value ≥ 2^32 then throw .length
  return (result.value, result.consumed)

private def readLE (bytes : List UInt8) (count : Nat) : Except SnappyError Nat := do
  if bytes.length < count then throw .truncated
  return (List.range count).foldl (fun n i => n + bytes[i]!.toNat * 2^(8*i)) 0

private inductive Token where
  | literal (bytes : List UInt8)
  | copy (offset length : Nat)

private def literal (tag : UInt8) (rest : List UInt8) :
    Except SnappyError (Token × List UInt8) := do
  let high := tag.toNat / 4
  let extra := if high < 60 then 0 else high - 59
  let minusOne ← if extra == 0 then pure high else readLE rest extra
  let length := 1 + minusOne
  if rest.length < extra + length then throw .truncated
  return (.literal (rest.drop extra |>.take length), rest.drop (extra+length))

private def token : List UInt8 → Except SnappyError (Token × List UInt8)
  | [] => .error .truncated
  | tag :: rest => do
    match tag.toNat % 4 with
    | 0 => literal tag rest
    | 1 =>
      let low ← readLE rest 1
      return (.copy ((tag.toNat / 32)*256+low) (4+(tag.toNat/4)%8), rest.drop 1)
    | kind =>
      let width := if kind == 2 then 2 else 4
      let offset ← readLE rest width
      return (.copy offset (1+tag.toNat/4), rest.drop width)

private def appendToken (declared : Nat) (out : Array UInt8) (t : Token) :
    Except SnappyError (Array UInt8) := do
  match t with
  | .literal bytes =>
    if out.size + bytes.length > declared then throw .length
    return out ++ bytes.toArray
  | .copy offset length =>
    if offset == 0 || offset > out.size then throw .offset
    if out.size + length > declared then throw .length
    return (List.range length).foldl (fun a _ => a.push a[a.size-offset]!) out

private def decodeLoop (declared : Nat) :
    Nat → List UInt8 → Array UInt8 → Except SnappyError (List UInt8)
  | _, [], out => if out.size == declared then .ok out.toList else .error .truncated
  | 0, _, _ => .error .truncated
  | fuel+1, rest, out => do
    let (t, tail) ← token rest
    let next ← appendToken declared out t
    decodeLoop declared fuel tail next

def snappyDecode (capacity : Nat) (input : List UInt8) :
    Except SnappyError (List UInt8) := do
  let (declared, consumed) ← snappyLengthPreamble input
  if declared > capacity then throw .length
  decodeLoop declared input.length (input.drop consumed) #[]

def maxCompressedLen (bytes : Nat) : Nat := 32 + bytes + bytes/6

def snappyEncode (input : List UInt8) : Except SnappyError (List UInt8) := do
  let length := input.length
  if length ≥ 2^32 then throw .length
  let .ok preamble := CodecAsm.Spec.Codec.UnsignedVarint.encode length | throw .length
  if length == 0 then return preamble
  let width := ((Nat.log2 (length-1))/8)+1
  let tag := if length ≤ 60 then [UInt8.ofNat (4*(length-1))] else
    [UInt8.ofNat (4*(59+width))] ++
      (List.range width).map (fun i => UInt8.ofNat ((length-1)/2^(8*i)%256))
  return preamble ++ tag ++ input

end Libp2pAsm.Woof
