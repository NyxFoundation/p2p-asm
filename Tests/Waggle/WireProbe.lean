import Lean
import Libp2pAsm.Woof.Framing

namespace Tests.Waggle.Wire
open Libp2pAsm.Woof

private def hex (bytes : List UInt8) : String :=
  let digits := "0123456789abcdef".toList.toArray
  String.ofList (bytes.flatMap fun b => [digits[b.toNat/16]!, digits[b.toNat%16]!])

private def frameResult (input : List UInt8) : Option Lean.Json := do
  let message ← (decodeFrame input).toOption
  let encoded ← (encodeFrame message).toOption
  let object ← (encodeAggregateID message.id).toOption
  let metadata ← message.metadata.mapM (fun m => (encodeProofChunkMetadata m).toOption)
  let piece ← message.piece.mapM (fun p => (encodeAggregatePiece p).toOption)
  return Lean.Json.mkObj [
    ("ok", Lean.toJson true), ("wire", Lean.toJson (hex encoded)),
    ("id", Lean.toJson (hex object)), ("metadata", Lean.toJson (metadata.map hex)),
    ("piece", Lean.toJson (piece.map hex))]

def run (kind : String) (capacity : Nat) (input output : System.FilePath) : IO Unit := do
  if capacity > MAX_STARK_PROOF_SIZE then throw (IO.userError "capacity exceeds probe limit")
  let input := (← IO.FS.readBinFile input).toList
  let result := if kind == "frame" then frameResult input else
    let decoded := if kind == "snappy-encode" then snappyEncode input
      else if kind == "snappy-decode" then snappyDecode capacity input
      else .error .length
    decoded.toOption.map fun bytes => Lean.Json.mkObj [
      ("ok", Lean.toJson true), ("wire", Lean.toJson (hex bytes))]
  IO.FS.writeFile output ((result.getD (Lean.Json.mkObj [("ok", Lean.toJson false)])).compress)
end Tests.Waggle.Wire

def main (args : List String) : IO Unit := do
  match args with
  | [kind, limit, input, output] =>
    let some capacity := limit.toNat? | throw (IO.userError "invalid capacity")
    Tests.Waggle.Wire.run kind capacity input output
  | _ => throw (IO.userError "usage: waggle-frame-probe mode capacity input output")
