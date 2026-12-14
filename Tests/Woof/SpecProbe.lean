import Lean
import Libp2pAsm.Woof.Merkle

namespace Tests.Woof.Spec
open Libp2pAsm.Woof

private def hex (bytes : List UInt8) : String :=
  String.ofList (bytes.flatMap fun b =>
    let digits := "0123456789abcdef".toList.toArray
    [digits[b.toNat / 16]!, digits[b.toNat % 16]!])

private def roundtrip (decode : List UInt8 → Except SszError α)
    (encode : α → Except SszError (List UInt8)) (bytes : List UInt8) :
    Except SszError (List UInt8) := decode bytes >>= encode

private def check (kind : String) (bytes : List UInt8) : Except SszError (List UInt8 × Root) := do
  match kind with
  | "id" => return (← roundtrip decodeAggregateID encodeAggregateID bytes, [])
  | "metadata" => return (← roundtrip decodeProofChunkMetadata encodeProofChunkMetadata bytes, [])
  | "data" =>
    let value ← decodeAttestationData bytes
    return (← encodeAttestationData value, attestationDataRoot value)
  | "attestation" =>
    let value ← decodeAttestation bytes
    return (← encodeAttestation value, attestationRoot value)
  | "header" =>
    let value ← decodeAggregateHeader bytes
    return (← encodeAggregateHeader value, ← headerRootOf value)
  | "signed" => return (← roundtrip decodeSignedAggregateHeader encodeSignedAggregateHeader bytes, [])
  | "chunk" => return (← roundtrip decodeProofChunk encodeProofChunk bytes, [])
  | "piece" => return (← roundtrip decodeAggregatePiece encodeAggregatePiece bytes, [])
  | "chunks" =>
    if bytes.length > MAX_STARK_PROOF_SIZE then .error .length
    return (bytes, computeProofChunksRoot bytes)
  | _ => .error .range

def run (kind : String) (input output : System.FilePath) : IO Unit := do
  let bytes := (← IO.FS.readBinFile input).toList
  let json := match check kind bytes with
    | .error _ => Lean.Json.mkObj [("ok", Lean.toJson false)]
    | .ok (wire, root) => Lean.Json.mkObj [("ok", Lean.toJson true),
        ("wire", Lean.toJson (hex wire)), ("root", Lean.toJson (hex root))]
  IO.FS.writeFile output json.compress
end Tests.Woof.Spec

def main (args : List String) : IO Unit := do
  match args with
  | [kind, input, output] => Tests.Woof.Spec.run kind input output
  | _ => throw (IO.userError "usage: woof-spec-probe kind input output")
