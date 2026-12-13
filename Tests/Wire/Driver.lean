import Std
import Libp2pAsm.Waggle.Codec
import Libp2pAsm.Woof.Codec
import Libp2pAsm.Woof.Framing

/-! Wire differential driver for the Python harness: reads one request per
stdin line and writes one response per stdout line.

Requests are `<op> key=value ...`. Values are lowercase hex (`hex`), a decimal
number (`slot`), or a comma-separated list of decimal bit indices (`have`).
Encode requests build the message; decode requests hex-decode the payload and
reply with the canonical re-encoding of the decoded value, so the harness can
compare byte-for-byte and malformed inputs surface as named errors. -/

/- ## Helpers -/

private def hexDigit (c : Char) : Nat :=
  if c ≥ '0' && c ≤ '9' then c.toNat - '0'.toNat
  else if c ≥ 'a' && c ≤ 'f' then 10 + c.toNat - 'a'.toNat
  else 0

private def hexBytes (s : String) : List UInt8 :=
  let digits := s.toList.map hexDigit
  let rec pairs : List Nat → List Nat → List UInt8
    | a :: b :: rest, acc => pairs rest ((a * 16 + b) :: acc)
    | _, acc => acc.reverse.map (fun n => n.toUInt8)
  pairs digits []

private def hexOfDigit (v : Nat) : Char :=
  if v < 10 then Char.ofNat (48 + v) else Char.ofNat (87 + v)

private def hexOf (bytes : List UInt8) : String :=
  bytes.foldl (fun text b =>
    text ++ String.ofList [hexOfDigit (b.toNat / 16), hexOfDigit (b.toNat % 16)]) ""

private def listOf (text : String) : List String :=
  (text.split (fun c => c == ',')).toList.map (fun s => s.toString)

private def csv (value : Option String) : List Nat :=
  match value with
  | .none => []
  | .some text => listOf text |>.filterMap (fun s => String.toNat? s)

private def bitsOfIndices (indices : List Nat) (width : Nat) : List Bool :=
  List.range width |>.map (fun i => indices.contains i)

private def tokensOf (text : String) : List String :=
  (text.split (fun c => c == ' ')).toList.map (fun s => s.toString) |>.filter (fun t => !t.isEmpty)

private def parseArgs (tokens : List String) : List (String × String) :=
  tokens.filterMap (fun token =>
    let parts := (token.split (fun c => c == '=')).toList.map (fun s => s.toString)
    match parts with
    | [key, value] => .some (key, value)
    | _ => .none)

private def arg (name : String) (args : List (String × String)) : Except String String :=
  match List.lookup name args with
  | .some value => .ok value
  | .none => .error s!"badargs: missing {name}"

private def optArg (name : String) (args : List (String × String)) : Option String :=
  List.lookup name args

private def argHex (name : String) (args : List (String × String)) : Except String (List UInt8) :=
  arg name args |>.map hexBytes

private def argNat (name : String) (args : List (String × String)) : Except String Nat :=
  arg name args |>.bind (fun text =>
    match String.toNat? text with
    | .some n => .ok n
    | .none => .error s!"badargs: {name}")

/- ## Error names -/

private def waggleName : Libp2pAsm.Waggle.DecodeError → String
  | .truncated => "truncated"
  | .varint => "varint"
  | .wireType => "wireType"
  | .fieldUnknown => "fieldUnknown"
  | .fieldMissing => "fieldMissing"
  | .fieldDuplicate => "fieldDuplicate"

private def woofName : Libp2pAsm.Woof.SszError → String
  | .length => "length"
  | .offset => "offset"
  | .bits => "bits"
  | .range => "range"
  | .truncated => "truncated"

private def snappyName : Libp2pAsm.Woof.SnappyError → String
  | .truncated => "snappy_truncated"
  | .offset => "snappy_offset"
  | .length => "snappy_length"

private def framedName : Libp2pAsm.Woof.FramingError → String
  | .snappy error => snappyName error
  | .ssz error => woofName error
  | .oversize => "oversize"
  | .chunkIndex => "chunkIndex"

private def waggled : Except Libp2pAsm.Waggle.DecodeError (List UInt8) →
    Except String (List UInt8)
  | .ok bytes => .ok bytes
  | .error error => .error (waggleName error)

private def woofed : Except Libp2pAsm.Woof.SszError (List UInt8) →
    Except String (List UInt8)
  | .ok bytes => .ok bytes
  | .error error => .error (woofName error)

private def framedRoundTrip (payload : Libp2pAsm.Woof.AggregatePiece)
    (strict : Bool) : Except String (List UInt8) :=
  match Libp2pAsm.Woof.decodeAggregatePieceSnappy
    (encodedOf Libp2pAsm.Woof.encodeAggregatePieceSnappy payload) strict with
  | .error error => .error (framedName error)
  | .ok piece => woofed (Libp2pAsm.Woof.encodeAggregatePiece piece)
where
  encodedOf : (Libp2pAsm.Woof.AggregatePiece → Except Libp2pAsm.Woof.SszError (List UInt8)) →
      Libp2pAsm.Woof.AggregatePiece → List UInt8
    | _, piece => (Libp2pAsm.Woof.encodeAggregatePieceSnappy piece).toOption.getD []

private def woofRoundTrip
    (decode : List UInt8 → Except Libp2pAsm.Woof.SszError α)
    (encode : α → Except Libp2pAsm.Woof.SszError (List UInt8))
    (payload : List UInt8) : Except String (List UInt8) :=
  match decode payload with
  | .error error => .error (woofName error)
  | .ok value => woofed (encode value)

/- ## Request dispatch -/

private def buildAttestationData (args : List (String × String)) :
    Except String Libp2pAsm.Woof.AttestationData := do
  return ⟨← argNat "dslot" args, ← argNat "dindex" args, ← argHex "bb" args,
    ← argNat "dse" args, ← argHex "sr" args, ← argNat "dte" args, ← argHex "tr" args⟩

private def buildSignedHeader (args : List (String × String)) :
    Except String Libp2pAsm.Woof.SignedAggregateHeader := do
  let data ← buildAttestationData args
  let width ← argNat "abitsw" args
  let aggregationBits := bitsOfIndices (csv (optArg "abits" args)) width
  let committeeBits := bitsOfIndices (csv (optArg "cbits" args)) 16
  let proot ← argHex "proot" args
  let signature ← argHex "sig" args
  let aggregatorIndex ← argNat "aggindex" args
  return ⟨⟨aggregatorIndex, { aggregationBits, data, committeeBits }, proot⟩, signature⟩

private def buildChunk (args : List (String × String)) :
    Except String Libp2pAsm.Woof.ProofChunk := do
  let proof ← argHex "proof" args
  let branch := List.range 6 |>.map (fun i => (proof.drop (i * 32)).take 32)
  let idx ← argNat "idx" args
  let chunk ← argHex "chunk" args
  return ⟨idx, chunk, branch⟩

private def optHex (name : String) (args : List (String × String)) :
    Except String (Option (List UInt8)) :=
  match List.lookup name args with
  | .none => .ok .none
  | .some text => .ok (.some (hexBytes text))

private def run (op : String) (args : List (String × String)) :
    Except String (List UInt8) :=
  match op with
  | "sub.enc" => do
    let topic ← argHex "topic" args
    waggled (Libp2pAsm.Waggle.encodeTopicSubscription ⟨topic⟩)
  | "sub.dec" => do
    let payload ← argHex "hex" args
    match Libp2pAsm.Waggle.decodeTopicSubscription payload with
    | .error error => .error (waggleName error)
    | .ok value => waggled (Libp2pAsm.Waggle.encodeTopicSubscription value)
  | "pieces.enc" => do
    let objectID ← argHex "object" args
    let piecesMetadata ← optHex "meta" args
    let pieces ← optHex "pieces" args
    waggled (Libp2pAsm.Waggle.encodeObjectPieces { objectID, piecesMetadata, pieces })
  | "pieces.dec" => do
    let payload ← argHex "hex" args
    match Libp2pAsm.Waggle.decodeObjectPieces payload with
    | .error error => .error (waggleName error)
    | .ok value => waggled (Libp2pAsm.Waggle.encodeObjectPieces value)
  | "aggid.enc" => do
    let slot ← argNat "slot" args
    let aggregatorIndex ← argNat "index" args
    let headerRoot ← argHex "root" args
    woofed (Libp2pAsm.Woof.encodeAggregateID ⟨slot, aggregatorIndex, headerRoot⟩)
  | "aggid.dec" =>
    argHex "hex" args |>.bind (woofRoundTrip
      Libp2pAsm.Woof.decodeAggregateID Libp2pAsm.Woof.encodeAggregateID)
  | "meta.enc" => do
    let haveBits := bitsOfIndices (csv (optArg "have" args)) 64
    let requestBits := bitsOfIndices (csv (optArg "request" args)) 64
    woofed (Libp2pAsm.Woof.encodeProofChunkMetadata ⟨haveBits, requestBits⟩)
  | "meta.dec" =>
    argHex "hex" args |>.bind (woofRoundTrip
      Libp2pAsm.Woof.decodeProofChunkMetadata Libp2pAsm.Woof.encodeProofChunkMetadata)
  | "shdr.enc" => do
    let signed ← buildSignedHeader args
    woofed (Libp2pAsm.Woof.encodeSignedAggregateHeader signed)
  | "shdr.dec" =>
    argHex "hex" args |>.bind (woofRoundTrip
      Libp2pAsm.Woof.decodeSignedAggregateHeader Libp2pAsm.Woof.encodeSignedAggregateHeader)
  | "ahdr.enc" => do
    let signed ← buildSignedHeader args
    woofed (Libp2pAsm.Woof.encodeAggregateHeader signed.message)
  | "ahdr.dec" =>
    argHex "hex" args |>.bind (woofRoundTrip
      Libp2pAsm.Woof.decodeAggregateHeader Libp2pAsm.Woof.encodeAggregateHeader)
  | "chunk.enc" => do
    let proofChunk ← buildChunk args
    woofed (Libp2pAsm.Woof.encodeProofChunk proofChunk)
  | "chunk.dec" =>
    argHex "hex" args |>.bind (woofRoundTrip
      Libp2pAsm.Woof.decodeProofChunk Libp2pAsm.Woof.encodeProofChunk)
  | "piece.enc" => do
    let proofChunk ← buildChunk args
    let signedHeader ←
      match optArg "noheader" args with
      | .some _ => .ok (Option.none : Option Libp2pAsm.Woof.SignedAggregateHeader)
      | .none =>
          match buildSignedHeader args with
          | .ok header => .ok (.some header)
          | .error error => .error error
    woofed (Libp2pAsm.Woof.encodeAggregatePiece ⟨signedHeader, proofChunk⟩)
  | "piece.dec" => do
    let payload ← argHex "hex" args
    match Libp2pAsm.Woof.decodeAggregatePiece payload with
    | .error error => .error (woofName error)
    | .ok value => woofed (Libp2pAsm.Woof.encodeAggregatePiece value)
  | "snap.enc" => do
    let payload ← argHex "hex" args
    .ok (Libp2pAsm.Woof.snappyEncode payload)
  | "snap.dec" => do
    let payload ← argHex "hex" args
    match Libp2pAsm.Woof.snappyDecode payload with
    | .error error => .error (snappyName error)
    | .ok plain => .ok plain
  | "fpiece.enc" => do
    let proofChunk ← buildChunk args
    let signedHeader ←
      match optArg "noheader" args with
      | .some _ => .ok (Option.none : Option Libp2pAsm.Woof.SignedAggregateHeader)
      | .none =>
          match buildSignedHeader args with
          | .ok header => .ok (.some header)
          | .error error => .error error
    woofed (Libp2pAsm.Woof.encodeAggregatePieceSnappy ⟨signedHeader, proofChunk⟩)
  | "fpiece.dec" => do
    let payload ← argHex "hex" args
    let strict := (optArg "strict" args).isSome
    match Libp2pAsm.Woof.decodeAggregatePieceSnappy payload strict with
    | .error error => .error (framedName error)
    | .ok piece => woofed (Libp2pAsm.Woof.encodeAggregatePiece piece)
  | _ => .error s!"badargs: unknown op {op}"

private def execute (text : String) : String :=
  match tokensOf text with
  | [] => "err badargs: empty"
  | op :: rest =>
    match run op (parseArgs rest) with
    | .ok bytes => s!"ok {hexOf bytes}"
    | .error text => s!"err {text}"

def main : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  repeat
    let line ← stdin.getLine
    if line.isEmpty then
      break
    let text := line.trimAscii.toString
    stdout.putStrLn (execute text)
  return ()
