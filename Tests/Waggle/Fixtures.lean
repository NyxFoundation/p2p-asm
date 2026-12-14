import Libp2pAsm.Waggle.Node

namespace Tests.Waggle.Fixtures
open Libp2pAsm.Waggle Libp2pAsm.Woof

def topic : TopicID := "/eth2/00000000/beacon_aggregate_and_proof/ssz_snappy".toUTF8.data.toList
def proof : List UInt8 := (List.range 64).map (fun n => UInt8.ofNat (n+1))
def chunks : List Chunk := computeProofChunks proof
def levels : List (List Root) := merkleLevels (chunks.map sha256)
def header : SignedAggregateHeader :=
  ⟨⟨7, ⟨[true, false], ⟨0, 0, zeroRoot, 0, zeroRoot, 0, zeroRoot⟩,
    true :: List.replicate 15 false⟩, treeRoot levels⟩, List.replicate XMSS_SIGNATURE_SIZE 42⟩
def aggregateId : AggregateID := ⟨0, 7, (headerRootOf header.message).toOption.get!⟩

/-- Test-only consensus adapters; production callers must supply real validation. -/
def consensus : Consensus := {
  topicOfSlot := fun _ => topic
  eligible := fun _ aggregator committee => aggregator == 7 && committee == 0
  committeeSize := fun _ committee => if committee == 0 then some 2 else none
  signatureValid := fun h => h.signature == List.replicate XMSS_SIGNATURE_SIZE 42
  proofValid := fun _ bytes => bytes == proof
}

def piece (index : Nat) (withHeader : Bool := true) : AggregatePiece :=
  let siblings := (List.range 6).map fun d =>
    (levels[d]?.getD []).toArray.getD ((index / 2^d) ^^^ 1) []
  ⟨if withHeader then some header else none, ⟨index, chunks[index]?.getD [], siblings⟩⟩

def joined (peers : List PeerId := [1, 2, 3]) (cfg : Config := {}) : Option Node := do
  let n ← (initNode cfg).toOption
  peers.foldlM (fun node peer => do
    let node ← (connectPeer node peer).toOption
    (subscribeStream node peer (peer*4) topic).toOption) n

def send (n : Node) (peer : PeerId) (message : Message) :
    Option (Node × Verdict) :=
  (encodeFrame message).toOption.map (receiveFrame consensus n peer (peer*4))

def pieceMessage (index : Nat) (withHeader : Bool := true) : Message :=
  ⟨aggregateId, none, some (piece index withHeader)⟩

def drain : Nat → Node → Option Node
  | 0, n => if n.pending.isEmpty then some n else none
  | fuel+1, n => do
    if n.pending.isEmpty then return n
    let (n, out, _) ← (emit n).toOption
    let n ← (settle n out.token true).toOption
    drain fuel n

def check (name : String) (condition : Bool) : IO Unit := do
  unless condition do throw (IO.userError s!"FAIL: {name}")
  IO.println s!"PASS: {name}"
end Tests.Waggle.Fixtures
