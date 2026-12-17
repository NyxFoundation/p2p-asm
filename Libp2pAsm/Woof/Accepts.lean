import Libp2pAsm.Waggle.State

namespace Libp2pAsm.Woof
open Libp2pAsm.Waggle

inductive Verdict where
  | accept | ignore | reject
  deriving BEq, DecidableEq, Repr

/-- Required consensus integration points, not default acceptance stubs. -/
structure Consensus where
  topicOfSlot : Nat → TopicID
  eligible : Nat → Nat → Nat → Bool
  committeeSize : Nat → Nat → Option Nat
  signatureValid : SignedAggregateHeader → Bool
  proofValid : SignedAggregateHeader → List UInt8 → Bool

def idInWindow (cfg : Config) (nowUs : Nat) (id : AggregateID) : Bool :=
  id.slot * cfg.slotUs ≤ nowUs + cfg.clockDisparityUs && nowUs ≤ expiresAt cfg id

def validateID (consensus : Consensus) (node : Node) (topic : TopicID)
    (id : AggregateID) : Except Verdict Unit := do
  if !(encodeAggregateID id).isOk then throw .reject
  if !idInWindow node.config node.nowUs id then throw .ignore
  if topic != consensus.topicOfSlot id.slot then throw .ignore
  if !(List.range MAX_COMMITTEES_PER_SLOT_PQ).any (consensus.eligible id.slot id.aggregatorIndex) then
    throw .reject
  if node.tracked.any (fun a => sameProducer a.id id && a.id != id && a.header.isSome) then
    throw .ignore
  pure ()

def validateHeader (consensus : Consensus) (cfg : Config) (id : AggregateID)
    (header : SignedAggregateHeader) : Except Verdict Unit := do
  if !(encodeSignedAggregateHeader header).isOk then throw .reject
  let h := header.message
  let .ok root := headerRootOf h | throw .reject
  if root != id.headerRoot || h.aggregate.data.slot != id.slot ||
      h.aggregatorIndex != id.aggregatorIndex then throw .reject
  let committees := indices h.aggregate.committeeBits
  let [committee] := committees | throw .reject
  let some size := consensus.committeeSize id.slot committee | throw .reject
  if h.aggregate.data.index > 1 || committee ≥ MAX_COMMITTEES_PER_SLOT_PQ ||
      h.aggregate.data.targetEpoch != id.slot / cfg.slotsPerEpoch ||
      h.aggregate.aggregationBits.length != size || !h.aggregate.aggregationBits.any (· == true) then
    throw .reject
  if !consensus.eligible id.slot h.aggregatorIndex committee || !consensus.signatureValid header then
    throw .reject
  pure ()

def validatePiece (consensus : Consensus) (cfg : Config) (a : AggregateState)
    (peer : PeerId) (piece : AggregatePiece) : Except Verdict SignedAggregateHeader := do
  let header ← match a.header with
    | some h => pure h
    | none => do
      let some h := piece.signedHeader | throw .ignore
      validateHeader consensus cfg a.id h
      pure h
  let chunk := piece.chunk
  if chunk.index ≥ TOTAL_PROOF_CHUNKS || (a.view peer).received.contains chunk.index then throw .reject
  if !verifyChunkInclusionProof chunk.chunk chunk.branch chunk.index header.message.proofChunksRoot then
    throw .reject
  return header

def validateMetadata (view : PeerView) (m : ProofChunkMetadata) :
    Except Verdict Unit := do
  let advertised := indices m.haveBits
  let request := indices m.requestBits
  if !(view.announced.all advertised.contains) then throw .reject
  if request.any (fun i => advertised.contains i || view.received.contains i) then
    throw .reject
  pure ()

end Libp2pAsm.Woof
