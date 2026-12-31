import Libp2pAsm.Woof.Chunking

/-! A byte-independent layout for EIP-8529's fixed 64 proof chunks. -/

namespace Libp2pAsm.X64.Woof.ProofChunks

structure Span where
  offset : Nat
  length : Nat
  deriving BEq, Repr

/-- Empty trailing spans point to the end of the input, never beyond it. -/
def span (length index : Nat) : Span :=
  let size := Libp2pAsm.Woof.chunkSize length
  let offset := min (index * size) length
  ⟨offset, min size (length - offset)⟩

def layout (length : Nat) : List Span :=
  (List.range Libp2pAsm.Woof.TOTAL_PROOF_CHUNKS).map (span length)

/-- The checked value-level API; pointer ownership is a separate ABI obligation. -/
def compute (length : Nat) : Except Nat (List Span) :=
  if length ≤ Libp2pAsm.Woof.MAX_STARK_PROOF_SIZE then .ok (layout length)
  else .error 1

def Span.read (s : Span) (proof : List UInt8) : List UInt8 :=
  (proof.drop s.offset).take s.length

end Libp2pAsm.X64.Woof.ProofChunks
