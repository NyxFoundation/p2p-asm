import Libp2pAsm.X64.Woof.ProofChunks.Executable

namespace Libp2pAsm.X64.Woof.ProofChunks

theorem span_bounds (length index : Nat) :
    (span length index).offset + (span length index).length ≤ length := by
  simp only [span]
  omega

theorem layout_length (length : Nat) : (layout length).length = 64 := by
  simp [layout, Libp2pAsm.Woof.TOTAL_PROOF_CHUNKS]

theorem read_span (proof : List UInt8) (index : Nat) :
    (span proof.length index).read proof =
      (proof.drop (index * Libp2pAsm.Woof.chunkSize proof.length)).take
        (Libp2pAsm.Woof.chunkSize proof.length) := by
  simp only [Span.read, span]
  by_cases h : index * Libp2pAsm.Woof.chunkSize proof.length ≤ proof.length
  · rw [Nat.min_eq_left h]
    rw [← List.length_drop]
    simp
  · have h' : proof.length ≤ index * Libp2pAsm.Woof.chunkSize proof.length := by omega
    simp [Nat.min_eq_right h', h']

/-- Reconstructing every descriptor gives exactly the existing abstract specification. -/
theorem layout_refines (proof : List UInt8) :
    (layout proof.length).map (fun s => s.read proof) =
      Libp2pAsm.Woof.computeProofChunks proof := by
  simp only [layout, List.map_map, Libp2pAsm.Woof.computeProofChunks]
  apply List.map_congr_left
  intro index _
  exact read_span proof index

theorem compute_success (length : Nat)
    (h : length ≤ Libp2pAsm.Woof.MAX_STARK_PROOF_SIZE) :
    compute length = .ok (layout length) := by
  simp [compute, h]

theorem compute_reject (length : Nat)
    (h : Libp2pAsm.Woof.MAX_STARK_PROOF_SIZE < length) :
    compute length = .error 1 := by
  simp [compute, Nat.not_le.mpr h]

end Libp2pAsm.X64.Woof.ProofChunks
