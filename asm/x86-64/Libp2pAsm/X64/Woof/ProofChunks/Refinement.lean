import Libp2pAsm.X64.Woof.ProofChunks.Correctness

namespace Libp2pAsm.X64.Woof.ProofChunks

theorem fold_or_zero (C : List UInt8) (slots : List Nat) (acc : BitVec 64) :
    slots.foldl (fun a j => a ||| qwordAt C j) acc = 0#64 ↔
      acc = 0#64 ∧ ∀ j ∈ slots, qwordAt C j = 0#64 := by
  induction slots generalizing acc with
  | nil => simp
  | cons j slots ih => simp only [List.foldl_cons, ih, BitVec.or_eq_zero_iff,
      List.mem_cons, forall_eq_or_imp, and_assoc]

theorem headerWord_valid (C : List UInt8) :
    headerWord C = 0#64 ↔ qwordAt C 0 = 1#64 ∧ ∀ j ∈ zeroSlots, qwordAt C j = 0#64 := by
  simp only [headerWord, fold_or_zero, BitVec.xor_eq_zero_iff]

/-- Interpret the exact descriptor bytes established by the machine procedure. -/
def views (output proof : List UInt8) : List (List UInt8) :=
  (List.range 64).map fun j =>
    (proof.drop (qwordAt output (2 * j)).toNat).take (qwordAt output (2 * j + 1)).toNat

theorem output_refines (output proof : List UInt8) (ho : output.length = 1024)
    (hp : proof.length ≤ 1048576) :
    views (outputPrefix output proof.length 64) proof =
      Libp2pAsm.Woof.computeProofChunks proof := by
  rw [← layout_refines proof]
  simp only [views, layout, List.map_map]
  apply List.map_congr_left
  intro j hj
  have hj' : j < 64 := List.mem_range.mp hj
  obtain ⟨hoffset, hlength⟩ := outputPrefix_span ho proof.length 64 j (by decide) hj'
  have hs := span_bounds proof.length j
  have ho' : (span proof.length j).offset < 2 ^ 64 := by omega
  have hl' : (span proof.length j).length < 2 ^ 64 := by omega
  simp only [hoffset, hlength, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ho',
    Nat.mod_eq_of_lt hl', Span.read, Function.comp_apply]

theorem resultContext_preserved (C : List UInt8) (hC : C.length = 256)
    (j : Nat) (h10 : j ≠ 10) (h11 : j ≠ 11) (h12 : j ≠ 12) :
    qwordAt (resultContext C) j = qwordAt C j := by
  have h1 := length_setQword (B := C) (j := 10) (BitVec.ofNat 64 (status C)) (by omega)
  unfold resultContext
  rw [qwordAt_setQword_ne _ (by rw [length_setQword _ (by omega)]; omega) h12,
    qwordAt_setQword_ne _ (by omega) h11, qwordAt_setQword_ne _ (by omega) h10]

end Libp2pAsm.X64.Woof.ProofChunks
