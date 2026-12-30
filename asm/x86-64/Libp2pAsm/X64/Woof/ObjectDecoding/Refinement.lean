import Libp2pAsm.X64.Woof.ObjectDecoding.Correctness
import Libp2pAsm.X64.Woof.ProofChunks.Refinement
import Libp2pAsm.X64.Woof.ObjectDecoding.OutputView

namespace Libp2pAsm.X64.Woof.ObjectDecoding

open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV Std.ExtHashMap
open Libp2pAsm.Waggle.Objects (Projection)
open Libp2pAsm.Waggle.Subscription (Error)

theorem headerWord_valid (C : List UInt8) :
    headerWord C = 0#64 ↔ qwordAt C 0 = 1#64 ∧ ∀ j ∈ zeroSlots, qwordAt C j = 0#64 := by
  simp only [headerWord, ProofChunks.fold_or_zero, BitVec.xor_eq_zero_iff]

theorem resultContext_preserved (C : List UInt8) (result : Except Nat Projection) (hC : C.length = 256)
    (j : Nat) (h10 : j ≠ 10) (h11 : j ≠ 11) (h12 : j ≠ 12) :
    qwordAt (resultContext C result) j = qwordAt C j := by
  cases result with
  | error status =>
    have h1 := length_setQword (B := C) (j := 10) (BitVec.ofNat 64 status) (by omega)
    simp only [resultContext, code]
    rw [qwordAt_setQword_ne _ (by rw [length_setQword _ (by omega)]; omega) h12,
      qwordAt_setQword_ne _ (by omega) h11, qwordAt_setQword_ne _ (by omega) h10]
  | ok span =>
    have h1 := length_setQword (B := C) (j := 10) 0#64 (by omega)
    simp only [resultContext, code]
    rw [qwordAt_setQword_ne _ (by rw [length_setQword _ (by omega)]; omega) h12,
      qwordAt_setQword_ne _ (by omega) h11, qwordAt_setQword_ne _ (by omega) h10]

/-- One statement connects the unfuelled parser, executable projection, output bytes and ABI. -/
theorem end_to_end [Kraken.WellFormedLayout program] (input : Input) (S W : List UInt8)
    (ra : Int64) (R : Mem 64 → Prop) (hC : input.context.length = 256)
    (hS : S.length = 848) (hW : W.length = 48)
    (hB : guardStatus input.context = 0 → input.bytes.length = (qwordAt input.context 11).toNat) :
    (Kraken.Program.toExecutable program).ProcSpec
      ((Kraken.Program.toExecutable program).addrOf 0) ra
      (fun s => Call 0 (Eq (input.context.At input.address) ⋆ dataFrame input S W R) ra s ∧
        s.regs.rdi.toBitVec = input.address)
      (fun s t => ∃ (S' : List UInt8) (result : Except Error Projection),
        S'.length = 848 ∧ Libp2pAsm.Waggle.Objects.decode input.bytes = result ∧
        result = (if input.bytes.length > Libp2pAsm.Waggle.Objects.maxMessage then .error .length
          else Libp2pAsm.Waggle.Objects.parse input.bytes Libp2pAsm.Waggle.Objects.initial) ∧
        Libp2pAsm.Waggle.decodeObjectPieces input.bytes =
          result.toOption.map (fun span => span.read input.bytes) ∧
        (∀ span, result = .ok span → view (updatedOutput input W) input.bytes = span.read input.bytes) ∧
        Ret 0 (Eq ((resultContext input.context (compute input.context input.bytes)).At input.address) ⋆
          dataFrame input S' (updatedOutput input W) R) ra s t ∧
        t.regs.rax.toBitVec = BitVec.ofNat 64 (code (compute input.context input.bytes))) := by
  intro s hs
  refine eventually_weaken _ _ _ _ ?_ (decodeObjectPieces_spec input S W ra R hC hS hW hB s hs)
  rintro st ⟨hpc, S', hS', hret, hax⟩
  refine ⟨hpc, S', Libp2pAsm.Waggle.Objects.decode input.bytes, hS', rfl,
    Libp2pAsm.Waggle.Objects.decode_refines _, rfl, ?_, hret, hax⟩
  intro span hr
  have hb := Libp2pAsm.Waggle.Objects.decode_bounds hr
  rw [updatedOutput, hr]
  exact output_refines W input.bytes span hW hb.2 hb.1

end Libp2pAsm.X64.Woof.ObjectDecoding
