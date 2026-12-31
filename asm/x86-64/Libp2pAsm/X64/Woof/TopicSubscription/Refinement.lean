import Libp2pAsm.X64.Woof.TopicSubscription.Correctness
import Libp2pAsm.X64.Woof.ProofChunks.Refinement
import Libp2pAsm.Waggle.Wire

namespace Libp2pAsm.X64.Woof.TopicSubscription

open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV Std.ExtHashMap
open Libp2pAsm.Waggle.Subscription (Span Error)

theorem headerWord_valid (C : List UInt8) :
    headerWord C = 0#64 ↔ qwordAt C 0 = 1#64 ∧ ∀ j ∈ zeroSlots, qwordAt C j = 0#64 := by
  simp only [headerWord, ProofChunks.fold_or_zero, BitVec.xor_eq_zero_iff]

/-- The topic represented by the exact two qwords published by the machine. -/
def view (output bytes : List UInt8) : List UInt8 :=
  (bytes.drop (qwordAt output 0).toNat).take (qwordAt output 1).toNat

theorem output_refines (output bytes : List UInt8) (span : Span) (ho : output.length = 16)
    (hb : span.offset + span.length ≤ bytes.length) (hl : bytes.length < 2 ^ 31) :
    view (outputSpan output span) bytes = span.read bytes := by
  obtain ⟨hoff, hlen⟩ := outputSpan_values ho span
  simp only [view, hoff, hlen, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show span.offset < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show span.length < 2 ^ 64 by omega), Span.read]

theorem resultContext_preserved (C : List UInt8) (result : Except Nat Span) (hC : C.length = 256)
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
    (hS : S.length = 816) (hW : W.length = 16)
    (hB : guardStatus input.context = 0 → input.bytes.length = (qwordAt input.context 11).toNat) :
    (Kraken.Program.toExecutable program).ProcSpec
      ((Kraken.Program.toExecutable program).addrOf 0) ra
      (fun s => Call 0 (Eq (input.context.At input.address) ⋆ dataFrame input S W R) ra s ∧
        s.regs.rdi.toBitVec = input.address)
      (fun s t => ∃ (S' : List UInt8) (result : Except Error Span),
        S'.length = 816 ∧ Libp2pAsm.Waggle.Subscription.decode input.bytes = result ∧
        result = (if input.bytes.length > Libp2pAsm.Waggle.Subscription.maxMessage then .error .length
          else Libp2pAsm.Waggle.Subscription.parse input.bytes ⟨0, [], none⟩) ∧
        Libp2pAsm.Waggle.decodeTopicSubscription input.bytes =
          result.toOption.map (fun span => { topicID := span.read input.bytes }) ∧
        (∀ span, result = .ok span → view (updatedOutput input W) input.bytes = span.read input.bytes) ∧
        Ret 0 (Eq ((resultContext input.context (compute input.context input.bytes)).At input.address) ⋆
          dataFrame input S' (updatedOutput input W) R) ra s t ∧
        t.regs.rax.toBitVec = BitVec.ofNat 64 (code (compute input.context input.bytes))) := by
  intro s hs
  refine eventually_weaken _ _ _ _ ?_ (decodeTopicSubscription_spec input S W ra R hC hS hW hB s hs)
  rintro st ⟨hpc, S', hS', hret, hax⟩
  refine ⟨hpc, S', Libp2pAsm.Waggle.Subscription.decode input.bytes, hS', rfl,
    Libp2pAsm.Waggle.Subscription.decode_refines _, rfl, ?_, hret, hax⟩
  intro span hr
  have hb := Libp2pAsm.Waggle.Subscription.decode_bounds hr
  rw [updatedOutput, hr]
  exact output_refines W input.bytes span hW hb.2 hb.1

end Libp2pAsm.X64.Woof.TopicSubscription
