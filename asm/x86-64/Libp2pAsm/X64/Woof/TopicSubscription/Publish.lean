import Libp2pAsm.X64.Woof.TopicSubscription.Core

namespace Libp2pAsm.X64.Woof.TopicSubscription

open Kraken (WellFormedLayout)
open Libp2pAsm.Waggle.Subscription (Span)
open Std.ExtHashMap

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

def published (s : MachineData) (m : Mem 64) : MachineData :=
  { s with regs := { s.regs with rax := 0 }, dmem := m }

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

theorem publish_exec (input : Input) (S W : List UInt8) (R : Mem 64 → Prop)
    (s : MachineData) (span : Span) (hC : input.context.length = 256) (hW : W.length = 16)
    (hdi : s.regs.rdi.toBitVec = input.address)
    (h10 : s.regs.r10.toBitVec = BitVec.ofNat 64 span.offset)
    (h11 : s.regs.r11.toBitVec = BitVec.ofNat 64 span.length)
    (hm : input.memory S (Eq (W.At (qwordAt input.context 12)) ⋆ R) s.dmem) :
    Eventually (step1 exe)
      (fun st => ∃ m, st = ⟨published s m, (exe).addrOf 213⟩ ∧
        input.memory S (Eq ((outputSpan W span).At (qwordAt input.context 12)) ⋆ R) m)
      ⟨s, (exe).addrOf 184⟩ := by
  have hmW : s.dmem =⋆ Eq (W.At (qwordAt input.context 12)) ⋆
      (Eq (input.context.At input.address) ⋆
        (Eq (S.At input.scratch) ⋆ (Eq (input.bytes.At input.base) ⋆ R))) := by
    simpa only [Input.memory, sep_comm_l] using hm
  refine load_step 12 rfl hm (by omega) (by omega)
    (by change s.regs.rdi.toBitVec + 96#64 = input.address + 96#64; rw [hdi]) ?_
  refine store_step 0 rfl hmW (by omega) (by omega) (by simp [Reg64s.get64, Reg64s.set64]) h10 ?_
  intro m1 hm1
  have hfirst : (setQword W 0 (BitVec.ofNat 64 span.offset)).length = 16 := by
    rw [length_setQword _ (by omega), hW]
  refine store_step 1 rfl hm1 (by change 16 ≤ _; rw [hfirst]; omega) (by rw [hfirst]; omega)
    (by simp [Reg64s.get64, Reg64s.set64]) h11 ?_
  intro m2 hm2
  refine const_step rfl rfl ?_
  refine jump_step 213 rfl rfl ?_
  refine Eventually.done _ ⟨m2, rfl, ?_⟩
  simpa only [Input.memory, outputSpan, sep_comm_l] using hm2

theorem publish_framed (input : Input) (W : List UInt8) (R : Mem 64 → Prop)
    (initial s : MachineData) (span : Span) (hC : input.context.length = 256) (hW : W.length = 16)
    (hf : Framed input (Eq (W.At (qwordAt input.context 12)) ⋆ R) initial s)
    (h10 : s.regs.r10.toBitVec = BitVec.ofNat 64 span.offset)
    (h11 : s.regs.r11.toBitVec = BitVec.ofNat 64 span.length) :
    Eventually (step1 exe)
      (fun st => Framed input (Eq ((outputSpan W span).At (qwordAt input.context 12)) ⋆ R) initial st.data ∧
        st.pc = (exe).addrOf 213 ∧ st.data.regs.rax.toBitVec = 0#64 ∧
        st.data.regs.r10.toBitVec = BitVec.ofNat 64 span.offset ∧
        st.data.regs.r11.toBitVec = BitVec.ofNat 64 span.length)
      ⟨s, (exe).addrOf 184⟩ := by
  rcases hf.scratch with ⟨S, hS, hm⟩
  refine eventually_weaken _ _ _ _ ?_ (publish_exec input S W R s span hC hW hf.context h10 h11 hm)
  rintro _ ⟨m, rfl, hm'⟩
  exact ⟨⟨hf.kept, hf.context, S, hS, hm'⟩, rfl, rfl, h10, h11⟩

end
end Libp2pAsm.X64.Woof.TopicSubscription
