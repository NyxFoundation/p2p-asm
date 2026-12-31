import Libp2pAsm.X64.Woof.TopicSubscription.MainLoop

namespace Libp2pAsm.X64.Woof.TopicSubscription

open Kraken (WellFormedLayout)

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

theorem initialize_core (input : Input) (S : List UInt8) (R : Mem 64 → Prop)
    (initial s : MachineData) (hS : S.length = 816)
    (hk : ProofChunks.Kept initial s) (hdi : s.regs.rdi.toBitVec = input.address)
    (h8 : s.regs.r8.toBitVec = input.scratch) (hsi : s.regs.rsi.toBitVec = input.base)
    (hdx : s.regs.rdx.toBitVec = input.base + BitVec.ofNat 64 input.bytes.length)
    (hm : input.memory S R s.dmem) :
    Eventually (step1 exe)
      (fun st => Core input R initial ⟨0, [], none⟩ st.data ∧ st.pc = (exe).addrOf 75)
      ⟨s, (exe).addrOf 71⟩ := by
  refine label_step rfl ?_
  refine const_step rfl rfl ?_
  refine store_const_step (c := BitVec.ofInt 64 (-1)) 100 rfl (swap hm) (by omega) (by omega)
    (by change s.regs.r8.toBitVec + 800#64 = input.scratch + 800#64; rw [h8]) rfl ?_
  intro m1 hm1
  have hfirst : (setQword S 100 (BitVec.ofInt 64 (-1))).length = 816 := by
    rw [length_setQword _ (by omega), hS]
  refine store_const_step (c := 0#64) 101 rfl hm1 (by change 816 ≤ _; rw [hfirst]; omega)
    (by rw [hfirst]; omega)
    (by change s.regs.r8.toBitVec + 808#64 = input.scratch + 808#64; rw [h8]) rfl ?_
  intro m2 hm2
  refine Eventually.done _ ⟨?_, rfl⟩
  refine ⟨Libp2pAsm.Waggle.Subscription.initial_valid _, hk, hdi, h8, ?_, hdx, rfl, ?_⟩
  · change s.regs.rsi.toBitVec = input.base + 0#64
    rw [BitVec.add_zero]
    exact hsi
  · refine ⟨_, ?_, swap hm2, ?_, ?_⟩
    · rw [length_setQword _ (by omega), hfirst]
    · simp [StackMatches]
    · change qwordAt (setQword (setQword S 100 (BitVec.ofInt 64 (-1))) 101 0#64) 100 = _
      rw [qwordAt_setQword_ne _ (by omega) (by decide), qwordAt_setQword_self _ (by omega)]

theorem parse_body (input : Input) (S : List UInt8) (R : Mem 64 → Prop)
    (initial s : MachineData) (hv : input.Valid) (hS : S.length = 816)
    (hk : ProofChunks.Kept initial s) (hdi : s.regs.rdi.toBitVec = input.address)
    (h8 : s.regs.r8.toBitVec = input.scratch) (hsi : s.regs.rsi.toBitVec = input.base)
    (hdx : s.regs.rdx.toBitVec = input.base + BitVec.ofNat 64 input.bytes.length)
    (hm : input.memory S R s.dmem) :
    Eventually (step1 exe) (ParsePost input R initial (Libp2pAsm.Waggle.Subscription.decode input.bytes))
      ⟨s, (exe).addrOf 71⟩ := by
  refine eventually_trans _ _ _ _ (initialize_core input S R initial s hS hk hdi h8 hsi hdx hm) ?_
  rintro ⟨t, pc⟩ ⟨hc, rfl⟩
  have hb : ¬ input.bytes.length > Libp2pAsm.Waggle.Subscription.maxMessage := by
    have := hv.2.2
    unfold Libp2pAsm.Waggle.Subscription.maxMessage
    omega
  rw [Libp2pAsm.Waggle.Subscription.decode_refines, ite_eq_right hb]
  exact parse_core input R initial t _ hv hc

end
end Libp2pAsm.X64.Woof.TopicSubscription
