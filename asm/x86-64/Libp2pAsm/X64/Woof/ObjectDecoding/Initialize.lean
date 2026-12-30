import Libp2pAsm.X64.Woof.ObjectDecoding.MainLoop
import Libp2pAsm.X64.Woof.ObjectDecoding.InitializationModel

namespace Libp2pAsm.X64.Woof.ObjectDecoding
open Kraken (WellFormedLayout)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

theorem initialize_core (input : Input) (S : List UInt8) (R : Mem 64 → Prop)
    (initial s : MachineData) (hS : S.length = 848)
    (hk : ProofChunks.Kept initial s) (hdi : s.regs.rdi.toBitVec = input.address)
    (h8 : s.regs.r8.toBitVec = input.scratch) (hsi : s.regs.rsi.toBitVec = input.base)
    (hdx : s.regs.rdx.toBitVec = input.base + BitVec.ofNat 64 input.bytes.length)
    (hm : input.memory S R s.dmem) :
    Eventually (step1 exe)
      (fun st => Core input R initial Libp2pAsm.Waggle.Objects.initial st.data ∧ st.pc = (exe).addrOf 79)
      ⟨s, (exe).addrOf 71⟩ := by
  refine label_step rfl ?_
  refine const_step rfl rfl ?_
  refine store_const_step (c := BitVec.ofInt 64 (-1)) 100 rfl (swap hm)
    (by rw [hS]; omega) (by rw [hS]; omega)
    (by change s.regs.r8.toBitVec + 800#64 = input.scratch + 800#64; rw [h8]) rfl ?_
  intro m1 hm1
  have hS1 : (setQword S 100 (BitVec.ofInt 64 (-1))).length = 848 := by
    rw [length_setQword _ (by rw [hS]; omega), hS]
  refine store_const_step (c := 0#64) 101 rfl hm1
    (by rw [hS1]; omega) (by rw [hS1]; omega)
    (by change s.regs.r8.toBitVec + 808#64 = input.scratch + 808#64; rw [h8]) rfl ?_
  intro m2 hm2
  have hS2 : (setQword (setQword S 100 (BitVec.ofInt 64 (-1))) 101 (0#64)).length = 848 := by
    rw [length_setQword _ (by rw [hS1]; omega), hS1]
  refine store_const_step (c := BitVec.ofInt 64 (-1)) 102 rfl hm2
    (by rw [hS2]; omega) (by rw [hS2]; omega)
    (by change s.regs.r8.toBitVec + 816#64 = input.scratch + 816#64; rw [h8]) rfl ?_
  intro m3 hm3
  have hS3 : (setQword (setQword (setQword S 100 (BitVec.ofInt 64 (-1))) 101 (0#64)) 102 (BitVec.ofInt 64 (-1))).length = 848 := by
    rw [length_setQword _ (by rw [hS2]; omega), hS2]
  refine store_const_step (c := 0#64) 103 rfl hm3
    (by rw [hS3]; omega) (by rw [hS3]; omega)
    (by change s.regs.r8.toBitVec + 824#64 = input.scratch + 824#64; rw [h8]) rfl ?_
  intro m4 hm4
  have hS4 : (setQword (setQword (setQword (setQword S 100 (BitVec.ofInt 64 (-1))) 101 (0#64)) 102 (BitVec.ofInt 64 (-1))) 103 (0#64)).length = 848 := by
    rw [length_setQword _ (by rw [hS3]; omega), hS3]
  refine store_const_step (c := BitVec.ofInt 64 (-1)) 104 rfl hm4
    (by rw [hS4]; omega) (by rw [hS4]; omega)
    (by change s.regs.r8.toBitVec + 832#64 = input.scratch + 832#64; rw [h8]) rfl ?_
  intro m5 hm5
  have hS5 : (setQword (setQword (setQword (setQword (setQword S 100 (BitVec.ofInt 64 (-1))) 101 (0#64)) 102 (BitVec.ofInt 64 (-1))) 103 (0#64)) 104 (BitVec.ofInt 64 (-1))).length = 848 := by
    rw [length_setQword _ (by rw [hS4]; omega), hS4]
  refine store_const_step (c := 0#64) 105 rfl hm5
    (by rw [hS5]; omega) (by rw [hS5]; omega)
    (by change s.regs.r8.toBitVec + 840#64 = input.scratch + 840#64; rw [h8]) rfl ?_
  intro m6 hm6
  refine Eventually.done _ ⟨?_, rfl⟩
  refine ⟨Libp2pAsm.Waggle.Objects.initial_valid _, hk, hdi, h8, ?_, hdx, rfl, ?_⟩
  · change s.regs.rsi.toBitVec = input.base + 0#64
    rw [BitVec.add_zero]
    exact hsi
  · exact ⟨initialScratch S, initialScratch_length hS, swap hm6,
      by simp [StackMatches, Libp2pAsm.Waggle.Objects.initial], initialScratch_matches hS⟩

theorem parse_body (input : Input) (S : List UInt8) (R : Mem 64 → Prop)
    (initial s : MachineData) (hv : input.Valid) (hS : S.length = 848)
    (hk : ProofChunks.Kept initial s) (hdi : s.regs.rdi.toBitVec = input.address)
    (h8 : s.regs.r8.toBitVec = input.scratch) (hsi : s.regs.rsi.toBitVec = input.base)
    (hdx : s.regs.rdx.toBitVec = input.base + BitVec.ofNat 64 input.bytes.length)
    (hm : input.memory S R s.dmem) :
    Eventually (step1 exe) (ParsePost input R initial (Libp2pAsm.Waggle.Objects.decode input.bytes))
      ⟨s, (exe).addrOf 71⟩ := by
  refine eventually_trans _ _ _ _ (initialize_core input S R initial s hS hk hdi h8 hsi hdx hm) ?_
  rintro ⟨t, pc⟩ ⟨hc, rfl⟩
  have hb : ¬ input.bytes.length > Libp2pAsm.Waggle.Objects.maxMessage := by
    have := hv.2.2
    unfold Libp2pAsm.Waggle.Objects.maxMessage Libp2pAsm.Waggle.Subscription.maxMessage
    omega
  rw [Libp2pAsm.Waggle.Objects.decode_refines, ite_eq_right hb]
  exact parse_core input R initial t _ hv hc

end
end Libp2pAsm.X64.Woof.ObjectDecoding
