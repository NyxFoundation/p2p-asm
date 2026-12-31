import Libp2pAsm.X64.Woof.ObjectDecoding.PublishWord

namespace Libp2pAsm.X64.Woof.ObjectDecoding
open Kraken (WellFormedLayout)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def outputCopied (s : MachineData) (S : List UInt8) (output : BitVec 64) (m : Mem 64) : MachineData :=
  { s with regs := { s.regs with rax := ⟨output⟩, r11 := ⟨qwordAt S 105⟩ }, dmem := m }

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

theorem publish_words (input : Input) (S W : List UInt8) (R : Mem 64 → Prop)
    (s : MachineData) (hC : input.context.length = 256) (hS : S.length = 848) (hW : W.length = 48)
    (hdi : s.regs.rdi.toBitVec = input.address) (h8 : s.regs.r8.toBitVec = input.scratch)
    (hm : input.memory S (Eq (W.At (qwordAt input.context 12)) ⋆ R) s.dmem) :
    Eventually (step1 exe)
      (fun st => ∃ m, st = ⟨outputCopied s S (qwordAt input.context 12) m, (exe).addrOf 205⟩ ∧
        input.memory S (Eq ((copiedOutput S W).At (qwordAt input.context 12)) ⋆ R) m)
      ⟨s, (exe).addrOf 192⟩ := by
  refine load_step 12 rfl hm (by omega) (by omega)
    (by change s.regs.rdi.toBitVec + 96#64 = input.address + 96#64; rw [hdi]) ?_
  refine eventually_trans _ _ _ _
    (publish_word input S W R _ 0 (by decide) hS hW h8 rfl hm) ?_
  rintro _ ⟨m1, rfl, hm1⟩
  have hW1 : (setQword W 0 (qwordAt S 100)).length = 48 := by
    rw [length_setQword _ (by rw [hW]; omega), hW]
  refine eventually_trans _ _ _ _
    (publish_word input S (setQword W 0 (qwordAt S 100)) R _ 1 (by decide) hS hW1 h8 rfl hm1) ?_
  rintro _ ⟨m2, rfl, hm2⟩
  have hW2 : (setQword (setQword W 0 (qwordAt S 100)) 1 (qwordAt S 101)).length = 48 := by
    rw [length_setQword _ (by rw [hW1]; omega), hW1]
  refine eventually_trans _ _ _ _
    (publish_word input S (setQword (setQword W 0 (qwordAt S 100)) 1 (qwordAt S 101)) R _ 2 (by decide) hS hW2 h8 rfl hm2) ?_
  rintro _ ⟨m3, rfl, hm3⟩
  have hW3 : (setQword (setQword (setQword W 0 (qwordAt S 100)) 1 (qwordAt S 101)) 2 (qwordAt S 102)).length = 48 := by
    rw [length_setQword _ (by rw [hW2]; omega), hW2]
  refine eventually_trans _ _ _ _
    (publish_word input S (setQword (setQword (setQword W 0 (qwordAt S 100)) 1 (qwordAt S 101)) 2 (qwordAt S 102)) R _ 3 (by decide) hS hW3 h8 rfl hm3) ?_
  rintro _ ⟨m4, rfl, hm4⟩
  have hW4 : (setQword (setQword (setQword (setQword W 0 (qwordAt S 100)) 1 (qwordAt S 101)) 2 (qwordAt S 102)) 3 (qwordAt S 103)).length = 48 := by
    rw [length_setQword _ (by rw [hW3]; omega), hW3]
  refine eventually_trans _ _ _ _
    (publish_word input S (setQword (setQword (setQword (setQword W 0 (qwordAt S 100)) 1 (qwordAt S 101)) 2 (qwordAt S 102)) 3 (qwordAt S 103)) R _ 4 (by decide) hS hW4 h8 rfl hm4) ?_
  rintro _ ⟨m5, rfl, hm5⟩
  have hW5 : (setQword (setQword (setQword (setQword (setQword W 0 (qwordAt S 100)) 1 (qwordAt S 101)) 2 (qwordAt S 102)) 3 (qwordAt S 103)) 4 (qwordAt S 104)).length = 48 := by
    rw [length_setQword _ (by rw [hW4]; omega), hW4]
  refine eventually_trans _ _ _ _
    (publish_word input S (setQword (setQword (setQword (setQword (setQword W 0 (qwordAt S 100)) 1 (qwordAt S 101)) 2 (qwordAt S 102)) 3 (qwordAt S 103)) 4 (qwordAt S 104)) R _ 5 (by decide) hS hW5 h8 rfl hm5) ?_
  rintro _ ⟨m6, rfl, hm6⟩
  exact Eventually.done _ ⟨m6, rfl, hm6⟩

end
end Libp2pAsm.X64.Woof.ObjectDecoding
