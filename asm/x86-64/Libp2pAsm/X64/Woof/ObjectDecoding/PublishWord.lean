import Libp2pAsm.X64.Woof.ObjectDecoding.OutputModel

namespace Libp2pAsm.X64.Woof.ObjectDecoding
open Kraken (WellFormedLayout)
open Std.ExtHashMap

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def wordCopied (s : MachineData) (word : BitVec 64) (m : Mem 64) : MachineData :=
  { s with regs := { s.regs with r11 := ⟨word⟩ }, dmem := m }

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

private theorem publish_word_0 (input : Input) (S W : List UInt8) (R : Mem 64 → Prop)
    (s : MachineData) (hS : S.length = 848) (hW : W.length = 48)
    (h8 : s.regs.r8.toBitVec = input.scratch) (ha : s.regs.rax.toBitVec = qwordAt input.context 12)
    (hm : input.memory S (Eq (W.At (qwordAt input.context 12)) ⋆ R) s.dmem) :
    Eventually (step1 exe)
      (fun st => ∃ m, st = ⟨wordCopied s (qwordAt S (100 + 0)) m, (exe).addrOf (195 + 2 * 0)⟩ ∧
        input.memory S (Eq ((setQword W 0 (qwordAt S (100 + 0))).At
          (qwordAt input.context 12)) ⋆ R) m)
      ⟨s, (exe).addrOf (193 + 2 * 0)⟩ := by
  have hmW : s.dmem =⋆ Eq (W.At (qwordAt input.context 12)) ⋆
      (Eq (input.context.At input.address) ⋆
        (Eq (S.At input.scratch) ⋆ (Eq (input.bytes.At input.base) ⋆ R))) := by
    simpa only [Input.memory, sep_comm_l] using hm
  refine load_step 100 rfl (swap hm) (by omega) (by omega) ?_ ?_
  · change s.regs.r8.toBitVec + 800#64 = input.scratch + 800#64
    rw [h8]
  refine store_step 0 rfl hmW (by omega) (by omega) ?_ rfl ?_
  · change s.regs.rax.toBitVec + 0#64 = qwordAt input.context 12 + 0#64
    rw [ha]
  intro m hm'
  refine Eventually.done _ ⟨m, rfl, ?_⟩
  simpa only [Input.memory, sep_comm_l, Reg64s.get64, Reg64s.set64, Nat.reduceAdd] using hm'

private theorem publish_word_1 (input : Input) (S W : List UInt8) (R : Mem 64 → Prop)
    (s : MachineData) (hS : S.length = 848) (hW : W.length = 48)
    (h8 : s.regs.r8.toBitVec = input.scratch) (ha : s.regs.rax.toBitVec = qwordAt input.context 12)
    (hm : input.memory S (Eq (W.At (qwordAt input.context 12)) ⋆ R) s.dmem) :
    Eventually (step1 exe)
      (fun st => ∃ m, st = ⟨wordCopied s (qwordAt S (100 + 1)) m, (exe).addrOf (195 + 2 * 1)⟩ ∧
        input.memory S (Eq ((setQword W 1 (qwordAt S (100 + 1))).At
          (qwordAt input.context 12)) ⋆ R) m)
      ⟨s, (exe).addrOf (193 + 2 * 1)⟩ := by
  have hmW : s.dmem =⋆ Eq (W.At (qwordAt input.context 12)) ⋆
      (Eq (input.context.At input.address) ⋆
        (Eq (S.At input.scratch) ⋆ (Eq (input.bytes.At input.base) ⋆ R))) := by
    simpa only [Input.memory, sep_comm_l] using hm
  refine load_step 101 rfl (swap hm) (by omega) (by omega) ?_ ?_
  · change s.regs.r8.toBitVec + 808#64 = input.scratch + 808#64
    rw [h8]
  refine store_step 1 rfl hmW (by omega) (by omega) ?_ rfl ?_
  · change s.regs.rax.toBitVec + 8#64 = qwordAt input.context 12 + 8#64
    rw [ha]
  intro m hm'
  refine Eventually.done _ ⟨m, rfl, ?_⟩
  simpa only [Input.memory, sep_comm_l, Reg64s.get64, Reg64s.set64, Nat.reduceAdd] using hm'

private theorem publish_word_2 (input : Input) (S W : List UInt8) (R : Mem 64 → Prop)
    (s : MachineData) (hS : S.length = 848) (hW : W.length = 48)
    (h8 : s.regs.r8.toBitVec = input.scratch) (ha : s.regs.rax.toBitVec = qwordAt input.context 12)
    (hm : input.memory S (Eq (W.At (qwordAt input.context 12)) ⋆ R) s.dmem) :
    Eventually (step1 exe)
      (fun st => ∃ m, st = ⟨wordCopied s (qwordAt S (100 + 2)) m, (exe).addrOf (195 + 2 * 2)⟩ ∧
        input.memory S (Eq ((setQword W 2 (qwordAt S (100 + 2))).At
          (qwordAt input.context 12)) ⋆ R) m)
      ⟨s, (exe).addrOf (193 + 2 * 2)⟩ := by
  have hmW : s.dmem =⋆ Eq (W.At (qwordAt input.context 12)) ⋆
      (Eq (input.context.At input.address) ⋆
        (Eq (S.At input.scratch) ⋆ (Eq (input.bytes.At input.base) ⋆ R))) := by
    simpa only [Input.memory, sep_comm_l] using hm
  refine load_step 102 rfl (swap hm) (by omega) (by omega) ?_ ?_
  · change s.regs.r8.toBitVec + 816#64 = input.scratch + 816#64
    rw [h8]
  refine store_step 2 rfl hmW (by omega) (by omega) ?_ rfl ?_
  · change s.regs.rax.toBitVec + 16#64 = qwordAt input.context 12 + 16#64
    rw [ha]
  intro m hm'
  refine Eventually.done _ ⟨m, rfl, ?_⟩
  simpa only [Input.memory, sep_comm_l, Reg64s.get64, Reg64s.set64, Nat.reduceAdd] using hm'

private theorem publish_word_3 (input : Input) (S W : List UInt8) (R : Mem 64 → Prop)
    (s : MachineData) (hS : S.length = 848) (hW : W.length = 48)
    (h8 : s.regs.r8.toBitVec = input.scratch) (ha : s.regs.rax.toBitVec = qwordAt input.context 12)
    (hm : input.memory S (Eq (W.At (qwordAt input.context 12)) ⋆ R) s.dmem) :
    Eventually (step1 exe)
      (fun st => ∃ m, st = ⟨wordCopied s (qwordAt S (100 + 3)) m, (exe).addrOf (195 + 2 * 3)⟩ ∧
        input.memory S (Eq ((setQword W 3 (qwordAt S (100 + 3))).At
          (qwordAt input.context 12)) ⋆ R) m)
      ⟨s, (exe).addrOf (193 + 2 * 3)⟩ := by
  have hmW : s.dmem =⋆ Eq (W.At (qwordAt input.context 12)) ⋆
      (Eq (input.context.At input.address) ⋆
        (Eq (S.At input.scratch) ⋆ (Eq (input.bytes.At input.base) ⋆ R))) := by
    simpa only [Input.memory, sep_comm_l] using hm
  refine load_step 103 rfl (swap hm) (by omega) (by omega) ?_ ?_
  · change s.regs.r8.toBitVec + 824#64 = input.scratch + 824#64
    rw [h8]
  refine store_step 3 rfl hmW (by omega) (by omega) ?_ rfl ?_
  · change s.regs.rax.toBitVec + 24#64 = qwordAt input.context 12 + 24#64
    rw [ha]
  intro m hm'
  refine Eventually.done _ ⟨m, rfl, ?_⟩
  simpa only [Input.memory, sep_comm_l, Reg64s.get64, Reg64s.set64, Nat.reduceAdd] using hm'

private theorem publish_word_4 (input : Input) (S W : List UInt8) (R : Mem 64 → Prop)
    (s : MachineData) (hS : S.length = 848) (hW : W.length = 48)
    (h8 : s.regs.r8.toBitVec = input.scratch) (ha : s.regs.rax.toBitVec = qwordAt input.context 12)
    (hm : input.memory S (Eq (W.At (qwordAt input.context 12)) ⋆ R) s.dmem) :
    Eventually (step1 exe)
      (fun st => ∃ m, st = ⟨wordCopied s (qwordAt S (100 + 4)) m, (exe).addrOf (195 + 2 * 4)⟩ ∧
        input.memory S (Eq ((setQword W 4 (qwordAt S (100 + 4))).At
          (qwordAt input.context 12)) ⋆ R) m)
      ⟨s, (exe).addrOf (193 + 2 * 4)⟩ := by
  have hmW : s.dmem =⋆ Eq (W.At (qwordAt input.context 12)) ⋆
      (Eq (input.context.At input.address) ⋆
        (Eq (S.At input.scratch) ⋆ (Eq (input.bytes.At input.base) ⋆ R))) := by
    simpa only [Input.memory, sep_comm_l] using hm
  refine load_step 104 rfl (swap hm) (by omega) (by omega) ?_ ?_
  · change s.regs.r8.toBitVec + 832#64 = input.scratch + 832#64
    rw [h8]
  refine store_step 4 rfl hmW (by omega) (by omega) ?_ rfl ?_
  · change s.regs.rax.toBitVec + 32#64 = qwordAt input.context 12 + 32#64
    rw [ha]
  intro m hm'
  refine Eventually.done _ ⟨m, rfl, ?_⟩
  simpa only [Input.memory, sep_comm_l, Reg64s.get64, Reg64s.set64, Nat.reduceAdd] using hm'

private theorem publish_word_5 (input : Input) (S W : List UInt8) (R : Mem 64 → Prop)
    (s : MachineData) (hS : S.length = 848) (hW : W.length = 48)
    (h8 : s.regs.r8.toBitVec = input.scratch) (ha : s.regs.rax.toBitVec = qwordAt input.context 12)
    (hm : input.memory S (Eq (W.At (qwordAt input.context 12)) ⋆ R) s.dmem) :
    Eventually (step1 exe)
      (fun st => ∃ m, st = ⟨wordCopied s (qwordAt S (100 + 5)) m, (exe).addrOf (195 + 2 * 5)⟩ ∧
        input.memory S (Eq ((setQword W 5 (qwordAt S (100 + 5))).At
          (qwordAt input.context 12)) ⋆ R) m)
      ⟨s, (exe).addrOf (193 + 2 * 5)⟩ := by
  have hmW : s.dmem =⋆ Eq (W.At (qwordAt input.context 12)) ⋆
      (Eq (input.context.At input.address) ⋆
        (Eq (S.At input.scratch) ⋆ (Eq (input.bytes.At input.base) ⋆ R))) := by
    simpa only [Input.memory, sep_comm_l] using hm
  refine load_step 105 rfl (swap hm) (by omega) (by omega) ?_ ?_
  · change s.regs.r8.toBitVec + 840#64 = input.scratch + 840#64
    rw [h8]
  refine store_step 5 rfl hmW (by omega) (by omega) ?_ rfl ?_
  · change s.regs.rax.toBitVec + 40#64 = qwordAt input.context 12 + 40#64
    rw [ha]
  intro m hm'
  refine Eventually.done _ ⟨m, rfl, ?_⟩
  simpa only [Input.memory, sep_comm_l, Reg64s.get64, Reg64s.set64, Nat.reduceAdd] using hm'

theorem publish_word (input : Input) (S W : List UInt8) (R : Mem 64 → Prop)
    (s : MachineData) (index : Nat) (hi : index < 6) (hS : S.length = 848) (hW : W.length = 48)
    (h8 : s.regs.r8.toBitVec = input.scratch) (ha : s.regs.rax.toBitVec = qwordAt input.context 12)
    (hm : input.memory S (Eq (W.At (qwordAt input.context 12)) ⋆ R) s.dmem) :
    Eventually (step1 exe)
      (fun st => ∃ m, st = ⟨wordCopied s (qwordAt S (100 + index)) m, (exe).addrOf (195 + 2 * index)⟩ ∧
        input.memory S (Eq ((setQword W index (qwordAt S (100 + index))).At
          (qwordAt input.context 12)) ⋆ R) m)
      ⟨s, (exe).addrOf (193 + 2 * index)⟩ := by
  have hi' : index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 ∨ index = 4 ∨ index = 5 := by omega
  rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl
  · exact publish_word_0 input S W R s hS hW h8 ha hm
  · exact publish_word_1 input S W R s hS hW h8 ha hm
  · exact publish_word_2 input S W R s hS hW h8 ha hm
  · exact publish_word_3 input S W R s hS hW h8 ha hm
  · exact publish_word_4 input S W R s hS hW h8 ha hm
  · exact publish_word_5 input S W R s hS hW h8 ha hm

end
end Libp2pAsm.X64.Woof.ObjectDecoding
