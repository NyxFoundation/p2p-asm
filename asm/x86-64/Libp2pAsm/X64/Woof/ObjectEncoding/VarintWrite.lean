import Libp2pAsm.X64.Woof.ObjectEncoding.VarintFacts

namespace Libp2pAsm.X64.Woof.ObjectEncoding
open TopicEncoding (setByte_head cons_sep split_copy_memory join_copy_memory)
open Kraken (WellFormedLayout)
open Std.ExtHashMap
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def advanced (s : MachineData) (b : UInt8) (f : StatusFlags) (m : Mem 64) : MachineData :=
  { s with
    regs := { s.regs with rdx := s.regs.rdx + 1, r10 := ⟨BitVec.ofNat 64 b.toNat⟩ }
    status := f
    dmem := m }

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

theorem write_last (s : MachineData) (b : UInt8) (W : List UInt8) (q : BitVec 64)
    (R : Mem 64 → Prop) (hw : 0 < W.length) (hl : W.length ≤ 2^64)
    (hdx : s.regs.rdx.toBitVec = q) (h10 : s.regs.r10.toBitVec = BitVec.ofNat 64 b.toNat)
    (hm : s.dmem =⋆ Eq (W.At q) ⋆ R) :
    Eventually (step1 exe)
      (fun st => ∃ f m, st = ⟨advanced s b f m, (exe).addrOf 155⟩ ∧
        m =⋆ Eq ((b :: W.drop 1).At q) ⋆ R) ⟨s, (exe).addrOf 152⟩ := by
  refine label_step rfl ?_
  refine store_byte_step (v := b.toBitVec) 0 rfl hm hw hl ?_ ?_ ?_
  · simpa only [Reg64s.get64, Int64.toBitVec_zero, BitVec.add_zero] using hdx
  · simpa using get_byte_of_nat s.regs .r10 b.toNat h10
  intro m hm'
  refine inc_step rfl rfl ?_; intro f
  refine Eventually.done _ ⟨f, m, ?_, ?_⟩
  · have h10' : s.regs.r10 = ⟨BitVec.ofNat 64 b.toNat⟩ := UInt64.toBitVec_inj.mp h10
    simp [advanced, stateOf, Reg64s.get64, Reg64s.set64, h10']
  · rwa [setByte_head] at hm'

theorem write_more (s : MachineData) (b : UInt8) (W : List UInt8) (q : BitVec 64)
    (R : Mem 64 → Prop) (hw : 0 < W.length) (hl : W.length ≤ 2^64)
    (hdx : s.regs.rdx.toBitVec = q)
    (h10 : s.regs.r10.toBitVec ||| 128#64 = BitVec.ofNat 64 b.toNat)
    (hm : s.dmem =⋆ Eq (W.At q) ⋆ R) :
    Eventually (step1 exe)
      (fun st => ∃ f m, st = ⟨advanced s b f m, (exe).addrOf 142⟩ ∧
        m =⋆ Eq ((b :: W.drop 1).At q) ⋆ R) ⟨s, (exe).addrOf 148⟩ := by
  refine or_const_step rfl h10 ?_; intro f
  refine store_byte_step (v := b.toBitVec) 0 rfl hm hw hl ?_ ?_ ?_
  · simpa only [Reg64s.get64, Reg64s.set64, Int64.toBitVec_zero, BitVec.add_zero] using hdx
  · simpa using get_byte_of_nat _ .r10 b.toNat (by simp [Reg64s.get64, Reg64s.set64])
  intro m hm'
  refine inc_step rfl rfl ?_; intro f'
  refine jump_step 142 rfl rfl ?_
  refine Eventually.done _ ⟨f', m, ?_, ?_⟩
  · simp [advanced, stateOf, Reg64s.get64, Reg64s.set64]
  · rwa [setByte_head] at hm'

end
end Libp2pAsm.X64.Woof.ObjectEncoding
