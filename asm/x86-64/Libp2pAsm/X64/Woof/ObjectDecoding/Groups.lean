import Libp2pAsm.X64.Woof.ObjectDecoding.VarintProof
import Libp2pAsm.X64.Woof.ObjectDecoding.Scratch

namespace Libp2pAsm.X64.Woof.ObjectDecoding

open Kraken (WellFormedLayout)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

theorem group_start_guard (s : MachineData) :
    Eventually (step1 exe)
      (fun st => ∃ f, st.data = { s with status := f } ∧
        st.pc = (exe).addrOf (if s.regs.r9.toNat < 100 then 143 else 237))
      ⟨s, (exe).addrOf 140⟩ := by
  refine label_step rfl ?_
  refine cmp_const_step rfl rfl rfl ?_
  intro f _ hc
  refine jae_step 237 rfl rfl hc ?_ ?_
  · intro h
    change ¬ s.regs.r9.toNat < 100 at h
    exact Eventually.done _ ⟨f, rfl, by rw [ite_eq_right h]⟩
  · intro h
    change s.regs.r9.toNat < 100 at h
    exact Eventually.done _ ⟨f, rfl, by rw [ite_eq_left h]⟩

def groupPushed (s : MachineData) (f : StatusFlags) (m : Mem 64) : MachineData :=
  { s with
    regs := { s.regs with r10 := ⟨s.regs.r10.toBitVec >>> 3⟩, r9 := s.regs.r9 + 1 }
    status := f
    dmem := m }

theorem group_push (s : MachineData) (S : List UInt8) (p : BitVec 64) (R : Mem 64 → Prop)
    (depth : Nat) (hd : depth < 100) (hs : S.length = 848)
    (hbase : s.regs.r8.toBitVec = p) (hdepth : s.regs.r9.toBitVec = BitVec.ofNat 64 depth)
    (hm : s.dmem =⋆ Eq (S.At p) ⋆ R) :
    Eventually (step1 exe)
      (fun st => ∃ f m, st = ⟨groupPushed s f m, (exe).addrOf 79⟩ ∧
        (m =⋆ Eq ((setQword S depth (s.regs.r10.toBitVec >>> 3)).At p) ⋆ R))
      ⟨s, (exe).addrOf 143⟩ := by
  refine shr3_step rfl ?_
  intro f1
  refine store_index_step depth rfl hm (by omega) (by omega) ?_ rfl ?_
  · simp only [Reg64s.get64, Reg64s.set64, hbase, hdepth, Int64.toBitVec_zero,
      BitVec.add_zero, ← BitVec.ofNat_mul, Nat.mul_comm depth]
  intro m1 hm1
  refine inc_step rfl rfl ?_
  intro f2
  refine jump_step 79 rfl rfl ?_
  exact Eventually.done _ ⟨f2, m1, rfl, hm1⟩

theorem group_end_guard (s : MachineData) :
    Eventually (step1 exe)
      (fun st => ∃ f, st.data = { s with status := f } ∧
        st.pc = (exe).addrOf (if s.regs.r9.toBitVec = 0#64 then 231 else 150))
      ⟨s, (exe).addrOf 147⟩ := by
  refine label_step rfl ?_
  refine test_step rfl rfl ?_
  intro f hz
  refine jz_step 231 rfl rfl hz ?_ ?_
  · intro h
    change s.regs.r9.toBitVec = 0#64 at h
    exact Eventually.done _ ⟨f, rfl, by rw [ite_eq_left h]⟩
  · intro h
    change ¬ s.regs.r9.toBitVec = 0#64 at h
    exact Eventually.done _ ⟨f, rfl, by rw [ite_eq_right h]⟩

def groupPopped (s : MachineData) (top : BitVec 64) (f : StatusFlags) : MachineData :=
  { s with
    regs := { s.regs with
      r9 := s.regs.r9 - 1
      r10 := ⟨s.regs.r10.toBitVec >>> 3⟩
      r11 := ⟨top⟩ }
    status := f }

theorem group_pop (s : MachineData) (S : List UInt8) (p : BitVec 64) (R : Mem 64 → Prop)
    (depth : Nat) (hd : depth < 100) (hs : S.length = 848)
    (hbase : s.regs.r8.toBitVec = p)
    (hdepth : s.regs.r9.toBitVec - 1#64 = BitVec.ofNat 64 depth)
    (hm : s.dmem =⋆ Eq (S.At p) ⋆ R) :
    Eventually (step1 exe)
      (fun st => ∃ f, st.data = groupPopped s (qwordAt S depth) f ∧
        st.pc = (exe).addrOf
          (if s.regs.r10.toBitVec >>> 3 = qwordAt S depth then 79 else 231))
      ⟨s, (exe).addrOf 150⟩ := by
  refine dec_step rfl rfl ?_
  intro f1 _
  refine shr3_step rfl ?_
  intro f2
  refine load_index_step depth rfl hm (by omega) (by omega) ?_ ?_
  · simp only [Reg64s.get64, Reg64s.set64, hbase, hdepth, Int64.toBitVec_zero,
      BitVec.add_zero, ← BitVec.ofNat_mul, Nat.mul_comm depth]
  refine cmp_step rfl rfl rfl ?_
  intro f3 hz _
  refine jnz_step 231 rfl rfl hz ?_ ?_
  · intro h
    simp only [Reg64s.get64, Reg64s.set64] at h
    exact Eventually.done _ ⟨f3, rfl, by rw [ite_eq_right h]⟩
  · intro h
    simp only [Reg64s.get64, Reg64s.set64] at h
    refine jump_step 79 rfl rfl ?_
    exact Eventually.done _ ⟨f3, rfl, by rw [ite_eq_left h]⟩

end
end Libp2pAsm.X64.Woof.ObjectDecoding
