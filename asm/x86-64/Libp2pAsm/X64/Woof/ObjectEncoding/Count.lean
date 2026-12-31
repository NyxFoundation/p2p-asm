import Libp2pAsm.X64.Woof.ObjectEncoding.Model
import Libp2pAsm.X64.Common.Machine.Encoding

namespace Libp2pAsm.X64.Woof.ObjectEncoding
open Kraken (WellFormedLayout)
open ProofChunks (Unwritten)
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem shr7_nat (n : Nat) (hn : n < 2^64) :
    BitVec.ofNat 64 n >>> 7 = BitVec.ofNat 64 (n/128) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

/-- Counting the shortest length prefix terminates without touching data memory. -/
theorem count_exec (n : Nat) (s : MachineData) (hn : n < 2^64)
    (h9 : s.regs.r9.toBitVec = BitVec.ofNat 64 n) :
    Eventually (step1 exe)
      (fun st => Unwritten s st.data ∧ st.pc = (exe).addrOf 61 ∧
        st.data.regs.rsi = s.regs.rsi ∧ st.data.regs.r10 = s.regs.r10 ∧
        st.data.regs.r8.toBitVec = s.regs.r8.toBitVec + BitVec.ofNat 64 (TopicEncoding.varintSize n-1))
      ⟨s, (exe).addrOf 55⟩ := by
  induction n using Nat.strongRecOn generalizing s with
  | _ n ih =>
    refine label_step rfl ?_
    refine cmp_const_step rfl h9 rfl ?_
    intro f _ hc
    refine jb_step 61 rfl rfl hc ?_ ?_
    · intro h
      have hn' : n < 128 := by simpa [Nat.mod_eq_of_lt hn] using h
      refine Eventually.done _ ⟨Unwritten.refl s, rfl, rfl, rfl, ?_⟩
      simp [TopicEncoding.varintSize, hn']
    · intro h
      have hn' : ¬ n < 128 := by simpa [Nat.mod_eq_of_lt hn] using h
      refine shr7_step rfl ?_; intro f1
      refine inc_step rfl rfl ?_; intro f2
      refine jump_step 55 rfl rfl ?_
      have hnext : s.regs.r9.toBitVec >>> 7 = BitVec.ofNat 64 (n/128) := by
        rw [h9, shr7_nat n hn]
      refine eventually_weaken _ _ _ _ ?_ (ih (n/128) (by omega) _ (by omega) hnext)
      rintro st ⟨hk, hp, hsi, h10, h8⟩
      refine ⟨hk, hp, hsi, h10, ?_⟩
      change st.data.regs.r8.toBitVec = _ at h8
      rw [h8]
      have hs := TopicEncoding.varintSize_positive (n/128)
      have he : TopicEncoding.varintSize n = 1 + TopicEncoding.varintSize (n/128) := by
        rw [TopicEncoding.varintSize, ite_eq_right hn']
      simp only [Reg64s.get64, Reg64s.set64, he]
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2
      omega

end
end Libp2pAsm.X64.Woof.ObjectEncoding
