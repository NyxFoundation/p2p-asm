import Libp2pAsm.X64.Woof.ObjectEncoding.Count

namespace Libp2pAsm.X64.Woof.ObjectEncoding
open Kraken (WellFormedLayout)
open ProofChunks (Unwritten)
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def countNext (j : BitVec 64) : Nat := if j = 0 then 35 else if j = 1 then 42 else 67

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

theorem count_next (s : MachineData) :
    Eventually (step1 exe)
      (fun st => Unwritten s st.data ∧ st.pc = (exe).addrOf (countNext s.regs.r10.toBitVec) ∧
        st.data.regs.r8 = s.regs.r8)
      ⟨s, (exe).addrOf 61⟩ := by
  refine label_step rfl ?_
  refine test_step rfl rfl ?_; intro f hz
  refine jz_step 35 rfl rfl hz ?_ ?_
  · intro h; exact Eventually.done _ ⟨Unwritten.refl s, by simp_all [Reg64s.get64, countNext], rfl⟩
  · intro h0
    refine cmp_const_step rfl rfl rfl ?_; intro f' hz' _
    refine jz_step 42 rfl rfl hz' ?_ ?_
    · intro h; exact Eventually.done _ ⟨Unwritten.refl s, by simp_all [Reg64s.get64, countNext], rfl⟩
    · intro h1
      refine jump_step 67 rfl rfl ?_
      exact Eventually.done _ ⟨Unwritten.refl s, by simp_all [Reg64s.get64, countNext], rfl⟩

theorem count_field (s : MachineData) (n : Nat) (hn : n < 2^64)
    (hsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 n) :
    Eventually (step1 exe)
      (fun st => Unwritten s st.data ∧
        st.pc = (exe).addrOf (if 2147483641 < n then 180 else countNext s.regs.r10.toBitVec) ∧
        (n ≤ 2147483641 → st.data.regs.r8.toBitVec =
          s.regs.r8.toBitVec + BitVec.ofNat 64 (TopicEncoding.encodedSize n)))
      ⟨s, (exe).addrOf 49⟩ := by
  refine label_step rfl ?_
  refine cmp_const_step rfl hsi rfl ?_; intro f hz hc
  refine ja_step 180 rfl rfl hz hc ?_ ?_
  · intro h
    have h' : 2147483641 < n := by simpa [Nat.mod_eq_of_lt hn] using h
    exact Eventually.done _ ⟨Unwritten.refl s, by simp [h'], by omega⟩
  · intro h
    have h' : n ≤ 2147483641 := by
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at h; change ¬ 2147483641 < n at h; omega
    refine add_step rfl rfl ?_; intro f1
    refine add_const_step rfl rfl ?_; intro f2
    refine move_step rfl hsi ?_
    refine eventually_trans _ _ _ _ (count_exec n _ hn (by simp [Reg64s.set64])) ?_
    rintro ⟨t, pc⟩ ⟨hk, hp, _, h10, h8⟩
    dsimp only at hk hp h10 h8; subst pc
    refine eventually_weaken _ _ _ _ ?_ (count_next t)
    rintro st ⟨hk', hp', h8'⟩
    refine ⟨hk.trans hk', ?_, fun _ => ?_⟩
    · simpa only [Nat.not_lt.mpr h', ↓reduceIte, h10, Reg64s.get64, Reg64s.set64] using hp'
    · rw [h8', h8]
      change s.regs.r8.toBitVec + s.regs.rsi.toBitVec + 2#64 +
        BitVec.ofNat 64 (TopicEncoding.varintSize n-1) = _
      rw [hsi, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      congr 2
      have := TopicEncoding.varintSize_positive n
      simp only [TopicEncoding.encodedSize]
      omega

end
end Libp2pAsm.X64.Woof.ObjectEncoding
