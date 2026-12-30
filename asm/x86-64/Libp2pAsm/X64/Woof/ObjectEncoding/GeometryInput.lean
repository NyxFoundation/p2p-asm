import Libp2pAsm.X64.Woof.ObjectEncoding.Model
import Libp2pAsm.X64.Common.Machine.Arithmetic

namespace Libp2pAsm.X64.Woof.ObjectEncoding
open Kraken (WellFormedLayout)
open ProofChunks (Unwritten)
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def inputRange (p n q e : BitVec 64) : Bool :=
  decide (p.toNat+n.toNat < 2^64) &&
    decide (n = 0 ∨ p.toNat+n.toNat ≤ q.toNat ∨ e.toNat ≤ p.toNat)

def geometryNext (j : BitVec 64) : Nat := if j = 0 then 82 else if j = 1 then 90 else 114

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

def RangePost (s : MachineData) (accept : Bool) (st : MachineState) : Prop :=
  Unwritten s st.data ∧ st.pc = (exe).addrOf (if accept then 108 else 186) ∧
    st.data.regs.r8 = s.regs.r8 ∧ st.data.regs.rdx = s.regs.rdx ∧ st.data.regs.r11 = s.regs.r11

theorem separate_input (s : MachineData) (p n q e : BitVec 64)
    (h9 : s.regs.r9.toBitVec = p) (hsi : s.regs.rsi.toBitVec = n)
    (hdx : s.regs.rdx.toBitVec = q) (h11 : s.regs.r11.toBitVec = e)
    (h10 : s.regs.r10.toBitVec = p+n) (hi : p.toNat+n.toNat < 2^64) :
    Eventually (step1 exe) (RangePost s (inputRange p n q e)) ⟨s, (exe).addrOf 102⟩ := by
  refine test_step rfl hsi ?_; intro f hz
  refine jz_step 108 rfl rfl hz ?_ ?_
  · intro h
    exact Eventually.done _ ⟨Unwritten.refl s, by simp [inputRange, h, p.isLt], rfl, rfl, rfl⟩
  · intro hn
    refine cmp_step rfl hdx h10 ?_; intro f' _ hc
    refine jae_step 108 rfl rfl hc ?_ ?_
    · intro h
      have h' : p.toNat+n.toNat ≤ q.toNat := by
        simp only [BitVec.toNat_add, Nat.mod_eq_of_lt hi] at h; omega
      exact Eventually.done _ ⟨Unwritten.refl s, by simp [inputRange, hi, h'], rfl, rfl, rfl⟩
    · intro hq
      have hq' : q.toNat < p.toNat+n.toNat := by
        simpa only [BitVec.toNat_add, Nat.mod_eq_of_lt hi] using hq
      refine cmp_step rfl h9 h11 ?_; intro f'' _ hc'
      refine jb_step 186 rfl rfl hc' ?_ ?_
      · intro hp
        have hf : inputRange p n q e = false := by
          simp only [inputRange, decide_eq_false_iff_not, Bool.and_eq_false_iff]
          exact .inr (by rintro (hzero | hbefore | hafter); exact hn hzero; omega; omega)
        exact Eventually.done _ ⟨Unwritten.refl s, by simp [hf], rfl, rfl, rfl⟩
      · intro hp
        have ht : inputRange p n q e = true := by
          simp only [inputRange, hi, decide_true, Bool.true_and, decide_eq_true_eq]
          exact .inr (.inr (by omega))
        exact Eventually.done _ ⟨Unwritten.refl s, by simp [ht], rfl, rfl, rfl⟩

theorem input_range (s : MachineData) (p n q e : BitVec 64)
    (h9 : s.regs.r9.toBitVec = p) (hsi : s.regs.rsi.toBitVec = n)
    (hdx : s.regs.rdx.toBitVec = q) (h11 : s.regs.r11.toBitVec = e) :
    Eventually (step1 exe) (RangePost s (inputRange p n q e)) ⟨s, (exe).addrOf 98⟩ := by
  refine label_step rfl ?_
  refine move_step rfl h9 ?_
  refine add_carry_step rfl ?_; intro f hc
  refine jb_step 186 rfl rfl hc ?_ ?_
  · intro h
    change 2^64 ≤ p.toNat+s.regs.rsi.toBitVec.toNat at h
    rw [hsi] at h
    exact Eventually.done _ ⟨Unwritten.refl s, by simp [inputRange, Nat.not_lt.mpr h], rfl, rfl, rfl⟩
  · intro h
    change ¬ 2^64 ≤ p.toNat+s.regs.rsi.toBitVec.toNat at h
    rw [hsi] at h
    refine eventually_weaken _ _ _ _ ?_ (separate_input _ p n q e h9 hsi hdx h11
      (by change p+s.regs.rsi.toBitVec = p+n; rw [hsi]) (by omega))
    rintro st ⟨hk, hp, h8, hd, he⟩
    exact ⟨hk, hp, h8, hd, he⟩

theorem geometry_next (s : MachineData) :
    Eventually (step1 exe)
      (fun st => Unwritten s st.data ∧ st.pc = (exe).addrOf (geometryNext s.regs.r8.toBitVec) ∧
        st.data.regs.rdx = s.regs.rdx ∧ st.data.regs.r11 = s.regs.r11)
      ⟨s, (exe).addrOf 108⟩ := by
  refine label_step rfl ?_
  refine test_step rfl rfl ?_; intro f hz
  refine jz_step 82 rfl rfl hz ?_ ?_
  · intro h; exact Eventually.done _ ⟨Unwritten.refl s, by simp_all [Reg64s.get64, geometryNext], rfl, rfl⟩
  · intro h0
    refine cmp_const_step rfl rfl rfl ?_; intro f' hz' _
    refine jz_step 90 rfl rfl hz' ?_ ?_
    · intro h; exact Eventually.done _ ⟨Unwritten.refl s, by simp_all [Reg64s.get64, geometryNext], rfl, rfl⟩
    · intro h1
      refine jump_step 114 rfl rfl ?_
      exact Eventually.done _ ⟨Unwritten.refl s, by simp_all [Reg64s.get64, geometryNext], rfl, rfl⟩

end
end Libp2pAsm.X64.Woof.ObjectEncoding
