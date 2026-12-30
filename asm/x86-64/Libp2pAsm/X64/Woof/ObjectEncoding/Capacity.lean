import Libp2pAsm.X64.Woof.ObjectEncoding.GeometryFlow
import Libp2pAsm.X64.Common.Machine.Bits

namespace Libp2pAsm.X64.Woof.ObjectEncoding
open Kraken (WellFormedLayout)
open Std.ExtHashMap
open ProofChunks (Unwritten)
set_option maxRecDepth 100000
set_option maxHeartbeats 400000

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

def GuardPost (s : MachineData) (C : List UInt8) (st : MachineState) : Prop :=
  Unwritten s st.data ∧ st.pc = (exe).addrOf (if status C = 0 then 114 else rejectIndex (status C)) ∧
    (status C = 0 → st.data.regs.rdx.toBitVec = qwordAt C 17)

theorem guard_geometry (s : MachineData) (C : List UInt8) (p : BitVec 64)
    (R : Mem 64 → Prop) (hC : C.length = 256) (hdi : s.regs.rdi.toBitVec = p)
    (hm : s.dmem =⋆ Eq (C.At p) ⋆ R) (hv : headerWord C = 0#64)
    (hmask : (qwordAt C 16).toNat ≤ 3) (hs : bodySize C ≤ 2147483647)
    (hcap : bodySize C ≤ (qwordAt C 18).toNat)
    (ho : (qwordAt C 17).toNat + bodySize C < 2^64)
    (hdx : s.regs.rdx.toBitVec = qwordAt C 17)
    (h11 : s.regs.r11.toBitVec = qwordAt C 17 + BitVec.ofNat 64 (bodySize C)) :
    Eventually (step1 exe) (GuardPost s C) ⟨s, (exe).addrOf 77⟩ := by
  refine eventually_weaken _ _ _ _ ?_ (geometry_object s C p R hC ho hdi hdx h11 hm)
  rintro st ⟨hk, hp, hd, _⟩
  have hd' : st.data.regs.rdx.toBitVec = qwordAt C 17 := by rw [hd]; exact hdx
  cases hg : geometryValid C <;>
    simp_all [GuardPost, status, Nat.not_lt.mpr hmask, Nat.not_lt.mpr hs,
      Nat.not_lt.mpr hcap, rejectIndex]

theorem guard_output (s : MachineData) (C : List UInt8) (p : BitVec 64)
    (R : Mem 64 → Prop) (hC : C.length = 256) (hdi : s.regs.rdi.toBitVec = p)
    (hm : s.dmem =⋆ Eq (C.At p) ⋆ R) (hv : headerWord C = 0#64)
    (hmask : (qwordAt C 16).toNat ≤ 3) (hs : bodySize C ≤ 2147483647)
    (hcap : bodySize C ≤ (qwordAt C 18).toNat)
    (h8 : s.regs.r8.toBitVec = BitVec.ofNat 64 (bodySize C)) :
    Eventually (step1 exe) (GuardPost s C) ⟨s, (exe).addrOf 73⟩ := by
  have hbound : bodySize C < 2^64 := by omega
  refine load_step 17 rfl hm (by omega) (by omega)
    (by change s.regs.rdi.toBitVec+136#64 = p+136#64; rw [hdi]) ?_
  refine move_step rfl rfl ?_
  refine add_carry_step rfl ?_; intro f hc
  refine jb_step 186 rfl rfl hc ?_ ?_
  · intro h
    change 2^64 ≤ (qwordAt C 17).toNat+s.regs.r8.toBitVec.toNat at h
    rw [h8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbound] at h
    have hg : geometryValid C = false := by simp [geometryValid, Nat.not_lt.mpr h]
    have hz : status C = 4 := by
      simp [status, hv, Nat.not_lt.mpr hmask, Nat.not_lt.mpr hs, Nat.not_lt.mpr hcap, hg]
    exact Eventually.done _ ⟨Unwritten.refl s, by simp [hz, rejectIndex], by simp [hz]⟩
  · intro h
    change ¬ 2^64 ≤ (qwordAt C 17).toNat+s.regs.r8.toBitVec.toNat at h
    rw [h8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbound] at h
    refine eventually_weaken _ _ _ _ ?_ (guard_geometry _ C p R hC hdi hm hv hmask hs hcap
      (by omega) rfl (by change qwordAt C 17+s.regs.r8.toBitVec = _; rw [h8]))
    rintro st ⟨hk, hp, ho⟩; exact ⟨hk, hp, ho⟩

theorem guard_capacity (s : MachineData) (C : List UInt8) (p : BitVec 64)
    (R : Mem 64 → Prop) (hC : C.length = 256) (hdi : s.regs.rdi.toBitVec = p)
    (hm : s.dmem =⋆ Eq (C.At p) ⋆ R) (hv : headerWord C = 0#64)
    (hmask : (qwordAt C 16).toNat ≤ 3) (hs : bodySize C < 2^64)
    (h8 : s.regs.r8.toBitVec = BitVec.ofNat 64 (bodySize C)) :
    Eventually (step1 exe) (GuardPost s C) ⟨s, (exe).addrOf 67⟩ := by
  refine label_step rfl ?_
  refine cmp_const_step rfl h8 rfl ?_; intro f hz hc
  refine ja_step 180 rfl rfl hz hc ?_ ?_
  · intro h
    have hl : 2147483647 < bodySize C := by simpa [Nat.mod_eq_of_lt hs] using h
    have hz : status C = 1 := by simp [status, hv, Nat.not_lt.mpr hmask, hl]
    exact Eventually.done _ ⟨Unwritten.refl s, by simp [hz, rejectIndex], by simp [hz]⟩
  · intro h
    have hl : bodySize C ≤ 2147483647 := by
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs] at h
      change ¬ 2147483647 < bodySize C at h; omega
    refine load_step 18 rfl hm (by omega) (by omega)
      (by change s.regs.rdi.toBitVec+144#64 = p+144#64; rw [hdi]) ?_
    refine cmp_step rfl rfl h8 ?_; intro f' _ hc'
    refine jb_step 183 rfl rfl hc' ?_ ?_
    · intro h
      have hcap : (qwordAt C 18).toNat < bodySize C := by
        simpa [Reg64s.get64, Reg64s.set64, Nat.mod_eq_of_lt hs] using h
      have hz : status C = 5 := by simp [status, hv, Nat.not_lt.mpr hmask, Nat.not_lt.mpr hl, hcap]
      exact Eventually.done _ ⟨Unwritten.refl s, by simp [hz, rejectIndex], by simp [hz]⟩
    · intro h
      have hcap : bodySize C ≤ (qwordAt C 18).toNat := by
        simp only [Reg64s.get64, Reg64s.set64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs] at h; omega
      refine eventually_weaken _ _ _ _ ?_ (guard_output _ C p R hC hdi hm hv hmask hl hcap h8)
      rintro st ⟨hk, hp, ho⟩; exact ⟨hk, hp, ho⟩

end
end Libp2pAsm.X64.Woof.ObjectEncoding
