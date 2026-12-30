import Libp2pAsm.X64.Woof.TopicEncoding.Geometry
import Libp2pAsm.X64.Woof.TopicEncoding.Count

namespace Libp2pAsm.X64.Woof.TopicEncoding
open Kraken (WellFormedLayout)
open Std.ExtHashMap
open ProofChunks (Unwritten)
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

def GuardPost (s : MachineData) (C : List UInt8) (st : MachineState) : Prop :=
  Unwritten s st.data ∧ st.pc = (exe).addrOf (if status C = 0 then 61 else rejectIndex (status C)) ∧
    (status C = 0 → st.data.regs.rsi.toBitVec = qwordAt C 11 ∧
      st.data.regs.r8.toBitVec = BitVec.ofNat 64 (encodedSize (qwordAt C 11).toNat) ∧
      st.data.regs.r9.toBitVec = qwordAt C 10 ∧ st.data.regs.rdx.toBitVec = qwordAt C 12)

theorem guard_geometry (s : MachineData) (C : List UInt8) (p : BitVec 64)
    (R : Mem 64 → Prop) (hC : C.length = 256) (hdi : s.regs.rdi.toBitVec = p)
    (hm : s.dmem =⋆ Eq (C.At p) ⋆ R) (hsi : s.regs.rsi.toBitVec = qwordAt C 11)
    (h8 : s.regs.r8.toBitVec = BitVec.ofNat 64 (encodedSize (qwordAt C 11).toNat))
    (hv : headerWord C = 0#64) (hn : (qwordAt C 11).toNat ≤ 2147483641)
    (hcap : encodedSize (qwordAt C 11).toNat ≤ (qwordAt C 13).toNat) :
    Eventually (step1 exe) (GuardPost s C) ⟨s, (exe).addrOf 47⟩ := by
  have hs := (valid_size _).mpr hn
  refine eventually_weaken _ _ _ _ ?_ (geometry_exec s C p R hC hdi hm (by omega) hsi h8)
  rintro st ⟨hk, hsi', h8', hp, ho⟩
  have hsi'' : st.data.regs.rsi.toBitVec = qwordAt C 11 := by rw [hsi']; exact hsi
  have h8'' : st.data.regs.r8.toBitVec = BitVec.ofNat 64 (encodedSize (qwordAt C 11).toNat) := by
    rw [h8']; exact h8
  cases hg : geometryValid C with
  | false =>
    simpa [GuardPost, status, hv, Nat.not_lt.mpr hn, Nat.not_lt.mpr hcap, hg, rejectIndex]
      using And.intro hk hp
  | true =>
    simpa [GuardPost, status, hv, Nat.not_lt.mpr hn, Nat.not_lt.mpr hcap, hg]
      using And.intro hk (And.intro hp (And.intro hsi'' (And.intro h8'' (ho hg))))

theorem guard_capacity (s : MachineData) (C : List UInt8) (p : BitVec 64)
    (R : Mem 64 → Prop) (hC : C.length = 256) (hdi : s.regs.rdi.toBitVec = p)
    (hm : s.dmem =⋆ Eq (C.At p) ⋆ R) (hsi : s.regs.rsi.toBitVec = qwordAt C 11)
    (h8 : s.regs.r8.toBitVec = BitVec.ofNat 64 (encodedSize (qwordAt C 11).toNat))
    (hv : headerWord C = 0#64) (hn : (qwordAt C 11).toNat ≤ 2147483641) :
    Eventually (step1 exe) (GuardPost s C) ⟨s, (exe).addrOf 43⟩ := by
  have hs : encodedSize (qwordAt C 11).toNat < 2^64 := by
    have := (valid_size _).mpr hn; omega
  refine label_step rfl ?_
  refine load_step 13 rfl hm (by omega) (by omega)
    (by change s.regs.rdi.toBitVec+104#64 = p+104#64; rw [hdi]) ?_
  refine cmp_step rfl rfl h8 ?_; intro f _ hc
  refine jb_step 98 rfl rfl hc ?_ ?_
  · intro h
    have hcap : (qwordAt C 13).toNat < encodedSize (qwordAt C 11).toNat := by
      simpa only [Reg64s.get64, Reg64s.set64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs] using h
    refine Eventually.done _ ?_
    simp only [GuardPost, status, hv, bne_self_eq_false, Bool.false_eq_true,
      ↓reduceIte, Nat.not_lt.mpr hn, hcap, rejectIndex]
    exact ⟨Unwritten.refl s, rfl, by intro h; cases h⟩
  · intro h
    have hcap : encodedSize (qwordAt C 11).toNat ≤ (qwordAt C 13).toNat := by
      simp only [Reg64s.get64, Reg64s.set64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs] at h; omega
    refine eventually_weaken _ _ _ _ ?_ (guard_geometry _ C p R hC hdi hm hsi h8 hv hn hcap)
    rintro st ⟨hk, hp, ho⟩
    exact ⟨hk, hp, ho⟩

end
end Libp2pAsm.X64.Woof.TopicEncoding
