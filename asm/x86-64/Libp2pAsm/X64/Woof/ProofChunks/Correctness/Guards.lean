import Libp2pAsm.X64.Woof.ProofChunks.Correctness.Header
import Libp2pAsm.X64.Woof.ProofChunks.Correctness.Ranges

namespace Libp2pAsm.X64.Woof.ProofChunks

open Kraken (WellFormedLayout)
open Std.ExtHashMap

def rejectIndex (code : Nat) : Nat :=
  if code = 1 then 75 else if code = 2 then 78 else if code = 4 then 81 else 84

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

def GuardPost (s : MachineData) (C : List UInt8) (st : MachineState) : Prop :=
  Unwritten s st.data ∧
    st.pc = (exe).addrOf (if status C = 0 then 54 else rejectIndex (status C)) ∧
    (status C = 0 → st.data.regs.rsi.toBitVec = qwordAt C 11 ∧
      st.data.regs.rdx.toBitVec = qwordAt C 12)

theorem guard_geometry (s : MachineData) (C : List UInt8) (p : BitVec 64)
    (R : Mem 64 → Prop) (hC : C.length = 256) (hdi : s.regs.rdi.toBitVec = p)
    (hm : s.dmem =⋆ Eq (C.At p) ⋆ R) (hsi : s.regs.rsi.toBitVec = qwordAt C 11)
    (hv : headerWord C = 0#64) (hn : (qwordAt C 11).toNat ≤ 1048576)
    (hcap : 1024 ≤ (qwordAt C 13).toNat) :
    Eventually (step1 exe) (GuardPost s C) ⟨s, (exe).addrOf 38⟩ := by
  refine eventually_weaken _ _ _ _ ?_ (geometry_exec s C p R hC hdi hm hsi)
  rintro st ⟨hkeep, hsi', hgeom⟩
  rcases hgeom with ⟨hg, hpc⟩ | ⟨hg, hpc, hdx⟩
  · simpa [GuardPost, status, hv, Nat.not_lt.mpr hn, Nat.not_lt.mpr hcap,
      hg, rejectIndex] using And.intro hkeep hpc
  · have hl : st.data.regs.rsi.toBitVec = qwordAt C 11 := by rw [hsi']; exact hsi
    simpa [GuardPost, status, hv, Nat.not_lt.mpr hn, Nat.not_lt.mpr hcap,
      hg] using And.intro hkeep (And.intro hpc (And.intro hl hdx))

theorem guard_capacity (s : MachineData) (C : List UInt8) (p : BitVec 64)
    (R : Mem 64 → Prop) (hC : C.length = 256) (hdi : s.regs.rdi.toBitVec = p)
    (hm : s.dmem =⋆ Eq (C.At p) ⋆ R) (hsi : s.regs.rsi.toBitVec = qwordAt C 11)
    (hv : headerWord C = 0#64) (hn : (qwordAt C 11).toNat ≤ 1048576) :
    Eventually (step1 exe) (GuardPost s C) ⟨s, (exe).addrOf 35⟩ := by
  refine load_step 13 rfl hm (by omega) (by omega)
    (by change s.regs.rdi.toBitVec + 104#64 = p + 104#64; rw [hdi]) ?_
  refine cmp_const_step rfl rfl rfl ?_
  intro f _ hc
  refine jb_step 84 rfl rfl hc ?_ ?_
  · intro h
    change (qwordAt C 13).toNat < 1024 at h
    refine Eventually.done _ ?_
    simp only [GuardPost, status, hv, bne_self_eq_false, Bool.false_eq_true,
      ↓reduceIte, Nat.not_lt.mpr hn, h, rejectIndex]
    exact ⟨Unwritten.refl s, rfl, by intro h; cases h⟩
  · intro h
    change ¬ (qwordAt C 13).toNat < 1024 at h
    refine eventually_weaken _ _ _ _ ?_ (guard_geometry _ C p R hC hdi hm hsi hv hn (by omega))
    rintro st ⟨hk, hp, hs⟩
    exact ⟨hk, hp, hs⟩

theorem guard_length (s : MachineData) (C : List UInt8) (p : BitVec 64)
    (R : Mem 64 → Prop) (hC : C.length = 256) (hdi : s.regs.rdi.toBitVec = p)
    (hm : s.dmem =⋆ Eq (C.At p) ⋆ R) (hv : headerWord C = 0#64) :
    Eventually (step1 exe) (GuardPost s C) ⟨s, (exe).addrOf 32⟩ := by
  refine load_step 11 rfl hm (by omega) (by omega)
    (by change s.regs.rdi.toBitVec + 88#64 = p + 88#64; rw [hdi]) ?_
  refine cmp_const_step rfl rfl rfl ?_
  intro f _ hc
  refine jae_step 75 rfl rfl hc ?_ ?_
  · intro h
    change ¬ (qwordAt C 11).toNat < 1048577 at h
    have hn : 1048576 < (qwordAt C 11).toNat := by omega
    refine Eventually.done _ ?_
    simp only [GuardPost, status, hv, bne_self_eq_false, Bool.false_eq_true,
      ↓reduceIte, hn, rejectIndex]
    exact ⟨Unwritten.refl s, rfl, by intro h; cases h⟩
  · intro h
    change (qwordAt C 11).toNat < 1048577 at h
    refine eventually_weaken _ _ _ _ ?_ (guard_capacity _ C p R hC hdi hm rfl hv (by omega))
    rintro st ⟨hk, hp, hs⟩
    exact ⟨hk, hp, hs⟩

theorem guard_header (s : MachineData) (C : List UInt8) (p : BitVec 64)
    (R : Mem 64 → Prop) (hC : C.length = 256) (hdi : s.regs.rdi.toBitVec = p)
    (hm : s.dmem =⋆ Eq (C.At p) ⋆ R) (hh : s.regs.rsi.toBitVec = headerWord C) :
    Eventually (step1 exe) (GuardPost s C) ⟨s, (exe).addrOf 30⟩ := by
  refine test_step rfl rfl ?_
  intro f hz
  refine jnz_step 78 rfl rfl hz ?_ ?_
  · intro h
    change ¬ s.regs.rsi.toBitVec = 0#64 at h
    rw [hh] at h
    refine Eventually.done _ ?_
    simp only [GuardPost, status, bne_iff_ne.mpr h, ↓reduceIte, rejectIndex]
    exact ⟨Unwritten.refl s, rfl, by intro h; cases h⟩
  · intro h
    change s.regs.rsi.toBitVec = 0#64 at h
    rw [hh] at h
    refine eventually_weaken _ _ _ _ ?_ (guard_length _ C p R hC hdi hm h)
    rintro st ⟨hk, hp, hs⟩
    exact ⟨hk, hp, hs⟩

theorem guards_exec (s : MachineData) (C : List UInt8) (p : BitVec 64)
    (R : Mem 64 → Prop) (hC : C.length = 256) (hdi : s.regs.rdi.toBitVec = p)
    (hm : s.dmem =⋆ Eq (C.At p) ⋆ R) :
    Eventually (step1 exe) (GuardPost s C) ⟨s, (exe).addrOf 0⟩ := by
  refine eventually_trans _ _ _ _ (header_read s C p R hC hdi hm) ?_
  rintro _ ⟨f, rfl⟩
  refine eventually_weaken _ _ _ _ ?_ (guard_header _ C p R hC hdi hm rfl)
  rintro st ⟨hk, hp, hs⟩
  exact ⟨hk, hp, hs⟩

end
end Libp2pAsm.X64.Woof.ProofChunks
