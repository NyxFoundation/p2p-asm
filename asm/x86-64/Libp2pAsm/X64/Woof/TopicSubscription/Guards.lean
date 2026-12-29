import Libp2pAsm.X64.Woof.TopicSubscription.Header
import Libp2pAsm.X64.Woof.TopicSubscription.Geometry

namespace Libp2pAsm.X64.Woof.TopicSubscription

open Kraken (WellFormedLayout)
open ProofChunks (Unwritten)

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

def guardRejectIndex (code : Nat) : Nat :=
  if code = 2 then 189 else if code = 1 then 192 else if code = 5 then 195 else 198

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

def GuardPost (s : MachineData) (C : List UInt8) (st : MachineState) : Prop :=
  Unwritten s st.data ∧
    st.pc = (exe).addrOf (if guardStatus C = 0 then 71 else guardRejectIndex (guardStatus C)) ∧
    (guardStatus C = 0 → st.data.regs.rsi.toBitVec = qwordAt C 10 ∧
      st.data.regs.rdx.toBitVec = qwordAt C 10 + qwordAt C 11 ∧
      st.data.regs.r8.toBitVec = qwordAt C 2)

theorem guard_geometry (s : MachineData) (C : List UInt8) (p : BitVec 64)
    (R : Mem 64 → Prop) (hC : C.length = 256) (hdi : s.regs.rdi.toBitVec = p)
    (hm : s.dmem =⋆ Eq (C.At p) ⋆ R) (hax : s.regs.rax.toBitVec = qwordAt C 11)
    (hv : headerWord C = 0#64) (hn : (qwordAt C 11).toNat ≤ 2147483647)
    (ho : 16 ≤ (qwordAt C 13).toNat) (hs : 816 ≤ (qwordAt C 3).toNat) :
    Eventually (step1 exe) (GuardPost s C) ⟨s, (exe).addrOf 39⟩ := by
  refine eventually_weaken _ _ _ _ ?_ (geometry_exec s C p R hC hdi hm hax)
  rintro st ⟨hk, hg⟩
  rcases hg with ⟨hg, hpc⟩ | ⟨hg, hpc, hsi, hdx, h8⟩
  · simpa [GuardPost, guardStatus, hv, Nat.not_lt.mpr hn, Nat.not_lt.mpr ho,
      Nat.not_lt.mpr hs, hg, guardRejectIndex] using And.intro hk hpc
  · simpa [GuardPost, guardStatus, hv, Nat.not_lt.mpr hn, Nat.not_lt.mpr ho,
      Nat.not_lt.mpr hs, hg] using And.intro hk (And.intro hpc (And.intro hsi (And.intro hdx h8)))

theorem guard_scratch_capacity (s : MachineData) (C : List UInt8) (p : BitVec 64)
    (R : Mem 64 → Prop) (hC : C.length = 256) (hdi : s.regs.rdi.toBitVec = p)
    (hm : s.dmem =⋆ Eq (C.At p) ⋆ R) (hax : s.regs.rax.toBitVec = qwordAt C 11)
    (hv : headerWord C = 0#64) (hn : (qwordAt C 11).toNat ≤ 2147483647)
    (ho : 16 ≤ (qwordAt C 13).toNat) :
    Eventually (step1 exe) (GuardPost s C) ⟨s, (exe).addrOf 36⟩ := by
  refine load_step 3 rfl hm (by omega) (by omega)
    (by change s.regs.rdi.toBitVec + 24#64 = p + 24#64; rw [hdi]) ?_
  refine cmp_const_step rfl rfl rfl ?_
  intro f _ hc
  refine jb_step 195 rfl rfl hc ?_ ?_
  · intro h
    change (qwordAt C 3).toNat < 816 at h
    refine Eventually.done _ ?_
    simp only [GuardPost, guardStatus, hv, bne_self_eq_false, Bool.false_eq_true,
      ↓reduceIte, Nat.not_lt.mpr hn, Nat.not_lt.mpr ho, h, guardRejectIndex]
    exact ⟨Unwritten.refl s, rfl, by intro h; cases h⟩
  · intro h
    change ¬ (qwordAt C 3).toNat < 816 at h
    refine eventually_weaken _ _ _ _ ?_ (guard_geometry _ C p R hC hdi hm hax hv hn ho (by omega))
    rintro st ⟨hk, hp, hs⟩
    exact ⟨hk, hp, hs⟩

theorem guard_output_capacity (s : MachineData) (C : List UInt8) (p : BitVec 64)
    (R : Mem 64 → Prop) (hC : C.length = 256) (hdi : s.regs.rdi.toBitVec = p)
    (hm : s.dmem =⋆ Eq (C.At p) ⋆ R) (hax : s.regs.rax.toBitVec = qwordAt C 11)
    (hv : headerWord C = 0#64) (hn : (qwordAt C 11).toNat ≤ 2147483647) :
    Eventually (step1 exe) (GuardPost s C) ⟨s, (exe).addrOf 33⟩ := by
  refine load_step 13 rfl hm (by omega) (by omega)
    (by change s.regs.rdi.toBitVec + 104#64 = p + 104#64; rw [hdi]) ?_
  refine cmp_const_step rfl rfl rfl ?_
  intro f _ hc
  refine jb_step 195 rfl rfl hc ?_ ?_
  · intro h
    change (qwordAt C 13).toNat < 16 at h
    refine Eventually.done _ ?_
    simp only [GuardPost, guardStatus, hv, bne_self_eq_false, Bool.false_eq_true,
      ↓reduceIte, Nat.not_lt.mpr hn, h, guardRejectIndex]
    exact ⟨Unwritten.refl s, rfl, by intro h; cases h⟩
  · intro h
    change ¬ (qwordAt C 13).toNat < 16 at h
    refine eventually_weaken _ _ _ _ ?_ (guard_scratch_capacity _ C p R hC hdi hm hax hv hn (by omega))
    rintro st ⟨hk, hp, hs⟩
    exact ⟨hk, hp, hs⟩

theorem guard_length (s : MachineData) (C : List UInt8) (p : BitVec 64)
    (R : Mem 64 → Prop) (hC : C.length = 256) (hdi : s.regs.rdi.toBitVec = p)
    (hm : s.dmem =⋆ Eq (C.At p) ⋆ R) (hv : headerWord C = 0#64) :
    Eventually (step1 exe) (GuardPost s C) ⟨s, (exe).addrOf 30⟩ := by
  refine load_step 11 rfl hm (by omega) (by omega)
    (by change s.regs.rdi.toBitVec + 88#64 = p + 88#64; rw [hdi]) ?_
  refine cmp_const_step rfl rfl rfl ?_
  intro f hz hc
  refine ja_step 192 rfl rfl hz hc ?_ ?_
  · intro h
    change 2147483647 < (qwordAt C 11).toNat at h
    refine Eventually.done _ ?_
    simp only [GuardPost, guardStatus, hv, bne_self_eq_false, Bool.false_eq_true,
      ↓reduceIte, h, guardRejectIndex]
    exact ⟨Unwritten.refl s, rfl, by intro h; cases h⟩
  · intro h
    change ¬ 2147483647 < (qwordAt C 11).toNat at h
    refine eventually_weaken _ _ _ _ ?_ (guard_output_capacity _ C p R hC hdi hm rfl hv (by omega))
    rintro st ⟨hk, hp, hs⟩
    exact ⟨hk, hp, hs⟩

theorem guard_header (s : MachineData) (C : List UInt8) (p : BitVec 64)
    (R : Mem 64 → Prop) (hC : C.length = 256) (hdi : s.regs.rdi.toBitVec = p)
    (hm : s.dmem =⋆ Eq (C.At p) ⋆ R) (hh : s.regs.r11.toBitVec = headerWord C) :
    Eventually (step1 exe) (GuardPost s C) ⟨s, (exe).addrOf 28⟩ := by
  refine test_step rfl rfl ?_
  intro f hz
  refine jnz_step 189 rfl rfl hz ?_ ?_
  · intro h
    change ¬ s.regs.r11.toBitVec = 0#64 at h
    rw [hh] at h
    refine Eventually.done _ ?_
    simp only [GuardPost, guardStatus, bne_iff_ne.mpr h, ↓reduceIte, guardRejectIndex]
    exact ⟨Unwritten.refl s, rfl, by intro h; cases h⟩
  · intro h
    change s.regs.r11.toBitVec = 0#64 at h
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
end Libp2pAsm.X64.Woof.TopicSubscription
