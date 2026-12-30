import Libp2pAsm.X64.Woof.TopicEncoding.Capacity
import Libp2pAsm.X64.Woof.TopicEncoding.Header

namespace Libp2pAsm.X64.Woof.TopicEncoding
open Kraken (WellFormedLayout)
open Std.ExtHashMap
open ProofChunks (Unwritten)
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem counted_size (v : BitVec 64) :
    v + 2#64 + BitVec.ofNat 64 (varintSize v.toNat-1) = BitVec.ofNat 64 (encodedSize v.toNat) := by
  calc _ = BitVec.ofNat 64 (v.toNat+2+(varintSize v.toNat-1)) := by
         rw [BitVec.ofNat_add, BitVec.ofNat_add]; simp
       _ = _ := by
         congr 1
         have := varintSize_positive v.toNat
         unfold encodedSize
         omega

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

theorem guard_count (s : MachineData) (C : List UInt8) (p : BitVec 64)
    (R : Mem 64 → Prop) (hC : C.length = 256) (hdi : s.regs.rdi.toBitVec = p)
    (hm : s.dmem =⋆ Eq (C.At p) ⋆ R) (hsi : s.regs.rsi.toBitVec = qwordAt C 11)
    (hv : headerWord C = 0#64) (hn : (qwordAt C 11).toNat ≤ 2147483641) :
    Eventually (step1 exe) (GuardPost s C) ⟨s, (exe).addrOf 35⟩ := by
  refine lea_step rfl rfl ?_
  refine move_step rfl hsi ?_
  refine eventually_trans _ _ _ _ (count_exec (qwordAt C 11).toNat _
    (qwordAt C 11).isLt (by simp [Reg64s.set64])) ?_
  rintro ⟨t, pc⟩ ⟨hk, hp, hs, h8⟩
  dsimp only at hp
  subst pc
  have hs' : t.regs.rsi.toBitVec = qwordAt C 11 := by rw [hs]; exact hsi
  have h8' : t.regs.r8.toBitVec = BitVec.ofNat 64 (encodedSize (qwordAt C 11).toNat) := by
    rw [h8]
    change s.regs.rsi.toBitVec + 2#64 + BitVec.ofNat 64 (varintSize (qwordAt C 11).toNat-1) = _
    rw [hsi, counted_size]
  have hdi' : t.regs.rdi.toBitVec = p := by rw [hk.1.2.2.2]; exact hdi
  have hm' : t.dmem =⋆ Eq (C.At p) ⋆ R := by rw [hk.2]; exact hm
  refine eventually_weaken _ _ _ _ ?_ (guard_capacity t C p R hC hdi' hm' hs' h8' hv hn)
  rintro st ⟨hk', hp', ho⟩
  exact ⟨hk.trans hk', hp', ho⟩

theorem guard_length (s : MachineData) (C : List UInt8) (p : BitVec 64)
    (R : Mem 64 → Prop) (hC : C.length = 256) (hdi : s.regs.rdi.toBitVec = p)
    (hm : s.dmem =⋆ Eq (C.At p) ⋆ R) (hv : headerWord C = 0#64) :
    Eventually (step1 exe) (GuardPost s C) ⟨s, (exe).addrOf 32⟩ := by
  refine load_step 11 rfl hm (by omega) (by omega)
    (by change s.regs.rdi.toBitVec+88#64 = p+88#64; rw [hdi]) ?_
  refine cmp_const_step rfl rfl rfl ?_; intro f hz hc
  refine ja_step 95 rfl rfl hz hc ?_ ?_
  · intro h
    change 2147483641 < (qwordAt C 11).toNat at h
    refine Eventually.done _ ?_
    simp only [GuardPost, status, hv, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, h, rejectIndex]
    exact ⟨Unwritten.refl s, rfl, by intro h; cases h⟩
  · intro h
    change ¬ 2147483641 < (qwordAt C 11).toNat at h
    refine eventually_weaken _ _ _ _ ?_ (guard_count _ C p R hC hdi hm rfl hv (by omega))
    rintro st ⟨hk, hp, ho⟩
    exact ⟨hk, hp, ho⟩

theorem guard_header (s : MachineData) (C : List UInt8) (p : BitVec 64)
    (R : Mem 64 → Prop) (hC : C.length = 256) (hdi : s.regs.rdi.toBitVec = p)
    (hm : s.dmem =⋆ Eq (C.At p) ⋆ R) (hh : s.regs.rsi.toBitVec = headerWord C) :
    Eventually (step1 exe) (GuardPost s C) ⟨s, (exe).addrOf 30⟩ := by
  refine test_step rfl rfl ?_; intro f hz
  refine jnz_step 92 rfl rfl hz ?_ ?_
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
    rintro st ⟨hk, hp, ho⟩
    exact ⟨hk, hp, ho⟩

theorem guards_exec (s : MachineData) (C : List UInt8) (p : BitVec 64)
    (R : Mem 64 → Prop) (hC : C.length = 256) (hdi : s.regs.rdi.toBitVec = p)
    (hm : s.dmem =⋆ Eq (C.At p) ⋆ R) :
    Eventually (step1 exe) (GuardPost s C) ⟨s, (exe).addrOf 0⟩ := by
  refine eventually_trans _ _ _ _ (header_read s C p R hC hdi hm) ?_
  rintro _ ⟨f, rfl⟩
  refine eventually_weaken _ _ _ _ ?_ (guard_header _ C p R hC hdi hm rfl)
  rintro st ⟨hk, hp, ho⟩
  exact ⟨hk, hp, ho⟩

end
end Libp2pAsm.X64.Woof.TopicEncoding
