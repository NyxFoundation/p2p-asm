import Libp2pAsm.X64.Woof.ObjectEncoding.Capacity
import Libp2pAsm.X64.Woof.ObjectEncoding.SizeFlow
import Libp2pAsm.X64.Woof.ObjectEncoding.Header

namespace Libp2pAsm.X64.Woof.ObjectEncoding
open Kraken (WellFormedLayout)
open Std.ExtHashMap
open ProofChunks (Unwritten)
set_option maxRecDepth 100000
set_option maxHeartbeats 400000

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

theorem guard_count (s : MachineData) (C : List UInt8) (p : BitVec 64)
    (R : Mem 64 → Prop) (hC : C.length = 256) (hdi : s.regs.rdi.toBitVec = p)
    (hm : s.dmem =⋆ Eq (C.At p) ⋆ R) (hv : headerWord C = 0#64)
    (hmask : (qwordAt C 16).toNat ≤ 3) (h8 : s.regs.r8.toBitVec = 0#64) :
    Eventually (step1 exe) (GuardPost s C) ⟨s, (exe).addrOf 31⟩ := by
  refine eventually_trans _ _ _ _ (size_object s C p R hC hdi h8 hm) ?_
  rintro ⟨t, pc⟩ ⟨hk, ho⟩
  dsimp only at hk ho
  cases hr : countObject C with
  | none =>
    simp only [hr] at ho
    have hl := countObject_none hr
    have hz : status C = 1 := by simp [status, hv, Nat.not_lt.mpr hmask, hl]
    exact Eventually.done _ ⟨hk, by simpa [hz, rejectIndex] using ho, by simp [hz]⟩
  | some n =>
    obtain ⟨hn, hs⟩ := countObject_some hr
    simp only [hr] at ho
    obtain ⟨hpc, h8'⟩ := ho
    subst pc
    have hdi' : t.regs.rdi.toBitVec = p := by rw [hk.1.2.2.2]; exact hdi
    have hm' : t.dmem =⋆ Eq (C.At p) ⋆ R := by rw [hk.2]; exact hm
    refine eventually_weaken _ _ _ _ ?_ (guard_capacity t C p R hC hdi' hm' hv hmask
      (by rwa [← hn]) (by rwa [← hn]))
    rintro st ⟨hk', hp', hd⟩; exact ⟨hk.trans hk', hp', hd⟩

theorem guard_mask (s : MachineData) (C : List UInt8) (p : BitVec 64)
    (R : Mem 64 → Prop) (hC : C.length = 256) (hdi : s.regs.rdi.toBitVec = p)
    (hm : s.dmem =⋆ Eq (C.At p) ⋆ R) (hv : headerWord C = 0#64) :
    Eventually (step1 exe) (GuardPost s C) ⟨s, (exe).addrOf 27⟩ := by
  refine load_step 16 rfl hm (by omega) (by omega)
    (by change s.regs.rdi.toBitVec+128#64 = p+128#64; rw [hdi]) ?_
  refine cmp_const_step rfl rfl rfl ?_; intro f hz hc
  refine ja_step 177 rfl rfl hz hc ?_ ?_
  · intro h
    have hmask : 3 < (qwordAt C 16).toNat := h
    have hz : status C = 2 := by simp [status, hmask]
    exact Eventually.done _ ⟨Unwritten.refl s, by simp [hz, rejectIndex], by simp [hz]⟩
  · intro h
    have hmask : (qwordAt C 16).toNat ≤ 3 := by change ¬ 3 < (qwordAt C 16).toNat at h; omega
    refine const_step rfl rfl ?_
    refine eventually_weaken _ _ _ _ ?_ (guard_count _ C p R hC hdi hm hv hmask rfl)
    rintro st ⟨hk, hp, hd⟩; exact ⟨hk, hp, hd⟩

theorem guard_header (s : MachineData) (C : List UInt8) (p : BitVec 64)
    (R : Mem 64 → Prop) (hC : C.length = 256) (hdi : s.regs.rdi.toBitVec = p)
    (hm : s.dmem =⋆ Eq (C.At p) ⋆ R) (hh : s.regs.rsi.toBitVec = headerWord C) :
    Eventually (step1 exe) (GuardPost s C) ⟨s, (exe).addrOf 25⟩ := by
  refine test_step rfl hh ?_; intro f hz
  refine jnz_step 177 rfl rfl hz ?_ ?_
  · intro h
    have hz : status C = 2 := by simp [status, h]
    exact Eventually.done _ ⟨Unwritten.refl s, by simp [hz, rejectIndex], by simp [hz]⟩
  · intro h
    refine eventually_weaken _ _ _ _ ?_ (guard_mask _ C p R hC hdi hm h)
    rintro st ⟨hk, hp, hd⟩; exact ⟨hk, hp, hd⟩

theorem guards_exec (s : MachineData) (C : List UInt8) (p : BitVec 64)
    (R : Mem 64 → Prop) (hC : C.length = 256) (hdi : s.regs.rdi.toBitVec = p)
    (hm : s.dmem =⋆ Eq (C.At p) ⋆ R) :
    Eventually (step1 exe) (GuardPost s C) ⟨s, (exe).addrOf 0⟩ := by
  refine eventually_trans _ _ _ _ (header_read s C p R hC hdi hm) ?_
  rintro _ ⟨f, rfl⟩
  refine eventually_weaken _ _ _ _ ?_ (guard_header _ C p R hC hdi hm rfl)
  rintro st ⟨hk, hp, hd⟩; exact ⟨hk, hp, hd⟩

end
end Libp2pAsm.X64.Woof.ObjectEncoding
