module

public import Libp2pAsm.X64.Woof.ProofChunks.Program
public import Libp2pAsm.X64.Common.Machine.Arithmetic
public import Kraken.X64.SysV

@[expose] public section

namespace Libp2pAsm.X64.Woof.ProofChunks

open Kraken (WellFormedLayout)
open Std.ExtHashMap

set_option maxRecDepth 100000

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

def chosen (s : MachineData) : BitVec 64 :=
  let remaining := s.regs.rsi.toBitVec - s.regs.r9.toBitVec
  if remaining.toNat < s.regs.r8.toBitVec.toNat then remaining else s.regs.r8.toBitVec

def selected (s : MachineData) (f : StatusFlags) : MachineData :=
  { s with regs := { s.regs with rax := ⟨chosen s⟩ }, status := f }

/-- The first part of the loop selects the shorter of the remainder and the chunk width. -/
theorem select_length (s : MachineData) :
    Eventually (step1 exe)
      (fun st => ∃ f, st = ⟨selected s f, (exe).addrOf 65⟩)
      ⟨s, (exe).addrOf 59⟩ := by
  refine label_step rfl ?_
  refine move_step rfl rfl ?_
  refine sub_step rfl rfl ?_
  intro f1
  refine cmp_step rfl rfl rfl ?_
  intro f2 _ hc
  refine jb_step 65 rfl rfl hc ?_ ?_
  · intro h
    refine Eventually.done _ ⟨f2, ?_⟩
    simp only [Reg64s.get64, Reg64s.set64] at h
    simp only [selected, chosen, h, ↓reduceIte, stateOf, Reg64s.set64, Reg64s.get64]
  · intro h
    refine move_step rfl rfl ?_
    refine Eventually.done _ ⟨f2, ?_⟩
    simp only [Reg64s.get64, Reg64s.set64] at h
    simp only [selected, chosen, h, ↓reduceIte, stateOf, Reg64s.set64, Reg64s.get64]

def written (W : List UInt8) (j : Nat) (offset length : BitVec 64) : List UInt8 :=
  setQword (setQword W (2 * j) offset) (2 * j + 1) length

def advanced (s : MachineData) (f : StatusFlags) (m : Mem 64) : MachineData :=
  { s with
    regs := { s.regs with
      rdx := s.regs.rdx + 16
      r9 := s.regs.r9 + s.regs.rax
      rcx := s.regs.rcx - 1 }
    status := f
    dmem := m }

/-- One pair is written; the remaining counter decides whether the loop repeats. -/
theorem write_turn (s : MachineData) (W : List UInt8) (q : BitVec 64) (R : Mem 64 → Prop)
    (j : Nat) (hj : j < 64) (hW : W.length = 1024)
    (hdx : s.regs.rdx.toBitVec = q + BitVec.ofNat 64 (16 * j))
    (hm : s.dmem =⋆ Eq (W.At q) ⋆ R) :
    Eventually (step1 exe)
      (fun st => ∃ f m,
        st.data = advanced s f m ∧
        (m =⋆ Eq ((written W j s.regs.r9.toBitVec s.regs.rax.toBitVec).At q) ⋆ R) ∧
        st.pc = if s.regs.rcx.toBitVec - 1#64 = 0#64 then (exe).addrOf 72 else (exe).addrOf 59)
      ⟨s, (exe).addrOf 65⟩ := by
  have hfirst : 8 * (2 * j) + 8 ≤ W.length := by omega
  have hsecond : 8 * (2 * j + 1) + 8 ≤ (setQword W (2 * j) s.regs.r9.toBitVec).length := by
    rw [length_setQword _ hfirst]; omega
  refine label_step rfl ?_
  refine store_step (2 * j) rfl hm hfirst (by omega) ?_ rfl ?_
  · change s.regs.rdx.toBitVec + 0#64 = q + BitVec.ofNat 64 (8 * (2 * j))
    rw [BitVec.add_zero, hdx, show 16 * j = 8 * (2 * j) by omega]
  intro m1 hm1
  refine store_step (2 * j + 1) rfl hm1 hsecond ?_ ?_ rfl ?_
  · rw [length_setQword _ hfirst]; omega
  · change s.regs.rdx.toBitVec + BitVec.ofNat 64 8 = q + BitVec.ofNat 64 (8 * (2 * j + 1))
    rw [hdx, BitVec.add_assoc, ← BitVec.ofNat_add,
      show 16 * j + 8 = 8 * (2 * j + 1) by omega]
  intro m2 hm2
  refine add_step rfl rfl ?_
  intro f1
  refine add_const_step rfl rfl ?_
  intro f2
  refine dec_step rfl rfl ?_
  intro f3 hz
  refine jnz_step 59 rfl rfl hz ?_ ?_
  · intro h
    refine Eventually.done _ ⟨f3, m2, ?_, hm2, ?_⟩
    · rfl
    · simp only [Reg64s.get64, Reg64s.set64] at h
      rw [ite_eq_right h]
  · intro h
    refine Eventually.done _ ⟨f3, m2, ?_, hm2, ?_⟩
    · rfl
    · simp only [Reg64s.get64, Reg64s.set64] at h
      rw [ite_eq_left h]

end
end Libp2pAsm.X64.Woof.ProofChunks
