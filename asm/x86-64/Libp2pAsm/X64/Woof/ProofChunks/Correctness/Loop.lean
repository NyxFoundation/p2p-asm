import Libp2pAsm.X64.Woof.ProofChunks.Correctness.Model
import Libp2pAsm.X64.Woof.ProofChunks.Correctness.Turn

namespace Libp2pAsm.X64.Woof.ProofChunks

open Kraken (WellFormedLayout)
open Std.ExtHashMap

def Kept (s t : MachineData) : Prop :=
  Kraken.X64.SysV.SavedRegs s t ∧ t.regs.rsp = s.regs.rsp ∧ t.df = s.df ∧ t.regs.rdi = s.regs.rdi

theorem chosen_span (s : MachineData) (n j : Nat) (hn : n ≤ 1048576)
    (hsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 n)
    (h8 : s.regs.r8.toBitVec = BitVec.ofNat 64 (Libp2pAsm.Woof.chunkSize n))
    (h9 : s.regs.r9.toBitVec = BitVec.ofNat 64 (span n j).offset) :
    chosen s = BitVec.ofNat 64 (span n j).length := by
  have ho : (span n j).offset ≤ n := by simp only [span]; omega
  have hs : Libp2pAsm.Woof.chunkSize n ≤ 16384 := by
    simp only [Libp2pAsm.Woof.chunkSize, Libp2pAsm.Woof.TOTAL_PROOF_CHUNKS]; omega
  have hr : n - (span n j).offset < 2 ^ 64 := by omega
  have hw : Libp2pAsm.Woof.chunkSize n < 2 ^ 64 := by omega
  rw [chosen, hsi, h8, h9, BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) ho]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hw]
  change (if n - (span n j).offset < Libp2pAsm.Woof.chunkSize n then _ else _) =
    BitVec.ofNat 64 (min (Libp2pAsm.Woof.chunkSize n) (n - (span n j).offset))
  split
  · rename_i h
    rw [Nat.min_eq_right (by omega)]
  · rename_i h
    rw [Nat.min_eq_left (by omega)]

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

structure LoopInv (initial : MachineData) (W : List UInt8) (q : BitVec 64)
    (R : Mem 64 → Prop) (n j : Nat) (s : MachineData) : Prop where
  kept : Kept initial s
  length : s.regs.rsi.toBitVec = BitVec.ofNat 64 n
  width : s.regs.r8.toBitVec = BitVec.ofNat 64 (Libp2pAsm.Woof.chunkSize n)
  offset : s.regs.r9.toBitVec = BitVec.ofNat 64 (span n j).offset
  output : s.regs.rdx.toBitVec = q + BitVec.ofNat 64 (16 * j)
  count : s.regs.rcx.toBitVec = BitVec.ofNat 64 (64 - j)
  memory : s.dmem =⋆ Eq ((outputPrefix W n j).At q) ⋆ R

omit [WellFormedLayout program] in
theorem advance_kept (s t : MachineData) (f1 f2 : StatusFlags) (m : Mem 64)
    (h : Kept s t) : Kept s (advanced (selected t f1) f2 m) := h

omit [WellFormedLayout program] in
theorem advance_inv (initial s : MachineData) (W : List UInt8) (q : BitVec 64)
    (R : Mem 64 → Prop) (n j : Nat) (hn : n ≤ 1048576) (hj : j < 64)
    (h : LoopInv initial W q R n j s) (f1 f2 : StatusFlags) (m : Mem 64)
    (hm : m =⋆ Eq ((written (outputPrefix W n j) j s.regs.r9.toBitVec (chosen s)).At q) ⋆ R) :
    LoopInv initial W q R n (j + 1) (advanced (selected s f1) f2 m) := by
  have hchosen := chosen_span s n j hn h.length h.width h.offset
  refine ⟨advance_kept _ _ _ _ _ h.kept, h.length, h.width, ?_, ?_, ?_, ?_⟩
  · change s.regs.r9.toBitVec + chosen s = _
    rw [h.offset, hchosen, ← BitVec.ofNat_add, span_next]
  · change s.regs.rdx.toBitVec + 16#64 = _
    rw [h.output, BitVec.add_assoc, ← BitVec.ofNat_add,
      show 16 * j + 16 = 16 * (j + 1) by omega]
  · change s.regs.rcx.toBitVec - 1#64 = _
    rw [h.count, BitVec.ofNat_sub_ofNat_of_le _ _ (by decide) (by omega),
      show 64 - j - 1 = 64 - (j + 1) by omega]
  · simpa only [advanced, written, h.offset, hchosen, outputPrefix, putSpan] using hm

theorem loop_turn (initial s : MachineData) (W : List UInt8) (q : BitVec 64)
    (R : Mem 64 → Prop) (n j : Nat) (hn : n ≤ 1048576) (hj : j < 64)
    (hW : W.length = 1024) (h : LoopInv initial W q R n j s) :
    Eventually (step1 exe)
      (fun st => LoopInv initial W q R n (j + 1) st.data ∧
        st.pc = if j + 1 = 64 then (exe).addrOf 72 else (exe).addrOf 59)
      ⟨s, (exe).addrOf 59⟩ := by
  refine eventually_trans _ _ _ _ (select_length s) ?_
  rintro _ ⟨f1, rfl⟩
  refine eventually_weaken _ _ _ _ ?_
    (write_turn (selected s f1) (outputPrefix W n j) q R j hj
      (outputPrefix_length hW n j (by omega)) h.output h.memory)
  rintro ⟨st, pc⟩ ⟨f2, m, hst, hm, hpc⟩
  dsimp only at hst hpc
  subst st
  refine ⟨advance_inv initial s W q R n j hn hj h f1 f2 m hm, ?_⟩
  have hz : (selected s f1).regs.rcx.toBitVec - 1#64 = 0#64 ↔ j + 1 = 64 := by
    change s.regs.rcx.toBitVec - 1#64 = 0#64 ↔ _
    rw [h.count]
    bv_omega
  simpa only [hz] using hpc

/-- Induction on the remaining count proves that every permitted loop execution terminates. -/
theorem finish_loop (initial : MachineData) (W : List UInt8) (q : BitVec 64)
    (R : Mem 64 → Prop) (n : Nat) (hn : n ≤ 1048576) (hW : W.length = 1024)
    (remaining : Nat) (hr : remaining ≤ 64) (s : MachineData)
    (h : LoopInv initial W q R n (64 - remaining) s) :
    Eventually (step1 exe)
      (fun st => LoopInv initial W q R n 64 st.data ∧ st.pc = (exe).addrOf 72)
      ⟨s, if remaining = 0 then (exe).addrOf 72 else (exe).addrOf 59⟩ := by
  induction remaining generalizing s with
  | zero => exact Eventually.done _ ⟨h, rfl⟩
  | succ remaining ih =>
    have hj : 64 - (remaining + 1) < 64 := by omega
    have hnext : 64 - (remaining + 1) + 1 = 64 - remaining := by omega
    have hz : 64 - remaining = 64 ↔ remaining = 0 := by omega
    refine eventually_trans _ _ _ _
      (loop_turn initial s W q R n (64 - (remaining + 1)) hn hj hW h) ?_
    rintro ⟨st, pc⟩ ⟨hinv, hpc⟩
    dsimp only at hinv hpc
    rw [hnext] at hinv hpc
    simp only [hpc, hz]
    exact ih (by omega) st hinv

end
end Libp2pAsm.X64.Woof.ProofChunks
