import Libp2pAsm.X64.Woof.ProofChunks.Correctness.Loop

namespace Libp2pAsm.X64.Woof.ProofChunks

open Kraken (WellFormedLayout)
open Std.ExtHashMap

set_option maxHeartbeats 2000000

theorem width_shift (n : Nat) (hn : n ≤ 1048576) :
    (BitVec.ofNat 64 n + 63#64) >>> 6 =
      BitVec.ofNat 64 (Libp2pAsm.Woof.chunkSize n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_ofNat,
    Libp2pAsm.Woof.chunkSize, Libp2pAsm.Woof.TOTAL_PROOF_CHUNKS]
  omega

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

theorem initialize_exec (s : MachineData) (W : List UInt8) (q : BitVec 64)
    (R : Mem 64 → Prop) (n : Nat) (hn : n ≤ 1048576)
    (hsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 n) (hdx : s.regs.rdx.toBitVec = q)
    (hm : s.dmem =⋆ Eq (W.At q) ⋆ R) :
    Eventually (step1 exe)
      (fun st => LoopInv s W q R n 0 st.data ∧ st.pc = (exe).addrOf 59)
      ⟨s, (exe).addrOf 54⟩ := by
  refine label_step rfl ?_
  refine lea_step rfl rfl ?_
  refine shr6_step rfl ?_
  intro f
  refine const_step rfl rfl ?_
  refine const_step rfl rfl ?_
  dsimp only [stateOf, Reg64s.get64, Reg64s.set64]
  refine Eventually.done _ ⟨?_, rfl⟩
  refine ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, hsi, ?_, ?_, ?_, rfl, hm⟩
  · change (s.regs.rsi.toBitVec + 63#64) >>> 6 = _
    rw [hsi, width_shift n hn]
  · simp only [span, Nat.zero_mul, Nat.min_eq_left (Nat.zero_le n)]
    rfl
  · simpa using hdx

end
end Libp2pAsm.X64.Woof.ProofChunks
