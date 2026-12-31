import Libp2pAsm.X64.Woof.ProofChunks.Correctness.Model
import Libp2pAsm.X64.Common.Machine.Arithmetic

namespace Libp2pAsm.X64.Woof.ProofChunks

open Kraken (WellFormedLayout)
open Std.ExtHashMap

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

theorem header_read (s : MachineData) (C : List UInt8) (p : BitVec 64) (R : Mem 64 → Prop)
    (hC : C.length = 256) (hdi : s.regs.rdi.toBitVec = p)
    (hm : s.dmem =⋆ Eq (C.At p) ⋆ R) :
    Eventually (step1 exe)
      (fun st => ∃ f, st = ⟨{ s with
        regs := { s.regs with rsi := ⟨headerWord C⟩ }
        status := f }, (exe).addrOf 30⟩)
      ⟨s, (exe).addrOf 0⟩ := by
  refine label_step rfl ?_
  refine load_step 0 rfl hm (by omega) (by omega) (by change s.regs.rdi.toBitVec + 0#64 = p + 0#64; rw [hdi]) ?_
  refine xor_const_step rfl ?_
  intro f
  refine or_mem_step 1 rfl hm (by omega) (by omega) (by simpa only [Reg64s.get64, Reg64s.set64, Int64.toBitVec_ofNat'] using congrArg (· + 8#64) hdi) ?_; intro f; dsimp only [stateOf, Reg64s.get64, Reg64s.set64]
  refine or_mem_step 2 rfl hm (by omega) (by omega) (by simpa only [Reg64s.get64, Reg64s.set64, Int64.toBitVec_ofNat'] using congrArg (· + 16#64) hdi) ?_; intro f; dsimp only [stateOf, Reg64s.get64, Reg64s.set64]
  refine or_mem_step 3 rfl hm (by omega) (by omega) (by simpa only [Reg64s.get64, Reg64s.set64, Int64.toBitVec_ofNat'] using congrArg (· + 24#64) hdi) ?_; intro f; dsimp only [stateOf, Reg64s.get64, Reg64s.set64]
  refine or_mem_step 4 rfl hm (by omega) (by omega) (by simpa only [Reg64s.get64, Reg64s.set64, Int64.toBitVec_ofNat'] using congrArg (· + 32#64) hdi) ?_; intro f; dsimp only [stateOf, Reg64s.get64, Reg64s.set64]
  refine or_mem_step 5 rfl hm (by omega) (by omega) (by simpa only [Reg64s.get64, Reg64s.set64, Int64.toBitVec_ofNat'] using congrArg (· + 40#64) hdi) ?_; intro f; dsimp only [stateOf, Reg64s.get64, Reg64s.set64]
  refine or_mem_step 6 rfl hm (by omega) (by omega) (by simpa only [Reg64s.get64, Reg64s.set64, Int64.toBitVec_ofNat'] using congrArg (· + 48#64) hdi) ?_; intro f; dsimp only [stateOf, Reg64s.get64, Reg64s.set64]
  refine or_mem_step 7 rfl hm (by omega) (by omega) (by simpa only [Reg64s.get64, Reg64s.set64, Int64.toBitVec_ofNat'] using congrArg (· + 56#64) hdi) ?_; intro f; dsimp only [stateOf, Reg64s.get64, Reg64s.set64]
  refine or_mem_step 8 rfl hm (by omega) (by omega) (by simpa only [Reg64s.get64, Reg64s.set64, Int64.toBitVec_ofNat'] using congrArg (· + 64#64) hdi) ?_; intro f; dsimp only [stateOf, Reg64s.get64, Reg64s.set64]
  refine or_mem_step 9 rfl hm (by omega) (by omega) (by simpa only [Reg64s.get64, Reg64s.set64, Int64.toBitVec_ofNat'] using congrArg (· + 72#64) hdi) ?_; intro f; dsimp only [stateOf, Reg64s.get64, Reg64s.set64]
  refine or_mem_step 14 rfl hm (by omega) (by omega) (by simpa only [Reg64s.get64, Reg64s.set64, Int64.toBitVec_ofNat'] using congrArg (· + 112#64) hdi) ?_; intro f; dsimp only [stateOf, Reg64s.get64, Reg64s.set64]
  refine or_mem_step 15 rfl hm (by omega) (by omega) (by simpa only [Reg64s.get64, Reg64s.set64, Int64.toBitVec_ofNat'] using congrArg (· + 120#64) hdi) ?_; intro f; dsimp only [stateOf, Reg64s.get64, Reg64s.set64]
  refine or_mem_step 16 rfl hm (by omega) (by omega) (by simpa only [Reg64s.get64, Reg64s.set64, Int64.toBitVec_ofNat'] using congrArg (· + 128#64) hdi) ?_; intro f; dsimp only [stateOf, Reg64s.get64, Reg64s.set64]
  refine or_mem_step 17 rfl hm (by omega) (by omega) (by simpa only [Reg64s.get64, Reg64s.set64, Int64.toBitVec_ofNat'] using congrArg (· + 136#64) hdi) ?_; intro f; dsimp only [stateOf, Reg64s.get64, Reg64s.set64]
  refine or_mem_step 18 rfl hm (by omega) (by omega) (by simpa only [Reg64s.get64, Reg64s.set64, Int64.toBitVec_ofNat'] using congrArg (· + 144#64) hdi) ?_; intro f; dsimp only [stateOf, Reg64s.get64, Reg64s.set64]
  refine or_mem_step 19 rfl hm (by omega) (by omega) (by simpa only [Reg64s.get64, Reg64s.set64, Int64.toBitVec_ofNat'] using congrArg (· + 152#64) hdi) ?_; intro f; dsimp only [stateOf, Reg64s.get64, Reg64s.set64]
  refine or_mem_step 20 rfl hm (by omega) (by omega) (by simpa only [Reg64s.get64, Reg64s.set64, Int64.toBitVec_ofNat'] using congrArg (· + 160#64) hdi) ?_; intro f; dsimp only [stateOf, Reg64s.get64, Reg64s.set64]
  refine or_mem_step 21 rfl hm (by omega) (by omega) (by simpa only [Reg64s.get64, Reg64s.set64, Int64.toBitVec_ofNat'] using congrArg (· + 168#64) hdi) ?_; intro f; dsimp only [stateOf, Reg64s.get64, Reg64s.set64]
  refine or_mem_step 22 rfl hm (by omega) (by omega) (by simpa only [Reg64s.get64, Reg64s.set64, Int64.toBitVec_ofNat'] using congrArg (· + 176#64) hdi) ?_; intro f; dsimp only [stateOf, Reg64s.get64, Reg64s.set64]
  refine or_mem_step 23 rfl hm (by omega) (by omega) (by simpa only [Reg64s.get64, Reg64s.set64, Int64.toBitVec_ofNat'] using congrArg (· + 184#64) hdi) ?_; intro f; dsimp only [stateOf, Reg64s.get64, Reg64s.set64]
  refine or_mem_step 24 rfl hm (by omega) (by omega) (by simpa only [Reg64s.get64, Reg64s.set64, Int64.toBitVec_ofNat'] using congrArg (· + 192#64) hdi) ?_; intro f; dsimp only [stateOf, Reg64s.get64, Reg64s.set64]
  refine or_mem_step 25 rfl hm (by omega) (by omega) (by simpa only [Reg64s.get64, Reg64s.set64, Int64.toBitVec_ofNat'] using congrArg (· + 200#64) hdi) ?_; intro f; dsimp only [stateOf, Reg64s.get64, Reg64s.set64]
  refine or_mem_step 26 rfl hm (by omega) (by omega) (by simpa only [Reg64s.get64, Reg64s.set64, Int64.toBitVec_ofNat'] using congrArg (· + 208#64) hdi) ?_; intro f; dsimp only [stateOf, Reg64s.get64, Reg64s.set64]
  refine or_mem_step 27 rfl hm (by omega) (by omega) (by simpa only [Reg64s.get64, Reg64s.set64, Int64.toBitVec_ofNat'] using congrArg (· + 216#64) hdi) ?_; intro f; dsimp only [stateOf, Reg64s.get64, Reg64s.set64]
  refine or_mem_step 28 rfl hm (by omega) (by omega) (by simpa only [Reg64s.get64, Reg64s.set64, Int64.toBitVec_ofNat'] using congrArg (· + 224#64) hdi) ?_; intro f; dsimp only [stateOf, Reg64s.get64, Reg64s.set64]
  refine or_mem_step 29 rfl hm (by omega) (by omega) (by simpa only [Reg64s.get64, Reg64s.set64, Int64.toBitVec_ofNat'] using congrArg (· + 232#64) hdi) ?_; intro f; dsimp only [stateOf, Reg64s.get64, Reg64s.set64]
  refine or_mem_step 30 rfl hm (by omega) (by omega) (by simpa only [Reg64s.get64, Reg64s.set64, Int64.toBitVec_ofNat'] using congrArg (· + 240#64) hdi) ?_; intro f; dsimp only [stateOf, Reg64s.get64, Reg64s.set64]
  refine or_mem_step 31 rfl hm (by omega) (by omega) (by simpa only [Reg64s.get64, Reg64s.set64, Int64.toBitVec_ofNat'] using congrArg (· + 248#64) hdi) ?_; intro f; dsimp only [stateOf, Reg64s.get64, Reg64s.set64]
  exact Eventually.done _ ⟨f, rfl⟩

end
end Libp2pAsm.X64.Woof.ProofChunks
