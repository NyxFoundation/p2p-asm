import Libp2pAsm.X64.Woof.ProofChunks.Correctness.Initialize
import Libp2pAsm.X64.Woof.ProofChunks.Correctness.Epilogue

namespace Libp2pAsm.X64.Woof.ProofChunks

open Kraken (WellFormedLayout)
open Std.ExtHashMap

theorem Kept.trans {s t u : MachineData} (h : Kept s t) (h' : Kept t u) : Kept s u :=
  (Unwritten.trans (s := s) (t := { t with dmem := s.dmem })
    (u := { u with dmem := s.dmem }) ⟨h, rfl⟩ ⟨h', rfl⟩).1

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

def BodyPost (s : MachineData) (W : List UInt8) (q : BitVec 64)
    (R : Mem 64 → Prop) (n : Nat) (st : MachineState) : Prop :=
  Kept s st.data ∧ (st.data.dmem =⋆ Eq ((outputPrefix W n 64).At q) ⋆ R) ∧
    st.pc = (exe).addrOf 89 ∧ st.data.regs.rax.toBitVec = 0#64 ∧
    st.data.regs.rcx.toBitVec = 64#64 ∧
    st.data.regs.r8.toBitVec = BitVec.ofNat 64 (Libp2pAsm.Woof.chunkSize n)

theorem body_exec (s : MachineData) (W : List UInt8) (q : BitVec 64)
    (R : Mem 64 → Prop) (n : Nat) (hn : n ≤ 1048576) (hW : W.length = 1024)
    (hsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 n) (hdx : s.regs.rdx.toBitVec = q)
    (hm : s.dmem =⋆ Eq (W.At q) ⋆ R) :
    Eventually (step1 exe) (BodyPost s W q R n) ⟨s, (exe).addrOf 54⟩ := by
  refine eventually_trans _ _ _ _ (initialize_exec s W q R n hn hsi hdx hm) ?_
  rintro ⟨t, pc⟩ ⟨hi, rfl⟩
  refine eventually_trans _ _ _ _ (finish_loop s W q R n hn hW 64 (by decide) t hi) ?_
  rintro ⟨u, pc⟩ ⟨hf, rfl⟩
  refine eventually_weaken _ _ _ _ ?_ (success_epilogue u)
  rintro st ⟨hk, hp, ha, hc, hw⟩
  refine ⟨hf.kept.trans hk.1, ?_, hp, ha, hc, hw.trans hf.width⟩
  rw [hk.2]
  exact hf.memory

end
end Libp2pAsm.X64.Woof.ProofChunks
