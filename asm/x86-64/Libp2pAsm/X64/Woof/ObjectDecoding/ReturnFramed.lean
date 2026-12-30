import Libp2pAsm.X64.Woof.ObjectDecoding.ResultModel
import Libp2pAsm.X64.Woof.ObjectDecoding.Core

namespace Libp2pAsm.X64.Woof.ObjectDecoding

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV
open Std.ExtHashMap
open Libp2pAsm.Waggle.Objects (Projection)

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

def ReturnedFrame (input : Input) (R : Mem 64 → Prop) (initial : MachineData)
    (ra : Int64) (result : Except Nat Projection) (st : MachineState) : Prop :=
  ∃ S : List UInt8, S.length = 848 ∧ st.pc = ra ∧
    SysV.Ret 0 (Eq ((resultContext input.context result).At input.address) ⋆
      (Eq (S.At input.scratch) ⋆ (Eq (input.bytes.At input.base) ⋆ R))) ra initial st.data ∧
    st.data.regs.rax.toBitVec = BitVec.ofNat 64 (code result)

omit [WellFormedLayout program] in
theorem framed_call (input : Input) (S : List UInt8) (R : Mem 64 → Prop)
    (initial s : MachineData) (ra : Int64) (Q : Mem 64 → Prop)
    (hk : ProofChunks.Kept initial s) (hcall : SysV.Call 0 Q ra initial)
    (hm : input.memory S (RetCell ra initial.regs.rsp.toBitVec ⋆ R) s.dmem) :
    SysV.Call 0 (Eq (input.context.At input.address) ⋆
      (Eq (S.At input.scratch) ⋆ (Eq (input.bytes.At input.base) ⋆ R))) ra s := by
  refine ⟨?_, hk.2.2.1.trans hcall.2.1, ?_⟩
  · simpa only [EntryAligned, hk.2.1] using hcall.1
  · simpa only [Input.memory, Reserve, Owned.zero, emp_sep, hk.2.1, sep_comm_l] using hm

theorem return_framed (input : Input) (R : Mem 64 → Prop) (initial s : MachineData)
    (ra : Int64) (Q : Mem 64 → Prop) (result : Except Nat Projection)
    (hC : input.context.length = 256) (hcall : SysV.Call 0 Q ra initial)
    (hf : Framed input (RetCell ra initial.regs.rsp.toBitVec ⋆ R) initial s)
    (hr : ResultRegisters input.context result s) :
    Eventually (step1 exe) (ReturnedFrame input R initial ra result) ⟨s, (exe).addrOf 243⟩ := by
  rcases hf.scratch with ⟨S, hS, hm⟩
  have hcall' := framed_call input S R initial s ra Q hf.kept hcall hm
  refine eventually_weaken _ _ _ _ ?_ (return_exec s input.context input.address ra _ hC hf.context hcall')
  rintro st ⟨hpc, hret, ha⟩
  rw [results_write input.context result s hr] at hret
  refine ⟨S, hS, hpc, ProofChunks.ret_kept hf.kept hret, ?_⟩
  rw [ha]
  exact hr.1

end
end Libp2pAsm.X64.Woof.ObjectDecoding
