import Libp2pAsm.X64.Woof.BulkCopy.Unrolled
import Libp2pAsm.X64.Woof.ProofChunks.Correctness.Body

namespace Libp2pAsm.X64.Woof.BulkCopy
open Kraken (WellFormedLayout)
open ProofChunks (Kept)

theorem vector_kept {s t : MachineData} (saved : vectorSaved t = vectorSaved s) : Kept s t := by
  have regs : t.regs = s.regs := congrArg (fun v => v.regs) saved
  have df : t.df = s.df := congrArg (fun v => v.df) saved
  simp only [Kept, Kraken.X64.SysV.SavedRegs, regs, df, and_self]

section
variable {P : Program} [WellFormedLayout P]
local notation "exe" => Kraken.Program.toExecutable P

theorem advance_exec (s : MachineData) (i target : Nat) (amount : Int64) (label : String)
    (src : P[i]? = some (ins (.add (.reg .r9) (.imm (.int64 amount)))))
    (dst : P[i+1]? = some (ins (.add (.reg .rdx) (.imm (.int64 amount)))))
    (len : P[i+2]? = some (ins (.sub (.reg .rsi) (.imm (.int64 amount)))))
    (jump : P[i+3]? = some (ins (.jmp (.rel (.sub (.label label) .after_current_instruction)))))
    (targetLabel : P.findIdx? (·.isLabel label) = some target) :
    Eventually (step1 exe) (fun st => Kept s st.data ∧ st.pc = (exe).addrOf target ∧
      st.data.regs.r8 = s.regs.r8 ∧ st.data.dmem = s.dmem ∧
      st.data.regs.r9.toBitVec = s.regs.r9.toBitVec + amount.toBitVec ∧
      st.data.regs.rdx.toBitVec = s.regs.rdx.toBitVec + amount.toBitVec ∧
      st.data.regs.rsi.toBitVec = s.regs.rsi.toBitVec - amount.toBitVec)
      ⟨s, (exe).addrOf i⟩ := by
  refine add_const_step src rfl ?_; intro f1
  refine add_const_step dst rfl ?_; intro f2
  refine sub_const_step len ?_; intro f3
  refine jump_step target jump targetLabel ?_
  dsimp only [stateOf, Reg64s.get64, Reg64s.set64]
  exact Eventually.done _ ⟨(ProofChunks.Unwritten.refl s).1, rfl, rfl, rfl, rfl, rfl, rfl⟩

def BlockPost (entry : Nat) (s : MachineData) (B W : List UInt8)
    (p q : BitVec 64) (R : Mem 64 → Prop) (n : Nat) (st : MachineState) : Prop :=
  Kept s st.data ∧ st.pc = (exe).addrOf entry ∧ st.data.regs.r8 = s.regs.r8 ∧
  (st.data.dmem =⋆ Eq (B.At p) ⋆ (Eq ((B.take n ++ W.drop n).At q) ⋆ R)) ∧
  st.data.regs.r9.toBitVec = p + .ofNat 64 n ∧
  st.data.regs.rdx.toBitVec = q + .ofNat 64 n ∧
  st.data.regs.rsi.toBitVec = s.regs.rsi.toBitVec - .ofNat 64 n

theorem after_vectors (s u : MachineData) (B W : List UInt8)
    (p q : BitVec 64) (R : Mem 64 → Prop) (n i entry : Nat) (label : String)
    (saved : vectorSaved u = vectorSaved s)
    (input : s.regs.r9.toBitVec = p) (output : s.regs.rdx.toBitVec = q)
    (memory : u.dmem =⋆ Eq (B.At p) ⋆ (Eq ((B.take n ++ W.drop n).At q) ⋆ R))
    (src : P[i]? = some (ins (.add (.reg .r9) (.imm (.int64 (.ofNat n))))))
    (dst : P[i+1]? = some (ins (.add (.reg .rdx) (.imm (.int64 (.ofNat n))))))
    (len : P[i+2]? = some (ins (.sub (.reg .rsi) (.imm (.int64 (.ofNat n))))))
    (jump : P[i+3]? = some (ins (.jmp (.rel (.sub (.label label) .after_current_instruction)))))
    (targetLabel : P.findIdx? (·.isLabel label) = some entry) :
    Eventually (step1 exe) (BlockPost (P := P) entry s B W p q R n) ⟨u, (exe).addrOf i⟩ := by
  have regs : u.regs = s.regs := congrArg (fun v => v.regs) saved
  refine eventually_weaken _ _ _ _ ?_
    (advance_exec u i entry (.ofNat n) label src dst len jump targetLabel)
  rintro st ⟨keep, pc, r8, mem, src, dst, len⟩
  refine ⟨(vector_kept saved).trans keep, pc, by rw [r8, regs], by rw [mem]; exact memory,
    ?_, ?_, ?_⟩
  · simpa only [regs, input, Int64.toBitVec_ofNat'] using src
  · simpa only [regs, output, Int64.toBitVec_ofNat'] using dst
  · simpa only [regs, Int64.toBitVec_ofNat'] using len

end
end Libp2pAsm.X64.Woof.BulkCopy
