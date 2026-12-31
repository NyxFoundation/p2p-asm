module
public import Libp2pAsm.X64.Common.Machine.ByteStore
public import Libp2pAsm.X64.Common.Machine.Bits
import Kraken.Tactics

public section
namespace Libp2pAsm.X64
open Kraken (WellFormedLayout)
section
variable {P : Program} [WellFormedLayout P] {post : MachineState → Prop} {i : Nat}
  {s : MachineData} {g : Reg64s} {f : StatusFlags} {m : Mem 64}
local notation "exe" => Kraken.Program.toExecutable P
local notation "Runs" => Eventually (step1 exe) post

theorem shr7_step {a : Reg64}
    (hd : P[i]? = some (ins (.shr (.reg (.low a .W64)) (.imm8 (.int64 7)))))
    (h : ∀ f' : StatusFlags, Runs
      ⟨stateOf s (g.set64 a (g.get64 a >>> 7)) f' m, (exe).addrOf (i+1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  refine step_at hd ?_
  sym =>
  kstep 0
  tactic =>
  simp (config := { zetaDelta := true }) only
  intro af of
  simpa [Effects.All, stateOf, Reg64s.get64, Reg64s.set64, Reg64s.get, Reg.base,
    Reg.offset, BitVec.take, BitVec.drop] using h _

end
end Libp2pAsm.X64
