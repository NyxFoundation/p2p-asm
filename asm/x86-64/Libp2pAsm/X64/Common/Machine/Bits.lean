module

public import Libp2pAsm.X64.Common.Machine.Arithmetic
import Kraken.Tactics

public section
namespace Libp2pAsm.X64

open Kraken (WellFormedLayout)

section
variable {P : Program} [WellFormedLayout P] {post : MachineState → Prop} {i : Nat}
  {s : MachineData} {g : Reg64s} {f : StatusFlags} {m : Mem 64}

local notation "exe" => Kraken.Program.toExecutable P
local notation "Runs" => Eventually (step1 exe) post

theorem or_step {a b : Reg64}
    (hd : P[i]? = some (ins (.or (.reg (.low a .W64)) (.reg (.low b .W64)))))
    (h : ∀ f' : StatusFlags, Runs
      ⟨stateOf s (g.set64 a (g.get64 a ||| g.get64 b)) f' m, (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  refine step_at hd ?_
  rw [← get_low, ← get_low] at h
  intro af
  exact h _

theorem and_const_step {a : Reg64} {v : Int64}
    (hd : P[i]? = some (ins (.and (.reg (.low a .W64)) (.imm (.int64 v)))))
    (h : ∀ f' : StatusFlags, Runs
      ⟨stateOf s (g.set64 a (g.get64 a &&& v.toBitVec)) f' m, (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  refine step_at hd ?_
  rw [← get_low, ← BitVec.setWidth_eq v.toBitVec] at h
  intro af
  exact h _

theorem sub_const_step {a : Reg64} {v : Int64}
    (hd : P[i]? = some (ins (.sub (.reg (.low a .W64)) (.imm (.int64 v)))))
    (h : ∀ f' : StatusFlags, Runs
      ⟨stateOf s (g.set64 a (g.get64 a - v.toBitVec)) f' m, (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  refine step_at hd ?_
  rw [← get_low, ← BitVec.setWidth_eq v.toBitVec] at h
  exact h _

theorem shr3_step {a : Reg64}
    (hd : P[i]? = some (ins (.shr (.reg (.low a .W64)) (.imm8 (.int64 3)))))
    (h : ∀ f' : StatusFlags, Runs
      ⟨stateOf s (g.set64 a (g.get64 a >>> 3)) f' m, (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  refine step_at hd ?_
  sym =>
  kstep 0
  tactic =>
  simp (config := { zetaDelta := true }) only
  intro af of
  simpa [Effects.All, stateOf, Reg64s.get64, Reg64s.set64, Reg64s.get, Reg.base, Reg.offset,
    BitVec.take, BitVec.drop] using h _

theorem shl_cl_step {a : Reg64} {count : Nat}
    (hd : P[i]? = some (ins (.shl (.reg (.low a .W64)) .cl)))
    (hc : ((g.rcx.toBitVec.take 8).toNat &&& 63) = count) (_hlt : count < 64)
    (h : ∀ f' : StatusFlags, Runs
      ⟨stateOf s (g.set64 a (g.get64 a <<< count)) f' m, (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  refine step_at hd ?_
  simp only [Directive.interp, Instr.interp, Operation.interp, RegOrMem.interp,
    ShiftCountExpr.interpMasked, ShiftCountExpr.interp, stateOf, hc, Effects.All]
  split
  · rename_i hz
    have hz' : count = 0 := by simpa using hz
    subst hz'
    simpa [Effects.All, MachineData.set, MachineData.setReg, Reg64s.set, get_low] using h f
  · intro af
    split
    · simpa [Effects.All, MachineData.set, MachineData.setReg, Reg64s.set, get_low] using h _
    · intro of
      simpa [Effects.All, MachineData.set, MachineData.setReg, Reg64s.set, get_low] using h _

theorem ja_step {l : String} {x y : BitVec 64} (k : Nat)
    (hd : P[i]? = some (ins (.jcc .a l))) (hk : P.findIdx? (·.isLabel l) = some k)
    (hz : f.zf = decide (x = y)) (hc : f.cf = decide (x.toNat < y.toNat))
    (h1 : y.toNat < x.toNat → Runs ⟨stateOf s g f m, (exe).addrOf k⟩)
    (h2 : ¬ y.toNat < x.toNat → Runs ⟨stateOf s g f m, (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  have hf : CondCode.a.interp f = decide (y.toNat < x.toNat) := by
    simp only [CondCode.interp, hz, hc]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq, ← BitVec.toNat_inj]
    omega
  exact jcc_step k hd hk (fun h => h1 (of_decide_eq_true (hf.symm.trans h)))
    (fun h => h2 (of_decide_eq_false (hf.symm.trans h)))

theorem load_index_step {r a b : Reg64} {d : Int64} {X : List UInt8} {p : BitVec 64}
    {R : Mem 64 → Prop} (j : Nat)
    (hd : P[i]? = some
      (ins (.mov (.reg (.low r .W64)) (.mem ⟨some (.reg a), some ⟨b, .W64⟩, .int64 d⟩))))
    (hm : m =⋆ Eq (X.At p) ⋆ R) (hj : 8 * j + 8 ≤ X.length) (hl : X.length ≤ 2 ^ 64)
    (ha : g.get64 a + g.get64 b * 8#64 + d.toBitVec = p + BitVec.ofNat 64 (8 * j))
    (h : Runs ⟨stateOf s (g.set64 r (qwordAt X j)) f m, (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  refine step_at hd ?_
  refine all_load (ret := fun v t => .done ⟨{ t with regs := t.regs.set64 r v },
    (exe).addrOf (i + 1)⟩) j hm hj hl (index_eq _ _ _ _ ha) ?_
  exact h

end
end Libp2pAsm.X64
