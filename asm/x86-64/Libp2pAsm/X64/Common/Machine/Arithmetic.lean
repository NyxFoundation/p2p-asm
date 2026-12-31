module

public import Libp2pAsm.X64.Common.Machine.Steps
import Libp2pAsm.X64.Common.Machine.StatusFlags
import Kraken.Tactics
import Kraken.X64.Sep

public section

namespace Libp2pAsm.X64

open Kraken (WellFormedLayout)

section
variable {P : Program} [WellFormedLayout P] {post : MachineState → Prop} {i : Nat}
  {s : MachineData} {g : Reg64s} {f : StatusFlags} {m : Mem 64}

local notation "exe" => Kraken.Program.toExecutable P
local notation "Runs" => Eventually (step1 exe) post

theorem sub_step {a b : Reg64}
    (hd : P[i]? = some (ins (.sub (.reg (.low a .W64)) (.reg (.low b .W64)))))
    {v : BitVec 64} (hv : g.get64 a - g.get64 b = v)
    (h : ∀ f' : StatusFlags, Runs ⟨stateOf s (g.set64 a v) f' m, (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  subst hv
  refine step_at hd ?_
  rw [← get_low, ← get_low] at h
  exact h _

theorem shr6_step {a : Reg64}
    (hd : P[i]? = some (ins (.shr (.reg (.low a .W64)) (.imm8 (.int64 6)))))
    (h : ∀ f' : StatusFlags, Runs
      ⟨stateOf s (g.set64 a (g.get64 a >>> 6)) f' m, (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  refine step_at hd ?_
  sym =>
  kstep 0
  tactic =>
  simp (config := { zetaDelta := true }) only
  intro af of
  simpa [Effects.All, stateOf, Reg64s.get64, Reg64s.set64, Reg64s.get, Reg.base, Reg.offset,
    BitVec.take, BitVec.drop] using h _

theorem xor_const_step {a : Reg64} {v : Int64}
    (hd : P[i]? = some (ins (.xor (.reg (.low a .W64)) (.imm (.int64 v)))))
    (h : ∀ f' : StatusFlags, Runs
      ⟨stateOf s (g.set64 a (g.get64 a ^^^ v.toBitVec)) f' m, (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  refine step_at hd ?_
  rw [← get_low, ← BitVec.setWidth_eq v.toBitVec] at h
  intro af
  exact h _

theorem or_mem_step {r a : Reg64} {d : Int64} {X : List UInt8} {p : BitVec 64}
    {R : Mem 64 → Prop} (j : Nat)
    (hd : P[i]? = some (ins (.or (.reg (.low r .W64)) (.mem (at_ a d)))))
    (hm : m =⋆ Eq (X.At p) ⋆ R) (hj : 8 * j + 8 ≤ X.length) (hl : X.length ≤ 2 ^ 64)
    (ha : g.get64 a + d.toBitVec = p + BitVec.ofNat 64 (8 * j))
    (h : ∀ f' : StatusFlags, Runs
      ⟨stateOf s (g.set64 r (g.get64 r ||| qwordAt X j)) f' m, (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  refine step_at hd ?_
  refine all_load (s := stateOf s g f m)
    (ret := fun v t => undefined fun af =>
      let value := g.get (.low r .W64) ||| v
      .done ⟨{ t with
        regs := t.regs.set64 r value
        status := .from_result value { cf := false, of := false, af } }, (exe).addrOf (i + 1)⟩)
    j hm hj hl (addr_eq _ _ _ ha) ?_
  rw [← get_low] at h
  intro af
  exact h _

theorem add_carry_step {a b : Reg64}
    (hd : P[i]? = some (ins (.add (.reg (.low a .W64)) (.reg (.low b .W64)))))
    (h : ∀ f' : StatusFlags,
      f'.cf = decide (2 ^ 64 ≤ (g.get64 a).toNat + (g.get64 b).toNat) →
      Runs ⟨stateOf s (g.set64 a (g.get64 a + g.get64 b)) f' m, (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  refine step_at hd ?_
  rw [BitVec.add_comm, ← get_low, ← get_low] at h
  exact h _ (by simpa only [StatusFlags.from_result, Nat.add_comm]
    using cf_add (g.get (.low b .W64)) (g.get (.low a .W64)))

theorem add_const_carry_step {a : Reg64} {v : Int64}
    (hd : P[i]? = some (ins (.add (.reg (.low a .W64)) (.imm (.int64 v)))))
    (h : ∀ f' : StatusFlags,
      f'.cf = decide (2 ^ 64 ≤ (g.get64 a).toNat + v.toBitVec.toNat) →
      Runs ⟨stateOf s (g.set64 a (g.get64 a + v.toBitVec)) f' m, (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  refine step_at hd ?_
  rw [BitVec.add_comm, ← get_low, ← BitVec.setWidth_eq v.toBitVec] at h
  exact h _ (by simpa only [StatusFlags.from_result, ConstExpr.interp!, BitVec.setWidth_eq, Nat.add_comm]
    using cf_add (v.toBitVec.setWidth 64) (g.get (.low a .W64)))

end
end Libp2pAsm.X64
