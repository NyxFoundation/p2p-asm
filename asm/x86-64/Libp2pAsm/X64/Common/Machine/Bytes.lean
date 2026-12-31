module

public import Libp2pAsm.X64.Common.Machine.Steps
import Kraken.X64.Sep

public section
namespace Libp2pAsm.X64

open Kraken (WellFormedLayout)
open Std.ExtHashMap

@[expose] def ByteRest (B : List UInt8) (p : BitVec 64) (j : Nat) (R : Mem 64 → Prop) :
    Mem 64 → Prop :=
  Eq ((B.take j).At p) ⋆ (Eq ((B.drop (j + 1)).At (p + BitVec.ofNat 64 j + 1#64)) ⋆ R)

theorem byte_sep {B : List UInt8} {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (j : Nat) (hm : m =⋆ Eq (B.At p) ⋆ R) (hj : j < B.length) (hl : B.length ≤ 2 ^ 64) :
    m =⋆ Eq ([B[j]].At (p + BitVec.ofNat 64 j)) ⋆ ByteRest B p j R := by
  have hb : B = B.take j ++ ([B[j]] ++ B.drop (j + 1)) := by
    change B = B.take j ++ (B[j] :: B.drop (j + 1))
    rw [← List.drop_eq_getElem_cons hj, List.take_append_drop]
  have ht : (B.take j).length = j := by simp only [List.length_take]; omega
  have hs : Eq (B.At p) = Eq ((B.take j).At p) ⋆
      (Eq ([B[j]].At (p + BitVec.ofNat 64 j)) ⋆
       Eq ((B.drop (j + 1)).At (p + BitVec.ofNat 64 j + 1#64))) := by
    calc Eq (B.At p) = Eq ((B.take j ++ ([B[j]] ++ B.drop (j + 1))).At p) :=
           congrArg (fun bytes => Eq (bytes.At p)) hb
         _ = _ := by
           rw [Mem.At_append_sep _ _ _ (by simp only [List.length_append,
             List.length_cons, List.length_nil, List.length_drop, ht]; omega),
             Mem.At_append_sep _ _ _ (by simp only [List.length_cons,
               List.length_nil, List.length_drop]; omega), ht]
           rfl
  rw [hs] at hm
  simpa only [ByteRest, sep_assoc, sep_comm_l] using hm

theorem byte_value (b : UInt8) :
    (BitVec.ofInt 8 (Int.ofBytes [b])).zeroExtend 64 = BitVec.ofNat 64 b.toNat := by
  simp only [Int.ofBytes, List.foldr, Int.zero_mul, Int.zero_add,
    BitVec.ofInt_natCast, BitVec.zeroExtend]
  exact BitVec.setWidth_ofNat_of_le_of_lt (by decide) b.toNat_lt

theorem all_load_byte {s : MachineData} {B : List UInt8} {p : BitVec 64}
    {R : Mem 64 → Prop} {Q : MachineState → Prop} {addr : BitVec 64}
    {ret : Width.W8.type → MachineData → Effects} (j : Nat)
    (hm : s.dmem =⋆ Eq (B.At p) ⋆ R) (hj : j < B.length) (hl : B.length ≤ 2 ^ 64)
    (ha : addr = p + BitVec.ofNat 64 j)
    (h : (ret (.ofInt 8 (Int.ofBytes [B[j]])) s).All Q) :
    (s.load addr .W8 ret).All Q := by
  subst ha
  rw [load_sep s _ .W8 ret _ _ (byte_sep j hm hj hl) (by rfl),
    Effects.All_require_read_access]
  exact h

section
variable {P : Program} [WellFormedLayout P] {post : MachineState → Prop} {i : Nat}
  {s : MachineData} {g : Reg64s} {f : StatusFlags} {m : Mem 64}
  {B : List UInt8} {p : BitVec 64} {R : Mem 64 → Prop}

local notation "exe" => Kraken.Program.toExecutable P
local notation "Runs" => Eventually (step1 exe) post

/-- Read exactly one byte; in particular this never reads past a guard page. -/
theorem load_byte_step {r a : Reg64} {d : Int64} (j : Nat)
    (hd : P[i]? = some (ins (.movzx (w' := .W8) (.reg (.low r .W64)) (.mem (at_ a d)))))
    (hm : m =⋆ Eq (B.At p) ⋆ R) (hj : j < B.length) (hl : B.length ≤ 2 ^ 64)
    (ha : g.get64 a + d.toBitVec = p + BitVec.ofNat 64 j)
    (h : Runs ⟨stateOf s (g.set64 r (.ofNat 64 B[j].toNat)) f m, (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  refine step_at hd ?_
  refine all_load_byte (ret := fun v t => .done
    ⟨{ t with regs := t.regs.set64 r (v.zeroExtend 64) }, (exe).addrOf (i + 1)⟩)
    j hm hj hl (addr_eq _ _ _ ha) ?_
  rw [byte_value]
  exact h

end
end Libp2pAsm.X64
