module

public import Libp2pAsm.X64.Common.Machine.Bytes
import Kraken.X64.Sep

public section
namespace Libp2pAsm.X64
open Kraken (WellFormedLayout)
open Std.ExtHashMap

@[expose] def setByte (B : List UInt8) (j : Nat) (v : BitVec 8) : List UInt8 :=
  B.take j ++ Int.toBytes 1 v.toInt ++ B.drop (j + 1)

theorem length_setByte {B : List UInt8} {j : Nat} (v : BitVec 8) (hj : j < B.length) :
    (setByte B j v).length = B.length := by
  simp only [setByte, List.length_append, List.length_take, List.length_drop, Int.toBytes_length]
  omega

theorem store_byte {B : List UInt8} {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (j : Nat) (v : BitVec 8) (hm : m =⋆ Eq (B.At p) ⋆ R)
    (hj : j < B.length) (hl : B.length ≤ 2^64) :
    Mem.storeInt m (p + BitVec.ofNat 64 j) 1 v.toInt =⋆ Eq ((setByte B j v).At p) ⋆ R := by
  have hs := Mem.storeInt_sep _ 1 _ _ m ⟨byte_sep j hm hj hl, by rfl⟩ v.toInt
  have ht : (B.take j).length = j := by simp; omega
  have hb : (Int.toBytes 1 v.toInt).length = 1 := Int.toBytes_length _ _
  unfold setByte
  rw [List.append_assoc,
    Mem.At_append_sep _ _ _ (by simp only [List.length_append, List.length_drop, ht, hb]; omega),
    Mem.At_append_sep _ _ _ (by simp only [List.length_drop, hb]; omega), ht, hb]
  simpa only [ByteRest, sep_assoc, sep_comm_l] using hs

theorem all_store_byte {s : MachineData} {B : List UInt8} {p : BitVec 64}
    {R : Mem 64 → Prop} {Q : MachineState → Prop} {addr : BitVec 64} {v : BitVec 8}
    {ret : MachineData → Effects} (j : Nat) (hm : s.dmem =⋆ Eq (B.At p) ⋆ R)
    (hj : j < B.length) (hl : B.length ≤ 2^64) (ha : addr = p + BitVec.ofNat 64 j)
    (h : ∀ m, (m =⋆ Eq ((setByte B j v).At p) ⋆ R) → (ret { s with dmem := m }).All Q) :
    (s.store addr v ret).All Q := by
  subst ha
  rw [store_sep s _ .W8 v ret _ _ (byte_sep j hm hj hl) (by rfl),
    Effects.All_require_write_access]
  exact h _ (store_byte j v hm hj hl)

section
variable {P : Program} [WellFormedLayout P] {post : MachineState → Prop} {i : Nat}
  {s : MachineData} {g : Reg64s} {f : StatusFlags} {m : Mem 64}
  {B : List UInt8} {p : BitVec 64} {R : Mem 64 → Prop}
local notation "exe" => Kraken.Program.toExecutable P
local notation "Runs" => Eventually (step1 exe) post

theorem store_byte_step {r a : Reg64} {d : Int64} (j : Nat)
    (hd : P[i]? = some (.instr (.regular .W64 .W8
      (.mov (.mem (at_ a d)) (.reg (.low r .W8))))))
    (hm : m =⋆ Eq (B.At p) ⋆ R) (hj : j < B.length) (hl : B.length ≤ 2^64)
    (ha : g.get64 a + d.toBitVec = p + BitVec.ofNat 64 j)
    {v : BitVec 8} (hv : g.get (.low r .W8) = v)
    (h : ∀ m', (m' =⋆ Eq ((setByte B j v).At p) ⋆ R) →
      Runs ⟨stateOf s g f m', (exe).addrOf (i+1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  subst hv
  refine step_at hd ?_
  exact all_store_byte (ret := fun t => .done ⟨t, (exe).addrOf (i+1)⟩)
    j hm hj hl (addr_eq _ _ _ ha) h

theorem store_byte_const_step {a : Reg64} {d c : Int64} (j : Nat)
    (hd : P[i]? = some (.instr (.regular .W64 .W8
      (.mov (.mem (at_ a d)) (.imm (.int64 c))))))
    (hm : m =⋆ Eq (B.At p) ⋆ R) (hj : j < B.length) (hl : B.length ≤ 2^64)
    (ha : g.get64 a + d.toBitVec = p + BitVec.ofNat 64 j)
    {v : BitVec 8} (hv : c.toBitVec.truncate 8 = v)
    (h : ∀ m', (m' =⋆ Eq ((setByte B j v).At p) ⋆ R) →
      Runs ⟨stateOf s g f m', (exe).addrOf (i+1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  subst hv
  refine step_at hd ?_
  exact all_store_byte (ret := fun t => .done ⟨t, (exe).addrOf (i+1)⟩)
    j hm hj hl (addr_eq _ _ _ ha) h

end
end Libp2pAsm.X64
