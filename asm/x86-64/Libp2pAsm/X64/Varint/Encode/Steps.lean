import Libp2pAsm.X64.Varint.Encode.Program
import Libp2pAsm.X64.Varint.Encode.Arithmetic
import Libp2pAsm.X64.Varint.Encode.Memory

namespace Libp2pAsm.X64.Varint.Encode

open Kraken (WellFormedLayout)
open Std.ExtHashMap

/-- Memory ownership is tracked separately; all nonvolatile registers, vector
registers, direction flag and the context pointer remain unchanged. -/
def saved (s : MachineData) : MachineData :=
  { s with
    regs := { s.regs with rax := 0, rsi := 0, rdx := 0, r10 := 0, r11 := 0 }
    status := .mk false false false false false false
    dmem := ∅ }

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

theorem digit_exec (s : MachineData) (v : BitVec 64) (hsi : s.regs.rsi.toBitVec = v) :
    Eventually (step1 exe)
      (fun st => ∃ f, st.data = { s with regs := { s.regs with
        rax := ⟨.ofNat 64 (v.toNat % 128)⟩ }, status := f } ∧
        st.pc = (exe).addrOf (if v.toNat < 128 then 15 else 9))
      ⟨s, (exe).addrOf 4⟩ := by
  refine label_step rfl ?_
  refine move_step rfl hsi ?_
  refine and_const_step rfl ?_
  intro f
  refine cmp_const_step rfl hsi rfl ?_
  intro f' _ hc
  refine jb_step 15 rfl rfl hc ?_ ?_
  · intro hv
    refine Eventually.done _ ⟨f', ?_, ?_⟩
    · simp only [stateOf, Reg64s.get64, Reg64s.set64,
        show (127 : Int64).toBitVec = 127#64 from rfl, digit_mask]
    · simp only [show v.toNat < 128 from hv, ↓reduceIte]
  · intro hv
    refine Eventually.done _ ⟨f', ?_, ?_⟩
    · simp only [stateOf, Reg64s.get64, Reg64s.set64,
        show (127 : Int64).toBitVec = 127#64 from rfl, digit_mask]
    · simp only [show ¬ v.toNat < 128 from hv, ↓reduceIte]

theorem continuation_exec (s : MachineData) (v : BitVec 64) (old : UInt8)
    (tail : List UInt8) (p : BitVec 64) (R : Mem 64 → Prop)
    (hm : s.dmem =⋆ Eq ((old :: tail).At p) ⋆ R) (hl : tail.length + 1 ≤ 2 ^ 64)
    (hsi : s.regs.rsi.toBitVec = v) (hdx : s.regs.rdx.toBitVec = p)
    (hax : s.regs.rax.toBitVec = .ofNat 64 (v.toNat % 128)) :
    Eventually (step1 exe)
      (fun st => saved st.data = saved s ∧ st.pc = (exe).addrOf 4 ∧
        (st.data.dmem =⋆ Eq (((v.toNat % 128 + 128).toUInt8 :: tail).At p) ⋆ R) ∧
        st.data.regs.rsi.toBitVec = v >>> 7 ∧
        st.data.regs.rdx.toBitVec = p + 1#64 ∧
        st.data.regs.r10.toBitVec = s.regs.r10.toBitVec + 1#64)
      ⟨s, (exe).addrOf 9⟩ := by
  refine or_const_step rfl (w := .ofNat 64 (v.toNat % 128 + 128)) ?_ ?_
  · change s.regs.rax.toBitVec ||| 128#64 = _
    rw [hax, continuation_mask]
  intro f
  refine store_head_step (v.toNat % 128 + 128).toUInt8 rfl hm hl ?_ ?_ ?_
  · simpa only [Reg64s.get64, Reg64s.set64, Int64.toBitVec_zero, BitVec.add_zero] using hdx
  · simpa [Reg64s.get, Reg64s.get64, Reg64s.set64, Reg.base, Reg.offset,
      BitVec.take, BitVec.drop] using low_byte (v.toNat % 128 + 128)
  intro m hm'
  refine inc_step rfl rfl ?_
  intro f1
  refine inc_step rfl rfl ?_
  intro f2
  refine shr7_step rfl ?_
  intro f3
  refine jump_step 4 rfl rfl ?_
  refine Eventually.done _ ⟨rfl, rfl, hm', ?_, ?_, rfl⟩
  · change s.regs.rsi.toBitVec >>> 7 = v >>> 7
    rw [hsi]
  · change s.regs.rdx.toBitVec + 1#64 = p + 1#64
    rw [hdx]

theorem terminal_exec (s : MachineData) (v : Nat) (old : UInt8)
    (tail : List UInt8) (p : BitVec 64) (R : Mem 64 → Prop)
    (hm : s.dmem =⋆ Eq ((old :: tail).At p) ⋆ R) (hl : tail.length + 1 ≤ 2 ^ 64)
    (hdx : s.regs.rdx.toBitVec = p) (hax : s.regs.rax.toBitVec = .ofNat 64 v) :
    Eventually (step1 exe)
      (fun st => saved st.data = saved s ∧ st.pc = (exe).addrOf 20 ∧
        (st.data.dmem =⋆ Eq ((v.toUInt8 :: tail).At p) ⋆ R) ∧
        st.data.regs.rax = 0 ∧ st.data.regs.r11 = 0 ∧
        st.data.regs.r10.toBitVec = s.regs.r10.toBitVec + 1#64)
      ⟨s, (exe).addrOf 15⟩ := by
  refine label_step rfl ?_
  refine store_head_step v.toUInt8 rfl hm hl ?_ ?_ ?_
  · simpa only [Reg64s.get64, Int64.toBitVec_zero, BitVec.add_zero] using hdx
  · simpa [Reg64s.get, Reg64s.get64, Reg.base, Reg.offset, BitVec.take, BitVec.drop, hax]
      using low_byte v
  intro m hm'
  refine inc_step rfl rfl ?_
  intro f
  refine const_step rfl rfl ?_
  refine const_step rfl rfl ?_
  exact Eventually.done _ ⟨rfl, rfl, hm', rfl, rfl, rfl⟩

end
end Libp2pAsm.X64.Varint.Encode
