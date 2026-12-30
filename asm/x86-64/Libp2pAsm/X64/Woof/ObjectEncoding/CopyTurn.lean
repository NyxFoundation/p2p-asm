import Libp2pAsm.X64.Woof.ObjectEncoding.Model
import Libp2pAsm.X64.Woof.TopicEncoding.ByteFacts

namespace Libp2pAsm.X64.Woof.ObjectEncoding
open TopicEncoding
open Kraken (WellFormedLayout)
open Std.ExtHashMap
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def copied (s : MachineData) (b : UInt8) (f : StatusFlags) (m : Mem 64) : MachineData :=
  { s with
    regs := { s.regs with
      r9 := s.regs.r9 + 1
      rdx := s.regs.rdx + 1
      rsi := s.regs.rsi - 1
      r10 := ⟨BitVec.ofNat 64 b.toNat⟩ }
    status := f
    dmem := m }

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

theorem copy_turn (s : MachineData) (b : UInt8) (B W : List UInt8) (p q : BitVec 64)
    (R : Mem 64 → Prop) (hb : B.length + 1 < 2^64) (hw : W.length = B.length+1)
    (h9 : s.regs.r9.toBitVec = p) (hdx : s.regs.rdx.toBitVec = q)
    (hm : s.dmem =⋆ Eq ((b :: B).At p) ⋆ (Eq (W.At q) ⋆ R)) :
    Eventually (step1 exe)
      (fun st => ∃ f m, st = ⟨copied s b f m, (exe).addrOf 155⟩ ∧
        m =⋆ Eq ((b :: B).At p) ⋆ (Eq ((b :: W.drop 1).At q) ⋆ R))
      ⟨s, (exe).addrOf 158⟩ := by
  refine load_byte_step 0 rfl hm (by simp) (by simp; omega) ?_ ?_
  · simpa only [Reg64s.get64, Int64.toBitVec_zero, BitVec.add_zero] using h9
  refine store_byte_step (v := b.toBitVec) 0 rfl (swap hm) (by omega) (by omega) ?_ ?_ ?_
  · simpa only [Reg64s.get64, Reg64s.set64, Int64.toBitVec_zero, BitVec.add_zero] using hdx
  · simp only [Reg64s.get, Reg64s.get64, Reg64s.set64, Reg.base, Reg.offset,
      BitVec.take, BitVec.drop, List.getElem_cons_zero]
    apply BitVec.eq_of_toNat_eq
    have hb8 := b.toNat_lt
    simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, UInt8.toNat_toBitVec,
      Width.bits, Nat.shiftRight_zero, Nat.sub_zero]
    omega
  intro m hm'
  refine inc_step rfl rfl ?_; intro f1
  refine inc_step rfl rfl ?_; intro f2
  refine dec_step rfl rfl ?_; intro f3 _
  refine jump_step 155 rfl rfl ?_
  refine Eventually.done _ ⟨f3, m, ?_, ?_⟩
  · simp [copied, stateOf, Reg64s.get64, Reg64s.set64]
  rw [setByte_head] at hm'
  exact swap hm'

end
end Libp2pAsm.X64.Woof.ObjectEncoding
