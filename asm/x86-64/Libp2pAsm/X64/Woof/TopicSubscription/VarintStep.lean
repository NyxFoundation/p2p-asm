import Libp2pAsm.X64.Woof.TopicSubscription.Program
import Libp2pAsm.X64.Woof.TopicSubscription.VarintArithmetic
import Libp2pAsm.X64.Common.Machine.Bytes

namespace Libp2pAsm.X64.Woof.TopicSubscription

open Kraken (WellFormedLayout)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

theorem varint_end_guard (s : MachineData) :
    Eventually (step1 exe)
      (fun st => ∃ f, st.data = { s with status := f } ∧
        st.pc = (exe).addrOf (if s.regs.rsi = s.regs.rdx then 201 else 86))
      ⟨s, (exe).addrOf 83⟩ := by
  refine label_step rfl ?_
  refine cmp_step rfl rfl rfl ?_
  intro f hz _
  refine jz_step 201 rfl rfl hz ?_ ?_
  · intro h
    refine Eventually.done _ ⟨f, rfl, ?_⟩
    have h' : s.regs.rsi = s.regs.rdx := by simpa only [Reg64s.get64, UInt64.toBitVec_inj] using h
    simp only [h', ↓reduceIte]
  · intro h
    refine Eventually.done _ ⟨f, rfl, ?_⟩
    simp only [Reg64s.get64] at h
    simp only [show s.regs.rsi ≠ s.regs.rdx by intro he; exact h (congrArg UInt64.toBitVec he),
      ↓reduceIte]

def byteLoaded (s : MachineData) (byte : UInt8) (f : StatusFlags) : MachineData :=
  { s with
    regs := { s.regs with rsi := s.regs.rsi + 1, r11 := ⟨.ofNat 64 byte.toNat⟩ }
    status := f }

theorem varint_load (s : MachineData) (B : List UInt8) (p : BitVec 64)
    (R : Mem 64 → Prop) (offset : Nat) (ho : offset < B.length) (hl : B.length ≤ 2 ^ 64)
    (hsi : s.regs.rsi.toBitVec = p + BitVec.ofNat 64 offset)
    (hm : s.dmem =⋆ Eq (B.At p) ⋆ R) :
    Eventually (step1 exe)
      (fun st => ∃ f, st = ⟨byteLoaded s B[offset] f, (exe).addrOf 88⟩)
      ⟨s, (exe).addrOf 86⟩ := by
  refine load_byte_step offset rfl hm ho hl ?_ ?_
  · simpa only [Reg64s.get64, Int64.toBitVec_zero, BitVec.add_zero] using hsi
  refine inc_step rfl rfl ?_
  intro f
  exact Eventually.done _ ⟨f, rfl⟩

theorem varint_tenth_guard (s : MachineData) :
    Eventually (step1 exe)
      (fun st => ∃ f, st.data = { s with status := f } ∧
        st.pc = (exe).addrOf
          (if s.regs.rcx.toBitVec = 63#64 ∧ 1 < s.regs.r11.toNat then 201 else 92))
      ⟨s, (exe).addrOf 88⟩ := by
  refine cmp_const_step rfl rfl rfl ?_
  intro f hz _
  refine jnz_step 92 rfl rfl hz ?_ ?_
  · intro h
    refine Eventually.done _ ⟨f, rfl, ?_⟩
    simpa only [Reg64s.get64] using congrArg (fun k => (exe).addrOf k)
      (ite_eq_right (show ¬ (s.regs.rcx.toBitVec = 63#64 ∧ 1 < s.regs.r11.toNat)
        from fun hc => h hc.1)).symm
  · intro heq
    refine cmp_const_step rfl rfl rfl ?_
    intro f' hz' hc'
    refine ja_step 201 rfl rfl hz' hc' ?_ ?_
    · intro hb
      refine Eventually.done _ ⟨f', rfl, ?_⟩
      change s.regs.rcx.toBitVec = 63#64 at heq
      change 1 < s.regs.r11.toNat at hb
      simp only [heq, hb, and_self, ↓reduceIte]
    · intro hb
      refine Eventually.done _ ⟨f', rfl, ?_⟩
      change ¬ 1 < s.regs.r11.toNat at hb
      simp only [hb, and_false, ↓reduceIte]

def accumulated (s : MachineData) (byte : UInt8) (index value : Nat)
    (f : StatusFlags) : MachineData :=
  { s with
    regs := { s.regs with
      rax := ⟨.ofNat 64 (value + (byte.toNat % 128) * 2 ^ (7 * index))⟩
      r11 := ⟨BitVec.ofNat 64 (byte.toNat % 128) <<< (7 * index)⟩
      rcx := ⟨.ofNat 64 (if byte.toNat < 128 then 7 * index else 7 * index + 7)⟩ }
    status := f }

theorem varint_accumulate (s : MachineData) (byte : UInt8) (index value : Nat)
    (hi : index ≤ 9) (hv : value < 2 ^ (7 * index))
    (hax : s.regs.rax.toBitVec = BitVec.ofNat 64 value)
    (hcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 (7 * index))
    (hbyte : s.regs.r11.toBitVec = BitVec.ofNat 64 byte.toNat) :
    Eventually (step1 exe)
      (fun st => ∃ f, st.data = accumulated s byte index value f ∧
        st.pc = (exe).addrOf (if byte.toNat < 128 then 103 else 83))
      ⟨s, (exe).addrOf 92⟩ := by
  have hc : (s.regs.rcx.toBitVec.take 8).toNat &&& 63 = 7 * index := by
    rw [hcx]; exact shift_count index hi
  have hcount : 7 * index < 64 := by omega
  refine label_step rfl ?_
  refine cmp_const_step rfl hbyte rfl ?_
  intro f _ hf
  refine jb_step 100 rfl rfl hf ?_ ?_
  · intro hb
    have hb' : byte.toNat < 128 := by simpa using hb
    refine label_step rfl ?_
    refine shl_cl_step rfl hc hcount ?_
    intro f1
    refine or_step rfl ?_
    intro f2
    refine Eventually.done _ ⟨f2, ?_, by rw [ite_eq_left hb']⟩
    have hreg : s.regs.rcx = ⟨BitVec.ofNat 64 (7 * index)⟩ := UInt64.toBitVec_inj.mp hcx
    simp only [stateOf, Reg64s.get64, Reg64s.set64, accumulated, hax, hbyte, hreg,
      Nat.mod_eq_of_lt hb', append_digit value byte.toNat (7 * index) hv, hb', ↓reduceIte]
  · intro hb
    have hb' : ¬ byte.toNat < 128 := by simpa using hb
    refine sub_const_step rfl ?_
    intro f1
    refine shl_cl_step rfl hc hcount ?_
    intro f2
    refine or_step rfl ?_
    intro f3
    refine add_const_step rfl rfl ?_
    intro f4
    refine jump_step 83 rfl rfl ?_
    refine Eventually.done _ ⟨f4, ?_, by rw [ite_eq_right hb']⟩
    simp only [stateOf, Reg64s.get64, Reg64s.set64, accumulated, hax, hbyte, hcx,
      show (128 : Int64).toBitVec = 128#64 from rfl,
      show (7 : Int64).toBitVec = 7#64 from rfl,
      continuation_digit byte (by omega), append_digit value _ (7 * index) hv,
      hb', ↓reduceIte, ← BitVec.ofNat_add]

end
end Libp2pAsm.X64.Woof.TopicSubscription
