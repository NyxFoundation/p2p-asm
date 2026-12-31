import Libp2pAsm.X64.Woof.ObjectEncoding.CountField
import Libp2pAsm.X64.Woof.ObjectEncoding.SizeModel

namespace Libp2pAsm.X64.Woof.ObjectEncoding
open Kraken (WellFormedLayout)
open Std.ExtHashMap
open ProofChunks (Unwritten)
set_option maxRecDepth 100000
set_option maxHeartbeats 400000

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

def SizePost (s : MachineData) (result : Option Nat) (st : MachineState) : Prop :=
  Unwritten s st.data ∧ match result with
    | none => st.pc = (exe).addrOf 180
    | some n => st.pc = (exe).addrOf 67 ∧ st.data.regs.r8.toBitVec = BitVec.ofNat 64 n

theorem size_pieces (s : MachineData) (C : List UInt8) (p : BitVec 64)
    (R : Mem 64 → Prop) (a : Nat) (hC : C.length = 256)
    (hdi : s.regs.rdi.toBitVec = p) (h8 : s.regs.r8.toBitVec = BitVec.ofNat 64 a)
    (hm : s.dmem =⋆ Eq (C.At p) ⋆ R) :
    Eventually (step1 exe) (SizePost s (countPieces C a)) ⟨s, (exe).addrOf 42⟩ := by
  refine label_step rfl ?_
  refine load_step 16 rfl hm (by omega) (by omega)
    (by change s.regs.rdi.toBitVec+128#64 = p+128#64; rw [hdi]) ?_
  refine test_const_step rfl rfl ?_; intro f hz
  refine jz_step 67 rfl rfl hz ?_ ?_
  · intro h
    have hp : present C 2 = false := by simpa [present, Reg64s.get64, Reg64s.set64] using h
    exact Eventually.done _ ⟨Unwritten.refl s,
      by simpa [countPieces, countInput, hp, Reg64s.set64] using And.intro (show (exe).addrOf 67 = (exe).addrOf 67 from rfl) h8⟩
  · intro h
    have hp : present C 2 = true := by simpa [present, Reg64s.get64, Reg64s.set64] using h
    refine load_step 15 rfl hm (by omega) (by omega)
      (by change s.regs.rdi.toBitVec+120#64 = p+120#64; rw [hdi]) ?_
    refine const_step rfl rfl ?_
    refine jump_step 49 rfl rfl ?_
    refine eventually_trans _ _ _ _ (count_field _ (inputLength C 2)
      (qwordAt C 15).isLt (by simp [inputLength, Reg64s.set64])) ?_
    rintro ⟨t, pc⟩ ⟨hk, hpc, hsum⟩
    dsimp only [stateOf, Reg64s.get64, Reg64s.set64] at hk hpc hsum
    by_cases hn : 2147483641 < inputLength C 2
    · exact Eventually.done _ ⟨hk, by simpa [SizePost, countPieces, countInput, hp, hn] using hpc⟩
    · have hp' : pc = (exe).addrOf 67 := by simpa [hn, countNext, Reg64s.set64] using hpc
      have h8' : t.regs.r8.toBitVec = BitVec.ofNat 64 (a+TopicEncoding.encodedSize (inputLength C 2)) := by
        rw [hsum (by omega)]
        change s.regs.r8.toBitVec + BitVec.ofNat 64 (TopicEncoding.encodedSize (inputLength C 2)) = _
        rw [h8, BitVec.ofNat_add]
      exact Eventually.done _ ⟨hk, by simpa [countPieces, countInput, hp, hn] using And.intro hp' h8'⟩

theorem size_metadata (s : MachineData) (C : List UInt8) (p : BitVec 64)
    (R : Mem 64 → Prop) (a : Nat) (hC : C.length = 256)
    (hdi : s.regs.rdi.toBitVec = p) (h8 : s.regs.r8.toBitVec = BitVec.ofNat 64 a)
    (hm : s.dmem =⋆ Eq (C.At p) ⋆ R) :
    Eventually (step1 exe) (SizePost s (countMetadata C a)) ⟨s, (exe).addrOf 35⟩ := by
  refine label_step rfl ?_
  refine load_step 16 rfl hm (by omega) (by omega)
    (by change s.regs.rdi.toBitVec+128#64 = p+128#64; rw [hdi]) ?_
  refine test_const_step rfl rfl ?_; intro f hz
  refine jz_step 42 rfl rfl hz ?_ ?_
  · intro h
    have hp : present C 1 = false := by simpa [present, Reg64s.get64, Reg64s.set64] using h
    refine eventually_weaken _ _ _ _ ?_ (size_pieces _ C p R a hC hdi h8 hm)
    rintro st ⟨hk, ho⟩
    exact ⟨hk, by simpa [countMetadata, countInput, hp] using ho⟩
  · intro h
    have hp : present C 1 = true := by simpa [present, Reg64s.get64, Reg64s.set64] using h
    refine load_step 13 rfl hm (by omega) (by omega)
      (by change s.regs.rdi.toBitVec+104#64 = p+104#64; rw [hdi]) ?_
    refine const_step rfl rfl ?_
    refine jump_step 49 rfl rfl ?_
    refine eventually_trans _ _ _ _ (count_field _ (inputLength C 1)
      (qwordAt C 13).isLt (by simp [inputLength, Reg64s.set64])) ?_
    rintro ⟨t, pc⟩ ⟨hk, hpc, hsum⟩
    dsimp only [stateOf, Reg64s.get64, Reg64s.set64] at hk hpc hsum
    by_cases hn : 2147483641 < inputLength C 1
    · exact Eventually.done _ ⟨hk, by simpa [SizePost, countMetadata, countInput, hp, hn] using hpc⟩
    · have hp' : pc = (exe).addrOf 42 := by simpa [hn, countNext, Reg64s.set64] using hpc
      have h8' : t.regs.r8.toBitVec = BitVec.ofNat 64 (a+TopicEncoding.encodedSize (inputLength C 1)) := by
        rw [hsum (by omega)]
        change s.regs.r8.toBitVec + BitVec.ofNat 64 (TopicEncoding.encodedSize (inputLength C 1)) = _
        rw [h8, BitVec.ofNat_add]
      clear hpc
      subst pc
      have hdi' : t.regs.rdi.toBitVec = p := by rw [hk.1.2.2.2]; exact hdi
      have hm' : t.dmem =⋆ Eq (C.At p) ⋆ R := by rw [hk.2]; exact hm
      refine eventually_weaken _ _ _ _ ?_
        (size_pieces t C p R (a+TopicEncoding.encodedSize (inputLength C 1)) hC hdi' h8' hm')
      rintro st ⟨hk', ho⟩
      exact ⟨hk.trans hk', by simpa [countMetadata, countInput, hp, hn] using ho⟩

theorem size_object (s : MachineData) (C : List UInt8) (p : BitVec 64)
    (R : Mem 64 → Prop) (hC : C.length = 256)
    (hdi : s.regs.rdi.toBitVec = p) (h8 : s.regs.r8.toBitVec = 0#64)
    (hm : s.dmem =⋆ Eq (C.At p) ⋆ R) :
    Eventually (step1 exe) (SizePost s (countObject C)) ⟨s, (exe).addrOf 31⟩ := by
  refine label_step rfl ?_
  refine load_step 11 rfl hm (by omega) (by omega)
    (by change s.regs.rdi.toBitVec+88#64 = p+88#64; rw [hdi]) ?_
  refine const_step rfl rfl ?_
  refine jump_step 49 rfl rfl ?_
  refine eventually_trans _ _ _ _ (count_field _ (inputLength C 0)
    (qwordAt C 11).isLt (by simp [inputLength, Reg64s.set64])) ?_
  rintro ⟨t, pc⟩ ⟨hk, hpc, hsum⟩
  dsimp only [stateOf, Reg64s.get64, Reg64s.set64] at hk hpc hsum
  by_cases hn : 2147483641 < inputLength C 0
  · exact Eventually.done _ ⟨hk, by simpa [countObject, countInput, present, hn] using hpc⟩
  · have hp' : pc = (exe).addrOf 35 := by simpa [hn, countNext, Reg64s.set64] using hpc
    clear hpc
    subst pc
    have h8' : t.regs.r8.toBitVec = BitVec.ofNat 64 (TopicEncoding.encodedSize (inputLength C 0)) := by
      rw [hsum (by omega)]
      change s.regs.r8.toBitVec + BitVec.ofNat 64 (TopicEncoding.encodedSize (inputLength C 0)) = _
      rw [h8, BitVec.zero_add]
    have hdi' : t.regs.rdi.toBitVec = p := by rw [hk.1.2.2.2]; exact hdi
    have hm' : t.dmem =⋆ Eq (C.At p) ⋆ R := by rw [hk.2]; exact hm
    refine eventually_weaken _ _ _ _ ?_
      (size_metadata t C p R (TopicEncoding.encodedSize (inputLength C 0)) hC hdi' h8' hm')
    rintro st ⟨hk', ho⟩
    exact ⟨hk.trans hk', by simpa [countObject, countInput, present, hn] using ho⟩

end
end Libp2pAsm.X64.Woof.ObjectEncoding
