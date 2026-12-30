import Libp2pAsm.X64.Woof.ObjectEncoding.FieldControl

namespace Libp2pAsm.X64.Woof.ObjectEncoding
open Kraken (WellFormedLayout)
open Std.ExtHashMap
set_option maxRecDepth 100000
set_option maxHeartbeats 400000

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

private theorem selected_0 (s : MachineData) (C B W : List UInt8) (p q : BitVec 64)
    (M : Mem 64) (R : Mem 64 → Prop) (hC : C.length = 256)
    (hdi : s.regs.rdi.toBitVec = p) (hdx : s.regs.rdx.toBitVec = q)
    (hB : B.length = inputLength C 0) (hn : B.length ≤ 2147483641)
    (hw : W.length = TopicEncoding.encodedSize B.length)
    (hview : ReadView M (qwordAt C 10) B)
    (hm : s.dmem =⋆ Eq (C.At p) ⋆ (Eq M ⋆ (Eq (W.At q) ⋆ R))) :
    Eventually (step1 exe) (FieldPost s C p q M B 18 0 R) ⟨s, (exe).addrOf 115⟩ := by
  refine load_step 10 rfl hm (by omega) (by omega)
    (by change s.regs.rdi.toBitVec+80#64 = p+80#64; rw [hdi]) ?_
  refine load_step 11 rfl hm (by omega) (by omega)
    (by change s.regs.rdi.toBitVec+88#64 = p+88#64; rw [hdi]) ?_
  refine const_step rfl rfl ?_
  refine const_step rfl rfl ?_
  refine jump_step 138 rfl rfl ?_
  refine eventually_weaken _ _ _ _ ?_ (write_loaded _ C B W p (qwordAt C 10) q M R
    18 0 hn hw hview rfl rfl (by simp [hB, inputLength, Reg64s.set64]) rfl hdx hm)
  rintro st ⟨hk, hp, hd, hout⟩
  exact ⟨hk, hp, hd, hout⟩

private theorem selected_1 (s : MachineData) (C B W : List UInt8) (p q : BitVec 64)
    (M : Mem 64) (R : Mem 64 → Prop) (hC : C.length = 256)
    (hdi : s.regs.rdi.toBitVec = p) (hdx : s.regs.rdx.toBitVec = q)
    (hB : B.length = inputLength C 1) (hn : B.length ≤ 2147483641)
    (hw : W.length = TopicEncoding.encodedSize B.length)
    (hview : ReadView M (qwordAt C 12) B)
    (hm : s.dmem =⋆ Eq (C.At p) ⋆ (Eq M ⋆ (Eq (W.At q) ⋆ R))) :
    Eventually (step1 exe) (FieldPost s C p q M B 26 1 R) ⟨s, (exe).addrOf 124⟩ := by
  refine load_step 12 rfl hm (by omega) (by omega)
    (by change s.regs.rdi.toBitVec+96#64 = p+96#64; rw [hdi]) ?_
  refine load_step 13 rfl hm (by omega) (by omega)
    (by change s.regs.rdi.toBitVec+104#64 = p+104#64; rw [hdi]) ?_
  refine const_step rfl rfl ?_
  refine const_step rfl rfl ?_
  refine jump_step 138 rfl rfl ?_
  refine eventually_weaken _ _ _ _ ?_ (write_loaded _ C B W p (qwordAt C 12) q M R
    26 1 hn hw hview rfl rfl (by simp [hB, inputLength, Reg64s.set64]) rfl hdx hm)
  rintro st ⟨hk, hp, hd, hout⟩
  exact ⟨hk, hp, hd, hout⟩

private theorem selected_2 (s : MachineData) (C B W : List UInt8) (p q : BitVec 64)
    (M : Mem 64) (R : Mem 64 → Prop) (hC : C.length = 256)
    (hdi : s.regs.rdi.toBitVec = p) (hdx : s.regs.rdx.toBitVec = q)
    (hB : B.length = inputLength C 2) (hn : B.length ≤ 2147483641)
    (hw : W.length = TopicEncoding.encodedSize B.length)
    (hview : ReadView M (qwordAt C 14) B)
    (hm : s.dmem =⋆ Eq (C.At p) ⋆ (Eq M ⋆ (Eq (W.At q) ⋆ R))) :
    Eventually (step1 exe) (FieldPost s C p q M B 34 2 R) ⟨s, (exe).addrOf 133⟩ := by
  refine load_step 14 rfl hm (by omega) (by omega)
    (by change s.regs.rdi.toBitVec+112#64 = p+112#64; rw [hdi]) ?_
  refine load_step 15 rfl hm (by omega) (by omega)
    (by change s.regs.rdi.toBitVec+120#64 = p+120#64; rw [hdi]) ?_
  refine const_step rfl rfl ?_
  refine const_step rfl rfl ?_
  refine jump_step 138 rfl rfl ?_
  refine eventually_weaken _ _ _ _ ?_ (write_loaded _ C B W p (qwordAt C 14) q M R
    34 2 hn hw hview rfl rfl (by simp [hB, inputLength, Reg64s.set64]) rfl hdx hm)
  rintro st ⟨hk, hp, hd, hout⟩
  exact ⟨hk, hp, hd, hout⟩

theorem selected_field (s : MachineData) (C B W : List UInt8) (p q : BitVec 64)
    (M : Mem 64) (R : Mem 64 → Prop) (j : Nat) (hj : j < 3) (hC : C.length = 256)
    (hdi : s.regs.rdi.toBitVec = p) (hdx : s.regs.rdx.toBitVec = q)
    (hB : B.length = inputLength C j) (hn : B.length ≤ 2147483641)
    (hw : W.length = TopicEncoding.encodedSize B.length)
    (hview : ReadView M (qwordAt C (10+2*j)) B)
    (hm : s.dmem =⋆ Eq (C.At p) ⋆ (Eq M ⋆ (Eq (W.At q) ⋆ R))) :
    Eventually (step1 exe)
      (FieldPost s C p q M B (UInt8.ofNat (18+8*j)) (BitVec.ofNat 64 j) R)
      ⟨s, (exe).addrOf (writePc j)⟩ := by
  have cases' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases cases' with rfl | rfl | rfl
  · exact selected_0 s C B W p q M R hC hdi hdx hB hn hw hview hm
  · exact selected_1 s C B W p q M R hC hdi hdx hB hn hw hview hm
  · exact selected_2 s C B W p q M R hC hdi hdx hB hn hw hview hm

end
end Libp2pAsm.X64.Woof.ObjectEncoding
