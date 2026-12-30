import Libp2pAsm.X64.Woof.ObjectEncoding.GeometryField

namespace Libp2pAsm.X64.Woof.ObjectEncoding
open Kraken (WellFormedLayout)
open Std.ExtHashMap
open ProofChunks (Unwritten)
set_option maxRecDepth 100000
set_option maxHeartbeats 400000

def geometryPieces (C : List UInt8) : Bool := !present C 2 || inputValid C 2
def geometryMetadata (C : List UInt8) : Bool :=
  (!present C 1 || inputValid C 1) && geometryPieces C

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

def GeometryPost (s : MachineData) (accept : Bool) (st : MachineState) : Prop :=
  Unwritten s st.data ∧ st.pc = (exe).addrOf (if accept then 114 else 186) ∧
    st.data.regs.rdx = s.regs.rdx ∧ st.data.regs.r11 = s.regs.r11

theorem geometry_pieces (s : MachineData) (C : List UInt8) (p : BitVec 64)
    (R : Mem 64 → Prop) (hC : C.length = 256)
    (ho : (qwordAt C 17).toNat + bodySize C < 2^64)
    (hdi : s.regs.rdi.toBitVec = p) (hdx : s.regs.rdx.toBitVec = qwordAt C 17)
    (h11 : s.regs.r11.toBitVec = qwordAt C 17 + BitVec.ofNat 64 (bodySize C))
    (hm : s.dmem =⋆ Eq (C.At p) ⋆ R) :
    Eventually (step1 exe) (GeometryPost s (geometryPieces C)) ⟨s, (exe).addrOf 90⟩ := by
  refine label_step rfl ?_
  refine load_step 16 rfl hm (by omega) (by omega)
    (by change s.regs.rdi.toBitVec+128#64 = p+128#64; rw [hdi]) ?_
  refine test_const_step rfl rfl ?_; intro f hz
  refine jz_step 114 rfl rfl hz ?_ ?_
  · intro h
    have hp : present C 2 = false := by simpa [present, Reg64s.get64, Reg64s.set64] using h
    exact Eventually.done _ ⟨Unwritten.refl s, by simp [geometryPieces, hp], rfl, rfl⟩
  · intro h
    have hp : present C 2 = true := by simpa [present, Reg64s.get64, Reg64s.set64] using h
    refine load_step 14 rfl hm (by omega) (by omega)
      (by change s.regs.rdi.toBitVec+112#64 = p+112#64; rw [hdi]) ?_
    refine load_step 15 rfl hm (by omega) (by omega)
      (by change s.regs.rdi.toBitVec+120#64 = p+120#64; rw [hdi]) ?_
    refine const_step rfl rfl ?_
    refine jump_step 98 rfl rfl ?_
    refine eventually_trans _ _ _ _ (geometry_field _ C 2 ho rfl rfl hdx h11) ?_
    rintro ⟨t, pc⟩ ⟨hk, hpc, hd, he⟩
    dsimp only [stateOf, Reg64s.get64, Reg64s.set64] at hk hpc hd he
    exact Eventually.done _ ⟨hk, by simpa [geometryPieces, hp, geometryNext] using hpc, hd, he⟩

theorem geometry_metadata (s : MachineData) (C : List UInt8) (p : BitVec 64)
    (R : Mem 64 → Prop) (hC : C.length = 256)
    (ho : (qwordAt C 17).toNat + bodySize C < 2^64)
    (hdi : s.regs.rdi.toBitVec = p) (hdx : s.regs.rdx.toBitVec = qwordAt C 17)
    (h11 : s.regs.r11.toBitVec = qwordAt C 17 + BitVec.ofNat 64 (bodySize C))
    (hm : s.dmem =⋆ Eq (C.At p) ⋆ R) :
    Eventually (step1 exe) (GeometryPost s (geometryMetadata C)) ⟨s, (exe).addrOf 82⟩ := by
  refine label_step rfl ?_
  refine load_step 16 rfl hm (by omega) (by omega)
    (by change s.regs.rdi.toBitVec+128#64 = p+128#64; rw [hdi]) ?_
  refine test_const_step rfl rfl ?_; intro f hz
  refine jz_step 90 rfl rfl hz ?_ ?_
  · intro h
    have hp : present C 1 = false := by simpa [present, Reg64s.get64, Reg64s.set64] using h
    refine eventually_weaken _ _ _ _ ?_ (geometry_pieces _ C p R hC ho hdi hdx h11 hm)
    rintro st ⟨hk, hpc, hd, he⟩
    exact ⟨hk, by simpa [geometryMetadata, hp] using hpc, hd, he⟩
  · intro h
    have hp : present C 1 = true := by simpa [present, Reg64s.get64, Reg64s.set64] using h
    refine load_step 12 rfl hm (by omega) (by omega)
      (by change s.regs.rdi.toBitVec+96#64 = p+96#64; rw [hdi]) ?_
    refine load_step 13 rfl hm (by omega) (by omega)
      (by change s.regs.rdi.toBitVec+104#64 = p+104#64; rw [hdi]) ?_
    refine const_step rfl rfl ?_
    refine jump_step 98 rfl rfl ?_
    refine eventually_trans _ _ _ _ (geometry_field _ C 1 ho rfl rfl hdx h11) ?_
    rintro ⟨t, pc⟩ ⟨hk, hpc, hd, he⟩
    dsimp only [stateOf, Reg64s.get64, Reg64s.set64] at hk hpc hd he
    cases hv : inputValid C 1 with
    | false =>
      exact Eventually.done _ ⟨hk, by simpa [geometryMetadata, hp, hv] using hpc, hd, he⟩
    | true =>
      have hpc' : pc = (exe).addrOf 90 := by simpa [hv, geometryNext] using hpc
      clear hpc
      subst pc
      have hdi' : t.regs.rdi.toBitVec = p := by rw [hk.1.2.2.2]; exact hdi
      have hm' : t.dmem =⋆ Eq (C.At p) ⋆ R := by rw [hk.2]; exact hm
      refine eventually_weaken _ _ _ _ ?_
        (geometry_pieces t C p R hC ho hdi' (by rw [hd]; exact hdx) (by rw [he]; exact h11) hm')
      rintro st ⟨hk', hpc', hd', he'⟩
      exact ⟨hk.trans hk', by simpa [geometryMetadata, hp, hv, geometryMetadata, geometryPieces] using hpc', hd'.trans hd, he'.trans he⟩

theorem geometry_object (s : MachineData) (C : List UInt8) (p : BitVec 64)
    (R : Mem 64 → Prop) (hC : C.length = 256)
    (ho : (qwordAt C 17).toNat + bodySize C < 2^64)
    (hdi : s.regs.rdi.toBitVec = p) (hdx : s.regs.rdx.toBitVec = qwordAt C 17)
    (h11 : s.regs.r11.toBitVec = qwordAt C 17 + BitVec.ofNat 64 (bodySize C))
    (hm : s.dmem =⋆ Eq (C.At p) ⋆ R) :
    Eventually (step1 exe) (GeometryPost s (geometryValid C)) ⟨s, (exe).addrOf 77⟩ := by
  refine label_step rfl ?_
  refine load_step 10 rfl hm (by omega) (by omega)
    (by change s.regs.rdi.toBitVec+80#64 = p+80#64; rw [hdi]) ?_
  refine load_step 11 rfl hm (by omega) (by omega)
    (by change s.regs.rdi.toBitVec+88#64 = p+88#64; rw [hdi]) ?_
  refine const_step rfl rfl ?_
  refine jump_step 98 rfl rfl ?_
  refine eventually_trans _ _ _ _ (geometry_field _ C 0 ho rfl rfl hdx h11) ?_
  rintro ⟨t, pc⟩ ⟨hk, hpc, hd, he⟩
  dsimp only [stateOf, Reg64s.get64, Reg64s.set64] at hk hpc hd he
  cases hv : inputValid C 0 with
  | false =>
    exact Eventually.done _ ⟨hk, by simpa [geometryValid, ho, hv] using hpc, hd, he⟩
  | true =>
    have hpc' : pc = (exe).addrOf 82 := by simpa [hv, geometryNext] using hpc
    clear hpc
    subst pc
    have hdi' : t.regs.rdi.toBitVec = p := by rw [hk.1.2.2.2]; exact hdi
    have hm' : t.dmem =⋆ Eq (C.At p) ⋆ R := by rw [hk.2]; exact hm
    refine eventually_weaken _ _ _ _ ?_
      (geometry_metadata t C p R hC ho hdi' (by rw [hd]; exact hdx) (by rw [he]; exact h11) hm')
    rintro st ⟨hk', hpc', hd', he'⟩
    exact ⟨hk.trans hk', by simpa [geometryValid, ho, hv, geometryMetadata, geometryPieces] using hpc', hd'.trans hd, he'.trans he⟩

end
end Libp2pAsm.X64.Woof.ObjectEncoding
