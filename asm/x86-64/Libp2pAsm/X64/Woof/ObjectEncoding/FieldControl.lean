import Libp2pAsm.X64.Woof.ObjectEncoding.ReadOnly

namespace Libp2pAsm.X64.Woof.ObjectEncoding
open Kraken (WellFormedLayout)
open Std.ExtHashMap
open ProofChunks (Kept Unwritten)
set_option maxRecDepth 100000
set_option maxHeartbeats 400000

def fieldNext (j : BitVec 64) : Nat := if j = 0 then 120 else if j = 1 then 129 else 170
def writePc (j : Nat) : Nat := if j = 0 then 115 else if j = 1 then 124 else 133

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

theorem field_next (s : MachineData) :
    Eventually (step1 exe)
      (fun st => Unwritten s st.data ∧ st.pc = (exe).addrOf (fieldNext s.regs.r8.toBitVec) ∧
        st.data.regs.rdx = s.regs.rdx)
      ⟨s, (exe).addrOf 164⟩ := by
  refine label_step rfl ?_
  refine test_step rfl rfl ?_; intro f hz
  refine jz_step 120 rfl rfl hz ?_ ?_
  · intro h; exact Eventually.done _ ⟨Unwritten.refl s, by simp_all [Reg64s.get64, fieldNext], rfl⟩
  · intro h0
    refine cmp_const_step rfl rfl rfl ?_; intro f' hz' _
    refine jz_step 129 rfl rfl hz' ?_ ?_
    · intro h; exact Eventually.done _ ⟨Unwritten.refl s, by simp_all [Reg64s.get64, fieldNext], rfl⟩
    · intro h1
      refine jump_step 170 rfl rfl ?_
      exact Eventually.done _ ⟨Unwritten.refl s, by simp_all [Reg64s.get64, fieldNext], rfl⟩

def FieldPost (s : MachineData) (C : List UInt8) (p q : BitVec 64) (M : Mem 64)
    (B : List UInt8) (tag : UInt8) (j : BitVec 64) (R : Mem 64 → Prop) (st : MachineState) : Prop :=
  Kept s st.data ∧ st.pc = (exe).addrOf (fieldNext j) ∧
    st.data.regs.rdx.toBitVec = q+BitVec.ofNat 64 (TopicEncoding.encodedSize B.length) ∧
    st.data.dmem =⋆ Eq (C.At p) ⋆ (Eq M ⋆ (Eq ((encodedField tag B).At q) ⋆ R))

theorem write_loaded (s : MachineData) (C B W : List UInt8) (p source q : BitVec 64)
    (M : Mem 64) (R : Mem 64 → Prop) (tag : UInt8) (j : BitVec 64)
    (hn : B.length ≤ 2147483641) (hw : W.length = TopicEncoding.encodedSize B.length)
    (hview : ReadView M source B) (h8 : s.regs.r8.toBitVec = j)
    (h10 : s.regs.r10.toBitVec = BitVec.ofNat 64 tag.toNat)
    (hsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 B.length)
    (h9 : s.regs.r9.toBitVec = source) (hdx : s.regs.rdx.toBitVec = q)
    (hm : s.dmem =⋆ Eq (C.At p) ⋆ (Eq M ⋆ (Eq (W.At q) ⋆ R))) :
    Eventually (step1 exe) (FieldPost s C p q M B tag j R) ⟨s, (exe).addrOf 138⟩ := by
  have hm' : s.dmem =⋆ Eq M ⋆ (Eq (W.At q) ⋆ (Eq (C.At p) ⋆ R)) := by
    simpa only [sep_assoc, sep_comm_l] using hm
  refine eventually_trans _ _ _ _ (body_readonly s tag M B W source q _ hn hw hview h10 hsi h9 hdx hm') ?_
  rintro ⟨t, pc⟩ ⟨hk, hp, h8', hd, hout⟩
  dsimp only at hk hp h8' hd hout
  subst pc
  refine eventually_weaken _ _ _ _ ?_ (field_next t)
  rintro st ⟨hk', hp', hd'⟩
  refine ⟨hk.trans hk'.1, by simpa [h8', h8] using hp', by rw [hd']; exact hd, ?_⟩
  rw [hk'.2]
  simpa only [sep_assoc, sep_comm_l] using hout

end
end Libp2pAsm.X64.Woof.ObjectEncoding
