import Libp2pAsm.X64.Woof.ObjectEncoding.Selected

namespace Libp2pAsm.X64.Woof.ObjectEncoding
open Kraken (WellFormedLayout)
open Std.ExtHashMap
open ProofChunks (Kept)
set_option maxRecDepth 100000
set_option maxHeartbeats 400000

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

def WritePost (s : MachineData) (C : List UInt8) (p q : BitVec 64) (M : Mem 64)
    (O : List UInt8) (stop : Nat) (R : Mem 64 → Prop) (st : MachineState) : Prop :=
  Kept s st.data ∧ st.pc = (exe).addrOf stop ∧
    st.data.regs.rdx.toBitVec = q+BitVec.ofNat 64 O.length ∧
    st.data.dmem =⋆ Eq (C.At p) ⋆ (Eq M ⋆ (Eq (O.At q) ⋆ R))

def Writes (C : List UInt8) (p : BitVec 64) (M : Mem 64) (O : List UInt8)
    (start stop : Nat) : Prop :=
  ∀ (s : MachineData) (W : List UInt8) (q : BitVec 64) (R : Mem 64 → Prop),
    s.regs.rdi.toBitVec = p → s.regs.rdx.toBitVec = q → W.length = O.length →
    (s.dmem =⋆ Eq (C.At p) ⋆ (Eq M ⋆ (Eq (W.At q) ⋆ R))) →
    Eventually (step1 exe) (WritePost s C p q M O stop R) ⟨s, (exe).addrOf start⟩

theorem writes_selected (C B : List UInt8) (p : BitVec 64) (M : Mem 64) (j : Nat)
    (hj : j < 3) (hC : C.length = 256) (hB : B.length = inputLength C j)
    (hn : B.length ≤ 2147483641) (hview : ReadView M (qwordAt C (10+2*j)) B) :
    Writes C p M (encodedField (UInt8.ofNat (18+8*j)) B) (writePc j) (fieldNext (BitVec.ofNat 64 j)) := by
  intro s W q R hdi hdx hw hm
  rw [encodedField_length] at hw
  refine eventually_weaken _ _ _ _ ?_ (selected_field s C B W p q M R j hj hC hdi hdx hB hn hw hview hm)
  rintro st ⟨hk, hp, hd, hout⟩
  exact ⟨hk, hp, by simpa [encodedField_length] using hd, hout⟩

/-- Sequential writers share read-only inputs and preserve the unconsumed output tail. -/
theorem Writes.append {C A B : List UInt8} {p : BitVec 64} {M : Mem 64} {i j k : Nat}
    (first : Writes C p M A i j) (second : Writes C p M B j k)
    (hsize : A.length+B.length ≤ 2^64) : Writes C p M (A++B) i k := by
  intro s W q R hdi hdx hw hm
  have hlen : W.length = A.length+B.length := by simpa using hw
  have htake : (W.take A.length).length = A.length := by simp; omega
  have hdrop : (W.drop A.length).length = B.length := by simp; omega
  rw [split_at W q A.length (by omega) (by omega)] at hm
  simp only [sep_assoc] at hm
  refine eventually_trans _ _ _ _ (first s (W.take A.length) q _ hdi hdx htake hm) ?_
  rintro ⟨t, pc⟩ ⟨hk, hp, hd, hout⟩
  dsimp only at hk hp hd hout
  subst pc
  have hdi' : t.regs.rdi.toBitVec = p := by rw [hk.2.2.2]; exact hdi
  have hnext : t.dmem =⋆ Eq (C.At p) ⋆ (Eq M ⋆
      (Eq ((W.drop A.length).At (q+BitVec.ofNat 64 A.length)) ⋆ (Eq (A.At q) ⋆ R))) := by
    simpa only [sep_assoc, sep_comm_l] using hout
  refine eventually_weaken _ _ _ _ ?_ (second t (W.drop A.length)
    (q+BitVec.ofNat 64 A.length) (Eq (A.At q) ⋆ R) hdi' hd hdrop hnext)
  rintro st ⟨hk', hp', hd', hout'⟩
  refine ⟨hk.trans hk', hp', ?_, ?_⟩
  · rw [hd', List.length_append, BitVec.ofNat_add, BitVec.add_assoc]
  · rw [Mem.At_append_sep A B q hsize]
    simpa only [sep_assoc, sep_comm_l] using hout'

end
end Libp2pAsm.X64.Woof.ObjectEncoding
