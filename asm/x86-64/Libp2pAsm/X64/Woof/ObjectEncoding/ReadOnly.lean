import Libp2pAsm.X64.Woof.ObjectEncoding.Body

namespace Libp2pAsm.X64.Woof.ObjectEncoding
open Std.ExtHashMap

/-- Independent views into one read-only memory may overlap each other. -/
def ReadView (M : Mem 64) (p : BitVec 64) (B : List UInt8) : Prop :=
  ∃ rest : Mem 64, Eq M = Eq (B.At p) ⋆ Eq rest

theorem readView_of_sep (M rest : Mem 64) (p : BitVec 64) (B : List UInt8)
    (h : M =⋆ Eq (B.At p) ⋆ Eq rest) : ReadView M p B := by
  refine ⟨rest, ?_⟩
  funext m
  apply propext
  constructor
  · intro he; subst m; exact h
  · rintro ⟨a, b, hu, hd, rfl, rfl⟩
    obtain ⟨a', b', hu', hd', rfl, rfl⟩ := h
    exact hu'.symm.trans hu

open Kraken (WellFormedLayout)
open ProofChunks (Kept)
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

/-- Copying a field restores the whole shared source, including aliased inputs. -/
theorem body_readonly (s : MachineData) (tag : UInt8) (M : Mem 64)
    (B W : List UInt8) (p q : BitVec 64) (R : Mem 64 → Prop)
    (hn : B.length ≤ 2147483641) (hw : W.length = TopicEncoding.encodedSize B.length)
    (hview : ReadView M p B)
    (h10 : s.regs.r10.toBitVec = BitVec.ofNat 64 tag.toNat)
    (hsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 B.length)
    (h9 : s.regs.r9.toBitVec = p) (hdx : s.regs.rdx.toBitVec = q)
    (hm : s.dmem =⋆ Eq M ⋆ (Eq (W.At q) ⋆ R)) :
    Eventually (step1 exe)
      (fun st => Kept s st.data ∧ st.pc = (exe).addrOf 164 ∧
        st.data.regs.r8 = s.regs.r8 ∧
        st.data.regs.rdx.toBitVec = q + BitVec.ofNat 64 (TopicEncoding.encodedSize B.length) ∧
        st.data.dmem =⋆ Eq M ⋆ (Eq ((encodedField tag B).At q) ⋆ R))
      ⟨s, (exe).addrOf 138⟩ := by
  obtain ⟨rest, he⟩ := hview
  rw [he, sep_assoc, sep_comm_l (Eq rest)] at hm
  refine eventually_weaken _ _ _ _ ?_
    (body_exec s tag B W p q (Eq rest ⋆ R) hn hw h10 hsi h9 hdx hm)
  rintro st ⟨hk, hp, h8, hdx', hm'⟩
  refine ⟨hk, hp, h8, hdx', ?_⟩
  rw [he, sep_assoc, sep_comm_l (Eq rest)]
  exact hm'

end
end Libp2pAsm.X64.Woof.ObjectEncoding
