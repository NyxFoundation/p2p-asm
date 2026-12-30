import Libp2pAsm.X64.Varint.Model
import Libp2pAsm.X64.Varint.Epilogue

namespace Libp2pAsm.X64.Varint

open Kraken (WellFormedLayout)
open CodecAsm.Spec.Codec

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

def BodyPost (s : MachineData) (B : List UInt8) (st : MachineState) : Prop :=
  saved st.data = saved s ∧ st.pc = (exe).addrOf 38 ∧
    Results (.ofNat 64 (result B).1) (.ofNat 64 (result B).2.1)
      (.ofNat 64 (result B).2.2) st.data

theorem body_exec (s : MachineData) (B : List UInt8) (p : BitVec 64)
    (R : Mem 64 → Prop) (hl : B.length < 2 ^ 64)
    (hsi : s.regs.rsi.toBitVec = p) (hdx : s.regs.rdx.toBitVec = p + .ofNat 64 B.length)
    (h8 : s.regs.r8.toBitVec = p) (hm : s.dmem =⋆ Eq (B.At p) ⋆ R) :
    Eventually (step1 exe) (BodyPost s B) ⟨s, (exe).addrOf 5⟩ := by
  refine eventually_trans _ _ _ _ (varint_exec 0 B p R s (by omega) hl
    (by simpa using hsi) hdx hm) ?_
  rintro ⟨t, pc⟩ ⟨hk, hp⟩
  have hkeep := varint_saved hk
  have h8' : t.regs.r8.toBitVec = p := (congrArg (fun u => u.regs.r8.toBitVec) hk).trans h8
  cases hr : ProtobufVarint.decode B with
  | error error =>
    simp only [List.drop_zero, hr] at hp
    subst pc
    refine eventually_weaken _ _ _ _ ?_ (error_exec t)
    rintro st ⟨h, hpc, hout⟩
    exact ⟨h.trans hkeep, hpc, by simpa [result, hr] using hout⟩
  | ok decoded =>
    simp only [List.drop_zero, hr] at hp
    obtain ⟨rfl, hax, hsi'⟩ := hp
    refine eventually_weaken _ _ _ _ ?_ (success_exec t)
    rintro st ⟨h, hpc, hout⟩
    refine ⟨h.trans hkeep, hpc, ?_⟩
    simpa [Results, hax, hsi', h8', BitVec.add_comm p, BitVec.add_sub_cancel, result, hr] using hout

end
end Libp2pAsm.X64.Varint
