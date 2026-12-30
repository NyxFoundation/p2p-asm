import Libp2pAsm.X64.Woof.ObjectEncoding.CopyTurn

namespace Libp2pAsm.X64.Woof.ObjectEncoding
open TopicEncoding (setByte_head cons_sep split_copy_memory join_copy_memory)
open Kraken (WellFormedLayout)
open Std.ExtHashMap
open ProofChunks (Kept)
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

/-- Every payload length terminates; the source and the arbitrary frame are preserved. -/
theorem copy_exec (B W : List UInt8) (p q : BitVec 64) (R : Mem 64 → Prop)
    (s : MachineData) (hb : B.length < 2^64) (hw : W.length = B.length)
    (h9 : s.regs.r9.toBitVec = p) (hdx : s.regs.rdx.toBitVec = q)
    (hsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 B.length)
    (hm : s.dmem =⋆ Eq (B.At p) ⋆ (Eq (W.At q) ⋆ R)) :
    Eventually (step1 exe)
      (fun st => Kept s st.data ∧ st.pc = (exe).addrOf 164 ∧
        st.data.regs.r8 = s.regs.r8 ∧
        st.data.regs.rdx.toBitVec = q + BitVec.ofNat 64 B.length ∧
        st.data.dmem =⋆ Eq (B.At p) ⋆ (Eq (B.At q) ⋆ R))
      ⟨s, (exe).addrOf 155⟩ := by
  induction B generalizing W p q R s with
  | nil =>
    have hW : W = [] := by simpa using hw
    subst W
    refine label_step rfl ?_
    refine test_step rfl hsi ?_; intro f hz
    refine jz_step 164 rfl rfl hz ?_ ?_
    · intro _; exact Eventually.done _ ⟨ProofChunks.Unwritten.refl s |>.1, rfl, rfl, by simpa using hdx, hm⟩
    · intro h; exact (h rfl).elim
  | cons b B ih =>
    have hb' : B.length + 1 < 2^64 := hb
    refine label_step rfl ?_
    refine test_step rfl hsi ?_; intro f hz
    refine jz_step 164 rfl rfl hz ?_ ?_
    · intro h; have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, List.length_cons] at this
      omega
    · intro _
      refine eventually_trans _ _ _ _ (copy_turn _ b B W p q R hb' hw h9 hdx hm) ?_
      rintro _ ⟨f', m, rfl, hm'⟩
      have hs : (copied {s with status := f} b f' m).regs.rsi.toBitVec =
          BitVec.ofNat 64 B.length := by
        change s.regs.rsi.toBitVec - 1#64 = _
        rw [hsi]; simp only [List.length_cons]
        rw [BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega)]
        simp
      refine eventually_weaken _ _ _ _ ?_ (ih (W.drop 1) (p+1#64) (q+1#64) _ _
        (by omega) (by simp only [List.length_drop]; rw [hw]; simp) (by change s.regs.r9.toBitVec+1#64 = _; rw [h9])
        (by change s.regs.rdx.toBitVec+1#64 = _; rw [hdx]) hs
        (split_copy_memory b B W p q R (by omega) hw hm'))
      rintro st ⟨hk, hp, h8, hdx', hm''⟩
      refine ⟨hk, hp, h8, ?_, join_copy_memory b B p q R (by omega) hm''⟩
      rw [hdx', List.length_cons, BitVec.ofNat_add, BitVec.add_assoc]
      congr 1
      exact BitVec.add_comm _ _

end
end Libp2pAsm.X64.Woof.ObjectEncoding
