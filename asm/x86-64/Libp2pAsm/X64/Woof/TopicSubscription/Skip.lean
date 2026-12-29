import Libp2pAsm.X64.Woof.TopicSubscription.Advance

namespace Libp2pAsm.X64.Woof.TopicSubscription

open Kraken (WellFormedLayout)
open Libp2pAsm.Waggle.Subscription (Cursor)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem Core.remaining_check {input : Input} {R : Mem 64 → Prop} {initial s : MachineData}
    {cursor : Cursor} (hv : input.Valid) (hc : Core input R initial cursor s) (length : Nat)
    (hl : length < 2 ^ 64) (hax : s.regs.rax.toBitVec = BitVec.ofNat 64 length) :
    (s.regs.rdx.toBitVec - s.regs.rsi.toBitVec).toNat < s.regs.rax.toNat ↔
      ¬ cursor.offset + length ≤ input.bytes.length := by
  change _ < s.regs.rax.toBitVec.toNat ↔ _
  have hb := hv.2.2
  have ho := hc.valid.1
  rw [hc.stop, hc.offset, remaining_bytes _ _ _ hc.valid.1 (by omega), hax]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl,
    Nat.mod_eq_of_lt (show input.bytes.length - cursor.offset < 2 ^ 64 by omega)]
  omega

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

def SkipPost (input : Input) (R : Mem 64 → Prop) (initial : MachineData)
    (cursor : Cursor) (length : Nat) (st : MachineState) : Prop :=
  if cursor.offset + length ≤ input.bytes.length then
    Core input R initial { cursor with offset := cursor.offset + length } st.data ∧
      st.pc = (exe).addrOf 75
  else Framed input R initial st.data ∧ st.pc = (exe).addrOf 201

theorem skip_core (input : Input) (R : Mem 64 → Prop) (initial s : MachineData)
    (cursor : Cursor) (hv : input.Valid) (hc : Core input R initial cursor s) (length : Nat)
    (hl : length < 2 ^ 64) (hax : s.regs.rax.toBitVec = BitVec.ofNat 64 length) :
    Eventually (step1 exe) (SkipPost input R initial cursor length) ⟨s, (exe).addrOf 171⟩ := by
  refine label_step rfl ?_
  refine eventually_trans _ _ _ _ (remaining_guard s 172 (.inr rfl)) ?_
  rintro ⟨t, pc⟩ ⟨f, rfl, hpc⟩
  dsimp only at hpc
  have hrem := hc.remaining_check hv length hl hax
  have hcore : Core input R initial cursor (remainingState s f) :=
    hc.working s.regs.rax s.regs.rcx s.regs.r10 (s.regs.rdx - s.regs.rsi) f
  by_cases hfits : cursor.offset + length ≤ input.bytes.length
  · rw [ite_eq_right (fun h => hrem.mp h hfits)] at hpc
    subst pc
    refine jump_step 168 rfl rfl ?_
    refine eventually_weaken _ _ _ _ ?_
      (advance_core input R initial (remainingState s f) cursor hcore length hax hfits)
    intro st hp
    unfold SkipPost
    rw [ite_eq_left hfits]
    exact hp
  · rw [ite_eq_left (hrem.mpr hfits)] at hpc
    subst pc
    refine Eventually.done _ ?_
    simp only [SkipPost, hfits, ↓reduceIte]
    exact ⟨hcore.framed, trivial⟩

end
end Libp2pAsm.X64.Woof.TopicSubscription
