import Libp2pAsm.X64.Woof.ObjectDecoding.Core
import Libp2pAsm.X64.Woof.ObjectDecoding.Groups

namespace Libp2pAsm.X64.Woof.ObjectDecoding

open Kraken (WellFormedLayout)
open Libp2pAsm.Waggle.Objects (Cursor maxDepth groupStart groupStart_valid)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem Core.depth_nat {input : Input} {R : Mem 64 → Prop} {initial s : MachineData}
    {cursor : Cursor} (hc : Core input R initial cursor s) : s.regs.r9.toNat = cursor.groups.length := by
  change s.regs.r9.toBitVec.toNat = _
  rw [hc.depth, BitVec.toNat_ofNat]
  have hd := hc.valid.2.1
  simp only [maxDepth, Libp2pAsm.Waggle.Subscription.maxDepth, Libp2pAsm.Waggle.Subscription.maxDepth] at hd
  omega

theorem Core.pushed {input : Input} {R : Mem 64 → Prop} {initial s : MachineData}
    {cursor : Cursor} (hc : Core input R initial cursor s) (S : List UInt8) (number : Nat)
    (hn : number < 2 ^ 32) (hd : cursor.groups.length < 100) (hS : S.length = 848)
    (hstack : StackMatches S cursor.groups) (hselected : SelectionMatches S cursor.selected)
    (m : Mem 64) (hm : input.memory (setQword S cursor.groups.length (.ofNat 64 number)) R m)
    (f : StatusFlags) :
    Core input R initial { cursor with groups := number :: cursor.groups } (groupPushed s f m) := by
  have hstart : groupStart cursor number = .ok { cursor with groups := number :: cursor.groups } := by
    simp [groupStart, maxDepth, Libp2pAsm.Waggle.Subscription.maxDepth, Nat.not_le.mpr hd]
  refine ⟨groupStart_valid hc.valid hn hstart, hc.kept, hc.context, hc.base,
    hc.offset, hc.stop, ?_, ?_⟩
  · change s.regs.r9.toBitVec + 1#64 = BitVec.ofNat 64 (number :: cursor.groups).length
    rw [hc.depth, List.length_cons, BitVec.ofNat_add]
  · refine ⟨_, ?_, hm, stack_push number hS hstack hd,
      selection_after_push _ _ hS hd hselected⟩
    rw [length_setQword _ (by omega), hS]

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

def GroupStartPost (input : Input) (R : Mem 64 → Prop) (initial : MachineData)
    (cursor : Cursor) (number : Nat) (st : MachineState) : Prop :=
  match groupStart cursor number with
  | .error _ => Framed input R initial st.data ∧ st.pc = (exe).addrOf 237
  | .ok next => Core input R initial next st.data ∧ st.pc = (exe).addrOf 79

theorem group_start_core (input : Input) (R : Mem 64 → Prop) (initial s : MachineData)
    (cursor : Cursor) (hc : Core input R initial cursor s) (number : Nat)
    (hn : number < 2 ^ 32) (h10 : s.regs.r10.toBitVec >>> 3 = BitVec.ofNat 64 number) :
    Eventually (step1 exe) (GroupStartPost input R initial cursor number) ⟨s, (exe).addrOf 140⟩ := by
  refine eventually_trans _ _ _ _ (group_start_guard s) ?_
  rintro ⟨t, pc⟩ ⟨f, rfl, hpc⟩
  dsimp only at hpc
  rw [hc.depth_nat] at hpc
  by_cases hd : cursor.groups.length < 100
  · rw [ite_eq_left hd] at hpc
    subst pc
    rcases hc.scratch with ⟨S, hS, hm, hstack, hselected⟩
    refine eventually_weaken _ _ _ _ ?_
      (group_push { s with status := f } S input.scratch _ cursor.groups.length hd hS
        hc.base hc.depth (swap hm))
    rintro _ ⟨f', m, rfl, hm'⟩
    change m =⋆ Eq ((setQword S cursor.groups.length (s.regs.r10.toBitVec >>> 3)).At input.scratch) ⋆ _ at hm'
    rw [h10] at hm'
    simp only [GroupStartPost, groupStart, maxDepth, Libp2pAsm.Waggle.Subscription.maxDepth, Nat.not_le.mpr hd, ↓reduceIte]
    exact ⟨(hc.with_status f).pushed S number hn hd hS hstack hselected m (swap hm') f', trivial⟩
  · rw [ite_eq_right hd] at hpc
    subst pc
    refine Eventually.done _ ?_
    simp only [GroupStartPost, groupStart, maxDepth, Libp2pAsm.Waggle.Subscription.maxDepth, show cursor.groups.length ≥ 100 by omega,
      ↓reduceIte]
    exact ⟨(hc.with_status f).framed, trivial⟩

end
end Libp2pAsm.X64.Woof.ObjectDecoding
