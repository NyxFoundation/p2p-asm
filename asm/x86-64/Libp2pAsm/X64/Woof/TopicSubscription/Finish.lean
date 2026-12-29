import Libp2pAsm.X64.Woof.TopicSubscription.PayloadCore

namespace Libp2pAsm.X64.Woof.TopicSubscription

open Kraken (WellFormedLayout)
open Libp2pAsm.Waggle.Subscription (Cursor Span)

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

def ParsePost (input : Input) (R : Mem 64 → Prop) (initial : MachineData)
    (result : Except Libp2pAsm.Waggle.Subscription.Error Span) (st : MachineState) : Prop :=
  Framed input R initial st.data ∧
    match result with
    | .error error => st.pc = (exe).addrOf (parseErrorTarget error)
    | .ok span => span.offset + span.length ≤ input.bytes.length ∧
        st.data.regs.r10.toBitVec = BitVec.ofNat 64 span.offset ∧
        st.data.regs.r11.toBitVec = BitVec.ofNat 64 span.length ∧ st.pc = (exe).addrOf 184

theorem finish_depth (s : MachineData) :
    Eventually (step1 exe)
      (fun st => ∃ f, st.data = { s with status := f } ∧ st.pc = (exe).addrOf
        (if s.regs.r9.toBitVec = 0#64 then 180 else 201))
      ⟨s, (exe).addrOf 177⟩ := by
  refine label_step rfl ?_
  refine test_step rfl rfl ?_
  intro f hz
  refine jnz_step 201 rfl rfl hz ?_ ?_
  · intro h
    change s.regs.r9.toBitVec ≠ 0#64 at h
    exact Eventually.done _ ⟨f, rfl, by rw [ite_eq_right h]⟩
  · intro h
    change s.regs.r9.toBitVec = 0#64 at h
    exact Eventually.done _ ⟨f, rfl, by rw [ite_eq_left h]⟩

theorem finish_topic_read (s : MachineData) (S : List UInt8) (q : BitVec 64) (R : Mem 64 → Prop)
    (hS : S.length = 816) (h8 : s.regs.r8.toBitVec = q) (hm : s.dmem =⋆ Eq (S.At q) ⋆ R) :
    Eventually (step1 exe)
      (fun st => ∃ f, if qwordAt S 100 = BitVec.ofInt 64 (-1) then
        st = ⟨working s s.regs.rax s.regs.rcx ⟨qwordAt S 100⟩ s.regs.r11 f, (exe).addrOf 204⟩
        else st = ⟨working s s.regs.rax s.regs.rcx ⟨qwordAt S 100⟩ ⟨qwordAt S 101⟩ f,
          (exe).addrOf 184⟩)
      ⟨s, (exe).addrOf 180⟩ := by
  refine load_step 100 rfl hm (by omega) (by omega) ?_ ?_
  · change s.regs.r8.toBitVec + 800#64 = q + 800#64; rw [h8]
  refine cmp_const_step rfl rfl rfl ?_
  intro f hz _
  refine jz_step 204 rfl rfl hz ?_ ?_
  · intro h
    change qwordAt S 100 = BitVec.ofInt 64 (-1) at h
    exact Eventually.done _ ⟨f, by rw [ite_eq_left h]; rfl⟩
  · intro h
    change qwordAt S 100 ≠ BitVec.ofInt 64 (-1) at h
    refine load_step 101 rfl hm (by omega) (by omega) ?_ ?_
    · change s.regs.r8.toBitVec + 808#64 = q + 808#64; rw [h8]
    exact Eventually.done _ ⟨f, by rw [ite_eq_right h]; rfl⟩

theorem finish_topic_core (input : Input) (R : Mem 64 → Prop) (initial s : MachineData)
    (cursor : Cursor) (hv : input.Valid) (hc : Core input R initial cursor s)
    (hg : cursor.groups = []) :
    Eventually (step1 exe) (ParsePost input R initial (Libp2pAsm.Waggle.Subscription.finish cursor))
      ⟨s, (exe).addrOf 180⟩ := by
  rcases hc.scratch with ⟨S, hS, hm, _, htopic⟩
  refine eventually_weaken _ _ _ _ ?_ (finish_topic_read s S input.scratch _ hS hc.base (swap hm))
  rintro st ⟨f, hp⟩
  cases ht : cursor.topic with
  | none =>
    simp only [TopicMatches, ht] at htopic
    rw [ite_eq_left htopic] at hp
    subst hp
    simp only [ParsePost, Libp2pAsm.Waggle.Subscription.finish, hg, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, ht]
    exact ⟨(hc.working _ _ _ _ _).framed, rfl⟩
  | some span =>
    simp only [TopicMatches, ht] at htopic
    have hb := hc.valid.2.2.2 span ht
    have hbound := hv.2.2
    have hoff := hc.valid.1
    have hne : qwordAt S 100 ≠ BitVec.ofInt 64 (-1) := by
      rw [htopic.1]
      intro hh
      have hn := congrArg BitVec.toNat hh
      simp only [BitVec.toNat_ofNat] at hn
      change span.offset % 2 ^ 64 = 18446744073709551615 at hn
      omega
    rw [ite_eq_right hne] at hp
    subst hp
    simp only [ParsePost, Libp2pAsm.Waggle.Subscription.finish, hg, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, ht]
    exact ⟨(hc.working _ _ _ _ _).framed, by omega, htopic.1, htopic.2, trivial⟩

theorem finish_core (input : Input) (R : Mem 64 → Prop) (initial s : MachineData)
    (cursor : Cursor) (hv : input.Valid) (hc : Core input R initial cursor s) :
    Eventually (step1 exe) (ParsePost input R initial (Libp2pAsm.Waggle.Subscription.finish cursor))
      ⟨s, (exe).addrOf 177⟩ := by
  refine eventually_trans _ _ _ _ (finish_depth s) ?_
  rintro ⟨t, pc⟩ ⟨f, rfl, hpc⟩
  dsimp only at hpc
  by_cases hg : cursor.groups = []
  · rw [ite_eq_left (hc.depth_zero.mpr hg)] at hpc
    subst pc
    exact finish_topic_core input R initial { s with status := f } cursor hv (hc.with_status f) hg
  · rw [ite_eq_right (fun h => hg (hc.depth_zero.mp h))] at hpc
    subst pc
    have hi : cursor.groups.isEmpty = false := by simpa using hg
    refine Eventually.done _ ?_
    simp only [ParsePost, Libp2pAsm.Waggle.Subscription.finish, hi, Bool.not_false, ↓reduceIte]
    exact ⟨(hc.with_status f).framed, rfl⟩

end
end Libp2pAsm.X64.Woof.TopicSubscription
