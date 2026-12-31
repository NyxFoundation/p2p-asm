import Libp2pAsm.X64.Woof.TopicSubscription.LengthDelimited
import Libp2pAsm.X64.Woof.TopicSubscription.VarintValue
import Libp2pAsm.X64.Woof.TopicSubscription.GroupEnd

namespace Libp2pAsm.X64.Woof.TopicSubscription

open Kraken (WellFormedLayout)
open Libp2pAsm.Waggle.Subscription (Cursor wire readVarint advance groupStart groupEnd)

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

theorem target0 : wireTarget 0 = 133 := rfl
theorem target1 : wireTarget 1 = 130 := rfl
theorem target2 : wireTarget 2 = 80 := rfl
theorem target3 : wireTarget 3 = 136 := rfl
theorem target4 : wireTarget 4 = 143 := rfl
theorem target5 : wireTarget 5 = 128 := rfl

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

theorem wire_varint_core (input : Input) (R : Mem 64 → Prop) (initial s : MachineData)
    (cursor : Cursor) (hv : input.Valid) (hc : Core input R initial cursor s)
    (tag : Nat) (hw : tag % 8 = 0) :
    Eventually (step1 exe) (RecordPost input R initial (wire input.bytes cursor tag))
      ⟨s, (exe).addrOf 133⟩ := by
  refine eventually_weaken _ _ _ _ ?_ (varint_value input R initial s cursor hv hc)
  intro st hp
  cases hr : readVarint input.bytes cursor.offset with
  | error error =>
    have he := read_error hr
    subst error
    simpa only [VarintValuePost, RecordPost, parseErrorTarget, wire, hw, hr, bind, Except.bind] using hp
  | ok pair =>
    rcases pair with ⟨value, offset⟩
    simpa only [VarintValuePost, RecordPost, parseErrorTarget, wire, hw, hr, bind, Except.bind, pure, Except.pure] using hp

theorem fixed_core (input : Input) (R : Mem 64 → Prop) (initial s : MachineData)
    (cursor : Cursor) (hv : input.Valid) (hc : Core input R initial cursor s)
    (index width : Nat) (hi : index = 128 ∧ width = 4 ∨ index = 130 ∧ width = 8) :
    Eventually (step1 exe) (RecordPost input R initial (advance input.bytes cursor width))
      ⟨s, (exe).addrOf index⟩ := by
  rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine const_step rfl rfl ?_
    refine jump_step 171 rfl rfl ?_
    have hh := skip_core input R initial (working s 4 s.regs.rcx s.regs.r10 s.regs.r11 s.status)
      cursor hv (hc.working _ _ _ _ _) 4 (by decide) rfl
    refine eventually_weaken _ _ _ _ ?_ hh
    intro st hp
    by_cases hf : cursor.offset + 4 ≤ input.bytes.length <;>
      simpa only [SkipPost, RecordPost, parseErrorTarget, advance, hf, ↓reduceIte] using hp
  · refine label_step rfl ?_
    refine const_step rfl rfl ?_
    refine jump_step 171 rfl rfl ?_
    have hh := skip_core input R initial (working s 8 s.regs.rcx s.regs.r10 s.regs.r11 s.status)
      cursor hv (hc.working _ _ _ _ _) 8 (by decide) rfl
    refine eventually_weaken _ _ _ _ ?_ hh
    intro st hp
    by_cases hf : cursor.offset + 8 ≤ input.bytes.length <;>
      simpa only [SkipPost, RecordPost, parseErrorTarget, advance, hf, ↓reduceIte] using hp

theorem group_start_record (input : Input) (R : Mem 64 → Prop) (initial : MachineData)
    (cursor : Cursor) (number : Nat) (st : MachineState) :
    GroupStartPost input R initial cursor number st =
      RecordPost input R initial (groupStart cursor number) st := by
  by_cases hd : cursor.groups.length ≥ Libp2pAsm.Waggle.Subscription.maxDepth <;>
    simp only [GroupStartPost, RecordPost, groupStart, hd, ↓reduceIte, parseErrorTarget]

theorem group_end_record (input : Input) (R : Mem 64 → Prop) (initial : MachineData)
    (cursor : Cursor) (number : Nat) (st : MachineState) :
    GroupEndPost input R initial cursor number st =
      RecordPost input R initial (groupEnd cursor number) st := by
  cases hg : cursor.groups with
  | nil => simp only [GroupEndPost, RecordPost, groupEnd, hg, parseErrorTarget]
  | cons first rest =>
    by_cases hm : first = number <;>
      simp only [GroupEndPost, RecordPost, groupEnd, hg, hm, ↓reduceIte, parseErrorTarget]

theorem wire_core (input : Input) (R : Mem 64 → Prop) (initial s : MachineData)
    (cursor : Cursor) (hv : input.Valid) (hc : Core input R initial cursor s) (tag : Nat)
    (ht : tagValid tag) (h10 : s.regs.r10.toBitVec = BitVec.ofNat 64 tag) :
    Eventually (step1 exe) (RecordPost input R initial (wire input.bytes cursor tag))
      ⟨s, (exe).addrOf (wireTarget (tag % 8))⟩ := by
  have htn : (BitVec.ofNat 64 tag).toNat = tag := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := ht.2; omega)]
  have hnumber : tag / 8 < 2 ^ 32 := by have := ht.2; omega
  have hshift : s.regs.r10.toBitVec >>> 3 = BitVec.ofNat 64 (tag / 8) := by
    rw [h10, field_number tag ht.2]
  match hw : tag % 8 with
  | 0 => simpa only [hw, target0] using
      wire_varint_core input R initial s cursor hv hc tag hw
  | 1 =>
    simpa only [hw, wire, target1] using
      fixed_core input R initial s cursor hv hc 130 8 (.inr ⟨rfl, rfl⟩)
  | 2 =>
    have htopic : s.regs.r10.toBitVec = 10#64 ↔ tag / 8 = 1 := by
      rw [h10, ← BitVec.toNat_inj, htn]
      change tag = 10 ↔ tag / 8 = 1
      omega
    have h0 : s.regs.r10.toBitVec ≠ 0#64 := by
      intro heq
      have hh := congrArg BitVec.toNat heq
      rw [h10, htn] at hh
      have := ht.1; change tag = 0 at hh; omega
    have h1 : s.regs.r10.toBitVec ≠ 1#64 := by
      intro heq
      have hh := congrArg BitVec.toNat heq
      rw [h10, htn] at hh
      have := ht.1; change tag = 1 at hh; omega
    simpa only [hw, wire, target2] using
      length_delimited_core input R initial s cursor hv hc (tag / 8) htopic h0 h1
  | 3 =>
    simp only [hw, wire, target3]
    refine eventually_weaken _ _ _ _ ?_
      (group_start_core input R initial s cursor hc (tag / 8) hnumber hshift)
    intro st hp
    rw [← group_start_record]
    exact hp
  | 4 =>
    simp only [hw, wire, target4]
    refine eventually_weaken _ _ _ _ ?_
      (group_end_core input R initial s cursor hc (tag / 8) hnumber hshift)
    intro st hp
    rw [← group_end_record]
    exact hp
  | 5 =>
    simpa only [hw, wire, target5] using
      fixed_core input R initial s cursor hv hc 128 4 (.inl ⟨rfl, rfl⟩)
  | n + 6 =>
    have hbad : wireTarget (n + 6) = 201 := by
      simp [wireTarget, show n + 6 ≠ 1 by omega,
        show n + 6 ≠ 2 by omega, show n + 6 ≠ 3 by omega, show n + 6 ≠ 4 by omega,
        show n + 6 ≠ 5 by omega]
    rw [hbad]
    refine Eventually.done _ ?_
    have hresult : wire input.bytes cursor tag = .error .malformed := by
      unfold wire
      rw [hw]
      rfl
    unfold RecordPost
    rw [hresult]
    exact ⟨hc.framed, rfl⟩

end
end Libp2pAsm.X64.Woof.TopicSubscription
