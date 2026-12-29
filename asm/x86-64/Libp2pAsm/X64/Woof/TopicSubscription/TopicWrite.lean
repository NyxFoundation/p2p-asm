import Libp2pAsm.X64.Woof.TopicSubscription.Advance

namespace Libp2pAsm.X64.Woof.TopicSubscription

open Kraken (WellFormedLayout)
open Libp2pAsm.Waggle.Subscription (Cursor)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def recorded (cursor : Cursor) (length : Nat) : Cursor :=
  { cursor with offset := cursor.offset + length, topic := some ⟨cursor.offset, length⟩ }

theorem Core.recorded {input : Input} {R : Mem 64 → Prop} {initial s : MachineData}
    {cursor : Cursor} (hc : Core input R initial cursor s) (S : List UInt8) (length : Nat)
    (hS : S.length = 816) (hstack : StackMatches S cursor.groups)
    (hax : s.regs.rax.toBitVec = BitVec.ofNat 64 length)
    (hfits : cursor.offset + length ≤ input.bytes.length) (m : Mem 64)
    (hm : input.memory (setQword (setQword S 100 (.ofNat 64 cursor.offset)) 101
      (.ofNat 64 length)) R m) (f g : StatusFlags) :
    Core input R initial (recorded cursor length)
      (TopicSubscription.advanced (topicStored s input.base f m) g) := by
  refine ⟨?_, hc.kept, hc.context, hc.base, ?_, hc.stop, hc.depth, ?_⟩
  · refine ⟨hfits, hc.valid.2.1, hc.valid.2.2.1, ?_⟩
    intro span ht
    cases ht
    exact Nat.le_refl _
  · change s.regs.rsi.toBitVec + s.regs.rax.toBitVec = _
    rw [hc.offset, hax, advance_address]
    rfl
  · have hfirst : (setQword S 100 (.ofNat 64 cursor.offset)).length = 816 := by
      rw [length_setQword _ (by omega), hS]
    refine ⟨_, ?_, hm, stack_after_topic _ _ hS hstack, topic_after_write _ _ hS⟩
    rw [length_setQword _ (by omega), hfirst]

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

theorem topic_write_core (input : Input) (R : Mem 64 → Prop) (initial s : MachineData)
    (cursor : Cursor) (hv : input.Valid) (hc : Core input R initial cursor s) (length : Nat)
    (hax : s.regs.rax.toBitVec = BitVec.ofNat 64 length)
    (hfits : cursor.offset + length ≤ input.bytes.length) :
    Eventually (step1 exe)
      (fun st => Core input R initial (recorded cursor length) st.data ∧ st.pc = (exe).addrOf 75)
      ⟨s, (exe).addrOf 163⟩ := by
  rcases hc.scratch with ⟨S, hS, hm, hstack, _⟩
  have hoff : s.regs.rsi.toBitVec - qwordAt input.context 10 =
      BitVec.ofNat 64 cursor.offset := by
    rw [hc.offset, Input.base, BitVec.add_comm, BitVec.add_sub_cancel]
  refine eventually_trans _ _ _ _
    (topic_store s input.context S input.address input.scratch _ hv.1 hS hc.context hc.base hm) ?_
  rintro _ ⟨f, m, rfl, hm'⟩
  rw [hoff, hax] at hm'
  refine eventually_weaken _ _ _ _ ?_ (advance_exec (topicStored s input.base f m))
  rintro _ ⟨g, rfl⟩
  exact ⟨hc.recorded S length hS hstack hax hfits m hm' f g, rfl⟩

end
end Libp2pAsm.X64.Woof.TopicSubscription
