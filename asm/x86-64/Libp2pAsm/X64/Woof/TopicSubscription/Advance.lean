import Libp2pAsm.X64.Woof.TopicSubscription.Core
import Libp2pAsm.X64.Woof.TopicSubscription.Payload

namespace Libp2pAsm.X64.Woof.TopicSubscription

open Kraken (WellFormedLayout)
open Libp2pAsm.Waggle.Subscription (Cursor)

theorem Core.advanced {input : Input} {R : Mem 64 → Prop} {initial s : MachineData}
    {cursor : Cursor} (hc : Core input R initial cursor s) (length : Nat)
    (hax : s.regs.rax.toBitVec = BitVec.ofNat 64 length)
    (hfits : cursor.offset + length ≤ input.bytes.length) (f : StatusFlags) :
    Core input R initial { cursor with offset := cursor.offset + length } (advanced s f) := by
  refine ⟨Libp2pAsm.Waggle.Subscription.valid_offset hc.valid _ (by omega) hfits,
    hc.kept, hc.context, hc.base, ?_, hc.stop, hc.depth, hc.scratch⟩
  change s.regs.rsi.toBitVec + s.regs.rax.toBitVec = _
  rw [hc.offset, hax, advance_address]

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

theorem advance_core (input : Input) (R : Mem 64 → Prop) (initial s : MachineData)
    (cursor : Cursor) (hc : Core input R initial cursor s) (length : Nat)
    (hax : s.regs.rax.toBitVec = BitVec.ofNat 64 length)
    (hfits : cursor.offset + length ≤ input.bytes.length) :
    Eventually (step1 exe)
      (fun st => Core input R initial { cursor with offset := cursor.offset + length } st.data ∧
        st.pc = (exe).addrOf 75)
      ⟨s, (exe).addrOf 168⟩ := by
  refine eventually_weaken _ _ _ _ ?_ (advance_exec s)
  rintro _ ⟨f, rfl⟩
  exact ⟨hc.advanced length hax hfits f, rfl⟩

end
end Libp2pAsm.X64.Woof.TopicSubscription
