import Libp2pAsm.X64.Woof.ObjectDecoding.Advance
import Libp2pAsm.X64.Woof.ObjectDecoding.FieldStore

namespace Libp2pAsm.X64.Woof.ObjectDecoding
open Kraken (WellFormedLayout)
open Libp2pAsm.Waggle.Objects (Cursor Selection)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def recorded (cursor : Cursor) (index length : Nat) : Cursor :=
  { cursor with
    offset := cursor.offset + length
    selected := cursor.selected.set index ⟨cursor.offset, length⟩ }

theorem Core.recorded {input : Input} {R : Mem 64 → Prop} {initial s : MachineData}
    {cursor : Cursor} (hc : Core input R initial cursor s) (S : List UInt8) (index length : Nat)
    (hi : index < 3) (hS : S.length = 848) (hstack : StackMatches S cursor.groups)
    (hselected : SelectionMatches S cursor.selected)
    (hax : s.regs.rax.toBitVec = BitVec.ofNat 64 length)
    (hfits : cursor.offset + length ≤ input.bytes.length) (m : Mem 64)
    (hm : input.memory (saveSpan S index ⟨cursor.offset, length⟩) R m) (f g : StatusFlags) :
    Core input R initial (recorded cursor index length)
      (ObjectDecoding.advanced (fieldStored s input.base f m) g) := by
  refine ⟨?_, hc.kept, hc.context, hc.base, ?_, hc.stop, hc.depth, ?_⟩
  · refine ⟨hfits, hc.valid.2.1, hc.valid.2.2.1, ?_⟩
    change (cursor.selected.set index ⟨cursor.offset, length⟩).Valid (cursor.offset + length)
    exact Selection.valid_set (Selection.valid_more hc.valid.2.2.2 (by omega)) hi (Nat.le_refl _)
  · change s.regs.rsi.toBitVec + s.regs.rax.toBitVec = _
    rw [hc.offset, hax, advance_address]
    rfl
  · exact ⟨_, saveSpan_length index _ hS hi, hm,
      stack_after_write index _ hS hi hstack, selection_after_write index _ hS hi hselected⟩

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

theorem field_write_indexed (input : Input) (R : Mem 64 → Prop) (initial s : MachineData)
    (cursor : Cursor) (hv : input.Valid) (hc : Core input R initial cursor s) (index length : Nat)
    (hi : index < 3) (h10 : s.regs.r10.toBitVec = BitVec.ofNat 64 (2 * index))
    (hax : s.regs.rax.toBitVec = BitVec.ofNat 64 length)
    (hfits : cursor.offset + length ≤ input.bytes.length) :
    Eventually (step1 exe)
      (fun st => Core input R initial (recorded cursor index length) st.data ∧ st.pc = (exe).addrOf 79)
      ⟨s, (exe).addrOf 172⟩ := by
  rcases hc.scratch with ⟨S, hS, hm, hstack, hselected⟩
  have hoff : s.regs.rsi.toBitVec - qwordAt input.context 10 = BitVec.ofNat 64 cursor.offset := by
    rw [hc.offset, Input.base, BitVec.add_comm, BitVec.add_sub_cancel]
  refine eventually_trans _ _ _ _
    (field_store s input.context S input.address input.scratch _ index hi hv.1 hS
      hc.context hc.base h10 hm) ?_
  rintro _ ⟨f, m, rfl, hm'⟩
  rw [hoff, hax] at hm'
  refine eventually_weaken _ _ _ _ ?_ (advance_exec (fieldStored s input.base f m))
  rintro _ ⟨g, rfl⟩
  exact ⟨hc.recorded S index length hi hS hstack hselected hax hfits m hm' f g, rfl⟩

theorem field_write_core (input : Input) (R : Mem 64 → Prop) (initial s : MachineData)
    (cursor : Cursor) (hv : input.Valid) (hc : Core input R initial cursor s) (number length : Nat)
    (hn : 2 ≤ number ∧ number ≤ 4)
    (ht : s.regs.r10.toBitVec = BitVec.ofNat 64 (8 * number + 2))
    (hax : s.regs.rax.toBitVec = BitVec.ofNat 64 length)
    (hfits : cursor.offset + length ≤ input.bytes.length) :
    Eventually (step1 exe)
      (fun st => Core input R initial (recorded cursor (number - 2) length) st.data ∧
        st.pc = (exe).addrOf 79)
      ⟨s, (exe).addrOf 169⟩ := by
  refine eventually_trans _ _ _ _ (field_index s number hn.1 hn.2 ht) ?_
  rintro _ ⟨f, rfl⟩
  exact field_write_indexed input R initial (fieldIndexed s (number - 2) f) cursor hv
    (hc.working s.regs.rax s.regs.rcx _ s.regs.r11 f) (number - 2) length (by omega) rfl hax hfits

end
end Libp2pAsm.X64.Woof.ObjectDecoding
