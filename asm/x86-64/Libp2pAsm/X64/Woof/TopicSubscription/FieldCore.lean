import Libp2pAsm.X64.Woof.TopicSubscription.WireCore

namespace Libp2pAsm.X64.Woof.TopicSubscription

open Kraken (WellFormedLayout)
open Libp2pAsm.Waggle.Subscription (Cursor readVarint field wire)

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

def checkedWire (bytes : List UInt8) (cursor : Cursor) (tag : Nat) :
    Except Libp2pAsm.Waggle.Subscription.Error Cursor :=
  if tag ≥ 2 ^ 32 || tag / 8 = 0 then .error .malformed else wire bytes cursor tag

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

theorem tag_core (input : Input) (R : Mem 64 → Prop) (initial s : MachineData)
    (cursor : Cursor) (hv : input.Valid) (hc : Core input R initial cursor s) (tag : Nat)
    (ht : tag < 2 ^ 64) (hax : s.regs.rax.toBitVec = BitVec.ofNat 64 tag) :
    Eventually (step1 exe) (RecordPost input R initial (checkedWire input.bytes cursor tag))
      ⟨s, (exe).addrOf 108⟩ := by
  have hn : s.regs.rax.toNat = tag := by
    change s.regs.rax.toBitVec.toNat = _
    rw [hax, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht]
  refine eventually_trans _ _ _ _ (tag_dispatch s) ?_
  rintro st ⟨f, hp⟩
  rw [hn] at hp
  by_cases hvalid : tagValid tag
  · rw [ite_eq_left hvalid] at hp
    subst hp
    have hcore : Core input R initial cursor (tagReady s f) := hc.working _ _ _ _ _
    have hr := wire_core input R initial (tagReady s f) cursor hv hcore tag hvalid hax
    have hgood := (tag_valid_iff tag).mp hvalid
    simpa only [checkedWire, Bool.or_eq_true, decide_eq_true_eq, hgood, ↓reduceIte] using hr
  · rw [ite_eq_right hvalid] at hp
    subst hp
    have hcore : Core input R initial cursor (tagChecked s f) := hc.working _ _ _ _ _
    have hbad : tag ≥ 2 ^ 32 ∨ tag / 8 = 0 := by
      by_cases hh : tag ≥ 2 ^ 32 ∨ tag / 8 = 0
      · exact hh
      · exact False.elim (hvalid ((tag_valid_iff tag).mpr hh))
    refine Eventually.done _ ?_
    simp only [RecordPost, checkedWire, Bool.or_eq_true, decide_eq_true_eq, hbad, ↓reduceIte]
    exact ⟨hcore.framed, rfl⟩

theorem tag_dispatch_core (input : Input) (R : Mem 64 → Prop) (initial s : MachineData)
    (cursor : Cursor) (hv : input.Valid) (hc : Core input R initial cursor s) (tag : Nat)
    (ht : tag < 2 ^ 64) (hax : s.regs.rax.toBitVec = BitVec.ofNat 64 tag)
    (hmode : s.regs.r10.toBitVec = 0#64) :
    Eventually (step1 exe) (RecordPost input R initial (checkedWire input.bytes cursor tag))
      ⟨s, (exe).addrOf 103⟩ := by
  refine eventually_trans _ _ _ _ (varint_dispatch s) ?_
  rintro ⟨t, pc⟩ ⟨f, rfl, hpc⟩
  dsimp only at hpc
  rw [ite_eq_left hmode] at hpc
  subst pc
  exact tag_core input R initial { s with status := f } cursor hv (hc.with_status f) tag ht hax

theorem field_core (input : Input) (R : Mem 64 → Prop) (initial s : MachineData)
    (cursor : Cursor) (hv : input.Valid) (hc : Core input R initial cursor s) :
    Eventually (step1 exe) (RecordPost input R initial (field input.bytes cursor))
      ⟨s, (exe).addrOf 78⟩ := by
  refine const_step rfl rfl ?_
  refine jump_step 80 rfl rfl ?_
  let started := working s s.regs.rax s.regs.rcx 0 s.regs.r11 s.status
  have hcore : Core input R initial cursor started := hc.working _ _ _ _ _
  refine eventually_trans _ _ _ _ (read_exec input R initial started cursor hv hcore) ?_
  intro st hp
  have hkeep := hp.1
  cases hr : readVarint input.bytes cursor.offset with
  | error error =>
    have he := read_error hr
    subst error
    simp only [ReadPost, hr] at hp
    refine Eventually.done _ ?_
    simp only [RecordPost, field, hr, bind, Except.bind]
    exact ⟨hcore.framed.after_unwritten (varint_unwritten hkeep), hp.2⟩
  | ok pair =>
    rcases pair with ⟨tag, offset⟩
    simp only [ReadPost, hr] at hp
    have hmode : st.data.regs.r10 = 0 := (varint_registers hkeep).2.2.2
    rcases st with ⟨t, pc⟩
    dsimp only at hp hmode
    have hpc := hp.2.1
    subst pc
    have hh := tag_dispatch_core input R initial t { cursor with offset } hv hp.2.2.2.2
      tag hp.2.2.1 hp.2.2.2.1 (by rw [hmode]; rfl)
    have hf : field input.bytes cursor = checkedWire input.bytes { cursor with offset } tag := by
      unfold field
      rw [hr]
      rfl
    rw [hf]
    exact hh

end
end Libp2pAsm.X64.Woof.TopicSubscription
