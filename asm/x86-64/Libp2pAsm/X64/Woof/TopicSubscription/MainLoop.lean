import Libp2pAsm.X64.Woof.TopicSubscription.FieldCore
import Libp2pAsm.X64.Woof.TopicSubscription.Finish

namespace Libp2pAsm.X64.Woof.TopicSubscription

open Kraken (WellFormedLayout)
open Libp2pAsm.Waggle.Subscription (Cursor scan field parse scan_refines field_bounds)

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

theorem Core.at_end {input : Input} {R : Mem 64 → Prop} {initial s : MachineData}
    {cursor : Cursor} (hv : input.Valid) (hc : Core input R initial cursor s) :
    s.regs.rsi.toBitVec = s.regs.rdx.toBitVec ↔ cursor.offset = input.bytes.length := by
  rw [hc.offset, hc.stop]
  have hl := hv.2.2
  have ho := hc.valid.1
  exact address_injective _ _ _ (by omega) (by omega)

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

theorem main_guard (s : MachineData) :
    Eventually (step1 exe)
      (fun st => ∃ f, st.data = { s with status := f } ∧ st.pc = (exe).addrOf
        (if s.regs.rsi.toBitVec = s.regs.rdx.toBitVec then 177 else 78))
      ⟨s, (exe).addrOf 75⟩ := by
  refine label_step rfl ?_
  refine cmp_step rfl rfl rfl ?_
  intro f hz _
  refine jz_step 177 rfl rfl hz ?_ ?_
  · intro h
    change s.regs.rsi.toBitVec = s.regs.rdx.toBitVec at h
    exact Eventually.done _ ⟨f, rfl, by rw [ite_eq_left h]⟩
  · intro h
    change s.regs.rsi.toBitVec ≠ s.regs.rdx.toBitVec at h
    exact Eventually.done _ ⟨f, rfl, by rw [ite_eq_right h]⟩

theorem scan_core (input : Input) (R : Mem 64 → Prop) (initial : MachineData) (hv : input.Valid)
    (fuel : Nat) (s : MachineData) (cursor : Cursor) (hc : Core input R initial cursor s)
    (hf : input.bytes.length - cursor.offset < fuel) :
    Eventually (step1 exe) (ParsePost input R initial (scan input.bytes fuel cursor))
      ⟨s, (exe).addrOf 75⟩ := by
  induction fuel generalizing cursor s with
  | zero => omega
  | succ fuel ih =>
    refine eventually_trans _ _ _ _ (main_guard s) ?_
    rintro ⟨t, pc⟩ ⟨f, rfl, hpc⟩
    dsimp only at hpc
    by_cases he : cursor.offset = input.bytes.length
    · rw [ite_eq_left ((hc.at_end hv).mpr he)] at hpc
      subst pc
      have hh := finish_core input R initial { s with status := f } cursor hv (hc.with_status f)
      simpa only [scan, he, ↓reduceIte] using hh
    · rw [ite_eq_right (fun h => he ((hc.at_end hv).mp h))] at hpc
      subst pc
      have hbound : ¬ cursor.offset > input.bytes.length := Nat.not_lt.mpr hc.valid.1
      refine eventually_trans _ _ _ _
        (field_core input R initial { s with status := f } cursor hv (hc.with_status f)) ?_
      intro st hp
      cases hr : field input.bytes cursor with
      | error error =>
        simp only [RecordPost, hr] at hp
        refine Eventually.done _ ?_
        simpa only [ParsePost, scan, he, hbound, ↓reduceIte, hr, bind, Except.bind] using hp
      | ok next =>
        simp only [RecordPost, hr] at hp
        have hb := field_bounds hr
        rcases st with ⟨u, pc⟩
        dsimp only at hp
        have hpc := hp.2
        subst pc
        have hh := ih u next hp.1 (by omega)
        simpa only [scan, he, hbound, ↓reduceIte, hr, bind, Except.bind] using hh

theorem parse_core (input : Input) (R : Mem 64 → Prop) (initial s : MachineData)
    (cursor : Cursor) (hv : input.Valid) (hc : Core input R initial cursor s) :
    Eventually (step1 exe) (ParsePost input R initial (parse input.bytes cursor))
      ⟨s, (exe).addrOf 75⟩ := by
  have hf : input.bytes.length - cursor.offset < input.bytes.length + 1 := by omega
  have hh := scan_core input R initial hv (input.bytes.length + 1) s cursor hc hf
  rw [scan_refines input.bytes _ cursor hf] at hh
  exact hh

end
end Libp2pAsm.X64.Woof.TopicSubscription
