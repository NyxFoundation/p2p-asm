import Libp2pAsm.X64.Woof.ObjectDecoding.FieldWrite
import Libp2pAsm.X64.Woof.ObjectDecoding.Skip
import Libp2pAsm.X64.Woof.ObjectDecoding.GroupStart

namespace Libp2pAsm.X64.Woof.ObjectDecoding

open Kraken (WellFormedLayout)
open Libp2pAsm.Waggle.Objects (Cursor payload advance maxMessage)

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

theorem Core.depth_zero {input : Input} {R : Mem 64 → Prop} {initial s : MachineData}
    {cursor : Cursor} (hc : Core input R initial cursor s) :
    s.regs.r9.toBitVec = 0#64 ↔ cursor.groups = [] := by
  rw [← BitVec.toNat_inj]
  change s.regs.r9.toNat = 0 ↔ _
  rw [hc.depth_nat, List.length_eq_zero_iff]

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

def parseErrorTarget : Libp2pAsm.Waggle.Objects.Error → Nat
  | .resource => 237
  | .missing => 234
  | .length => 222
  | _ => 231

def RecordPost (input : Input) (R : Mem 64 → Prop) (initial : MachineData)
    (result : Except Libp2pAsm.Waggle.Objects.Error Cursor) (st : MachineState) : Prop :=
  match result with
  | .error error => Framed input R initial st.data ∧
      st.pc = (exe).addrOf (parseErrorTarget error)
  | .ok next => Core input R initial next st.data ∧ st.pc = (exe).addrOf 79

theorem payload_select_core (input : Input) (R : Mem 64 → Prop) (initial s : MachineData)
    (cursor : Cursor) (hv : input.Valid) (hc : Core input R initial cursor s) (number length : Nat)
    (hlen : length ≤ maxMessage) (hax : s.regs.rax.toBitVec = BitVec.ofNat 64 length)
    (hfits : cursor.offset + length ≤ input.bytes.length)
    (htag : s.regs.r10.toNat = 8 * number + 2) :
    Eventually (step1 exe) (RecordPost input R initial (payload input.bytes cursor number length))
      ⟨s, (exe).addrOf 163⟩ := by
  refine eventually_trans _ _ _ _ (field_select s) ?_
  rintro ⟨t, pc⟩ ⟨f, rfl, hpc⟩
  dsimp only at hpc
  simp only [htag, hc.depth_zero] at hpc
  have hcond : (18 ≤ 8 * number + 2 ∧ 8 * number + 2 ≤ 34 ∧ cursor.groups = []) ↔
      (2 ≤ number ∧ number ≤ 4 ∧ cursor.groups = []) := by
    constructor <;> rintro ⟨hl, hu, hg⟩ <;> exact ⟨by omega, by omega, hg⟩
  simp only [hcond] at hpc
  by_cases hselect : 2 ≤ number ∧ number ≤ 4 ∧ cursor.groups = []
  · rw [ite_eq_left hselect] at hpc
    subst pc
    refine eventually_weaken _ _ _ _ ?_
      (field_write_core input R initial { s with status := f } cursor hv (hc.with_status f)
        number length ⟨hselect.1, hselect.2.1⟩
        (by change s.regs.r10.toBitVec = _; rw [← htag];
            simp only [UInt64.toNat, BitVec.ofNat_toNat, BitVec.setWidth_eq])
        hax hfits)
    intro st hp
    have hresult : payload input.bytes cursor number length = .ok (recorded cursor (number - 2) length) := by
      simp [payload, advance, Nat.not_lt.mpr hlen, hselect.1, hselect.2.1, hselect.2.2, recorded, hfits]
    unfold RecordPost
    rw [hresult]
    exact hp
  · rw [ite_eq_right hselect] at hpc
    subst pc
    refine eventually_weaken _ _ _ _ ?_
      (advance_core input R initial { s with status := f } cursor (hc.with_status f)
        length hax hfits)
    intro st hp
    have hbool : (2 ≤ number && number ≤ 4 && cursor.groups.isEmpty) = false := by
      simpa [Bool.and_eq_true, and_assoc] using hselect
    have hresult : payload input.bytes cursor number length =
        .ok { cursor with offset := cursor.offset + length } := by
      simp [payload, advance, Nat.not_lt.mpr hlen, hbool, hfits]
    unfold RecordPost
    rw [hresult]
    exact hp

theorem payload_remaining_core (input : Input) (R : Mem 64 → Prop) (initial s : MachineData)
    (cursor : Cursor) (hv : input.Valid) (hc : Core input R initial cursor s) (number length : Nat)
    (hlen : length ≤ maxMessage) (hax : s.regs.rax.toBitVec = BitVec.ofNat 64 length)
    (htag : s.regs.r10.toNat = 8 * number + 2) :
    Eventually (step1 exe) (RecordPost input R initial (payload input.bytes cursor number length))
      ⟨s, (exe).addrOf 159⟩ := by
  have hl : length < 2 ^ 64 := by
    unfold maxMessage Libp2pAsm.Waggle.Subscription.maxMessage at hlen; omega
  refine eventually_trans _ _ _ _ (remaining_guard s 159 (.inl rfl)) ?_
  rintro ⟨t, pc⟩ ⟨f, rfl, hpc⟩
  dsimp only at hpc
  have hrem := hc.remaining_check hv length hl hax
  have hcore : Core input R initial cursor (remainingState s f) :=
    hc.working s.regs.rax s.regs.rcx s.regs.r10 (s.regs.rdx - s.regs.rsi) f
  by_cases hfits : cursor.offset + length ≤ input.bytes.length
  · rw [ite_eq_right (fun h => hrem.mp h hfits)] at hpc
    subst pc
    exact payload_select_core input R initial (remainingState s f) cursor hv hcore
      number length hlen hax hfits htag
  · rw [ite_eq_left (hrem.mpr hfits)] at hpc
    subst pc
    refine Eventually.done _ ?_
    simp only [RecordPost, payload, Nat.not_lt.mpr hlen, ↓reduceIte, advance, hfits]
    exact ⟨hcore.framed, rfl⟩

theorem payload_core (input : Input) (R : Mem 64 → Prop) (initial s : MachineData)
    (cursor : Cursor) (hv : input.Valid) (hc : Core input R initial cursor s) (number length : Nat)
    (hl : length < 2 ^ 64) (hax : s.regs.rax.toBitVec = BitVec.ofNat 64 length)
    (htag : s.regs.r10.toNat = 8 * number + 2) :
    Eventually (step1 exe) (RecordPost input R initial (payload input.bytes cursor number length))
      ⟨s, (exe).addrOf 156⟩ := by
  have hn : s.regs.rax.toNat = length := by
    change s.regs.rax.toBitVec.toNat = _
    rw [hax, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl]
  refine eventually_trans _ _ _ _ (length_guard s) ?_
  rintro ⟨t, pc⟩ ⟨f, rfl, hpc⟩
  dsimp only at hpc
  rw [hn] at hpc
  by_cases hlen : length > maxMessage
  · have hb : 2147483647 < length := hlen
    rw [ite_eq_left hb] at hpc
    subst pc
    refine Eventually.done _ ?_
    simp only [RecordPost, payload, hlen, ↓reduceIte]
    exact ⟨(hc.with_status f).framed, rfl⟩
  · have hb : ¬ 2147483647 < length := hlen
    rw [ite_eq_right hb] at hpc
    subst pc
    exact payload_remaining_core input R initial { s with status := f } cursor hv
      (hc.with_status f) number length (by omega) hax htag

end
end Libp2pAsm.X64.Woof.ObjectDecoding
