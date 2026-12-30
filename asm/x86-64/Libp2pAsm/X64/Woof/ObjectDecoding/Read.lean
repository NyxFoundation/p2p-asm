import Libp2pAsm.X64.Woof.ObjectDecoding.Core
import Libp2pAsm.X64.Woof.ObjectDecoding.Dispatch

namespace Libp2pAsm.X64.Woof.ObjectDecoding

open Kraken (WellFormedLayout)
open Libp2pAsm.Waggle.Objects (Cursor readVarint)
open CodecAsm.Spec.Codec.ProtobufVarint (decode decodeLoop)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

def ReadPost (input : Input) (R : Mem 64 → Prop) (initial s : MachineData)
    (cursor : Cursor) (st : MachineState) : Prop :=
  varintSaved st.data = varintSaved s ∧
  match readVarint input.bytes cursor.offset with
  | .error _ => st.pc = (exe).addrOf 231
  | .ok (value, offset) => st.pc = (exe).addrOf 107 ∧ value < 2 ^ 64 ∧
    st.data.regs.rax.toBitVec = BitVec.ofNat 64 value ∧
    Core input R initial { cursor with offset } st.data

theorem read_exec (input : Input) (R : Mem 64 → Prop) (initial s : MachineData)
    (cursor : Cursor) (hv : input.Valid) (hc : Core input R initial cursor s) :
    Eventually (step1 exe) (ReadPost input R initial s cursor) ⟨s, (exe).addrOf 84⟩ := by
  rcases hc.input_memory with ⟨frame, hm⟩
  refine eventually_weaken _ _ _ _ ?_
    (varint_exec cursor.offset input.bytes input.base frame s hc.valid.1
      (by have := hv.2.2; omega) hc.offset hc.stop hm)
  intro st hp
  refine ⟨hp.1, ?_⟩
  cases hr : decode (input.bytes.drop cursor.offset) with
  | error error =>
    simp only [readVarint, Libp2pAsm.Waggle.Subscription.readVarint, hr] at hp ⊢
    exact hp.2
  | ok result =>
    have hloop : decodeLoop 10 0 0 (input.bytes.drop cursor.offset) = .ok result := hr
    have hvalue := decoded_value_bound 10 0 0 _ result (by decide) rfl (by decide) hloop
    have hread : readVarint input.bytes cursor.offset =
        .ok (result.value, cursor.offset + result.consumed) := by simp [readVarint, Libp2pAsm.Waggle.Subscription.readVarint, hr]
    have hbounds := Libp2pAsm.Waggle.Subscription.readVarint_bounds hread
    simp only [VarintPost, hr] at hp
    rw [hread]
    exact ⟨hp.2.1, hvalue, hp.2.2.1,
      hc.after_varint hp.1 _ (by omega) hbounds.2 hp.2.2.2⟩

theorem dispatch_core (input : Input) (R : Mem 64 → Prop) (initial s : MachineData)
    (cursor : Cursor) (hc : Core input R initial cursor s) :
    Eventually (step1 exe)
      (fun st => Core input R initial cursor st.data ∧ st.pc = (exe).addrOf
        (if s.regs.r10.toBitVec = 0#64 then 112 else if s.regs.r10.toBitVec = 1#64 then 79 else 156))
      ⟨s, (exe).addrOf 107⟩ := by
  refine eventually_weaken _ _ _ _ ?_ (varint_dispatch s)
  rintro ⟨t, pc⟩ ⟨f, rfl, hp⟩
  exact ⟨hc.with_status f, hp⟩

end
end Libp2pAsm.X64.Woof.ObjectDecoding
