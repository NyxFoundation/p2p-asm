import Libp2pAsm.X64.Woof.TopicSubscription.PayloadCore
import Libp2pAsm.X64.Woof.TopicSubscription.Read

namespace Libp2pAsm.X64.Woof.TopicSubscription

open Kraken (WellFormedLayout)
open Libp2pAsm.Waggle.Subscription (Cursor readVarint)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem read_error {bytes : List UInt8} {offset : Nat}
    {error : Libp2pAsm.Waggle.Subscription.Error} (h : readVarint bytes offset = .error error) :
    error = .malformed := by
  unfold readVarint at h
  split at h
  · cases h; rfl
  · contradiction

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

theorem length_dispatch_core (input : Input) (R : Mem 64 → Prop) (initial s : MachineData)
    (cursor : Cursor) (hv : input.Valid) (hc : Core input R initial cursor s) (number length : Nat)
    (hl : length < 2 ^ 64) (hax : s.regs.rax.toBitVec = BitVec.ofNat 64 length)
    (htag : s.regs.r10.toBitVec = 10#64 ↔ number = 1)
    (hm0 : s.regs.r10.toBitVec ≠ 0#64) (hm1 : s.regs.r10.toBitVec ≠ 1#64) :
    Eventually (step1 exe)
      (RecordPost input R initial (Libp2pAsm.Waggle.Subscription.payload input.bytes cursor number length))
      ⟨s, (exe).addrOf 103⟩ := by
  refine eventually_trans _ _ _ _ (varint_dispatch s) ?_
  rintro ⟨t, pc⟩ ⟨f, rfl, hpc⟩
  dsimp only at hpc
  rw [ite_eq_right hm0, ite_eq_right hm1] at hpc
  subst pc
  exact payload_core input R initial { s with status := f } cursor hv (hc.with_status f)
    number length hl hax htag

theorem length_delimited_core (input : Input) (R : Mem 64 → Prop) (initial s : MachineData)
    (cursor : Cursor) (hv : input.Valid) (hc : Core input R initial cursor s) (number : Nat)
    (htag : s.regs.r10.toBitVec = 10#64 ↔ number = 1)
    (hm0 : s.regs.r10.toBitVec ≠ 0#64) (hm1 : s.regs.r10.toBitVec ≠ 1#64) :
    Eventually (step1 exe) (RecordPost input R initial
      (Libp2pAsm.Waggle.Subscription.lengthDelimited input.bytes cursor number))
      ⟨s, (exe).addrOf 80⟩ := by
  refine eventually_trans _ _ _ _ (read_exec input R initial s cursor hv hc) ?_
  intro st hp
  have hkeep := hp.1
  cases hr : readVarint input.bytes cursor.offset with
  | error error =>
    have he := read_error hr
    subst error
    simp only [ReadPost, hr] at hp
    refine Eventually.done _ ?_
    simp only [RecordPost, Libp2pAsm.Waggle.Subscription.lengthDelimited, hr, bind, Except.bind]
    exact ⟨hc.framed.after_unwritten (varint_unwritten hkeep), hp.2⟩
  | ok pair =>
    rcases pair with ⟨length, offset⟩
    simp only [ReadPost, hr] at hp
    have hmode := (varint_registers hkeep).2.2.2
    rcases st with ⟨t, pc⟩
    dsimp only at hp hmode
    have hpc := hp.2.1
    subst pc
    have hresult := length_dispatch_core input R initial t { cursor with offset } hv
      hp.2.2.2.2 number length hp.2.2.1 hp.2.2.2.1
      (by rw [hmode]; exact htag) (by rw [hmode]; exact hm0) (by rw [hmode]; exact hm1)
    simpa only [Libp2pAsm.Waggle.Subscription.lengthDelimited, hr, bind, Except.bind] using hresult

end
end Libp2pAsm.X64.Woof.TopicSubscription
