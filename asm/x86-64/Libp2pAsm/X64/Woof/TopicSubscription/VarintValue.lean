import Libp2pAsm.X64.Woof.TopicSubscription.Read

namespace Libp2pAsm.X64.Woof.TopicSubscription

open Kraken (WellFormedLayout)
open Libp2pAsm.Waggle.Subscription (Cursor readVarint)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

def VarintValuePost (input : Input) (R : Mem 64 → Prop) (initial : MachineData)
    (cursor : Cursor) (st : MachineState) : Prop :=
  match readVarint input.bytes cursor.offset with
  | .error _ => Framed input R initial st.data ∧ st.pc = (exe).addrOf 201
  | .ok (_, offset) => Core input R initial { cursor with offset } st.data ∧ st.pc = (exe).addrOf 75

theorem varint_value (input : Input) (R : Mem 64 → Prop) (initial s : MachineData)
    (cursor : Cursor) (hv : input.Valid) (hc : Core input R initial cursor s) :
    Eventually (step1 exe) (VarintValuePost input R initial cursor) ⟨s, (exe).addrOf 133⟩ := by
  refine label_step rfl ?_
  refine const_step rfl rfl ?_
  refine jump_step 80 rfl rfl ?_
  let started := working s s.regs.rax s.regs.rcx 1 s.regs.r11 s.status
  have hcore : Core input R initial cursor started :=
    hc.working s.regs.rax s.regs.rcx 1 s.regs.r11 s.status
  refine eventually_trans _ _ _ _ (read_exec input R initial started cursor hv hcore) ?_
  intro st hp
  have hkeep := hp.1
  cases hr : readVarint input.bytes cursor.offset with
  | error error =>
    simp only [ReadPost, hr] at hp
    refine Eventually.done _ ?_
    simp only [VarintValuePost, hr]
    exact ⟨hcore.framed.after_unwritten (varint_unwritten hkeep), hp.2⟩
  | ok pair =>
    rcases pair with ⟨value, offset⟩
    simp only [ReadPost, hr] at hp
    have hmode : st.data.regs.r10 = 1 := (varint_registers hkeep).2.2.2
    rcases st with ⟨t, pc⟩
    dsimp only at hp hmode
    have hpc := hp.2.1
    subst pc
    refine eventually_weaken _ _ _ _ ?_
      (dispatch_core input R initial t { cursor with offset } hp.2.2.2.2)
    rintro st ⟨hnext, hpc⟩
    simp only [hmode] at hpc
    simp only [VarintValuePost, hr]
    refine ⟨hnext, ?_⟩
    simpa using hpc

end
end Libp2pAsm.X64.Woof.TopicSubscription
