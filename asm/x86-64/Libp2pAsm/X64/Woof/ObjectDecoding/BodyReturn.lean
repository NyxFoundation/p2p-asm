import Libp2pAsm.X64.Woof.ObjectDecoding.Initialize
import Libp2pAsm.X64.Woof.ObjectDecoding.Publish
import Libp2pAsm.X64.Woof.ObjectDecoding.ReturnFramed
import Libp2pAsm.X64.Woof.ObjectDecoding.Epilogue

namespace Libp2pAsm.X64.Woof.ObjectDecoding

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV
open Std.ExtHashMap
open Libp2pAsm.Waggle.Objects (Projection)
open Libp2pAsm.Waggle.Subscription (Error)

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

theorem Framed.swap {input : Input} {A B R : Mem 64 → Prop} {initial s : MachineData}
    (hf : Framed input (A ⋆ (B ⋆ R)) initial s) : Framed input (B ⋆ (A ⋆ R)) initial s := by
  rcases hf.scratch with ⟨S, hS, hm⟩
  exact ⟨hf.kept, hf.context, S, hS, by simpa only [Input.memory, sep_comm_l] using hm⟩

theorem Ready.swap {input : Input} {A B R : Mem 64 → Prop} {initial s : MachineData}
    {p : Projection} (hr : Ready input (A ⋆ (B ⋆ R)) initial p s) :
    Ready input (B ⋆ (A ⋆ R)) initial p s := by
  rcases hr.scratch with ⟨S, hS, hm, hs⟩
  exact ⟨hr.valid, hr.kept, hr.context, hr.base, S, hS,
    by simpa only [Input.memory, sep_comm_l] using hm, hs⟩

/-- Rejection needs no ownership of the output address; any output in R is preserved. -/
def outputFrame (input : Input) (W : List UInt8) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  match Libp2pAsm.Waggle.Objects.decode input.bytes with
  | .error _ => R
  | .ok _ => Eq (W.At (qwordAt input.context 12)) ⋆ R

def updatedOutput (input : Input) (W : List UInt8) : List UInt8 :=
  match Libp2pAsm.Waggle.Objects.decode input.bytes with
  | .error _ => W
  | .ok span => outputSpans W span

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

theorem finish_parse_reject (input : Input) (R : Mem 64 → Prop) (initial s : MachineData)
    (ra : Int64) (Q : Mem 64 → Prop) (error : Error) (hC : input.context.length = 256)
    (hcall : SysV.Call 0 Q ra initial)
    (hf : Framed input (RetCell ra initial.regs.rsp.toBitVec ⋆ R) initial s) :
    Eventually (step1 exe) (ReturnedFrame input R initial ra (.error error.status))
      ⟨s, (exe).addrOf (parseErrorTarget error)⟩ := by
  rw [parse_reject_index]
  have he : error.status = 1 ∨ error.status = 2 ∨ error.status = 4 ∨ error.status = 5 ∨
      error.status = 6 ∨ error.status = 7 ∨ error.status = 8 := by cases error <;> simp [Error.status]
  refine eventually_trans _ _ _ _ (reject_exec s error.status he) ?_
  rintro ⟨t, pc⟩ ⟨hk, rfl, ha, ho, hl⟩
  exact return_framed input R initial t ra Q (.error error.status) hC hcall
    (hf.after_unwritten hk) ⟨ha, ho, hl⟩

theorem finish_parse_success (input : Input) (W : List UInt8) (R : Mem 64 → Prop)
    (initial s : MachineData) (ra : Int64) (Q : Mem 64 → Prop) (span : Projection)
    (hC : input.context.length = 256) (hW : W.length = 48) (hcall : SysV.Call 0 Q ra initial)
    (hb : input.bytes.length < 2^31)
    (hf : Ready input (RetCell ra initial.regs.rsp.toBitVec ⋆
      (Eq (W.At (qwordAt input.context 12)) ⋆ R)) initial span s) :
    Eventually (step1 exe)
      (ReturnedFrame input (Eq ((outputSpans W span).At (qwordAt input.context 12)) ⋆ R)
        initial ra (.ok span))
      ⟨s, (exe).addrOf 192⟩ := by
  refine eventually_trans _ _ _ _
    (publish_ready input W (RetCell ra initial.regs.rsp.toBitVec ⋆ R) initial s span hC hW hb hf.swap) ?_
  rintro ⟨t, pc⟩ ⟨hf', rfl, ha, ho, hl⟩
  exact return_framed input _ initial t ra Q (.ok span) hC hcall hf'.swap ⟨ha, ho, hl⟩

theorem body_return (input : Input) (S W : List UInt8) (R : Mem 64 → Prop)
    (initial s : MachineData) (ra : Int64) (Q : Mem 64 → Prop) (hv : input.Valid)
    (hS : S.length = 848) (hW : W.length = 48) (hcall : SysV.Call 0 Q ra initial)
    (hk : ProofChunks.Kept initial s) (hdi : s.regs.rdi.toBitVec = input.address)
    (h8 : s.regs.r8.toBitVec = input.scratch) (hsi : s.regs.rsi.toBitVec = input.base)
    (hdx : s.regs.rdx.toBitVec = input.base + BitVec.ofNat 64 input.bytes.length)
    (hm : input.memory S (RetCell ra initial.regs.rsp.toBitVec ⋆ outputFrame input W R) s.dmem) :
    Eventually (step1 exe)
      (ReturnedFrame input (outputFrame input (updatedOutput input W) R) initial ra
        ((Libp2pAsm.Waggle.Objects.decode input.bytes).mapError Error.status))
      ⟨s, (exe).addrOf 71⟩ := by
  refine eventually_trans _ _ _ _ (parse_body input S _ initial s hv hS hk hdi h8 hsi hdx hm) ?_
  intro st hp
  cases hr : Libp2pAsm.Waggle.Objects.decode input.bytes with
  | error error =>
    simp only [ParsePost, outputFrame, hr] at hp
    rcases st with ⟨t, pc⟩
    dsimp only at hp
    have hpc := hp.2
    subst pc
    simpa only [outputFrame, updatedOutput, hr, Except.mapError] using
      finish_parse_reject input R initial t ra Q error hv.1 hcall hp.1
  | ok span =>
    simp only [ParsePost, outputFrame, hr] at hp
    rcases st with ⟨t, pc⟩
    dsimp only at hp
    have hpc := hp.2
    subst pc
    simpa only [outputFrame, updatedOutput, hr, Except.mapError] using
      finish_parse_success input W R initial t ra Q span hv.1 hW hcall hv.2.2 hp.1

end
end Libp2pAsm.X64.Woof.ObjectDecoding
