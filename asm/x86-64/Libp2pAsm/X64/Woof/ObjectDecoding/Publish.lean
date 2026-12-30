import Libp2pAsm.X64.Woof.ObjectDecoding.Presence
import Libp2pAsm.X64.Woof.ObjectDecoding.ResultModel

namespace Libp2pAsm.X64.Woof.ObjectDecoding
open Kraken (WellFormedLayout)
open Libp2pAsm.Waggle.Objects (Projection)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def successState (s : MachineData) (consumed : BitVec 64) : MachineData :=
  { s with regs := { s.regs with rax := 0, r11 := ⟨consumed⟩ } }

def published (s : MachineData) (C : List UInt8) (p : Projection) (f : StatusFlags) (m : Mem 64) : MachineData :=
  { s with
    regs := { s.regs with rax := 0, r10 := ⟨.ofNat 64 (presence p)⟩, r11 := ⟨qwordAt C 11⟩ }
    status := f
    dmem := m }

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

theorem success_exec (s : MachineData) (C : List UInt8) (p : BitVec 64) (R : Mem 64 → Prop)
    (hC : C.length = 256) (hdi : s.regs.rdi.toBitVec = p) (hm : s.dmem =⋆ Eq (C.At p) ⋆ R) :
    Eventually (step1 exe) (fun st => st = ⟨successState s (qwordAt C 11), (exe).addrOf 243⟩)
      ⟨s, (exe).addrOf 215⟩ := by
  refine label_step rfl ?_
  refine load_step 11 rfl hm (by omega) (by omega)
    (by change s.regs.rdi.toBitVec + 88#64 = p + 88#64; rw [hdi]) ?_
  refine const_step rfl rfl ?_
  refine jump_step 243 rfl rfl ?_
  exact Eventually.done _ rfl

theorem publish_exec (input : Input) (S W : List UInt8) (R : Mem 64 → Prop)
    (s : MachineData) (p : Projection) (hC : input.context.length = 256) (hS : S.length = 848)
    (hW : W.length = 48) (hb : input.bytes.length < 2^31) (hv : p.Valid input.bytes.length)
    (hdi : s.regs.rdi.toBitVec = input.address) (h8 : s.regs.r8.toBitVec = input.scratch)
    (hselected : SelectionMatches S p.selection)
    (hm : input.memory S (Eq (W.At (qwordAt input.context 12)) ⋆ R) s.dmem) :
    Eventually (step1 exe)
      (fun st => ∃ f m, st = ⟨published s input.context p f m, (exe).addrOf 243⟩ ∧
        input.memory S (Eq ((outputSpans W p).At (qwordAt input.context 12)) ⋆ R) m)
      ⟨s, (exe).addrOf 192⟩ := by
  refine eventually_trans _ _ _ _ (publish_words input S W R s hC hS hW hdi h8 hm) ?_
  rintro _ ⟨m, rfl, hm'⟩
  rw [copiedOutput_correct hselected] at hm'
  refine eventually_trans _ _ _ _
    (metadata_presence (outputCopied s S (qwordAt input.context 12) m)
      S input.scratch _ hS h8 (swap hm')) ?_
  rintro _ ⟨f, rfl⟩
  refine eventually_weaken _ _ _ _ ?_
    (success_exec _ input.context input.address _ hC hdi hm')
  rintro _ rfl
  refine ⟨f, m, ?_, hm'⟩
  simp only [successState, outputCopied, presenceState, published, presence_correct hselected hb hv]

theorem publish_ready (input : Input) (W : List UInt8) (R : Mem 64 → Prop)
    (initial s : MachineData) (p : Projection) (hC : input.context.length = 256) (hW : W.length = 48)
    (hb : input.bytes.length < 2^31)
    (hr : Ready input (Eq (W.At (qwordAt input.context 12)) ⋆ R) initial p s) :
    Eventually (step1 exe)
      (fun st => Framed input (Eq ((outputSpans W p).At (qwordAt input.context 12)) ⋆ R) initial st.data ∧
        st.pc = (exe).addrOf 243 ∧ ResultRegisters input.context (.ok p) st.data)
      ⟨s, (exe).addrOf 192⟩ := by
  rcases hr.scratch with ⟨S, hS, hm, hselected⟩
  refine eventually_weaken _ _ _ _ ?_
    (publish_exec input S W R s p hC hS hW hb hr.valid hr.context hr.base hselected hm)
  rintro _ ⟨f, m, rfl, hm'⟩
  exact ⟨⟨hr.kept, hr.context, S, hS, hm'⟩, rfl, rfl, rfl, rfl⟩

end
end Libp2pAsm.X64.Woof.ObjectDecoding
