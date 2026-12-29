import Libp2pAsm.X64.Woof.TopicSubscription.BodyReturn

namespace Libp2pAsm.X64.Woof.TopicSubscription

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV
open Std.ExtHashMap
open Libp2pAsm.Waggle.Subscription (Error)

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

/-- Input and scratch ownership are required only after all ABI guards succeed. -/
def dataFrame (input : Input) (S W : List UInt8) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  if guardStatus input.context = 0 then
    Eq (S.At input.scratch) ⋆ (Eq (input.bytes.At input.base) ⋆ outputFrame input W R)
  else R

theorem guard_success_length {C : List UInt8} (h : guardStatus C = 0) :
    (qwordAt C 11).toNat < 2 ^ 31 := by
  unfold guardStatus at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · omega

theorem compute_on_rejection (input : Input) (h : guardStatus input.context ≠ 0) :
    compute input.context input.bytes = .error (guardStatus input.context) := by
  unfold compute
  rw [ite_eq_left h]

theorem compute_on_success (input : Input) (h : guardStatus input.context = 0) :
    compute input.context input.bytes =
      (Libp2pAsm.Waggle.Subscription.decode input.bytes).mapError Error.status := by
  unfold compute
  rw [ite_eq_right (fun hn => hn h)]

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

theorem finish_guard_reject (input : Input) (R : Mem 64 → Prop) (s : MachineData) (ra : Int64)
    (hC : input.context.length = 256) (hdi : s.regs.rdi.toBitVec = input.address)
    (hcall : SysV.Call 0 (Eq (input.context.At input.address) ⋆ R) ra s)
    (hz : guardStatus input.context ≠ 0) :
    Eventually (step1 exe)
      (fun st => st.pc = ra ∧
        SysV.Ret 0 (Eq ((resultContext input.context (compute input.context input.bytes)).At
          input.address) ⋆ R) ra s st.data ∧
        st.data.regs.rax.toBitVec = BitVec.ofNat 64 (code (compute input.context input.bytes)))
      ⟨s, (exe).addrOf (guardRejectIndex (guardStatus input.context))⟩ := by
  rw [guard_reject_index input.context hz]
  have hc : guardStatus input.context = 1 ∨ guardStatus input.context = 2 ∨
      guardStatus input.context = 4 ∨ guardStatus input.context = 5 ∨
      guardStatus input.context = 6 ∨ guardStatus input.context = 7 ∨ guardStatus input.context = 8 := by
    rcases (guard_status_cases input.context).resolve_left hz with h | h | h | h <;> simp [h]
  refine eventually_trans _ _ _ _ (reject_exec s (guardStatus input.context) hc) ?_
  rintro ⟨t, pc⟩ ⟨hk, rfl, ha, ho, hl⟩
  have hdi' : t.regs.rdi.toBitVec = input.address := by rw [hk.1.2.2.2]; exact hdi
  refine eventually_weaken _ _ _ _ ?_ (return_exec t input.context input.address ra R hC hdi'
    (ProofChunks.call_unwritten hk hcall))
  rintro st ⟨hpc, hret, hax⟩
  have hr : ResultRegisters (compute input.context input.bytes) t := by
    rw [compute_on_rejection input hz]
    change t.regs.rax.toBitVec = BitVec.ofNat 64 (guardStatus input.context) ∧
      t.regs.r10.toBitVec = 0#64 ∧ t.regs.r11.toBitVec = 0#64
    exact ⟨ha, ho, hl⟩
  rw [results_write input.context _ t hr] at hret
  exact ⟨hpc, ProofChunks.ret_kept hk.1 hret, by rw [hax]; exact hr.1⟩

/-- Total refinement of all accepted and rejected calls, including the SysV return frame. -/
theorem decodeTopicSubscription_spec (input : Input) (S W : List UInt8) (ra : Int64)
    (R : Mem 64 → Prop) (hC : input.context.length = 256) (hS : S.length = 816) (hW : W.length = 16)
    (hB : guardStatus input.context = 0 → input.bytes.length = (qwordAt input.context 11).toNat) :
    (exe).ProcSpec ((exe).addrOf 0) ra
      (fun s => SysV.Call 0 (Eq (input.context.At input.address) ⋆ dataFrame input S W R) ra s ∧
        s.regs.rdi.toBitVec = input.address)
      (fun s t => ∃ S' : List UInt8, S'.length = 816 ∧
        SysV.Ret 0 (Eq ((resultContext input.context (compute input.context input.bytes)).At input.address) ⋆
          dataFrame input S' (updatedOutput input W) R) ra s t ∧
        t.regs.rax.toBitVec = BitVec.ofNat 64 (code (compute input.context input.bytes))) := by
  rintro s ⟨hcall, hdi⟩
  have hm := hcall.2.2
  simp only [Reserve, Owned.zero, emp_sep] at hm
  refine eventually_trans _ _ _ _ (guards_exec s input.context input.address _ hC hdi (swap hm)) ?_
  rintro ⟨t, pc⟩ ⟨hk, hpc, hargs⟩
  dsimp only at hk hpc hargs
  have hdi' : t.regs.rdi.toBitVec = input.address := by rw [hk.1.2.2.2]; exact hdi
  have hcall' := ProofChunks.call_unwritten hk hcall
  by_cases hz : guardStatus input.context = 0
  · rw [ite_eq_left hz] at hpc
    subst pc
    have hv : input.Valid := ⟨hC, hB hz, by rw [hB hz]; exact guard_success_length hz⟩
    have hmem : input.memory S (RetCell ra s.regs.rsp.toBitVec ⋆ outputFrame input W R) t.dmem := by
      simpa only [Input.memory, dataFrame, hz, ↓reduceIte, Reserve, Owned.zero, emp_sep,
        hk.1.2.1, sep_comm_l] using hcall'.2.2
    have hend : t.regs.rdx.toBitVec = input.base + BitVec.ofNat 64 input.bytes.length := by
      simpa only [Input.base, hB hz, BitVec.ofNat_toNat, BitVec.setWidth_eq] using (hargs hz).2.1
    refine eventually_weaken _ _ _ _ ?_ (body_return input S W R s t ra _ hv hS hW hcall hk.1 hdi'
      (hargs hz).2.2 (hargs hz).1 hend hmem)
    rintro st ⟨S', hS', hpc, hret, hax⟩
    refine ⟨hpc, S', hS', ?_, ?_⟩
    · simpa only [compute_on_success input hz, hz, ↓reduceIte, dataFrame] using hret
    · rw [compute_on_success input hz]
      exact hax
  · rw [ite_eq_right hz] at hpc
    subst pc
    simp only [dataFrame, hz, ↓reduceIte] at hcall'
    refine eventually_weaken _ _ _ _ ?_ (finish_guard_reject input R t ra hC hdi' hcall' hz)
    rintro st ⟨hpc, hret, hax⟩
    refine ⟨hpc, S, hS, ?_, hax⟩
    simpa only [dataFrame, hz, ↓reduceIte] using ProofChunks.ret_kept hk.1 hret

end
end Libp2pAsm.X64.Woof.TopicSubscription
