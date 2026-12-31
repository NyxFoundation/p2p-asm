import Libp2pAsm.X64.Woof.ObjectDecoding.PayloadCore
import Libp2pAsm.X64.Woof.ObjectDecoding.Ready

namespace Libp2pAsm.X64.Woof.ObjectDecoding
open Kraken (WellFormedLayout)
open Libp2pAsm.Waggle.Objects (Cursor Projection)

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

def ParsePost (input : Input) (R : Mem 64 → Prop) (initial : MachineData)
    (result : Except Libp2pAsm.Waggle.Objects.Error Projection) (st : MachineState) : Prop :=
  match result with
  | .error error => Framed input R initial st.data ∧ st.pc = (exe).addrOf (parseErrorTarget error)
  | .ok projection => Ready input R initial projection st.data ∧ st.pc = (exe).addrOf 192

theorem finish_depth (s : MachineData) :
    Eventually (step1 exe)
      (fun st => ∃ f, st.data = { s with status := f } ∧ st.pc = (exe).addrOf
        (if s.regs.r9.toBitVec = 0#64 then 189 else 231))
      ⟨s, (exe).addrOf 186⟩ := by
  refine label_step rfl ?_
  refine test_step rfl rfl ?_
  intro f hz
  refine jnz_step 231 rfl rfl hz ?_ ?_
  · intro h
    change s.regs.r9.toBitVec ≠ 0#64 at h
    exact Eventually.done _ ⟨f, rfl, by rw [ite_eq_right h]⟩
  · intro h
    change s.regs.r9.toBitVec = 0#64 at h
    exact Eventually.done _ ⟨f, rfl, by rw [ite_eq_left h]⟩

theorem finish_required_read (s : MachineData) (S : List UInt8) (q : BitVec 64) (R : Mem 64 → Prop)
    (hS : S.length = 848) (h8 : s.regs.r8.toBitVec = q) (hm : s.dmem =⋆ Eq (S.At q) ⋆ R) :
    Eventually (step1 exe)
      (fun st => ∃ f, st.data = working s s.regs.rax s.regs.rcx ⟨qwordAt S 100⟩ s.regs.r11 f ∧
        st.pc = (exe).addrOf (if qwordAt S 100 = BitVec.ofInt 64 (-1) then 234 else 192))
      ⟨s, (exe).addrOf 189⟩ := by
  refine load_step 100 rfl hm (by omega) (by omega) ?_ ?_
  · change s.regs.r8.toBitVec + 800#64 = q + 800#64; rw [h8]
  refine cmp_const_step rfl rfl rfl ?_
  intro f hz _
  refine jz_step 234 rfl rfl hz ?_ ?_
  · intro h
    change qwordAt S 100 = BitVec.ofInt 64 (-1) at h
    exact Eventually.done _ ⟨f, rfl, by rw [ite_eq_left h]⟩
  · intro h
    change qwordAt S 100 ≠ BitVec.ofInt 64 (-1) at h
    exact Eventually.done _ ⟨f, rfl, by rw [ite_eq_right h]⟩

theorem finish_required_core (input : Input) (R : Mem 64 → Prop) (initial s : MachineData)
    (cursor : Cursor) (hv : input.Valid) (hc : Core input R initial cursor s)
    (hg : cursor.groups = []) :
    Eventually (step1 exe) (ParsePost input R initial (Libp2pAsm.Waggle.Objects.finish cursor)) ⟨s, (exe).addrOf 189⟩ := by
  rcases hc.scratch with ⟨S, hS, hm, _, hselected⟩
  have hobject := (hselected 0 (by decide)).1
  change qwordAt S 100 = spanOffset cursor.selected.objectID at hobject
  refine eventually_weaken _ _ _ _ ?_ (finish_required_read s S input.scratch _ hS hc.base (swap hm))
  rintro ⟨t, pc⟩ ⟨f, rfl, hp⟩
  cases ht : cursor.selected.objectID with
  | none =>
    rw [ht] at hobject
    dsimp only [spanOffset] at hobject
    rw [ite_eq_left hobject] at hp
    simp only [ParsePost, Libp2pAsm.Waggle.Objects.finish, hg, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ht]
    exact ⟨(hc.working _ _ _ _ _).framed, hp⟩
  | some span =>
    rw [ht] at hobject
    dsimp only [spanOffset] at hobject
    have hb := hc.valid.2.2.2 0 (by decide) span ht
    have hbound := hv.2.2
    have hoff := hc.valid.1
    have hne : qwordAt S 100 ≠ BitVec.ofInt 64 (-1) := by
      rw [hobject]
      intro hh
      have hn := congrArg BitVec.toNat hh
      change span.offset % 2^64 = 18446744073709551615 at hn
      omega
    rw [ite_eq_right hne] at hp
    have heq := selection_projection cursor.selected span ht
    have hfinish : Libp2pAsm.Waggle.Objects.finish cursor = .ok ⟨span, cursor.selected.metadata, cursor.selected.pieces⟩ := by
      simp only [Libp2pAsm.Waggle.Objects.finish, hg, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ht]
    rw [hfinish]
    refine ⟨⟨Libp2pAsm.Waggle.Objects.finish_bounds hc.valid hfinish,
      hc.kept, hc.context, hc.base, S, hS, hm, ?_⟩, hp⟩
    rw [heq]
    exact hselected

theorem finish_core (input : Input) (R : Mem 64 → Prop) (initial s : MachineData)
    (cursor : Cursor) (hv : input.Valid) (hc : Core input R initial cursor s) :
    Eventually (step1 exe) (ParsePost input R initial (Libp2pAsm.Waggle.Objects.finish cursor)) ⟨s, (exe).addrOf 186⟩ := by
  refine eventually_trans _ _ _ _ (finish_depth s) ?_
  rintro ⟨t, pc⟩ ⟨f, rfl, hpc⟩
  dsimp only at hpc
  by_cases hg : cursor.groups = []
  · rw [ite_eq_left (hc.depth_zero.mpr hg)] at hpc
    subst pc
    exact finish_required_core input R initial { s with status := f } cursor hv (hc.with_status f) hg
  · rw [ite_eq_right (fun h => hg (hc.depth_zero.mp h))] at hpc
    subst pc
    have hi : cursor.groups.isEmpty = false := by simpa using hg
    refine Eventually.done _ ?_
    simp only [ParsePost, Libp2pAsm.Waggle.Objects.finish, hi, Bool.not_false, ↓reduceIte]
    exact ⟨(hc.with_status f).framed, rfl⟩

end
end Libp2pAsm.X64.Woof.ObjectDecoding
