import Libp2pAsm.X64.Woof.ObjectDecoding.GroupStart

namespace Libp2pAsm.X64.Woof.ObjectDecoding

open Kraken (WellFormedLayout)
open Libp2pAsm.Waggle.Objects (Cursor maxDepth groupEnd groupEnd_valid)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem Core.depth_pred {input : Input} {R : Mem 64 → Prop} {initial s : MachineData}
    {cursor : Cursor} (hc : Core input R initial cursor s) (first : Nat) (rest : List Nat)
    (hg : cursor.groups = first :: rest) :
    s.regs.r9.toBitVec - 1#64 = BitVec.ofNat 64 rest.length := by
  rw [hc.depth, hg, List.length_cons, BitVec.ofNat_add, BitVec.add_sub_cancel]

theorem Core.popped {input : Input} {R : Mem 64 → Prop} {initial s : MachineData}
    {cursor : Cursor} (hc : Core input R initial cursor s) (first : Nat) (rest : List Nat)
    (hg : cursor.groups = first :: rest) (top : BitVec 64) (f : StatusFlags) :
    Core input R initial { cursor with groups := rest } (groupPopped s top f) := by
  have hend : groupEnd cursor first = .ok { cursor with groups := rest } := by
    simp [groupEnd, hg]
  refine ⟨groupEnd_valid hc.valid hend, hc.kept, hc.context, hc.base,
    hc.offset, hc.stop, hc.depth_pred first rest hg, ?_⟩
  rcases hc.scratch with ⟨S, hS, hm, hstack, hselected⟩
  rw [hg] at hstack
  exact ⟨S, hS, hm, stack_pop hstack, hselected⟩

theorem Core.popped_frame {input : Input} {R : Mem 64 → Prop} {initial s : MachineData}
    {cursor : Cursor} (hc : Core input R initial cursor s) (top : BitVec 64) (f : StatusFlags) :
    Framed input R initial (groupPopped s top f) :=
  ⟨hc.kept, hc.context, hc.framed.scratch⟩

theorem group_number_eq {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ b = a := by
  rw [← BitVec.toNat_inj]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega)]
  exact eq_comm

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

def GroupEndPost (input : Input) (R : Mem 64 → Prop) (initial : MachineData)
    (cursor : Cursor) (number : Nat) (st : MachineState) : Prop :=
  match groupEnd cursor number with
  | .error _ => Framed input R initial st.data ∧ st.pc = (exe).addrOf 231
  | .ok next => Core input R initial next st.data ∧ st.pc = (exe).addrOf 79

theorem group_end_nonempty (input : Input) (R : Mem 64 → Prop) (initial s : MachineData)
    (cursor : Cursor) (hc : Core input R initial cursor s) (number first : Nat) (rest : List Nat)
    (hn : number < 2 ^ 32) (h10 : s.regs.r10.toBitVec >>> 3 = BitVec.ofNat 64 number)
    (hg : cursor.groups = first :: rest) :
    Eventually (step1 exe) (GroupEndPost input R initial cursor number) ⟨s, (exe).addrOf 150⟩ := by
  rcases hc.scratch with ⟨S, hS, hm, hstack, _⟩
  have hd := hc.valid.2.1
  have hfirst := hc.valid.2.2.1 first (by rw [hg]; exact List.mem_cons_self)
  simp only [hg, List.length_cons, maxDepth, Libp2pAsm.Waggle.Subscription.maxDepth, Libp2pAsm.Waggle.Subscription.maxDepth] at hd
  rw [hg] at hstack
  have htop := stack_top hstack
  have heq : s.regs.r10.toBitVec >>> 3 = qwordAt S rest.length ↔ first = number := by
    rw [h10, htop]
    exact group_number_eq hn hfirst
  refine eventually_weaken _ _ _ _ ?_
    (group_pop s S input.scratch _ rest.length (by omega) hS hc.base
      (hc.depth_pred first rest hg) (swap hm))
  rintro ⟨t, pc⟩ ⟨f, rfl, hpc⟩
  dsimp only at hpc
  by_cases hmatch : first = number
  · rw [ite_eq_left (heq.mpr hmatch)] at hpc
    simp only [GroupEndPost, groupEnd, hg, hmatch, ↓reduceIte]
    exact ⟨hc.popped first rest hg _ f, hpc⟩
  · rw [ite_eq_right (fun h => hmatch (heq.mp h))] at hpc
    simp only [GroupEndPost, groupEnd, hg, hmatch, ↓reduceIte]
    exact ⟨hc.popped_frame _ f, hpc⟩

theorem group_end_core (input : Input) (R : Mem 64 → Prop) (initial s : MachineData)
    (cursor : Cursor) (hc : Core input R initial cursor s) (number : Nat)
    (hn : number < 2 ^ 32) (h10 : s.regs.r10.toBitVec >>> 3 = BitVec.ofNat 64 number) :
    Eventually (step1 exe) (GroupEndPost input R initial cursor number) ⟨s, (exe).addrOf 147⟩ := by
  refine eventually_trans _ _ _ _ (group_end_guard s) ?_
  rintro ⟨t, pc⟩ ⟨f, rfl, hpc⟩
  dsimp only at hpc
  cases hg : cursor.groups with
  | nil =>
    have hz : s.regs.r9.toBitVec = 0#64 := by rw [hc.depth, hg]; rfl
    rw [ite_eq_left hz] at hpc
    subst pc
    refine Eventually.done _ ?_
    simp only [GroupEndPost, groupEnd, hg]
    exact ⟨(hc.with_status f).framed, trivial⟩
  | cons first rest =>
    have hnz : s.regs.r9.toBitVec ≠ 0#64 := by
      intro hz
      have h := congrArg BitVec.toNat hz
      change s.regs.r9.toNat = 0 at h
      rw [hc.depth_nat, hg, List.length_cons] at h
      omega
    rw [ite_eq_right hnz] at hpc
    subst pc
    exact group_end_nonempty input R initial { s with status := f } cursor
      (hc.with_status f) number first rest hn h10 hg

end
end Libp2pAsm.X64.Woof.ObjectDecoding
