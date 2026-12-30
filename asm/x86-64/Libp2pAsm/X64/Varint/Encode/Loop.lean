import Libp2pAsm.X64.Varint.Encode.Steps
import Libp2pAsm.X64.Varint.Encode.Spec

namespace Libp2pAsm.X64.Varint.Encode

open Kraken (WellFormedLayout)
open CodecAsm.Spec.Codec
open CodecAsm.Refinement.Codec.UnsignedVarint
open Std.ExtHashMap

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

def LoopPost (s : MachineData) (B bytes : List UInt8) (p : BitVec 64)
    (R : Mem 64 → Prop) (st : MachineState) : Prop :=
  saved st.data = saved s ∧ st.pc = (exe).addrOf 20 ∧
    (st.data.dmem =⋆ Eq ((bytes ++ B.drop bytes.length).At p) ⋆ R) ∧
    st.data.regs.rax = 0 ∧ st.data.regs.r11 = 0 ∧
    st.data.regs.r10.toBitVec = s.regs.r10.toBitVec + .ofNat 64 bytes.length

theorem loop_terminal (s : MachineData) (v : Nat) (old : UInt8) (tail : List UInt8)
    (p : BitVec 64) (R : Mem 64 → Prop)
    (hm : s.dmem =⋆ Eq ((old :: tail).At p) ⋆ R) (hl : tail.length + 1 ≤ 2 ^ 64)
    (hdx : s.regs.rdx.toBitVec = p) (hax : s.regs.rax.toBitVec = .ofNat 64 v) :
    Eventually (step1 exe) (LoopPost s (old :: tail) [v.toUInt8] p R)
      ⟨s, (exe).addrOf 15⟩ := by
  refine eventually_weaken _ _ _ _ ?_ (terminal_exec s v old tail p R hm hl hdx hax)
  intro st h
  simpa only [LoopPost, List.length_cons, List.length_nil, List.drop_succ_cons,
    List.drop_zero, List.singleton_append] using h

theorem loop_continue_post (s u : MachineData) (B bytes : List UInt8)
    (b old : UInt8) (p : BitVec 64) (R : Mem 64 → Prop) (st : MachineState)
    (hl : B.length + 1 ≤ 2 ^ 64) (hs : bytes.length ≤ B.length)
    (hk : saved u = saved s) (hc : u.regs.r10.toBitVec = s.regs.r10.toBitVec + 1#64)
    (h : LoopPost u B bytes (p + 1#64) (Eq ([b].At p) ⋆ R) st) :
    LoopPost s (old :: B) (b :: bytes) p R st := by
  obtain ⟨hkeep, hpc, hm, ha, hb, hn⟩ := h
  refine ⟨hkeep.trans hk, hpc, ?_, ha, hb, ?_⟩
  · have hm' := join_head (swap hm) (by
      simp only [List.length_append, List.length_drop]; omega)
    simpa only [List.length_cons, List.drop_succ_cons, List.cons_append] using hm'
  · rw [hn, hc, BitVec.add_assoc, ← BitVec.ofNat_add]
    simp only [List.length_cons, Nat.add_comm 1]

/-- Every successful bounded specification encoding executes to completion,
writing precisely its prefix and preserving the remaining output bytes. -/
theorem encode_loop (fuel : Nat) (v : BitVec 64) (bytes B : List UInt8)
    (p : BitVec 64) (R : Mem 64 → Prop) (s : MachineData)
    (he : UnsignedVarint.encodeLoop fuel v.toNat = .ok bytes)
    (hs : bytes.length ≤ B.length) (hl : B.length ≤ 2 ^ 64)
    (hsi : s.regs.rsi.toBitVec = v) (hdx : s.regs.rdx.toBitVec = p)
    (hm : s.dmem =⋆ Eq (B.At p) ⋆ R) :
    Eventually (step1 exe) (LoopPost s B bytes p R) ⟨s, (exe).addrOf 4⟩ := by
  induction fuel generalizing v bytes B p R s with
  | zero => simp [UnsignedVarint.encodeLoop] at he
  | succ fuel ih =>
    have hb := (encodeLoop_width _ _ _ he).1
    cases B with
    | nil => simp only [List.length_nil] at hs; omega
    | cons old tail =>
      refine eventually_trans _ _ _ _ (digit_exec s v hsi) ?_
      rintro ⟨t, pc⟩ ⟨f, rfl, hpc⟩
      by_cases hv : v.toNat < 128
      · rw [ite_eq_left hv] at hpc
        dsimp only at hpc; subst pc
        simp only [encodeLoop_step, hv, ↓reduceIte, Except.ok.injEq] at he
        subst bytes
        refine eventually_weaken _ _ _ _ ?_
          (loop_terminal _ v.toNat old tail p R hm hl hdx
            (by simp only [Nat.mod_eq_of_lt hv]))
        intro st h
        exact h
      · rw [ite_eq_right hv] at hpc
        dsimp only at hpc; subst pc
        cases hr : UnsignedVarint.encodeLoop fuel (v.toNat / 128) with
        | error e => simp only [encodeLoop_step, hv, ↓reduceIte, hr] at he; cases he
        | ok rest =>
          simp only [encodeLoop_step, hv, ↓reduceIte, hr, Except.ok.injEq] at he
          subst bytes
          refine eventually_trans _ _ _ _
            (continuation_exec _ v old tail p R hm hl hsi hdx rfl) ?_
          rintro ⟨u, pc⟩ ⟨hk, rfl, hmem, hvalue, hptr, hcount⟩
          have hmem' := swap (head_sep hmem hl)
          have henc : UnsignedVarint.encodeLoop fuel (v >>> 7).toNat = .ok rest := by
            simpa only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] using hr
          refine eventually_weaken _ _ _ _ ?_
            (ih (v >>> 7) rest tail (p + 1#64) _ u henc (by simpa using hs)
              (by simp only [List.length_cons] at hl; omega) hvalue hptr hmem')
          intro st h
          exact loop_continue_post _ u tail rest _ old p R st hl (by simpa using hs) hk hcount h

end
end Libp2pAsm.X64.Varint.Encode
