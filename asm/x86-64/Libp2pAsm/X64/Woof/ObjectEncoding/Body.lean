import Libp2pAsm.X64.Woof.ObjectEncoding.Prefix
import Libp2pAsm.X64.Woof.ObjectEncoding.Copy

namespace Libp2pAsm.X64.Woof.ObjectEncoding
open Kraken (WellFormedLayout)
open Std.ExtHashMap
open Libp2pAsm.Waggle
open ProofChunks (Kept)
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem split_at (W : List UInt8) (q : BitVec 64) (j : Nat)
    (hj : j ≤ W.length) (hw : W.length ≤ 2^64) :
    Eq (W.At q) = Eq ((W.take j).At q) ⋆ Eq ((W.drop j).At (q+BitVec.ofNat 64 j)) := by
  have h := Mem.At_append_sep (W.take j) (W.drop j) q (by simp; omega)
  simpa [List.take_append_drop, Nat.min_eq_left hj] using h


section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

theorem body_exec (s : MachineData) (tag : UInt8) (B W : List UInt8) (p q : BitVec 64)
    (R : Mem 64 → Prop) (hn : B.length ≤ 2147483641) (hw : W.length = TopicEncoding.encodedSize B.length)
    (h10 : s.regs.r10.toBitVec = BitVec.ofNat 64 tag.toNat)
    (hsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 B.length)
    (h9 : s.regs.r9.toBitVec = p) (hdx : s.regs.rdx.toBitVec = q)
    (hm : s.dmem =⋆ Eq (B.At p) ⋆ (Eq (W.At q) ⋆ R)) :
    Eventually (step1 exe)
      (fun st => Kept s st.data ∧ st.pc = (exe).addrOf 164 ∧ st.data.regs.r8 = s.regs.r8 ∧
        st.data.regs.rdx.toBitVec = q + BitVec.ofNat 64 (TopicEncoding.encodedSize B.length) ∧
        st.data.dmem =⋆ Eq (B.At p) ⋆ (Eq ((encodedField tag B).At q) ⋆ R))
      ⟨s, (exe).addrOf 138⟩ := by
  let j := 1 + TopicEncoding.varintSize B.length
  have hs := (TopicEncoding.valid_size _).mpr hn
  have hj : j ≤ W.length := by simp only [j, TopicEncoding.encodedSize] at hw ⊢; omega
  have hP : (W.take j).length = j := by simp; omega
  have hT : (W.drop j).length = B.length := by simp only [List.length_drop, hw, TopicEncoding.encodedSize, j]; omega
  have hm' : s.dmem =⋆ Eq ((W.take j).At q) ⋆
      (Eq ((W.drop j).At (q+BitVec.ofNat 64 j)) ⋆ (Eq (B.At p) ⋆ R)) := by
    rw [split_at W q j hj (by omega)] at hm
    simpa only [sep_assoc, sep_comm_l] using hm
  refine eventually_trans _ _ _ _ (prefix_exec s tag B.length (W.take j) q _ (by omega) hP h10 hsi hdx hm') ?_
  rintro ⟨t, pc⟩ ⟨hk, hp, hsi', h8, h9', hdx', hm''⟩
  dsimp only at hp; subst pc
  have hmCopy : t.dmem =⋆ Eq (B.At p) ⋆ (Eq ((W.drop j).At (q+BitVec.ofNat 64 j)) ⋆
      (Eq ((tag :: putVarint B.length []).At q) ⋆ R)) := by
    simpa only [sep_assoc, sep_comm_l] using hm''
  refine eventually_weaken _ _ _ _ ?_ (copy_exec B (W.drop j) p (q+BitVec.ofNat 64 j) _ t
    (by omega) hT (by rw [h9']; exact h9) hdx' (by rw [hsi']; exact hsi) hmCopy)
  rintro st ⟨hk', hp', h8', hdx'', hm'''⟩
  refine ⟨hk.trans hk', hp', h8'.trans h8, ?_, ?_⟩
  · rw [hdx'', BitVec.add_assoc, ← BitVec.ofNat_add]
    rfl
  · have hlen : ((tag :: putVarint B.length []) ++ B).length ≤ 2^64 := by
      simp only [List.length_append, List.length_cons, ← TopicEncoding.varintSize_eq_length]
      unfold TopicEncoding.encodedSize at hs
      omega
    rw [encodedField, Mem.At_append_sep (tag :: putVarint B.length []) B q
      (by simpa only [List.length_append] using hlen)]
    simpa only [List.length_cons, ← TopicEncoding.varintSize_eq_length, j, Nat.add_comm, sep_assoc, sep_comm_l] using hm'''

end
end Libp2pAsm.X64.Woof.ObjectEncoding
