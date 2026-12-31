import Libp2pAsm.X64.Common.Machine.Encoding

namespace Libp2pAsm.X64.Woof.TopicEncoding
open Std.ExtHashMap

theorem byte_bytes (b : UInt8) : Int.toBytes 1 b.toBitVec.toInt = [b] := by
  simpa [Int.ofBytes, BitVec.toInt_eq_toNat_bmod] using Int.toBytes_bmod_ofBytes 1 [b] rfl

theorem byte_from_nat (b : UInt8) : BitVec.ofNat 8 b.toNat = b.toBitVec := by
  simp

theorem setByte_head (W : List UInt8) (b : UInt8) :
    setByte W 0 b.toBitVec = b :: W.drop 1 := by
  simp [setByte, byte_bytes]

theorem cons_sep (b : UInt8) (B : List UInt8) (p : BitVec 64) (h : B.length + 1 ≤ 2^64) :
    Eq ((b :: B).At p) = Eq ([b].At p) ⋆ Eq (B.At (p+1#64)) := by
  exact Mem.At_append_sep [b] B p (by simp; omega)

theorem split_copy_memory {m : Mem 64} (b : UInt8) (B W : List UInt8)
    (p q : BitVec 64) (R : Mem 64 → Prop) (hb : B.length + 1 ≤ 2^64)
    (hw : W.length = B.length + 1)
    (hm : m =⋆ Eq ((b :: B).At p) ⋆ (Eq ((b :: W.drop 1).At q) ⋆ R)) :
    m =⋆ Eq (B.At (p+1#64)) ⋆ (Eq ((W.drop 1).At (q+1#64)) ⋆
      (Eq ([b].At p) ⋆ (Eq ([b].At q) ⋆ R))) := by
  rw [cons_sep b B p hb, cons_sep b (W.drop 1) q (by simp; omega)] at hm
  simpa only [sep_assoc, sep_comm_l] using hm

theorem join_copy_memory {m : Mem 64} (b : UInt8) (B : List UInt8)
    (p q : BitVec 64) (R : Mem 64 → Prop) (hb : B.length + 1 ≤ 2^64)
    (hm : m =⋆ Eq (B.At (p+1#64)) ⋆ (Eq (B.At (q+1#64)) ⋆
      (Eq ([b].At p) ⋆ (Eq ([b].At q) ⋆ R)))) :
    m =⋆ Eq ((b :: B).At p) ⋆ (Eq ((b :: B).At q) ⋆ R) := by
  rw [cons_sep b B p hb, cons_sep b B q hb]
  simpa only [sep_assoc, sep_comm_l] using hm

end Libp2pAsm.X64.Woof.TopicEncoding
