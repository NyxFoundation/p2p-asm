import Libp2pAsm.X64.Woof.TopicEncoding.ByteFacts
import SnappyAsm.X64.Block.VectorMemory

namespace Libp2pAsm.X64.Woof.BulkCopy
open Std.ExtHashMap

theorem prefix_sep (B : List UInt8) (p : BitVec 64) (n : Nat)
    (hn : n ≤ B.length) (hb : B.length ≤ 2^64) :
    Eq (B.At p) = Eq ((B.take n).At p) ⋆ Eq ((B.drop n).At (p + .ofNat 64 n)) := by
  have h := Mem.At_append_sep (B.take n) (B.drop n) p (by
    simp only [List.length_take, List.length_drop]; omega)
  simpa only [List.take_append_drop, List.length_take, Nat.min_eq_left hn] using h

theorem split_memory {m : Mem 64} (B W : List UInt8) (p q : BitVec 64)
    (R : Mem 64 → Prop) (n : Nat) (hn : n ≤ B.length)
    (hb : B.length ≤ 2^64) (hw : W.length = B.length)
    (hm : m =⋆ Eq (B.At p) ⋆ (Eq ((B.take n ++ W.drop n).At q) ⋆ R)) :
    m =⋆ Eq ((B.drop n).At (p + .ofNat 64 n)) ⋆
      (Eq ((W.drop n).At (q + .ofNat 64 n)) ⋆
        (Eq ((B.take n).At p) ⋆ (Eq ((B.take n).At q) ⋆ R))) := by
  rw [prefix_sep B p n hn hb, Mem.At_append_sep (B.take n) (W.drop n) q (by
    simp only [List.length_take, List.length_drop]; omega)] at hm
  rw [List.length_take, Nat.min_eq_left hn] at hm
  simpa only [sep_assoc, sep_comm_l] using hm

theorem join_memory {m : Mem 64} (B : List UInt8) (p q : BitVec 64)
    (R : Mem 64 → Prop) (n : Nat) (hn : n ≤ B.length) (hb : B.length ≤ 2^64)
    (hm : m =⋆ Eq ((B.drop n).At (p + .ofNat 64 n)) ⋆
      (Eq ((B.drop n).At (q + .ofNat 64 n)) ⋆
        (Eq ((B.take n).At p) ⋆ (Eq ((B.take n).At q) ⋆ R)))) :
    m =⋆ Eq (B.At p) ⋆ (Eq (B.At q) ⋆ R) := by
  rw [prefix_sep B p n hn hb, prefix_sep B q n hn hb]
  simpa only [sep_assoc, sep_comm_l] using hm

end Libp2pAsm.X64.Woof.BulkCopy
