import Libp2pAsm.X64.Woof.TopicEncoding.ByteFacts
import Libp2pAsm.X64.Woof.ObjectEncoding.Count

namespace Libp2pAsm.X64.Woof.ObjectEncoding
open TopicEncoding (setByte_head cons_sep split_copy_memory join_copy_memory)
open Libp2pAsm.Waggle

def digit (n : Nat) : UInt8 := UInt8.ofNat (if n < 128 then n else 128 + n % 128)

theorem masked (n : Nat) (hn : n < 2^64) :
    BitVec.ofNat 64 n &&& 127#64 = BitVec.ofNat 64 (n % 128) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  change n &&& (2^7-1) = n % 128 % 2^64
  rw [Nat.and_two_pow_sub_one_eq_mod]; omega

theorem continued (n : Nat) (hn : n < 2^64) :
    (BitVec.ofNat 64 n &&& 127#64) ||| 128#64 = BitVec.ofNat 64 (128 + n % 128) := by
  have h (v : BitVec 64) : (v &&& 127#64) ||| 128#64 = 128#64 + (v &&& 127#64) := by
    rw [← BitVec.add_eq_or_of_and_eq_zero _ _ (by rw [BitVec.and_assoc]; simp)]
    exact BitVec.add_comm _ _
  rw [h, masked n hn, ← BitVec.ofNat_add]

theorem get_byte_of_nat (g : Reg64s) (r : Reg64) (n : Nat)
    (h : g.get64 r = BitVec.ofNat 64 n) :
    g.get (.low r .W8) = (UInt8.ofNat n).toBitVec := by
  simp only [Reg64s.get, Reg.base, Reg.offset, BitVec.take, BitVec.drop, h]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, UInt8.toNat_toBitVec,
    Width.bits, Nat.shiftRight_zero, Nat.sub_zero]
  change n % 2^64 % 2^64 % 256 = n % 256
  omega

theorem put_last (n : Nat) (h : n < 128) : putVarint n [] = [digit n] := by
  rw [putVarint]; simp [h, digit]

theorem put_more (n : Nat) (h : ¬ n < 128) :
    putVarint n [] = digit n :: putVarint (n/128) [] := by
  rw [putVarint, ite_eq_right h, SubscriptionEncoding.put_acc]
  simp [digit, h]

end Libp2pAsm.X64.Woof.ObjectEncoding
