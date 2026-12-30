import Libp2pAsm.Waggle.ObjectsSpec
import Libp2pAsm.Waggle.SubscriptionEncoding

namespace Libp2pAsm.Waggle.ObjectsEncoding
open Subscription (Span)
open CodecAsm.Spec.Codec.ProtobufVarint

def fieldPrefix (number : Nat) (B : List UInt8) : List UInt8 :=
  UInt8.ofNat (number*8+2) :: putVarint B.length []

def span (before : List UInt8) (number : Nat) (B : List UInt8) : Span :=
  ⟨before.length+(fieldPrefix number B).length, B.length⟩

theorem field_shape (number : Nat) (hn : 2 ≤ number ∧ number ≤ 4) (B : List UInt8) :
    field number B = fieldPrefix number B ++ B := by
  unfold field fieldPrefix
  rw [putVarint, ite_eq_left (by omega)]
  rfl

theorem read_length (before tail B : List UInt8) (number : Nat) (hB : B.length < 2^31) :
    Subscription.readVarint (before ++ (fieldPrefix number B ++ B) ++ tail) (before.length+1) =
      .ok (B.length, before.length+(fieldPrefix number B).length) := by
  have h9 := SubscriptionEncoding.loop_put B.length 9 0 0 (B++tail) (by omega) (by omega) (by omega)
  have h10 := SubscriptionEncoding.decodeLoop_more _ _ _ _ _ h9
  have hd : before.drop (before.length+1) = [] := by
    apply List.eq_nil_of_length_eq_zero; simp
  simp [Subscription.readVarint, decode, fieldPrefix, List.drop_append, List.append_assoc, hd, h10,
    Nat.add_assoc, Nat.add_comm]

theorem read_tag (before tail B : List UInt8) (number : Nat) (hn : 2 ≤ number ∧ number ≤ 4) :
    Subscription.readVarint (before ++ (fieldPrefix number B ++ B) ++ tail) before.length =
      .ok (number*8+2, before.length+1) := by
  have hc : number = 2 ∨ number = 3 ∨ number = 4 := by omega
  rcases hc with rfl | rfl | rfl <;>
    simp [Subscription.readVarint, decode, decodeLoop, fieldPrefix, List.append_assoc]

theorem field_decodes (before tail B : List UInt8) (number : Nat)
    (hn : 2 ≤ number ∧ number ≤ 4) (hB : B.length < 2^31) (selected : Objects.Selection) :
    Objects.field (before ++ field number B ++ tail) ⟨before.length, [], selected⟩ =
      .ok ⟨before.length+(field number B).length, [], selected.set (number-2) (span before number B)⟩ := by
  have ht := read_tag before tail B number hn
  have hl := read_length before tail B number hB
  rw [field_shape number hn B]
  simp only [Objects.field, Objects.readVarint, ht, bind, Except.bind]
  have hwire : (number*8+2)%8 = 2 := by omega
  have hnum : (number*8+2)/8 = number := by omega
  simp only [bind, Except.bind, Bool.or_eq_true, decide_eq_true_eq,
    Objects.wire, hwire, Objects.lengthDelimited, hnum, Objects.readVarint, hl, Objects.payload,
    Objects.maxMessage, Subscription.maxMessage]
  have hlength : ¬ B.length > 2^31-1 := by omega
  simp [hlength, hn.1, hn.2, Objects.advance, span, List.length_append]
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  simp [Nat.add_assoc]

theorem parse_field (before tail B : List UInt8) (number : Nat)
    (hn : 2 ≤ number ∧ number ≤ 4) (hB : B.length < 2^31) (selected : Objects.Selection) :
    Objects.parse (before ++ field number B ++ tail) ⟨before.length, [], selected⟩ =
      Objects.parse (before ++ field number B ++ tail)
        ⟨before.length+(field number B).length, [], selected.set (number-2) (span before number B)⟩ := by
  have hpos : 0 < (field number B).length := by rw [field_shape number hn B]; simp [fieldPrefix]
  have hlt : before.length < (before ++ field number B ++ tail).length := by simp; omega
  rw [Objects.parse, ite_eq_right (Nat.ne_of_lt hlt), ite_eq_right (Nat.not_lt.mpr (Nat.le_of_lt hlt)),
    field_decodes before tail B number hn hB selected]

theorem span_reads (before tail B : List UInt8) (number : Nat) (hn : 2 ≤ number ∧ number ≤ 4) :
    (span before number B).read (before ++ field number B ++ tail) = B := by
  rw [field_shape number hn B]
  have hd : before.drop (before.length+(fieldPrefix number B).length) = [] := by
    apply List.eq_nil_of_length_eq_zero; simp
  simp [span, Span.read, List.append_assoc, List.drop_append, hd]

end Libp2pAsm.Waggle.ObjectsEncoding
