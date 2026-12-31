import Libp2pAsm.Waggle.SubscriptionEncoding

namespace Libp2pAsm.Waggle

open Subscription (Cursor Span readVarint)
open CodecAsm.Spec.Codec.ProtobufVarint

theorem topic_encoding (t : List UInt8) :
    encodeTopicSubscription ⟨t⟩ = 10 :: (putVarint t.length [] ++ t) := by
  unfold encodeTopicSubscription field
  rw [putVarint]
  simp

theorem decode_encoded_topic (t : List UInt8)
    (h : (10 :: (putVarint t.length [] ++ t)).length < 2 ^ 31) :
    Subscription.decode (10 :: (putVarint t.length [] ++ t)) =
      .ok ⟨1 + (putVarint t.length []).length, t.length⟩ := by
  have hl : t.length < 2 ^ 31 := by simp at h; omega
  have h2 := SubscriptionEncoding.read_encoded_length t hl
  generalize hp : putVarint t.length [] = P at *
  have h1 : readVarint (10 :: (P ++ t)) 0 = .ok (10, 1) := by
    simp [readVarint, decode, decodeLoop]
  have hf : Subscription.field (10 :: (P ++ t)) ⟨0, [], none⟩ =
      .ok ⟨1 + P.length + t.length, [], some ⟨1 + P.length, t.length⟩⟩ := by
    simp only [Subscription.field, h1, bind, Except.bind]
    simp only [Subscription.wire, Subscription.lengthDelimited, h2, bind, Except.bind,
      Subscription.payload, Subscription.advance, Subscription.maxMessage]
    have : ¬ t.length > 2 ^ 31 - 1 := by omega
    simp [this]; omega
  have hlen : (10 :: (P ++ t)).length = 1 + P.length + t.length := by simp; omega
  unfold Subscription.decode
  rw [ite_eq_right (by unfold Subscription.maxMessage; omega), hlen]
  rw [Subscription.scan, ite_eq_right (by simp [hlen]; omega), ite_eq_right (by simp), hf]
  simp only [bind, Except.bind]
  obtain ⟨k, hk⟩ : ∃ k, 1 + P.length + t.length = k + 1 := ⟨P.length + t.length, by omega⟩
  rw [hk, Subscription.scan, ← hk, ite_eq_left hlen.symm]
  rfl

/-- Every topic whose complete encoding fits the protobuf limit survives a roundtrip. -/
theorem decode_encode_topicSubscription (s : TopicSubscription)
    (h : (encodeTopicSubscription s).length < 2 ^ 31) :
    decodeTopicSubscription (encodeTopicSubscription s) = some s := by
  obtain ⟨t⟩ := s
  rw [topic_encoding] at h ⊢
  rw [decodeTopicSubscription, decode_encoded_topic t h]
  simp [Except.toOption, Span.read, Nat.add_comm 1]

end Libp2pAsm.Waggle
