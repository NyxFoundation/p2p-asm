import Libp2pAsm.X64.Varint.Return
import CodecAsm.Spec.Codec.ProtobufVarint

namespace Libp2pAsm.X64.Varint

open CodecAsm.Spec.Codec

/-- The existing non-PQ codec specification, with the public ABI's error projection. -/
def result (B : List UInt8) : Nat × Nat × Nat :=
  match ProtobufVarint.decode B with
  | .error _ => (1, 0, 0)
  | .ok r => (0, r.value, r.consumed)

def resultContext (C B : List UInt8) : List UInt8 :=
  let (status, value, count) := result B
  writeResults C (.ofNat 64 status) (.ofNat 64 value) (.ofNat 64 count)

theorem context_preserved (C B : List UInt8) (hC : C.length = 256) (j : Nat)
    (_hj : j < 32) (h10 : j ≠ 10) (h11 : j ≠ 11) (h12 : j ≠ 12) :
    qwordAt (resultContext C B) j = qwordAt C j := by
  have l1 := length_setQword (B := C) (j := 10) (.ofNat 64 (result B).1) (by omega)
  have l2 := length_setQword (B := setQword C 10 (.ofNat 64 (result B).1))
    (j := 11) (.ofNat 64 (result B).2.1) (by omega)
  unfold resultContext writeResults
  rw [qwordAt_setQword_ne _ (by rw [l2, l1, hC]; decide) (by omega),
    qwordAt_setQword_ne _ (by rw [l1, hC]; decide) (by omega),
    qwordAt_setQword_ne _ (by omega) (by omega)]

end Libp2pAsm.X64.Varint
