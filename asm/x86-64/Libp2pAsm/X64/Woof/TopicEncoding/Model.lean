import Libp2pAsm.X64.Woof.TopicEncoding.Program
import Libp2pAsm.X64.Woof.TopicEncoding.Executable
import Libp2pAsm.X64.Woof.ProofChunks.Correctness.ABI

namespace Libp2pAsm.X64.Woof.TopicEncoding

abbrev headerWord := ProofChunks.headerWord

def geometryValid (C : List UInt8) : Bool :=
  let input := (qwordAt C 10).toNat
  let length := (qwordAt C 11).toNat
  let output := (qwordAt C 12).toNat
  let size := encodedSize length
  decide (input + length < 2^64) && decide (output + size < 2^64) &&
    decide (length = 0 ∨ input + length ≤ output ∨ output + size ≤ input)

def status (C : List UInt8) : Nat :=
  if headerWord C != 0#64 then 2
  else if 2147483641 < (qwordAt C 11).toNat then 1
  else if (qwordAt C 13).toNat < encodedSize (qwordAt C 11).toNat then 5
  else if !geometryValid C then 4
  else 0

def resultContext (C : List UInt8) : List UInt8 :=
  ProofChunks.writeResults C (BitVec.ofNat 64 (status C))
    (BitVec.ofNat 64 (if status C = 0 then encodedSize (qwordAt C 11).toNat else 0))
    (if status C = 0 then qwordAt C 11 else 0#64)

def rejectIndex (status : Nat) : Nat :=
  if status = 2 then 92 else if status = 1 then 95 else if status = 5 then 98 else 101

theorem status_cases (C : List UInt8) :
    status C = 0 ∨ status C = 1 ∨ status C = 2 ∨ status C = 4 ∨ status C = 5 := by
  unfold status
  split
  · exact .inr (.inr (.inl rfl))
  · split
    · exact .inr (.inl rfl)
    · split
      · exact .inr (.inr (.inr (.inr rfl)))
      · split
        · exact .inr (.inr (.inr (.inl rfl)))
        · exact .inl rfl

end Libp2pAsm.X64.Woof.TopicEncoding
