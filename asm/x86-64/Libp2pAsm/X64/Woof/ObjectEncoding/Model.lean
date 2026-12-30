import Libp2pAsm.X64.Woof.ObjectEncoding.Program
import Libp2pAsm.X64.Woof.ObjectEncoding.Executable
import Libp2pAsm.X64.Woof.ProofChunks.Correctness.ABI

namespace Libp2pAsm.X64.Woof.ObjectEncoding

def headerWord (C : List UInt8) : BitVec 64 :=
  zeroSlots.foldl (fun word j => word ||| qwordAt C j) (qwordAt C 0 ^^^ 1#64)

def present (C : List UInt8) (j : Nat) : Bool :=
  j == 0 || ((qwordAt C 16 &&& BitVec.ofNat 64 j) != 0#64)

def inputLength (C : List UInt8) (j : Nat) : Nat := (qwordAt C (11+2*j)).toNat
def contribution (C : List UInt8) (j : Nat) : Nat :=
  if present C j then TopicEncoding.encodedSize (inputLength C j) else 0
def bodySize (C : List UInt8) : Nat := contribution C 0 + contribution C 1 + contribution C 2

def inputValid (C : List UInt8) (j : Nat) : Bool :=
  let p := (qwordAt C (10+2*j)).toNat
  let n := inputLength C j
  let q := (qwordAt C 17).toNat
  decide (p+n < 2^64) && decide (n = 0 ∨ p+n ≤ q ∨ q+bodySize C ≤ p)

def geometryValid (C : List UInt8) : Bool :=
  decide ((qwordAt C 17).toNat + bodySize C < 2^64) && inputValid C 0 &&
    (!present C 1 || inputValid C 1) && (!present C 2 || inputValid C 2)

def status (C : List UInt8) : Nat :=
  if headerWord C != 0#64 || 3 < (qwordAt C 16).toNat then 2
  else if 2147483647 < bodySize C then 1
  else if (qwordAt C 18).toNat < bodySize C then 5
  else if !geometryValid C then 4 else 0

def resultContext (C : List UInt8) : List UInt8 :=
  ProofChunks.writeResults C (BitVec.ofNat 64 (status C))
    (BitVec.ofNat 64 (if status C = 0 then bodySize C else 0))
    (if status C = 0 then qwordAt C 16 else 0#64)

def rejectIndex (status : Nat) : Nat :=
  if status = 2 then 177 else if status = 1 then 180 else if status = 5 then 183 else 186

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

end Libp2pAsm.X64.Woof.ObjectEncoding
