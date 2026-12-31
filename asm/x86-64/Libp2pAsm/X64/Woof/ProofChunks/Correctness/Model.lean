import Libp2pAsm.X64.Woof.ProofChunks.ExecutableSpec
import Libp2pAsm.X64.Woof.ProofChunks.Program
import Libp2pAsm.X64.Common.Machine.Qwords

namespace Libp2pAsm.X64.Woof.ProofChunks

def headerWord (context : List UInt8) : BitVec 64 :=
  zeroSlots.foldl (fun acc j => acc ||| qwordAt context j) (qwordAt context 0 ^^^ 1#64)

def geometryValid (context : List UInt8) : Bool :=
  let input := (qwordAt context 10).toNat
  let length := (qwordAt context 11).toNat
  let output := (qwordAt context 12).toNat
  decide (input + length < 2 ^ 64) &&
    (qwordAt context 12 &&& 7#64 == 0#64) &&
    decide (output + 1024 < 2 ^ 64) &&
    decide (length = 0 ∨ input + length ≤ output ∨ output + 1024 ≤ input)

/-- Validation precedence is part of ABI v1. No output is published before it finishes. -/
def status (context : List UInt8) : Nat :=
  if headerWord context != 0#64 then 2
  else if 1048576 < (qwordAt context 11).toNat then 1
  else if (qwordAt context 13).toNat < 1024 then 5
  else if !geometryValid context then 4
  else 0

def resultContext (context : List UInt8) : List UInt8 :=
  let code := status context
  let count := if code = 0 then 64 else 0
  let size := if code = 0 then Libp2pAsm.Woof.chunkSize (qwordAt context 11).toNat else 0
  setQword (setQword (setQword context 10 (.ofNat 64 code)) 11 (.ofNat 64 count)) 12
    (.ofNat 64 size)

def putSpan (output : List UInt8) (length index : Nat) : List UInt8 :=
  let s := span length index
  setQword (setQword output (2 * index) (.ofNat 64 s.offset)) (2 * index + 1)
    (.ofNat 64 s.length)

def outputPrefix (output : List UInt8) (length : Nat) : Nat → List UInt8
  | 0 => output
  | count + 1 => putSpan (outputPrefix output length count) length count

theorem outputPrefix_length {output : List UInt8} (h : output.length = 1024)
    (length count : Nat) (hc : count ≤ 64) :
    (outputPrefix output length count).length = 1024 := by
  induction count with
  | zero => exact h
  | succ count ih =>
    have hprev := ih (by omega)
    simp only [outputPrefix, putSpan]
    rw [length_setQword _ (by rw [length_setQword _ (by omega)]; omega),
      length_setQword _ (by omega), hprev]

theorem outputPrefix_span {output : List UInt8} (h : output.length = 1024)
    (length count index : Nat) (hc : count ≤ 64) (hi : index < count) :
    qwordAt (outputPrefix output length count) (2 * index) =
      BitVec.ofNat 64 (span length index).offset ∧
    qwordAt (outputPrefix output length count) (2 * index + 1) =
      BitVec.ofNat 64 (span length index).length := by
  induction count with
  | zero => omega
  | succ count ih =>
    have hprev := outputPrefix_length h length count (by omega)
    have hfirst := length_setQword (B := outputPrefix output length count) (j := 2 * count)
      (BitVec.ofNat 64 (span length count).offset) (by omega)
    simp only [outputPrefix, putSpan]
    by_cases heq : index = count
    · subst heq
      constructor
      · rw [qwordAt_setQword_ne _ (by omega) (by omega),
          qwordAt_setQword_self _ (by omega)]
      · rw [qwordAt_setQword_self _ (by omega)]
    · have hh := ih (by omega) (by omega)
      constructor
      · rw [qwordAt_setQword_ne _ (by omega) (by omega),
          qwordAt_setQword_ne _ (by omega) (by omega)]
        exact hh.1
      · rw [qwordAt_setQword_ne _ (by omega) (by omega),
          qwordAt_setQword_ne _ (by omega) (by omega)]
        exact hh.2

theorem span_next (length index : Nat) :
    (span length index).offset + (span length index).length =
      (span length (index + 1)).offset := by
  simp only [span, Nat.add_mul, Nat.one_mul]
  omega

end Libp2pAsm.X64.Woof.ProofChunks
