import Libp2pAsm.X64.Varint.Correctness
import Libp2pAsm.X64.Varint.Encode.Correctness

namespace Libp2pAsm.X64.Varint.Concrete
open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV Std.ExtHashMap

set_option maxRecDepth 8192

@[instance_reducible] def unitLayout (P : Program) : Layout P :=
  ⟨4096, fun _ => 1, fun _ => by decide⟩

instance decodeLayout : WellFormedLayout program where
  toLayout := unitLayout program
  no_overflow := by decide
  unique_labels := by decide

instance encodeLayout : WellFormedLayout Encode.program where
  toLayout := unitLayout Encode.program
  no_overflow := by decide
  unique_labels := by decide

def retBytes : List UInt8 := Int.toBytes 8 (32768 : Int64).toBitVec.toInt
def padding (B : List UInt8) : List UInt8 := List.replicate (240 - B.length) 0
def bytes (C B T : List UInt8) : List UInt8 := retBytes ++ (C ++ (B ++ (padding B ++ T)))
def state (C B T : List UInt8) : MachineData :=
  { regs := { rsp := 8, rdi := 16 }, dmem := (bytes C B T).At 8#64 }
def frame (B : List UInt8) : Mem 64 → Prop := Eq ((padding B).At (272#64 + .ofNat 64 B.length))

theorem call_owned (C B T : List UInt8) (hC : C.length = 256) (hB : B.length ≤ 240)
    (hT : T.length ≤ 16384) :
    SysV.Call 0 (Eq (C.At 16#64) ⋆ (Eq (B.At 272#64) ⋆ (Eq (T.At 512#64) ⋆ frame B)))
      32768 (state C B T) := by
  have hr : retBytes.length = 8 := Int.toBytes_length 8 _
  have hg : (padding B).length = 240 - B.length := List.length_replicate
  have hm : Eq ((bytes C B T).At 8#64) (state C B T).dmem := rfl
  unfold bytes at hm
  rw [Mem.At_append_sep _ _ _ (by simp only [List.length_append, hr, hC, hg]; omega),
    Mem.At_append_sep _ _ _ (by simp only [List.length_append, hC, hg]; omega),
    Mem.At_append_sep _ _ _ (by simp only [List.length_append, hg]; omega),
    Mem.At_append_sep _ _ _ (by omega)] at hm
  simp only [hr, hC, hg, show 8#64 + 8#64 = 16#64 from rfl,
    show 16#64 + 256#64 = 272#64 from rfl] at hm
  have address : 272#64 + BitVec.ofNat 64 B.length + BitVec.ofNat 64 (240 - B.length) = 512#64 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_of_le hB]
    rfl
  rw [address, sep_comm (Eq ((padding B).At (272#64 + BitVec.ofNat 64 B.length)))] at hm
  have hsp : (state C B T).regs.rsp.toBitVec = 8#64 := by
    change (8 : UInt64).toBitVec = 8#64
    decide
  refine ⟨?_, rfl, ?_⟩
  · change (8 : UInt64).toBitVec.toNat % 16 = 8
    decide
  · simpa only [Reserve, Owned.zero, emp_sep, frame, retBytes, hsp, RetCell] using hm

def context (value count : BitVec 64) : List UInt8 :=
  writeResults (List.replicate 256 0) value count 0

def decodeInput : List UInt8 := [150, 1]
def decodeContext : List UInt8 := context 272 2
def encodeBuffer : List UInt8 := List.replicate 10 165
def encodeContext : List UInt8 := context 150 272
def callerFrame (B : List UInt8) : Mem 64 → Prop := Eq (([] : List UInt8).At 512#64) ⋆ frame B

theorem decode_call :
    SysV.Call 0 (Eq (decodeContext.At 16#64) ⋆
      (Eq (decodeInput.At (qwordAt decodeContext 10)) ⋆ callerFrame decodeInput))
      32768 (state decodeContext decodeInput []) := by
  rw [show qwordAt decodeContext 10 = 272#64 by decide]
  exact call_owned _ _ _ (by decide) (by decide) (by decide)

theorem encode_call :
    SysV.Call 0 (Eq (encodeContext.At 16#64) ⋆
      (Eq (encodeBuffer.At (qwordAt encodeContext 11)) ⋆ callerFrame encodeBuffer))
      32768 (state encodeContext encodeBuffer []) := by
  rw [show qwordAt encodeContext 11 = 272#64 by decide]
  exact call_owned _ _ _ (by decide) (by decide) (by decide)

theorem state_argument (C B T : List UInt8) : (state C B T).regs.rdi.toBitVec = 16#64 := by
  change (16 : UInt64).toBitVec = 16#64
  decide

end Libp2pAsm.X64.Varint.Concrete
