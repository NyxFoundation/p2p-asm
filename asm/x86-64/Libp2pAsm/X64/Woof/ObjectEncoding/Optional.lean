import Libp2pAsm.X64.Woof.ObjectEncoding.Composition
import Libp2pAsm.X64.Woof.ObjectEncoding.Value

namespace Libp2pAsm.X64.Woof.ObjectEncoding
open Kraken (WellFormedLayout)
open Std.ExtHashMap
open ProofChunks (Unwritten)
set_option maxRecDepth 100000
set_option maxHeartbeats 400000

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

theorem writes_optional_1 (C : List UInt8) (p : BitVec 64) (M : Mem 64)
    (payload : Option (List UInt8)) (hC : C.length = 256)
    (hmatch : optionalMatch C 1 payload) (hview : optionalView C M 1 payload)
    (hs : optionalSize payload < 2^31) :
    Writes C p M (optionalWire 1 payload) 120 129 := by
  intro s W q R hdi hdx hw hm
  refine label_step rfl ?_
  refine load_step 16 rfl hm (by omega) (by omega)
    (by change s.regs.rdi.toBitVec+128#64 = p+128#64; rw [hdi]) ?_
  refine test_const_step rfl rfl ?_; intro f hz
  refine jz_step 129 rfl rfl hz ?_ ?_
  · intro h
    have hp : present C 1 = false := by simpa [present, Reg64s.get64, Reg64s.set64] using h
    cases payload with
    | some B => simp [optionalMatch, hp] at hmatch
    | none =>
      have hW : W = [] := by simpa [optionalWire] using hw
      subst W
      exact Eventually.done _ ⟨(Unwritten.refl s).1, rfl, by simpa [optionalWire, Reg64s.set64] using hdx, hm⟩
  · intro h
    have hp : present C 1 = true := by simpa [present, Reg64s.get64, Reg64s.set64] using h
    cases payload with
    | none => simp [optionalMatch, hp] at hmatch
    | some B =>
      obtain ⟨_, hl⟩ := hmatch
      have hn : B.length ≤ 2147483641 :=
        (TopicEncoding.valid_size B.length).mp (by simpa [optionalSize] using hs)
      refine eventually_weaken _ _ _ _ ?_
        (writes_selected C B p M 1 (by omega) hC hl hn hview _ W q R hdi hdx hw hm)
      rintro st ⟨hk, hpc, hd, hout⟩
      exact ⟨hk, hpc, hd, hout⟩

theorem writes_optional_2 (C : List UInt8) (p : BitVec 64) (M : Mem 64)
    (payload : Option (List UInt8)) (hC : C.length = 256)
    (hmatch : optionalMatch C 2 payload) (hview : optionalView C M 2 payload)
    (hs : optionalSize payload < 2^31) :
    Writes C p M (optionalWire 2 payload) 129 170 := by
  intro s W q R hdi hdx hw hm
  refine label_step rfl ?_
  refine load_step 16 rfl hm (by omega) (by omega)
    (by change s.regs.rdi.toBitVec+128#64 = p+128#64; rw [hdi]) ?_
  refine test_const_step rfl rfl ?_; intro f hz
  refine jz_step 170 rfl rfl hz ?_ ?_
  · intro h
    have hp : present C 2 = false := by simpa [present, Reg64s.get64, Reg64s.set64] using h
    cases payload with
    | some B => simp [optionalMatch, hp] at hmatch
    | none =>
      have hW : W = [] := by simpa [optionalWire] using hw
      subst W
      exact Eventually.done _ ⟨(Unwritten.refl s).1, rfl, by simpa [optionalWire, Reg64s.set64] using hdx, hm⟩
  · intro h
    have hp : present C 2 = true := by simpa [present, Reg64s.get64, Reg64s.set64] using h
    cases payload with
    | none => simp [optionalMatch, hp] at hmatch
    | some B =>
      obtain ⟨_, hl⟩ := hmatch
      have hn : B.length ≤ 2147483641 :=
        (TopicEncoding.valid_size B.length).mp (by simpa [optionalSize] using hs)
      refine eventually_weaken _ _ _ _ ?_
        (writes_selected C B p M 2 (by omega) hC hl hn hview _ W q R hdi hdx hw hm)
      rintro st ⟨hk, hpc, hd, hout⟩
      exact ⟨hk, hpc, hd, hout⟩

end
end Libp2pAsm.X64.Woof.ObjectEncoding
