import Libp2pAsm.X64.Woof.ObjectDecoding.PublishWords

namespace Libp2pAsm.X64.Woof.ObjectDecoding
open Kraken (WellFormedLayout)
open Libp2pAsm.Waggle.Objects (Projection Selection Span)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def presentBit (S : List UInt8) (index bit : Nat) : Nat :=
  if qwordAt S index = BitVec.ofInt 64 (-1) then 0 else bit

def presenceState (s : MachineData) (word : BitVec 64) (mask : Nat) (f : StatusFlags) : MachineData :=
  { s with regs := { s.regs with r10 := ⟨.ofNat 64 mask⟩, r11 := ⟨word⟩ }, status := f }

theorem presentBit_correct (value : Option Span) (word : BitVec 64) (bit size : Nat)
    (hw : word = spanOffset value) (hb : size < 2^31)
    (hv : ∀ span, value = some span → span.offset + span.length ≤ size) :
    (if word = BitVec.ofInt 64 (-1) then 0 else bit) = if value.isSome then bit else 0 := by
  cases value with
  | none => simp only [hw, spanOffset, ↓reduceIte, Option.isSome_none, Bool.false_eq_true]
  | some span =>
    have hs := hv span rfl
    have hn : word ≠ BitVec.ofInt 64 (-1) := by
      rw [hw]
      intro he
      have he' := congrArg BitVec.toNat he
      change span.offset % 2^64 = 18446744073709551615 at he'
      omega
    simp only [hn, ↓reduceIte, Option.isSome_some]

theorem presence_correct {S : List UInt8} {p : Projection} {size : Nat}
    (h : SelectionMatches S p.selection) (hb : size < 2^31) (hv : p.Valid size) :
    presentBit S 102 1 + presentBit S 104 2 = presence p := by
  have h1 := (h 1 (by decide)).1
  have h2 := (h 2 (by decide)).1
  unfold presentBit presence
  rw [presentBit_correct p.metadata _ 1 size h1 hb (hv 1 (by decide)),
    presentBit_correct p.pieces _ 2 size h2 hb (hv 2 (by decide))]

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

theorem pieces_presence (s : MachineData) (S : List UInt8) (q : BitVec 64) (R : Mem 64 → Prop)
    (mask : Nat) (hmask : mask < 2) (hS : S.length = 848) (h8 : s.regs.r8.toBitVec = q)
    (h10 : s.regs.r10.toBitVec = BitVec.ofNat 64 mask) (hm : s.dmem =⋆ Eq (S.At q) ⋆ R) :
    Eventually (step1 exe)
      (fun st => ∃ f, st = ⟨presenceState s (qwordAt S 104) (mask + presentBit S 104 2) f,
        (exe).addrOf 215⟩)
      ⟨s, (exe).addrOf 210⟩ := by
  refine label_step rfl ?_
  refine load_step 104 rfl hm (by omega) (by omega)
    (by change s.regs.r8.toBitVec + 832#64 = q + 832#64; rw [h8]) ?_
  refine cmp_const_step rfl rfl rfl ?_
  intro f hz _
  refine jz_step 215 rfl rfl hz ?_ ?_
  · intro h
    change qwordAt S 104 = BitVec.ofInt 64 (-1) at h
    refine Eventually.done _ ⟨f, ?_⟩
    have hr : s.regs.r10 = ⟨.ofNat 64 mask⟩ := UInt64.toBitVec_inj.mp h10
    simp only [stateOf, Reg64s.set64, presenceState, presentBit, h, ↓reduceIte, Nat.add_zero, hr]
  · intro h
    change qwordAt S 104 ≠ BitVec.ofInt 64 (-1) at h
    refine or_const_step (w := .ofNat 64 (mask + 2)) rfl ?_ ?_
    · simp only [Reg64s.get64, Reg64s.set64, h10]
      have hm' : mask = 0 ∨ mask = 1 := by omega
      rcases hm' with rfl | rfl <;> rfl
    intro f'
    refine Eventually.done _ ⟨f', ?_⟩
    simp only [stateOf, Reg64s.set64, presenceState, presentBit, h, ↓reduceIte]

theorem metadata_presence (s : MachineData) (S : List UInt8) (q : BitVec 64) (R : Mem 64 → Prop)
    (hS : S.length = 848) (h8 : s.regs.r8.toBitVec = q) (hm : s.dmem =⋆ Eq (S.At q) ⋆ R) :
    Eventually (step1 exe)
      (fun st => ∃ f, st = ⟨presenceState s (qwordAt S 104)
        (presentBit S 102 1 + presentBit S 104 2) f, (exe).addrOf 215⟩)
      ⟨s, (exe).addrOf 205⟩ := by
  refine const_step rfl rfl ?_
  refine load_step 102 rfl hm (by omega) (by omega)
    (by change s.regs.r8.toBitVec + 816#64 = q + 816#64; rw [h8]) ?_
  refine cmp_const_step rfl rfl rfl ?_
  intro f hz _
  refine jz_step 210 rfl rfl hz ?_ ?_
  · intro h
    change qwordAt S 102 = BitVec.ofInt 64 (-1) at h
    refine eventually_weaken _ _ _ _ ?_
      (pieces_presence (presenceState s (qwordAt S 102) 0 f) S q R 0 (by decide) hS h8 rfl hm)
    rintro _ ⟨g, rfl⟩
    exact ⟨g, by simp only [presenceState, presentBit, h, ↓reduceIte]⟩
  · intro h
    change qwordAt S 102 ≠ BitVec.ofInt 64 (-1) at h
    refine or_const_step (w := 1#64) rfl (by change 0#64 ||| 1#64 = 1#64; decide) ?_
    intro f'
    refine eventually_weaken _ _ _ _ ?_
      (pieces_presence (presenceState s (qwordAt S 102) 1 f') S q R 1 (by decide) hS h8 rfl hm)
    rintro _ ⟨g, rfl⟩
    exact ⟨g, by simp only [presenceState, presentBit, h, ↓reduceIte]⟩

end
end Libp2pAsm.X64.Woof.ObjectDecoding
