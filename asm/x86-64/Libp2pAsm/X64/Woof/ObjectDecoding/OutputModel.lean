import Libp2pAsm.X64.Woof.ObjectDecoding.Ready

namespace Libp2pAsm.X64.Woof.ObjectDecoding
open Libp2pAsm.Waggle.Objects (Projection Selection)

def scratchWords (S : List UInt8) : List (BitVec 64) :=
  [qwordAt S 100, qwordAt S 101, qwordAt S 102, qwordAt S 103, qwordAt S 104, qwordAt S 105]

theorem selection_words {S : List UInt8} {p : Projection} (h : SelectionMatches S p.selection) :
    scratchWords S = outputWords p := by
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  simp only [FieldMatches, Projection.selection, Selection.get, Nat.mul_zero, Nat.add_zero,
    Nat.mul_one] at h0 h1 h2
  change qwordAt S 100 = _ ∧ qwordAt S 101 = _ at h0
  change qwordAt S 102 = _ ∧ qwordAt S 103 = _ at h1
  change qwordAt S 104 = _ ∧ qwordAt S 105 = _ at h2
  simp only [scratchWords, outputWords, h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]

def copiedOutput (S W : List UInt8) : List UInt8 :=
  writes W (((List.range 6).zip (scratchWords S)).reverse)

theorem copiedOutput_correct {S W : List UInt8} {p : Projection}
    (h : SelectionMatches S p.selection) : copiedOutput S W = outputSpans W p := by
  simp only [copiedOutput, outputSpans, selection_words h]

end Libp2pAsm.X64.Woof.ObjectDecoding
