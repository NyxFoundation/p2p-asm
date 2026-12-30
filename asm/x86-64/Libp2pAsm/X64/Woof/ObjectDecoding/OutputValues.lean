import Libp2pAsm.X64.Woof.ObjectDecoding.OutputModel

namespace Libp2pAsm.X64.Woof.ObjectDecoding
open Libp2pAsm.Waggle.Objects (Projection)

def outputEntries (p : Projection) : List (Nat × BitVec 64) :=
  [(5, spanLength p.pieces), (4, spanOffset p.pieces),
   (3, spanLength p.metadata), (2, spanOffset p.metadata),
   (1, spanLength (some p.objectID)), (0, spanOffset (some p.objectID))]

theorem outputEntries_bound {W : List UInt8} (p : Projection) (hW : W.length = 48) :
    ∀ e ∈ outputEntries p, 8 * e.1 + 8 ≤ W.length := by
  intro e he
  simp only [outputEntries, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hW]

theorem outputSpans_length {W : List UInt8} (p : Projection) (hW : W.length = 48) :
    (outputSpans W p).length = 48 := by
  change (writes W (outputEntries p)).length = 48
  rw [length_writes _ (outputEntries_bound p hW), hW]

theorem outputSpans_values {W : List UInt8} (p : Projection) (hW : W.length = 48) :
    qwordAt (outputSpans W p) 0 = spanOffset (some p.objectID) ∧
    qwordAt (outputSpans W p) 1 = spanLength (some p.objectID) ∧
    qwordAt (outputSpans W p) 2 = spanOffset p.metadata ∧
    qwordAt (outputSpans W p) 3 = spanLength p.metadata ∧
    qwordAt (outputSpans W p) 4 = spanOffset p.pieces ∧
    qwordAt (outputSpans W p) 5 = spanLength p.pieces := by
  have he : outputSpans W p = writes W (outputEntries p) := rfl
  rw [he]
  simp only [qwordAt_writes _ _ (outputEntries_bound p hW)]
  simp [outputEntries, List.lookup_cons]

end Libp2pAsm.X64.Woof.ObjectDecoding
