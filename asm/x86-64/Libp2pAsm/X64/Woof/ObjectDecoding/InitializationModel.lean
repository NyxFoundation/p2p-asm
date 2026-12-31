import Libp2pAsm.X64.Woof.ObjectDecoding.Ready

namespace Libp2pAsm.X64.Woof.ObjectDecoding
open Libp2pAsm.Waggle.Objects (initial Selection)

def initialWords : List (Nat × BitVec 64) :=
  [(105, 0), (104, BitVec.ofInt 64 (-1)), (103, 0),
   (102, BitVec.ofInt 64 (-1)), (101, 0), (100, BitVec.ofInt 64 (-1))]

def initialScratch (scratch : List UInt8) : List UInt8 := writes scratch initialWords

theorem initialWords_bound {S : List UInt8} (hS : S.length = 848) :
    ∀ e ∈ initialWords, 8 * e.1 + 8 ≤ S.length := by
  intro e he
  simp only [initialWords, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hS]

theorem initialScratch_length {S : List UInt8} (hS : S.length = 848) :
    (initialScratch S).length = 848 := by
  rw [initialScratch, length_writes _ (initialWords_bound hS), hS]

theorem initialScratch_matches {S : List UInt8} (hS : S.length = 848) :
    SelectionMatches (initialScratch S) initial.selected := by
  intro i hi
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  simp only [FieldMatches, initialScratch]
  rw [qwordAt_writes _ _ (initialWords_bound hS), qwordAt_writes _ _ (initialWords_bound hS)]
  rcases hi' with rfl | rfl | rfl <;>
    simp [initialWords, initial, Selection.get, spanOffset, spanLength, List.lookup_cons]

end Libp2pAsm.X64.Woof.ObjectDecoding
