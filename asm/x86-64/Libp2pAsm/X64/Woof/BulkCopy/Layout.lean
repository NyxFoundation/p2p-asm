import Libp2pAsm.X64.Woof.BulkCopy.Program
import Libp2pAsm.X64.Common.Machine.Encoding

namespace Libp2pAsm.X64.Woof.BulkCopy

/-- Exact instruction sequences and labels, checked against each enclosing Program. -/
structure Layout (P : Program) (label : String → String) (done : String)
    (entry bulk finish : Nat) : Prop where
  entryCode : ∀ j : Fin 9, P[entry+j.val]? = (BulkCopy.entryCode label)[j.val]?
  bulkCode : ∀ j : Fin 36, P[bulk+j.val]? = (BulkCopy.code label done)[j.val]?
  findEntry : P.findIdx? (·.isLabel (label "copy")) = some entry
  findByte : P.findIdx? (·.isLabel (label "byte")) = some (entry+2)
  findBulk : P.findIdx? (·.isLabel (label "bulk")) = some bulk
  findShort : P.findIdx? (·.isLabel (label "short")) = some (bulk+23)
  findTail : P.findIdx? (·.isLabel (label "tail")) = some (bulk+32)
  findFinish : P.findIdx? (·.isLabel (label done)) = some finish

namespace Layout
variable {P : Program} {label : String → String} {done : String} {entry bulk finish : Nat}
  (layout : Layout P label done entry bulk finish)
include layout

theorem entryInstr (j : Fin 9) {instruction : Directive}
    (code : (BulkCopy.entryCode label)[j.val]? = some instruction) :
    P[entry+j.val]? = some instruction := (layout.entryCode j).trans code

theorem bulkInstr (j : Fin 36) {instruction : Directive}
    (code : (BulkCopy.code label done)[j.val]? = some instruction) :
    P[bulk+j.val]? = some instruction := (layout.bulkCode j).trans code

theorem vectorCode (j : Fin 8) :
    P[bulk+3+2*j.val]? = some (vectorLoad (.ofNat (16*j.val))) ∧
    P[bulk+3+2*j.val+1]? = some (vectorStore (.ofNat (16*j.val))) := by
  have concrete : ∀ k : Fin 8,
      (BulkCopy.code label done)[3+2*k.val]? = some (vectorLoad (.ofNat (16*k.val))) ∧
      (BulkCopy.code label done)[3+2*k.val+1]? = some (vectorStore (.ofNat (16*k.val))) := by
    simp [Fin.forall_fin_succ, BulkCopy.code, BulkCopy.vectors, List.range_succ]
  constructor
  · simpa only [Nat.add_assoc] using
      layout.bulkInstr ⟨3+2*j.val, by omega⟩ (concrete j).1
  · simpa only [Nat.add_assoc] using
      layout.bulkInstr ⟨3+2*j.val+1, by omega⟩ (concrete j).2

end Layout
end Libp2pAsm.X64.Woof.BulkCopy
