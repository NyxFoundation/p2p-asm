import Libp2pAsm.X64.Woof.ProofChunks.Nonvacuity
import Libp2pAsm.X64.Woof.ProofChunks.Refinement
-- These separately pinned expected types are part of the audit contract.
-- Keep the full binders and pre/postconditions here; do not infer the type from
-- the theorem under audit or regenerate this block during CI.
namespace Libp2pAsm.X64.Woof.ProofChunks
open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV Std.ExtHashMap
set_option linter.unusedVariables false

-- AUDIT TYPE: computeProofChunks_spec
example : ∀ [Kraken.WellFormedLayout program] (C W : List UInt8) (p : BitVec 64) (ra : Int64)
    (R : Mem 64 → Prop) (hC : C.length = 256) (hW : W.length = 1024),
    (Kraken.Program.toExecutable program).ProcSpec ((Kraken.Program.toExecutable program).addrOf 0) ra
      (fun s => SysV.Call 0 (Eq (C.At p) ⋆ outputFrame C W R) ra s ∧
        s.regs.rdi.toBitVec = p)
      (fun s t => SysV.Ret 0 (Eq ((resultContext C).At p) ⋆
        outputFrame C (outputPrefix W (qwordAt C 11).toNat 64) R) ra s t ∧
        t.regs.rax.toBitVec = BitVec.ofNat 64 (status C)) :=
  @Libp2pAsm.X64.Woof.ProofChunks.computeProofChunks_spec

-- AUDIT TYPE: end_to_end
example : ∀ [Kraken.WellFormedLayout program] (C W proof : List UInt8)
    (p : BitVec 64) (ra : Int64) (R : Mem 64 → Prop)
    (hC : C.length = 256) (hW : W.length = 1024)
    (hz : status C = 0) (hl : (qwordAt C 11).toNat = proof.length),
    (Kraken.Program.toExecutable program).ProcSpec
      ((Kraken.Program.toExecutable program).addrOf 0) ra
      (fun s => Call 0 (Eq (C.At p) ⋆ (Eq (W.At (qwordAt C 12)) ⋆ R)) ra s ∧
        s.regs.rdi.toBitVec = p)
      (fun s t => ∃ O spans,
        compute proof.length = .ok spans ∧ O.length = 1024 ∧
        views O proof = spans.map (fun span => span.read proof) ∧
        spans.map (fun span => span.read proof) = Libp2pAsm.Woof.computeProofChunks proof ∧
        Ret 0 (Eq ((resultContext C).At p) ⋆ (Eq (O.At (qwordAt C 12)) ⋆ R)) ra s t ∧
        t.regs.rax.toBitVec = 0#64) :=
  @Libp2pAsm.X64.Woof.ProofChunks.end_to_end

-- AUDIT TYPE: resultContext_preserved
example : ∀ (C : List UInt8) (hC : C.length = 256)
    (j : Nat) (h10 : j ≠ 10) (h11 : j ≠ 11) (h12 : j ≠ 12),
    qwordAt (resultContext C) j = qwordAt C j :=
  @Libp2pAsm.X64.Woof.ProofChunks.resultContext_preserved

end Libp2pAsm.X64.Woof.ProofChunks


open Lean in
run_cmd do
  let allowed := [`propext, `Quot.sound, `Classical.choice]
  let env ← getEnv
  let mut audited : Nat := 0
  for (name, info) in env.constants.toList do
    let userName := (privateToUserName? name).getD name
    if (`Libp2pAsm.X64).isPrefixOf userName || (`Libp2pAsm.Woof).isPrefixOf userName then
      if let .axiomInfo _ := info then
        throwError "New x86-64 axiom declaration: {name}"
      for dependency in ← collectAxioms name do
        unless allowed.contains dependency do
          throwError "Unexpected axiom in {name}: {dependency}"
      audited := audited + 1
  if audited = 0 then
    throwError "No x86-64 declarations were audited"
  logInfo m!"Audited {audited} x86-64 declarations (including private declarations and definitions)"

#print axioms Libp2pAsm.X64.Woof.ProofChunks.computeProofChunks_spec
#print axioms Libp2pAsm.X64.Woof.ProofChunks.layout_refines
#print axioms Libp2pAsm.X64.Woof.ProofChunks.outputPrefix_span
#print axioms Libp2pAsm.X64.Woof.ProofChunks.output_refines
#print axioms Libp2pAsm.X64.Woof.ProofChunks.end_to_end

#print axioms Libp2pAsm.X64.Woof.ProofChunks.Nonvacuity.concrete
