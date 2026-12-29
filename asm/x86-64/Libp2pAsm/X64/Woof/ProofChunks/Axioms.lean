import Libp2pAsm.X64.Woof.ProofChunks.Refinement

open Lean in
run_cmd do
  let allowed := [`propext, `Quot.sound, `Classical.choice]
  let env ← getEnv
  let mut audited : Nat := 0
  for (name, info) in env.constants.toList do
    let userName := (privateToUserName? name).getD name
    if (`Libp2pAsm.X64).isPrefixOf userName then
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
