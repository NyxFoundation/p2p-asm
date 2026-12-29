import Libp2pAsm.X64.Woof.ProofChunks.Refinement

open Lean in
run_cmd do
  let allowed := [`propext, `Quot.sound, `Classical.choice]
  let env ← getEnv
  let mut audited : Nat := 0
  for (name, info) in env.constants.toList do
    if (`Libp2pAsm.X64).isPrefixOf name then
      if let .axiomInfo _ := info then
        throwError "New x86-64 axiom declaration: {name}"
    if (`Libp2pAsm.X64).isPrefixOf name && info.isTheorem then
      for dependency in ← collectAxioms name do
        unless allowed.contains dependency do
          throwError "Unexpected axiom in {name}: {dependency}"
      audited := audited + 1
  if audited = 0 then
    throwError "No x86-64 proof declarations were audited"
  logInfo m!"Audited {audited} x86-64 proof declarations"

#print axioms Libp2pAsm.X64.Woof.ProofChunks.computeProofChunks_spec
#print axioms Libp2pAsm.X64.Woof.ProofChunks.layout_refines
#print axioms Libp2pAsm.X64.Woof.ProofChunks.outputPrefix_span
#print axioms Libp2pAsm.X64.Woof.ProofChunks.output_refines
