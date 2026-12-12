import Tests.ParserProof.Axioms
import Tests.ParserProof.PeerIdShared
import CodecAsm.Rv64.Logic.ParserPosition

run_cmd do
  let env ← Lean.getEnv
  let roots := [`CodecAsm.Refinement.AsmProtobuf, `CryptoAsm.Refinement.AsmDer,
    `CryptoAsm.Refinement.Identity, `CodecAsm.Rv64.Logic.Parser, `ParserProof]
  let allowed := [`propext, `Quot.sound, `Classical.choice]
  let mut count : Nat := 0
  for (name, info) in env.constants.toList do
    if roots.any (·.isPrefixOf name) && info.isTheorem then
      count := count+1
      for dependency in ← Lean.collectAxioms name do
        unless allowed.contains dependency do
          throwError "Unexpected dependency in {name}: {dependency}"
  Lean.logInfo m!"Audited {count} parser-proof theorems and all transitive axioms"

#print axioms CryptoAsm.Refinement.Identity.Peer.peerId_embedded
#print axioms CryptoAsm.Refinement.Identity.Peer.result_spec
