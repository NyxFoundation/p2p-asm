import Libp2pAsm
import CodecAsm.Rv64.SAsm
import CodecAsm.Refinement.Codec.Axioms
import CodecAsm.Tests.AsmCodecProof.Axioms
import CryptoAsm.Tests.AsmCrypto.ProofAudit
import QuicAsm.Tests.HashCrypto.ProofAudit
import CryptoAsm.Tests.Aead.ProofAudit
import CryptoAsm.Tests.Curve25519.ProofAudit
import Tests.AbiProof.Axioms
import CryptoAsm.Tests.Weierstrass.ProofAudit
import Tests.AbiProof.ClockAxioms
import QuicAsm.Tests.QuicCrypto.ProofAudit
import CryptoAsm.Tests.RSA.ProofAudit
import QuicAsm.Tests.Tls.ProofAudit
import QuicAsm.Tests.CertificateAuth.ProofAudit
import Tests.Kernel.ProofAudit
import Libp2pAsm.Waggle.Codec
import Libp2pAsm.Woof.Codec

run_cmd do
  let env ← Lean.getEnv
  let allowed := [`propext, `Quot.sound, `Classical.choice]
  for (name, info) in env.constants.toList do
    if (`Libp2pAsm).isPrefixOf name || (`QuicAsm).isPrefixOf name || (`CodecAsm).isPrefixOf name || (`CryptoAsm).isPrefixOf name && info.isTheorem then
      for dependency in ← Lean.collectAxioms name do
        unless allowed.contains dependency do
          throwError "Unexpected proof dependency in {name}: {dependency}"

#print axioms CryptoAsm.Refinement.Codec.Der.decode_bounds
#print axioms CryptoAsm.Refinement.Codec.Der.encode_overflow
#print axioms CryptoAsm.Refinement.Codec.Der.context_zero

#print axioms QuicAsm.Spec.Limits.defaults_valid
#print axioms QuicAsm.Spec.Limits.defaults_reservations

#print axioms CodecAsm.Rv64.SAsm.Cond.neg_neg
#print axioms CodecAsm.Rv64.SAsm.Stmt.flatten_length
#print axioms CodecAsm.Rv64.State.getReg_setReg_same
#print axioms CodecAsm.Rv64.State.getReg_setReg_other
#print axioms CodecAsm.Refinement.addWords_sequence_correct
#print axioms CodecAsm.Refinement.addWords_run_correct
#print axioms CodecAsm.Refinement.buffer_bounds
#print axioms CodecAsm.Refinement.resolveBuffer_sound
#print axioms CryptoAsm.Spec.Crypto.SHA256.hash
#print axioms CryptoAsm.Spec.Crypto.SHA512.hash
#print axioms CryptoAsm.Spec.Crypto.HMAC.sha256
#print axioms CryptoAsm.Spec.Crypto.HKDF.derive
