import Libp2pAsm.X64.Varint.Correctness
import Libp2pAsm.X64.Varint.Bounds
import Libp2pAsm.X64.Varint.Encode.Correctness

open Lean in
run_cmd do
  let allowed := [`propext, `Quot.sound, `Classical.choice]
  let env ← getEnv
  let mut audited : Nat := 0
  for (name, info) in env.constants.toList do
    let userName := (privateToUserName? name).getD name
    if (`Libp2pAsm.X64).isPrefixOf userName || (`CodecAsm.Spec.Codec).isPrefixOf userName ||
        (`CodecAsm.Refinement.Codec).isPrefixOf userName then
      if let .axiomInfo _ := info then
        throwError "New x86-64 axiom declaration: {name}"
      for dependency in ← collectAxioms name do
        unless allowed.contains dependency do
          throwError "Unexpected axiom in {name}: {dependency}"
      audited := audited + 1
  if audited = 0 then
    throwError "No varint declarations were audited"
  logInfo m!"Audited {audited} non-PQ x86-64 and codec declarations"

#print axioms Libp2pAsm.X64.Varint.decodeVarint_spec
#print axioms Libp2pAsm.X64.Varint.context_preserved
#print axioms Libp2pAsm.X64.Varint.result_bounds
#print axioms Libp2pAsm.X64.Varint.Encode.encodeVarint_spec
#print axioms Libp2pAsm.X64.Varint.Encode.context_preserved
#print axioms Libp2pAsm.X64.Varint.Encode.encode_total
#print axioms Libp2pAsm.X64.Varint.Encode.encode_minimal
#print axioms Libp2pAsm.X64.Varint.Encode.encode_value
#print axioms Libp2pAsm.X64.Varint.Encode.native_specs_round_trip
