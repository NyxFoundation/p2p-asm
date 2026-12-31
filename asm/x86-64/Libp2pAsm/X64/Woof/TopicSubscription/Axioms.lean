import Libp2pAsm.X64.Woof.TopicSubscription.Refinement
import Libp2pAsm.Waggle.SubscriptionRoundtrip

open Lean in
run_cmd do
  let allowed := [`propext, `Quot.sound, `Classical.choice]
  let env ← getEnv
  let mut audited : Nat := 0
  for (name, info) in env.constants.toList do
    let userName := (privateToUserName? name).getD name
    if (`Libp2pAsm.X64).isPrefixOf userName ||
        (`Libp2pAsm.Waggle).isPrefixOf userName then
      if let .axiomInfo _ := info then
        throwError "New x86-64 axiom declaration: {name}"
      for dependency in ← collectAxioms name do
        unless allowed.contains dependency do
          throwError "Unexpected axiom in {name}: {dependency}"
      audited := audited + 1
  if audited = 0 then
    throwError "No subscription declarations were audited"
  logInfo m!"Audited {audited} x86-64 and Waggle declarations (including private declarations and definitions)"

#print axioms Libp2pAsm.Waggle.decode_encode_topicSubscription
#print axioms Libp2pAsm.Waggle.Subscription.decode_refines
#print axioms Libp2pAsm.X64.Woof.TopicSubscription.varint_exec
#print axioms Libp2pAsm.X64.Woof.TopicSubscription.parse_core
#print axioms Libp2pAsm.X64.Woof.TopicSubscription.decodeTopicSubscription_spec
#print axioms Libp2pAsm.X64.Woof.TopicSubscription.resultContext_preserved
#print axioms Libp2pAsm.X64.Woof.TopicSubscription.end_to_end
