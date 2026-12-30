import Libp2pAsm.X64.Woof.ProofChunks.Axioms
import Libp2pAsm.X64.Woof.TopicSubscription.Axioms
import Libp2pAsm.X64.Woof.TopicEncoding.Axioms
import Libp2pAsm.X64.Woof.ObjectDecoding.Axioms
import Libp2pAsm.X64.Woof.ObjectEncoding.Axioms
import Libp2pAsm.Waggle.Tests
import Libp2pAsm.Waggle
import Libp2pAsm.Woof

/-! Audit the complete local x86-64, Waggle and WOOF source closure. CI also
compares Lean's imported module names with every source file in these trees. -/
open Lean in
run_cmd do
  let allowed := [`propext, `Quot.sound, `Classical.choice]
  let mut audited : Nat := 0
  for (name, info) in (← getEnv).constants.toList do
    let userName := (privateToUserName? name).getD name
    if [`Libp2pAsm.X64, `Libp2pAsm.Waggle, `Libp2pAsm.Woof].any (·.isPrefixOf userName) then
      if let .axiomInfo _ := info then
        throwError "New x86-64 axiom declaration: {name}"
      for dependency in ← collectAxioms name do
        unless allowed.contains dependency do
          throwError "Unexpected axiom in {name}: {dependency}"
      audited := audited + 1
  logInfo m!"Audited {audited} declarations across the complete local source closure"
