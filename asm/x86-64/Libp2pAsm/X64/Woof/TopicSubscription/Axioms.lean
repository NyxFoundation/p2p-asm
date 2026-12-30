import Libp2pAsm.X64.Woof.TopicSubscription.Nonvacuity
import Libp2pAsm.X64.Woof.TopicSubscription.Refinement
import Libp2pAsm.Waggle.SubscriptionRoundtrip
-- These separately pinned expected types are part of the audit contract.
-- Keep the full binders and pre/postconditions here; do not infer the type from
-- the theorem under audit or regenerate this block during CI.
namespace Libp2pAsm.X64.Woof.TopicSubscription
open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV Std.ExtHashMap
set_option linter.unusedVariables false
open Libp2pAsm.Waggle.Subscription (Span Error)

-- AUDIT TYPE: decodeTopicSubscription_spec
example : ∀ [Kraken.WellFormedLayout program] (input : Input) (S W : List UInt8) (ra : Int64)
    (R : Mem 64 → Prop) (hC : input.context.length = 256) (hS : S.length = 816) (hW : W.length = 16)
    (hB : guardStatus input.context = 0 → input.bytes.length = (qwordAt input.context 11).toNat),
    (Kraken.Program.toExecutable program).ProcSpec ((Kraken.Program.toExecutable program).addrOf 0) ra
      (fun s => SysV.Call 0 (Eq (input.context.At input.address) ⋆ dataFrame input S W R) ra s ∧
        s.regs.rdi.toBitVec = input.address)
      (fun s t => ∃ S' : List UInt8, S'.length = 816 ∧
        SysV.Ret 0 (Eq ((resultContext input.context (compute input.context input.bytes)).At input.address) ⋆
          dataFrame input S' (updatedOutput input W) R) ra s t ∧
        t.regs.rax.toBitVec = BitVec.ofNat 64 (code (compute input.context input.bytes))) :=
  @Libp2pAsm.X64.Woof.TopicSubscription.decodeTopicSubscription_spec

-- AUDIT TYPE: end_to_end
example : ∀ [Kraken.WellFormedLayout program] (input : Input) (S W : List UInt8)
    (ra : Int64) (R : Mem 64 → Prop) (hC : input.context.length = 256)
    (hS : S.length = 816) (hW : W.length = 16)
    (hB : guardStatus input.context = 0 → input.bytes.length = (qwordAt input.context 11).toNat),
    (Kraken.Program.toExecutable program).ProcSpec
      ((Kraken.Program.toExecutable program).addrOf 0) ra
      (fun s => Call 0 (Eq (input.context.At input.address) ⋆ dataFrame input S W R) ra s ∧
        s.regs.rdi.toBitVec = input.address)
      (fun s t => ∃ (S' : List UInt8) (result : Except Error Span),
        S'.length = 816 ∧ Libp2pAsm.Waggle.Subscription.decode input.bytes = result ∧
        result = (if input.bytes.length > Libp2pAsm.Waggle.Subscription.maxMessage then .error .length
          else Libp2pAsm.Waggle.Subscription.parse input.bytes ⟨0, [], none⟩) ∧
        Libp2pAsm.Waggle.decodeTopicSubscription input.bytes =
          result.toOption.map (fun span => { topicID := span.read input.bytes }) ∧
        (∀ span, result = .ok span → view (updatedOutput input W) input.bytes = span.read input.bytes) ∧
        Ret 0 (Eq ((resultContext input.context (compute input.context input.bytes)).At input.address) ⋆
          dataFrame input S' (updatedOutput input W) R) ra s t ∧
        t.regs.rax.toBitVec = BitVec.ofNat 64 (code (compute input.context input.bytes))) :=
  @Libp2pAsm.X64.Woof.TopicSubscription.end_to_end

-- AUDIT TYPE: resultContext_preserved
example : ∀ (C : List UInt8) (result : Except Nat Span) (hC : C.length = 256)
    (j : Nat) (h10 : j ≠ 10) (h11 : j ≠ 11) (h12 : j ≠ 12),
    qwordAt (resultContext C result) j = qwordAt C j :=
  @Libp2pAsm.X64.Woof.TopicSubscription.resultContext_preserved

end Libp2pAsm.X64.Woof.TopicSubscription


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

#print axioms Libp2pAsm.X64.Woof.TopicSubscription.Nonvacuity.concrete
