import Libp2pAsm.X64.Woof.TopicEncoding.Nonvacuity
import Libp2pAsm.X64.Woof.TopicEncoding.Refinement
-- These separately pinned expected types are part of the audit contract.
-- Keep the full binders and pre/postconditions here; do not infer the type from
-- the theorem under audit or regenerate this block during CI.
namespace Libp2pAsm.X64.Woof.TopicEncoding
open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV Std.ExtHashMap
set_option linter.unusedVariables false

-- AUDIT TYPE: encodeTopicSubscription_spec
example : ∀ [Kraken.WellFormedLayout program] (C B W : List UInt8) (p : BitVec 64) (ra : Int64)
    (R : Mem 64 → Prop) (hC : C.length = 256)
    (hvalid : status C = 0 → B.length = (qwordAt C 11).toNat ∧ W.length = encodedSize B.length),
    (Kraken.Program.toExecutable program).ProcSpec ((Kraken.Program.toExecutable program).addrOf 0) ra
      (fun s => SysV.Call 0 (Eq (C.At p) ⋆ dataFrame C B W R) ra s ∧ s.regs.rdi.toBitVec = p)
      (fun s t => SysV.Ret 0 (Eq ((resultContext C).At p) ⋆
        dataFrame C B (Libp2pAsm.Waggle.encodeTopicSubscription ⟨B⟩) R) ra s t ∧
        t.regs.rax.toBitVec = BitVec.ofNat 64 (status C)) :=
  @Libp2pAsm.X64.Woof.TopicEncoding.encodeTopicSubscription_spec

-- AUDIT TYPE: end_to_end
example : ∀ [Kraken.WellFormedLayout program] (C B W : List UInt8)
    (p : BitVec 64) (ra : Int64) (R : Mem 64 → Prop)
    (hC : C.length = 256) (hB : B.length = (qwordAt C 11).toNat)
    (hW : W.length = encodedSize B.length) (hz : status C = 0),
    (Kraken.Program.toExecutable program).ProcSpec
      ((Kraken.Program.toExecutable program).addrOf 0) ra
      (fun s => Call 0 (Eq (C.At p) ⋆
        (Eq (B.At (qwordAt C 10)) ⋆ (Eq (W.At (qwordAt C 12)) ⋆ R))) ra s ∧
        s.regs.rdi.toBitVec = p)
      (fun s t => ∃ O,
        encode B = .ok O ∧ O = Libp2pAsm.Waggle.encodeTopicSubscription ⟨B⟩ ∧
        Libp2pAsm.Waggle.decodeTopicSubscription O = some ⟨B⟩ ∧
        Ret 0 (Eq ((resultContext C).At p) ⋆
          (Eq (B.At (qwordAt C 10)) ⋆ (Eq (O.At (qwordAt C 12)) ⋆ R))) ra s t ∧
        t.regs.rax.toBitVec = 0#64) :=
  @Libp2pAsm.X64.Woof.TopicEncoding.end_to_end

-- AUDIT TYPE: resultContext_preserved
example : ∀ (C : List UInt8) (hC : C.length = 256)
    (j : Nat) (h10 : j ≠ 10) (h11 : j ≠ 11) (h12 : j ≠ 12),
    qwordAt (resultContext C) j = qwordAt C j :=
  @Libp2pAsm.X64.Woof.TopicEncoding.resultContext_preserved

end Libp2pAsm.X64.Woof.TopicEncoding


open Lean in
run_cmd do
  let allowed := [`propext, `Quot.sound, `Classical.choice]
  let env ← getEnv
  let mut audited : Nat := 0
  for (name, info) in env.constants.toList do
    let userName := (privateToUserName? name).getD name
    if (`Libp2pAsm.X64).isPrefixOf userName || (`Libp2pAsm.Waggle).isPrefixOf userName then
      if let .axiomInfo _ := info then
        throwError "New x86-64 axiom declaration: {name}"
      for dependency in ← collectAxioms name do
        unless allowed.contains dependency do
          throwError "Unexpected axiom in {name}: {dependency}"
      audited := audited + 1
  if audited = 0 then
    throwError "No topic encoding declarations were audited"
  logInfo m!"Audited {audited} x86-64 and Waggle declarations (including private declarations and definitions)"

#print axioms Libp2pAsm.X64.Woof.TopicEncoding.varint_exec
#print axioms Libp2pAsm.X64.Woof.TopicEncoding.copy_exec
#print axioms Libp2pAsm.X64.Woof.TopicEncoding.encodeTopicSubscription_spec
#print axioms Libp2pAsm.X64.Woof.TopicEncoding.resultContext_preserved
#print axioms Libp2pAsm.X64.Woof.TopicEncoding.end_to_end

#print axioms Libp2pAsm.X64.Woof.TopicEncoding.Nonvacuity.concrete
