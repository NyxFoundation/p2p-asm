import Libp2pAsm.X64.Varint.Correctness
import Libp2pAsm.X64.Varint.Bounds
import Libp2pAsm.X64.Varint.Encode.Correctness
import Libp2pAsm.X64.Varint.Concrete
import Libp2pAsm.X64.Varint.Exports

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV Std.ExtHashMap
open Libp2pAsm.X64 Libp2pAsm.X64.Varint

set_option maxRecDepth 8192

-- State each published Program's complete contract independently. A theorem
-- with a new success/validity assumption cannot satisfy this type.
namespace Libp2pAsm.X64.Varint.Audit

def DecodeContract (P : Program) : Prop :=
  ∀ [WellFormedLayout P] (C B : List UInt8) (p : BitVec 64) (ra : Int64)
    (R : Mem 64 → Prop) (_hC : C.length = 256) (_hB : B.length = (qwordAt C 11).toNat),
    (Kraken.Program.toExecutable P).ProcSpec ((Kraken.Program.toExecutable P).addrOf 0) ra
      (fun s => SysV.Call 0 (Eq (C.At p) ⋆ (Eq (B.At (qwordAt C 10)) ⋆ R)) ra s ∧
        s.regs.rdi.toBitVec = p)
      (fun s t => SysV.Ret 0
        (Eq ((resultContext C B).At p) ⋆ (Eq (B.At (qwordAt C 10)) ⋆ R)) ra s t ∧
        t.regs.rax.toBitVec = .ofNat 64 (result B).1)

def EncodeContract (P : Program) : Prop :=
  ∀ [WellFormedLayout P]
    (C B : List UInt8) (p : BitVec 64) (ra : Int64)
    (R : Mem 64 → Prop) (_hC : C.length = 256) (_hB : B.length = 10),
    (Kraken.Program.toExecutable P).ProcSpec ((Kraken.Program.toExecutable P).addrOf 0) ra
      (fun s => SysV.Call 0 (Eq (C.At p) ⋆ (Eq (B.At (qwordAt C 11)) ⋆ R)) ra s ∧
        s.regs.rdi.toBitVec = p)
      (fun s t => ∃ bytes, Encode.encode (qwordAt C 10) = .ok bytes ∧
        0 < bytes.length ∧ bytes.length ≤ 10 ∧
        SysV.Ret 0 (Eq ((Encode.resultContext C bytes.length).At p) ⋆
          (Eq ((bytes ++ B.drop bytes.length).At (qwordAt C 11)) ⋆ R)) ra s t ∧
        t.regs.rax = 0)

structure CertifiedEntrypoint where
  entry : String × Program
  contract : Program → Prop
  checked : contract entry.2

def certifiedEntrypoints : List CertifiedEntrypoint :=
  [⟨(symbol, program), DecodeContract, @decodeVarint_spec⟩,
   ⟨(Encode.symbol, Encode.program), EncodeContract, @Encode.encodeVarint_spec⟩]

-- Every emitted name/program has exactly the independently typed certificate above.
example : Exports.entries = certifiedEntrypoints.map (·.entry) := rfl

end Libp2pAsm.X64.Varint.Audit

-- Constructed nonempty calls and layouts rule out vacuous shared preconditions.
section
open Concrete
local notation "decodeExe" => Kraken.Program.toExecutable program
local notation "encodeExe" => Kraken.Program.toExecutable Encode.program

example : Eventually (step1 decodeExe)
    (fun st => st.pc = 32768 ∧ st.data.regs.rax.toBitVec = 0#64)
    ⟨state decodeContext decodeInput [], (decodeExe).addrOf 0⟩ := by
  refine eventually_weaken _ _ _ _ ?_ ((decodeVarint_spec decodeContext decodeInput 16#64 32768
    (callerFrame decodeInput) (by decide) (by decide)) _ ⟨decode_call, state_argument _ _ _⟩)
  rintro st ⟨pc, _, status⟩
  exact ⟨pc, status.trans (by decide)⟩

example : Eventually (step1 encodeExe)
    (fun st => st.pc = 32768 ∧ st.data.regs.rax = 0)
    ⟨state encodeContext encodeBuffer [], (encodeExe).addrOf 0⟩ := by
  refine eventually_weaken _ _ _ _ ?_ ((Encode.encodeVarint_spec encodeContext encodeBuffer 16#64 32768
    (callerFrame encodeBuffer) (by decide) (by decide)) _ ⟨encode_call, state_argument _ _ _⟩)
  rintro st ⟨pc, bytes, _, _, _, _, status⟩
  exact ⟨pc, status⟩
end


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
