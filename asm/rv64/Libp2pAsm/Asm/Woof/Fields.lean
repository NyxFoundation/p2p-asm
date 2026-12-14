import Libp2pAsm.Asm.Woof.Schema

namespace Libp2pAsm.Asm.Woof
open CodecAsm.Rv64 CodecAsm.Asm CodecAsm.Asm.Crypto.Util
open CodecAsm.Asm.Crypto.Link

/-- Current field: s8=absolute input pointer; s9=length. -/
def validateField (f : Field) (checkLength : Bool := true) : Part := .seq [
  if checkLength then .seq [
    if f.minimum == 0 then .asm empty else .seq [
      .asm (constant .x5 f.minimum), guard (.ltu .x25 .x5) 1],
    .asm (constant .x5 f.maximum), guard (.ltu .x5 .x25) 1] else .asm empty,
  if f.check == 1 then .seq [
    .asm (block [.ADD .x5 .x24 .x25, .LBU .x6 .x5 (-1)]),
    guard (.eq .x6 .x0) 2,
    .asm (constant .x5 4097),
    .ite (.eq .x25 .x5) (.seq [
      .asm (constant .x5 1), guard (.ne .x6 .x5) 2]) (.asm empty)]
  else if f.check == 2 then .seq [
    .asm (block [.LBU .x6 .x24 0]), .asm (constant .x5 64),
    guard (.geu .x6 .x5) 2]
  else .asm empty]

def loadField (slot : Nat) : SAsm.Stmt := block [
  .LD .x23 .x18 (imm (8+16*slot)), .LD .x25 .x18 (imm (16+16*slot)),
  .ADD .x24 .x8 .x23]

def measureField (f : Field) : Part := .seq [
  .asm (loadField f.slot), guard (.ltu .x9 .x23) 1,
  .asm (block [.SUB .x5 .x9 .x23]), guard (.ltu .x5 .x25) 1,
  validateField f, .asm (block [.ADD .x21 .x21 .x25])]

def unusedFields (segments : List Segment) : Part :=
  let used := segments.filterMap fun s => match s with | .field f => some f.slot | _ => none
  .seq ((List.range 9).filterMap fun i =>
    if used.contains i then none else some (.seq [
      .asm (loadField i), .asm (block [.OR .x5 .x23 .x25]),
      guard (.ne .x5 .x0) 2]))

def decodeField (f : Field) : Part := .seq [
  if f.variableSize then .seq [
    if f.headerLimit then guard (.ltu .x27 .x21) 1 else .asm empty,
    .asm (block [.SUB .x25 (if f.headerLimit then .x27 else .x9) .x21])]
  else .asm (constant .x25 f.maximum),
  -- A variable span ends at input length or the already-bounded header end.
  if f.variableSize then .asm empty else .seq [
    .asm (block [.SUB .x5 .x9 .x21]), guard (.ltu .x5 .x25) 1],
  .asm (block [.ADD .x24 .x8 .x21]), validateField f f.variableSize,
  .asm (block [.SD .x18 .x21 (imm (8+16*f.slot)),
    .SD .x18 .x25 (imm (16+16*f.slot)), .ADD .x21 .x21 .x25])]

def decodeWord (value : Option Nat) : Part := .seq [
  .asm (block [.SUB .x5 .x9 .x21]), .asm (constant .x7 4),
  guard (.ltu .x5 .x7) 1,
  .asm (block [.ADD .x24 .x8 .x21]), .asm (readWord .x5 .x24),
  match value with
  | some n => .seq [.asm (constant .x7 n), guard (.ne .x5 .x7) 3]
  | none => guard (.ne .x5 .x27) 3,
  .asm (block [.ADDI .x21 .x21 4])]

end Libp2pAsm.Asm.Woof
