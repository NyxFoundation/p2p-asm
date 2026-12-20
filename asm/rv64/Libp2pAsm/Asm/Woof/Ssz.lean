import Libp2pAsm.Asm.Woof.Fields

/-! WOOF SSZ borrowed-span leaves. Decode a0=input, a1=length, a2=descriptor,
a3=capacity. Encode additionally a4=output, a5=capacity. Descriptor: LE64
header-present (only AggregatePiece), then nine offset/length pairs. The
schema defines the used slots. Every unused pair must be zero.
Result a0=status, a1=consumed/written, a2=152 for decode and 0 for encode.
Status 1 length/span, 2 value/mask, 3 SSZ offset, 4 geometry, 5 capacity.
Output is unchanged on failure. Decoder owns 272 stack bytes, encoder 112.
Descriptor is 8-aligned, sp 16-aligned. Buffers and stack are mapped and
disjoint as documented; callees preserve ra/sp/gp/tp and saved registers,
clear other registers, and wipe their entire stack frames. -/
namespace Libp2pAsm.Asm.Woof
open CodecAsm.Rv64 CodecAsm.Asm CodecAsm.Asm.Crypto.Util
open CodecAsm.Asm.Crypto.Link

private def selectPiece : Part := .seq [
  .asm (constant .x5 8), guard (.ltu .x9 .x5) 1,
  .asm (block [.ADDI .x24 .x8 4]), .asm (readWord .x27 .x24),
  .asm (constant .x5 8), guard (.ltu .x27 .x5) 3,
  guard (.ltu .x9 .x27) 3,
  .asm (block [.SLTU .x22 .x5 .x27])]

private def decodeBody (segments : List Segment) : Part := .seq [
  .seq (segments.map fun s => match s with
    | .field f => decodeField f
    | .offset n => decodeWord (some n)
    | .split => decodeWord none),
  -- A trailing variable field consumes the remainder by construction.
  match segments.getLast? with
  | some (.field f) => if f.variableSize then .asm empty else guard (.ne .x21 .x9) 1
  | _ => guard (.ne .x21 .x9) 1,
  .asm (sequence [block [.SD .x18 .x22 0], constant .x25 descriptorSize,
    copy .x19 .x18 .x25,
    block [.ADDI .x10 .x0 0, .ADDI .x11 .x9 0, .ADDI .x12 .x0 152]]),
  done]

def decodeSsz (kind : String) : Except String SAsm.Stmt := do
  let plain ← layout kind false
  let headed ← layout kind true
  let body := if kind == "piece" then .seq [selectPiece,
    .ite (.ne .x22 .x0) (decodeBody headed) (decodeBody plain)] else decodeBody plain
  program (.seq [.asm (setup false), body]) [exitBody 160]

private def emitSegment : Segment → Part
  | .field f => .asm (sequence [loadField f.slot,
      block [.ADD .x26 .x19 .x21], copy .x26 .x24 .x25,
      block [.ADD .x21 .x21 .x25]])
  | .offset n => .asm (sequence [constant .x5 n,
      block [.ADD .x26 .x19 .x21], writeWord .x5 .x26,
      block [.ADDI .x21 .x21 4]])
  | .split => .asm (sequence [
      .ite (.eq .x22 .x0) (constant .x5 8)
        (sequence [constant .x5 (8 + 4 + 4 + Libp2pAsm.Woof.XMSS_SIGNATURE_SIZE + 44 + 134),
          block [.LD .x7 .x18 96, .ADD .x5 .x5 .x7]]),
      block [.ADD .x26 .x19 .x21], writeWord .x5 .x26,
      block [.ADDI .x21 .x21 4]])

private def encodeBody (segments : List Segment) : Part := .seq [
  unusedFields segments,
  .seq (segments.map fun s => match s with
    | .field f => measureField f
    | _ => .asm (block [.ADDI .x21 .x21 4])),
  guard (.ltu .x20 .x21) 5,
  .asm (block [.ADDI .x21 .x0 0]),
  .seq (segments.map emitSegment),
  .asm (block [.ADDI .x10 .x0 0, .ADDI .x11 .x21 0, .ADDI .x12 .x0 0]), done]

def encodeSsz (kind : String) : Except String SAsm.Stmt := do
  let plain ← layout kind false
  let headed ← layout kind true
  let body := if kind == "piece" then .seq [
      .asm (constant .x5 1), guard (.ltu .x5 .x22) 2,
      .ite (.ne .x22 .x0) (encodeBody headed) (encodeBody plain)]
    else .seq [guard (.ne .x22 .x0) 2, encodeBody plain]
  program (.seq [.asm (setup true), body]) [exitBody 0]

end Libp2pAsm.Asm.Woof
