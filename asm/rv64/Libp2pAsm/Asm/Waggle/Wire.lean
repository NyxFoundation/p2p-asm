import Libp2pAsm.Asm.Waggle.Common
import CodecAsm.Asm.Codec.ProtobufVarint
import CodecAsm.Asm.Codec.UnsignedVarint

/-! Waggle protobuf leaf ABI. Decode: a0=input, a1=length, a2=descriptor,
a3=descriptor capacity; returns a0=status, a1=consumed, a2=56 on success.
Encode: a0=input, a1=length, a2=descriptor, a3=descriptor capacity,
a4=output, a5=capacity; returns a0=status, a1=written, a2=0.

Descriptors contain seven LE64 words: presence bits and three offset/length
pairs relative to input. TopicSubscription uses slot 0 (field 1); ObjectPieces
uses slots 0..2 (fields 2..4). Present empty fields differ from absent fields.
Decoding accepts any field order and non-minimal protobuf varints; the S-1
policy rejects unknown fields, duplicates and missing required fields.

Status 1 truncated/out-of-bounds span, 2 uint32 overflow, 4 invalid geometry,
5 capacity, 6 invalid field/type/mask, 7 missing required field, 8 duplicate.
Failure clears result counts and leaves output untouched. Descriptors must
be 8-aligned; sp is 16-aligned. Decode owns 176 stack bytes; encode owns 112.
Input and descriptor are readable; output and stack writable, disjoint from
read-only spans and code. The routines check ranges and overlap; mapping and
permissions are caller preconditions. Callee-saved registers, ra/sp/gp/tp are
preserved; remaining temporaries are cleared. New proofs are deferred. -/

namespace Libp2pAsm.Asm.Waggle
open CodecAsm.Rv64 CodecAsm.Asm CodecAsm.Asm.Crypto.Util
open CodecAsm.Asm.Crypto.Link
open CryptoAsm.Asm.Crypto.Curve25519 (disjoint)

private def decodeSetup : SAsm.Stmt := sequence [
  descriptorCheck .x12 .x13, range .x10 .x11,
  disjoint .x10 .x11 .x12 .x29,
  stackDisjoint .x10 .x11 176, stackDisjoint .x12 .x29 176,
  enter, block [.ADDI .x2 .x2 (-64), .ADDI .x8 .x10 0,
    .ADDI .x9 .x10 0, .ADDI .x18 .x11 0, .ADDI .x19 .x12 0,
    .ADDI .x20 .x11 0, .ADDI .x21 .x2 0, .ADDI .x22 .x0 0],
  block ((List.range 8).map fun i => .SD .x21 .x0 (imm (8*i)))]

private def varint : Part := .seq [
  .asm (block [.ADDI .x10 .x9 0, .ADDI .x11 .x18 0]), .call 0,
  .ite (.ne .x10 .x0) (failed) (.asm empty),
  .asm (block [.ADD .x9 .x9 .x12, .SUB .x18 .x18 .x12])]

private def tag (first count : Nat) : Part := .seq [varint,
  .asm (block [.SRLI .x5 .x11 32]), rejectOwned (.ne .x5 .x0) 6,
  .asm (block [.ANDI .x5 .x11 7, .ADDI .x6 .x0 2]),
  rejectOwned (.ne .x5 .x6) 6,
  .asm (block [.SRLI .x24 .x11 3, .ADDI .x5 .x0 (imm first),
    .ADDI .x6 .x0 (imm (first + count))]),
  rejectOwned (.ltu .x24 .x5) 6, rejectOwned (.geu .x24 .x6) 6,
  .asm (block [.SUB .x24 .x24 .x5, .ADDI .x23 .x0 1,
    .SLL .x23 .x23 .x24, .AND .x5 .x22 .x23]),
  rejectOwned (.ne .x5 .x0) 8]

private def field (first count : Nat) : Part := .seq [tag first count, varint,
  .asm (block [.SRLI .x5 .x11 32]), rejectOwned (.ne .x5 .x0) 2,
  rejectOwned (.ltu .x18 .x11) 1,
  .asm (block [.OR .x22 .x22 .x23, .SLLI .x7 .x24 4,
    .ADD .x7 .x21 .x7, .SUB .x5 .x9 .x8,
    .SD .x7 .x5 8, .SD .x7 .x11 16,
    .ADD .x9 .x9 .x11, .SUB .x18 .x18 .x11])]

private def decoded : Part := .seq [
  .asm (block [.ANDI .x5 .x22 1]), rejectOwned (.eq .x5 .x0) 7,
  .asm (block [.SD .x21 .x22 0, .ADDI .x25 .x0 56]),
  .asm (copy .x19 .x21 .x25),
  .asm (block [.ADDI .x10 .x0 0, .ADDI .x11 .x20 0, .ADDI .x12 .x0 56]),
  cleanup]

private def decoder (first count : Nat) : Except String SAsm.Stmt :=
  program (.seq [.asm decodeSetup, .loop (.ne .x18 .x0) (field first count), decoded])
    [.asm CodecAsm.Asm.Codec.ProtobufVarint.decode, exitBody true]

private def encodeSetup : SAsm.Stmt := sequence [
  descriptorCheck .x12 .x13, range .x10 .x11, range .x14 .x15,
  disjoint .x10 .x11 .x14 .x15, disjoint .x12 .x29 .x14 .x15,
  stackDisjoint .x10 .x11 112, stackDisjoint .x12 .x29 112,
  stackDisjoint .x14 .x15 112, enter,
  block [.ADDI .x8 .x10 0, .ADDI .x9 .x11 0,
    .ADDI .x18 .x12 0, .ADDI .x19 .x14 0, .ADDI .x20 .x15 0,
    .ADDI .x22 .x14 0, .LD .x23 .x12 0, .ADDI .x26 .x0 0]]

private def present (index : Nat) (body : Part) : Part := .seq [
  .asm (block [.ANDI .x5 .x23 (imm (2^index))]),
  .ite (.ne .x5 .x0) body (.asm empty)]

private def loadField (index : Nat) : SAsm.Stmt := block [
  .LD .x24 .x18 (imm (8 + 16*index)), .LD .x25 .x18 (imm (16 + 16*index))]

private def measure (index : Nat) : Part := present index (.seq [
  .asm (loadField index), .asm (block [.SRLI .x5 .x25 32]),
  rejectOwned (.ne .x5 .x0) 2, rejectOwned (.ltu .x9 .x24) 1,
  .asm (block [.SUB .x5 .x9 .x24]), rejectOwned (.ltu .x5 .x25) 1,
  .asm (sequence [block [.ADD .x26 .x26 .x25, .ADDI .x26 .x26 2,
      .ADDI .x28 .x25 0, .ADDI .x30 .x0 128],
    .loop (.geu .x28 .x30) (block [.ADDI .x26 .x26 1, .SRLI .x28 .x28 7])])])

private def emitField (first index : Nat) : Part := present index (.seq [
  .asm (loadField index),
  .asm (block [.ADDI .x5 .x0 (imm ((first + index)*8 + 2)),
    .SB .x22 .x5 0, .ADDI .x22 .x22 1,
    .ADDI .x10 .x25 0, .ADDI .x11 .x22 0, .SUB .x5 .x22 .x19,
    .SUB .x12 .x20 .x5]), .call 0,
  .ite (.ne .x10 .x0) (failed) (.asm empty),
  .asm (block [.ADD .x22 .x22 .x11, .ADD .x24 .x8 .x24]),
  .asm (copy .x22 .x24 .x25), .asm (block [.ADD .x22 .x22 .x25])])

private def encoder (first count : Nat) : Except String SAsm.Stmt :=
  program (.seq [
    .asm encodeSetup, .asm (block [.SRLI .x5 .x23 (BitVec.ofNat 6 count)]),
    rejectOwned (.ne .x5 .x0) 6,
    .asm (block [.ANDI .x5 .x23 1]), rejectOwned (.eq .x5 .x0) 7,
    .seq ((List.range count).map measure), rejectOwned (.ltu .x20 .x26) 5,
    .seq ((List.range count).map (emitField first)),
    .asm (block [.ADDI .x10 .x0 0, .SUB .x11 .x22 .x19, .ADDI .x12 .x0 0]),
    cleanup]) [.asm CodecAsm.Asm.Codec.UnsignedVarint.encode, exitBody false]

def decodeTopicSubscription := decoder 1 1
def decodeObjectPieces := decoder 2 3
def encodeTopicSubscription := encoder 1 1
def encodeObjectPieces := encoder 2 3

end Libp2pAsm.Asm.Waggle
