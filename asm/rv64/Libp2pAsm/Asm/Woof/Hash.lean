import Libp2pAsm.Asm.Woof.Common
import CryptoAsm.Asm.Crypto.Whole

namespace Libp2pAsm.Asm.Woof
open CodecAsm.Rv64 CodecAsm.Asm CodecAsm.Asm.Crypto.Util
open CodecAsm.Asm.Crypto.Link
open CryptoAsm.Asm.Crypto.Curve25519 (ptr)

/-- Workspace has 2048 tree bytes, 64 digest/pair bytes, and 704 SHA bytes. -/
def hashWorkspaceSize : Nat := 2816

def hashGeometry : SAsm.Stmt := sequence [
  block [.ADDI .x30 .x0 0], constant .x29 hashWorkspaceSize,
  checkRange .x10 .x11, checkRange .x14 .x29, constant .x7 32,
  checkRange .x12 .x7, constant .x17 512, checkRange .x16 .x17,
  block [.OR .x5 .x14 .x16, .ANDI .x5 .x5 7], invalid (.ne .x5 .x0),
  checkStack 288, checkDisjoint .x10 .x11 .x28 .x31,
  checkDisjoint .x12 .x7 .x28 .x31, checkDisjoint .x14 .x29 .x28 .x31,
  checkDisjoint .x16 .x17 .x28 .x31, checkDisjoint .x10 .x11 .x12 .x7,
  checkDisjoint .x10 .x11 .x14 .x29, checkDisjoint .x12 .x7 .x14 .x29,
  checkDisjoint .x12 .x7 .x16 .x17, checkDisjoint .x14 .x29 .x16 .x17,
  reject (.ne .x30 .x0) 4]

private def hashSetup : SAsm.Stmt := sequence [
  constant .x7 1048576, reject (.ltu .x7 .x11) 1,
  capacity .x13 32, capacity .x15 hashWorkspaceSize, capacity .x17 512,
  hashGeometry, enter,
  block [.ADDI .x8 .x10 0, .ADDI .x9 .x11 0, .ADDI .x18 .x12 0,
    .ADDI .x19 .x14 0, .ADDI .x20 .x16 0,
    .ADDI .x21 .x11 63, .SRLI .x21 .x21 6,
    .ADDI .x22 .x0 0, .ADDI .x23 .x0 0, .ADDI .x24 .x0 64,
    .ADDI .x25 .x14 0]]

/-- Caller sets a0/a1/a2; all other SHA inputs derive from owned regions. -/
def hashCall : Part := .seq [
  .asm (block (ptr .x13 .x19 2112 ++ [
    .ADDI .x14 .x0 704, .ADDI .x15 .x20 0])), .call 1]

private def leaves : Part := .loop (.ltu .x22 .x24) (.seq [
  .asm (sequence [
    block [.ADD .x10 .x8 .x23, .SUB .x11 .x9 .x23],
    .ite (.ltu .x21 .x11) (block [.ADDI .x11 .x21 0]) empty,
    block [.ADD .x23 .x23 .x11, .ADDI .x12 .x25 0]]),
  hashCall, .asm (block [.ADDI .x25 .x25 32, .ADDI .x22 .x22 1])])

private def level : Part := .seq [
  .asm (block [.SRLI .x24 .x24 1, .ADDI .x22 .x0 0,
    .ADDI .x25 .x19 0, .ADDI .x26 .x19 0]),
  .loop (.ltu .x22 .x24) (.seq [
    .asm (block ([.ADDI .x10 .x26 0, .ADDI .x11 .x0 64] ++ ptr .x12 .x19 2048)),
    hashCall,
    .asm (sequence [block (ptr .x27 .x19 2048), constant .x7 32,
      copy .x25 .x27 .x7,
      block [.ADDI .x22 .x22 1, .ADDI .x25 .x25 32, .ADDI .x26 .x26 64]])])]

private def finishRoot : Part := .seq [
  .asm (sequence [constant .x7 32, copy .x18 .x19 .x7,
    constant .x7 hashWorkspaceSize, wipe .x19 .x7,
    block [.ADDI .x10 .x0 0, .ADDI .x11 .x0 32, .ADDI .x12 .x0 0]]), done]

/-- a0=proof, a1=length, a2=root, a3=root capacity, a4=workspace,
a5=workspace capacity, a6=SHA table, a7=table capacity. Returns status/32/0.
The immutable SHA table contains 64 zero-extended LE64 SHA-256 constants.
288 stack bytes. Errors leave all buffers unchanged; success wipes workspace.
The SHA body is linked from crypto-asm, not reimplemented. -/
def computeProofChunksRoot : Except String SAsm.Stmt :=
  program (.seq [.asm hashSetup, leaves,
    .asm (constant .x21 1), .loop (.ltu .x21 .x24) level, finishRoot])
    [exitBody 0, .asm (CryptoAsm.Asm.Crypto.Whole.body .sha256)]

end Libp2pAsm.Asm.Woof
