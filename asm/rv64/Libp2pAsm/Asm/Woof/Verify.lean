import Libp2pAsm.Asm.Woof.Hash

namespace Libp2pAsm.Asm.Woof
open CodecAsm.Rv64 CodecAsm.Asm CodecAsm.Asm.Crypto.Util
open CodecAsm.Asm.Crypto.Link
open CryptoAsm.Asm.Crypto.Curve25519 (ptr)

private def verifySetup : SAsm.Stmt := sequence [
  constant .x7 197, reject (.ltu .x11 .x7) 1,
  constant .x7 16581, reject (.ltu .x7 .x11) 1,
  capacity .x13 32, capacity .x15 hashWorkspaceSize, capacity .x17 512,
  hashGeometry, enter,
  block [.ADDI .x8 .x10 0, .ADDI .x9 .x11 0, .ADDI .x18 .x12 0,
    .ADDI .x19 .x14 0, .ADDI .x20 .x16 0, .LBU .x21 .x10 0,
    .ADDI .x22 .x0 6, .ADDI .x23 .x10 5]]

private def chunkDigest : Part := .seq [
  .asm (constant .x5 64), guard (.geu .x21 .x5) 2,
  .asm (block [.ADDI .x24 .x8 1]), .asm (readWord .x5 .x24),
  .asm (constant .x7 197), guard (.ne .x5 .x7) 3,
  .asm (block [.ADDI .x10 .x8 197, .ADDI .x11 .x9 (-197),
    .ADDI .x12 .x19 0]), hashCall]

private def pair : SAsm.Stmt := sequence [
  block (ptr .x24 .x19 2048), constant .x25 32,
  block [.ANDI .x5 .x21 1],
  .ite (.eq .x5 .x0)
    (sequence [copy .x24 .x19 .x25, block [.ADDI .x24 .x24 32],
      copy .x24 .x23 .x25])
    (sequence [copy .x24 .x23 .x25, block [.ADDI .x24 .x24 32],
      copy .x24 .x19 .x25])]

private def ascend : Part := .loop (.ne .x22 .x0) (.seq [
  .asm pair, .asm (block (ptr .x10 .x19 2048 ++ [
    .ADDI .x11 .x0 64, .ADDI .x12 .x19 0])), hashCall,
  .asm (block [.SRLI .x21 .x21 1, .ADDI .x22 .x22 (-1),
    .ADDI .x23 .x23 32])])

private def compareRoot : SAsm.Stmt := sequence [
  block [.ADDI .x21 .x0 0, .ADDI .x22 .x0 32,
    .ADDI .x24 .x19 0, .ADDI .x25 .x18 0],
  .loop (.ne .x22 .x0) (block [
    .LBU .x5 .x24 0, .LBU .x6 .x25 0, .XOR .x5 .x5 .x6,
    .OR .x21 .x21 .x5, .ADDI .x24 .x24 1, .ADDI .x25 .x25 1,
    .ADDI .x22 .x22 (-1)]),
  constant .x7 hashWorkspaceSize, wipe .x19 .x7,
  block [.SLTIU .x11 .x21 1, .ADDI .x10 .x0 0, .ADDI .x12 .x0 0]]

/-- Same arguments as computeProofChunksRoot, except a0/a1 contain the SSZ
ProofChunk (index, offset, six sibling nodes, chunk); a2 points to the expected
read-only root. Returns status in a0 and validity in a1. Root mismatch is a
successful check with validity zero. Every valid/mismatched check wipes the
2816-byte workspace and 288-byte stack. Malformed SSZ touches only 112 stack
bytes, leaving workspace unchanged. Geometry failures touch no memory. -/
def verifyProofChunkInclusion : Except String SAsm.Stmt :=
  program (.seq [.asm verifySetup, chunkDigest, ascend, .asm compareRoot, done])
    [exitBody 0, .asm (CryptoAsm.Asm.Crypto.Whole.body .sha256)]

end Libp2pAsm.Asm.Woof
