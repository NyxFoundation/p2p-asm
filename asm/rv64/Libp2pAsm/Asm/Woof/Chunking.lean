import Libp2pAsm.Asm.Woof.Common

namespace Libp2pAsm.Asm.Woof
open CodecAsm.Rv64 CodecAsm.Asm CodecAsm.Asm.Crypto.Util
open CodecAsm.Asm.Crypto.Link
open Libp2pAsm.Asm.Waggle (leaveResults)

/-- a0=proof, a1=length, a2=64 LE64 offset/length pairs, a3=capacity.
Result a0=status, a1=64, a2=ceil(length/64). 112-byte stack, 1024-byte
output, 8-aligned output. Empty trailing chunks borrow the end of input. -/
def computeProofChunks : Except String SAsm.Stmt :=
  program (.seq [
    .asm (sequence [constant .x7 1048576, reject (.ltu .x7 .x11) 1,
      capacity .x13 1024, block [.ADDI .x30 .x0 0], constant .x29 1024,
      checkRange .x10 .x11, checkRange .x12 .x29,
      block [.ANDI .x5 .x12 7], invalid (.ne .x5 .x0), checkStack 112,
      checkDisjoint .x10 .x11 .x12 .x29, checkDisjoint .x10 .x11 .x28 .x31,
      checkDisjoint .x12 .x29 .x28 .x31, reject (.ne .x30 .x0) 4, enter,
      block [.ADDI .x8 .x12 0, .ADDI .x9 .x11 0, .ADDI .x18 .x0 0,
        .ADDI .x19 .x11 63, .SRLI .x19 .x19 6, .ADDI .x20 .x0 64]]),
    .loop (.ne .x20 .x0) (.asm (sequence [
      block [.SUB .x21 .x9 .x18],
      .ite (.ltu .x19 .x21) (block [.ADDI .x21 .x19 0]) empty,
      block [.SD .x8 .x18 0, .SD .x8 .x21 8, .ADD .x18 .x18 .x21,
        .ADDI .x8 .x8 16, .ADDI .x20 .x20 (-1)]])),
    .asm (block [.ADDI .x10 .x0 0, .ADDI .x11 .x0 64, .ADDI .x12 .x19 0]),
    done]) [exitBody 0]

end Libp2pAsm.Asm.Woof
