import CodecAsm.Rv64.Execution
import CodecAsm.Rv64.SAsm
import CodecAsm.Asm.Crypto.Quic.Common
import CodecAsm.Asm.Crypto.Util
import CodecAsm.Asm.Basic
import Libp2pAsm.Asm.Kernel.Common

namespace Libp2pAsm.Asm.Kernel

open _root_.CodecAsm.Asm _root_.CodecAsm.Asm.Crypto.Util
open _root_.CodecAsm.Rv64

/-- a0=generation -> a0=nonwrapping next, a1=permanent retirement bit.
This exact block is shared with registry release; it never emits a wrapped generation. -/
def generationCode : List CodecAsm.Rv64.Instr := [
  .ADDI .x5 .x0 (-1),.SLTU .x6 .x10 .x5,.ADD .x10 .x10 .x6,.XORI .x11 .x6 1]

def nextGeneration : SAsm.Stmt := seq [ins generationCode,
  ins ([.ADDI .x12 .x0 0] ++ clear),.ret]

end Libp2pAsm.Asm.Kernel
