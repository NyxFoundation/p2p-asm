module

import Libp2pAsm.X64.Woof.ProofChunks.Program
import Kraken.X64.PrintATT

open Libp2pAsm.X64.Woof.ProofChunks

/-- ELF metadata only; every instruction comes from the shared Program value. -/
def assembly : String :=
  String.intercalate "\n"
    [".text", s!".globl {symbol}", s!".type {symbol}, @function",
     Kraken.X64.toATT program, s!".size {symbol}, .-{symbol}",
     ".section .note.GNU-stack,\"\",@progbits"] ++ "\n"

public def main (args : List String) : IO UInt32 := do
  if args != ["computeProofChunks"] then
    (← IO.getStderr).putStrLn "usage: emit-woof computeProofChunks"
    return 2
  (← IO.getStdout).putStr assembly
  return 0
