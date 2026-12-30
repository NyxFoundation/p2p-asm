module

import Libp2pAsm.X64.Varint.Encode.Program
import Kraken.X64.PrintATT

open Libp2pAsm.X64.Varint.Encode

public def main : IO Unit := do
  let output ← IO.getStdout
  output.putStr (String.intercalate "\n"
    [".text", s!".globl {symbol}", s!".type {symbol}, @function",
     Kraken.X64.toATT program, s!".size {symbol}, .-{symbol}",
     ".section .note.GNU-stack,\"\",@progbits"] ++ "\n")
