module

import Libp2pAsm.X64.Woof.ProofChunks.Program
import Libp2pAsm.X64.Woof.TopicSubscription.Program
import Libp2pAsm.X64.Woof.TopicEncoding.Program
import Libp2pAsm.X64.Woof.ObjectDecoding.Program
import Libp2pAsm.X64.Woof.ObjectEncoding.Program
import Kraken.X64.PrintATT

open Libp2pAsm.X64.Woof

/-- ELF metadata only; every instruction comes from the shared Program value. -/
def assembly (symbol : String) (program : Program) : String :=
  String.intercalate "\n"
    [".text", s!".globl {symbol}", s!".type {symbol}, @function",
     Kraken.X64.toATT program, s!".size {symbol}, .-{symbol}",
     ".section .note.GNU-stack,\"\",@progbits"] ++ "\n"

public def main (args : List String) : IO UInt32 := do
  let rendered := match args with
    | ["computeProofChunks"] => some (assembly ProofChunks.symbol ProofChunks.program)
    | ["decodeTopicSubscription"] => some (assembly TopicSubscription.symbol TopicSubscription.program)
    | ["encodeTopicSubscription"] => some (assembly TopicEncoding.symbol TopicEncoding.program)
    | ["decodeObjectPieces"] => some (assembly ObjectDecoding.symbol ObjectDecoding.program)
    | ["encodeObjectPieces"] => some (assembly ObjectEncoding.symbol ObjectEncoding.program)
    | _ => none
  let some output := rendered | do
    (← IO.getStderr).putStrLn "usage: emit-woof {computeProofChunks|decodeTopicSubscription|encodeTopicSubscription|decodeObjectPieces|encodeObjectPieces}"
    return 2
  (← IO.getStdout).putStr output
  return 0
