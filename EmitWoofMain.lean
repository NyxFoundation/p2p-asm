module

import Libp2pAsm.X64.Woof.ProofChunks.Program
import Libp2pAsm.X64.Woof.TopicSubscription.Program
import Libp2pAsm.X64.Woof.TopicEncoding.Program
import Libp2pAsm.X64.Woof.ObjectDecoding.Program
import Libp2pAsm.X64.Woof.ObjectEncoding.Program
import Kraken.X64.PrintATT

open Libp2pAsm.X64.Woof

/-- One registry drives emission, artifact membership, and final-theorem audit cases. -/
structure Entry where
  command : String
  unit : String
  symbol : String
  program : Program

def entries : List Entry :=
  [⟨"computeProofChunks", "ProofChunks", ProofChunks.symbol, ProofChunks.program⟩,
   ⟨"decodeTopicSubscription", "TopicSubscription", TopicSubscription.symbol, TopicSubscription.program⟩,
   ⟨"encodeTopicSubscription", "TopicEncoding", TopicEncoding.symbol, TopicEncoding.program⟩,
   ⟨"decodeObjectPieces", "ObjectDecoding", ObjectDecoding.symbol, ObjectDecoding.program⟩,
   ⟨"encodeObjectPieces", "ObjectEncoding", ObjectEncoding.symbol, ObjectEncoding.program⟩]

/-- ELF metadata only; every instruction comes from the shared Program value. -/
def assembly (symbol : String) (program : Program) : String :=
  String.intercalate "\n"
    [".text", s!".globl {symbol}", s!".type {symbol}, @function",
     Kraken.X64.toATT program, s!".size {symbol}, .-{symbol}",
     ".section .note.GNU-stack,\"\",@progbits"] ++ "\n"

public def main (args : List String) : IO UInt32 := do
  if args = ["--list"] then
    for entry in entries do
      (← IO.getStdout).putStrLn s!"{entry.command}\t{entry.unit}\t{entry.symbol}"
    return 0
  let [command] := args | do
    (← IO.getStderr).putStrLn "usage: emit-woof --list | <listed command>"
    return 2
  let some entry := entries.find? (·.command == command) | do
    (← IO.getStderr).putStrLn "unknown entry point; use emit-woof --list"
    return 2
  (← IO.getStdout).putStr (assembly entry.symbol entry.program)
  return 0
