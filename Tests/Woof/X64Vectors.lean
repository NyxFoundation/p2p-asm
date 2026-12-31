import Libp2pAsm.X64.Woof.ProofChunks.Executable

open Libp2pAsm.X64.Woof.ProofChunks

def lengths : List Nat :=
  [0, 1, 63, 64, 65, 1048575, 1048576] ++
    (List.range 5000).map (fun i => ((i + 8529) * 48271) % 1048577)

def main : IO Unit := do
  let out ← IO.getStdout
  for n in lengths do
    let fields := (layout n).flatMap (fun s => [toString s.offset, toString s.length])
    out.putStrLn (String.intercalate " " (toString n :: fields))
