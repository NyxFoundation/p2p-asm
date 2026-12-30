import Libp2pAsm.X64.Varint.Encode.Spec

def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let some value := line.trimAscii.toString.toNat?
      | throw (IO.userError "invalid test value")
    if value ≥ 2 ^ 64 then throw (IO.userError "test value exceeds u64")
    let .ok bytes := Libp2pAsm.X64.Varint.Encode.encode (.ofNat 64 value)
      | throw (IO.userError "total encoder rejected a u64")
    output.putStrLn (String.intercalate " " (bytes.map (fun b => toString b.toNat)))
