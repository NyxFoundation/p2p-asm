import Libp2pAsm.X64.Woof.TopicEncoding.Executable

open Libp2pAsm.X64.Woof.TopicEncoding

private def parseBytes (line : String) : Except String (List UInt8) := do
  if line = "-" then return []
  (line.splitOn " ").mapM fun value => do
    let some n := value.toNat? | throw "invalid test byte"
    if n > 255 then throw "test byte out of range"
    return UInt8.ofNat n

def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let .ok bytes := parseBytes line.trimAscii.toString
      | throw (IO.userError "invalid oracle input")
    match encode bytes with
    | .ok wire => output.putStrLn ("0 " ++ String.intercalate " " (wire.map (toString ·.toNat)))
    | .error status => output.putStrLn s!"{status}"
