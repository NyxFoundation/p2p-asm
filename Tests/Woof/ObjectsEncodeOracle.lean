import Libp2pAsm.X64.Woof.ObjectEncoding.Executable

open Libp2pAsm.X64.Woof.ObjectEncoding

private def parseBytes (line : String) : Except String (List UInt8) := do
  if line = "-" then return []
  (line.splitOn " ").mapM fun value => do
    let some n := value.toNat? | throw "invalid test byte"
    if n > 255 then throw "test byte out of range"
    return UInt8.ofNat n

private def parseOptional (line : String) : Except String (Option (List UInt8)) :=
  if line = "absent" then .ok none else (parseBytes line).map some

private def parseValue (line : String) : Except String Libp2pAsm.Waggle.ObjectPieces := do
  let [object, metadata, pieces] := line.splitOn " | " | throw "invalid field count"
  return ⟨← parseBytes object, ← parseOptional metadata, ← parseOptional pieces⟩

def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let .ok value := parseValue line.trimAscii.toString
      | throw (IO.userError "invalid oracle input")
    match encode value with
    | .ok wire => output.putStrLn ("0 " ++ String.intercalate " " (wire.map (toString ·.toNat)))
    | .error status => output.putStrLn s!"{status}"
