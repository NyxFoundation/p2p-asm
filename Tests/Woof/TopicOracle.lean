import Libp2pAsm.Waggle.Subscription

open Libp2pAsm.Waggle.Subscription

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
    match decode bytes with
    | .ok span => output.putStrLn s!"0 {span.offset} {span.length}"
    | .error error => output.putStrLn s!"{error.status} 0 0"
