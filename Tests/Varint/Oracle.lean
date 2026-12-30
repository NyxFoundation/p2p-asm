import CodecAsm.Spec.Codec.ProtobufVarint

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
    match CodecAsm.Spec.Codec.ProtobufVarint.decode bytes with
    | .ok r => output.putStrLn s!"0 {r.value} {r.consumed}"
    | .error _ => output.putStrLn "1 0 0"
