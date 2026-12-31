import Libp2pAsm.Waggle.Objects

open Libp2pAsm.Waggle.Objects

private def parseBytes (line : String) : Except String (List UInt8) := do
  if line = "-" then return []
  (line.splitOn " ").mapM fun value => do
    let some n := value.toNat? | throw "invalid test byte"
    if n > 255 then throw "test byte out of range"
    return UInt8.ofNat n

private def spanWords : Option Span → List Nat
  | none => [18446744073709551615, 0]
  | some span => [span.offset, span.length]

private def resultWords (bytes : List UInt8) : List Nat :=
  match decode bytes with
  | .error error => [error.status, 0, 0]
  | .ok p =>
    let mask := (if p.metadata.isSome then 1 else 0) + (if p.pieces.isSome then 2 else 0)
    [0, mask, bytes.length] ++ spanWords (some p.objectID) ++ spanWords p.metadata ++ spanWords p.pieces

def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let .ok bytes := parseBytes line.trimAscii.toString
      | throw (IO.userError "invalid oracle input")
    output.putStrLn (String.intercalate " " ((resultWords bytes).map toString))
