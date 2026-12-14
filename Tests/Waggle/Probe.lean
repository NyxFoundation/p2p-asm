import Lean
import Libp2pAsm.Asm.Waggle.Wire
import CodecAsm.Codegen.Assembly
import CodecAsm.Tests.Snappy.Support

namespace Tests.Waggle
open CodecAsm.Rv64
open LeanAsm.Rv64 (Image)
open CodecAsm.Tests.Snappy (loadCase snapshot)

private def routine : String → Except String SAsm.Stmt
  | "decode-topic" => Libp2pAsm.Asm.Waggle.decodeTopicSubscription
  | "decode-pieces" => Libp2pAsm.Asm.Waggle.decodeObjectPieces
  | "encode-topic" => Libp2pAsm.Asm.Waggle.encodeTopicSubscription
  | "encode-pieces" => Libp2pAsm.Asm.Waggle.encodeObjectPieces
  | _ => .error "unknown Waggle routine"

private def execute (image : Image) (initial : State) : IO (State × Nat × Array Nat) := do
  unless image.valid initial.memory do throw (IO.userError "invalid program image")
  let rec loop (fuel steps : Nat) (state : State) (visited : Array Bool) :
      IO (State × Nat × Array Nat) := do
    if state.pc == 0x80000 then
      return (state, steps, (List.range visited.size).filterMap
        (fun i => if visited[i]! then some i else none) |>.toArray)
    match fuel with
    | 0 => throw (IO.userError "execution budget exhausted")
    | fuel + 1 =>
      let index := (state.pc.toNat - image.base.toNat) / 4
      let .ok next := step image state | throw (IO.userError "model trapped")
      loop fuel (steps + 1) next (visited.set! index true)
  loop 10000000 0 initial (Array.replicate image.code.size false)

def probe (kind : String) (dir : System.FilePath) : IO Unit := do
  let c ← loadCase dir
  let .ok stmt := routine kind | throw (IO.userError "routine linking failed")
  let .ok lowered := stmt.lower | throw (IO.userError "routine lowering failed")
  let .ok bytes := encodeProgram lowered | throw (IO.userError "encoding failed")
  IO.FS.writeFile (dir / "protocol.S") (CodecAsm.Codegen.assembly lowered)
  IO.FS.writeBinFile (dir / "encoded.bin") bytes
  let (state, steps, visited) ← execute { base := 0x10000, code := lowered } c.start
  IO.FS.writeBinFile (dir / "case-0/after.bin") (snapshot state)
  IO.FS.writeFile (dir / "case-0/steps.txt") s!"{steps}\n"
  let coverage := Lean.Json.mkObj [
    ("instructions", Lean.toJson lowered.size), ("visited", Lean.toJson visited)]
  IO.FS.writeFile (dir / "case-0/coverage.json") coverage.compress

end Tests.Waggle

def main (args : List String) : IO Unit := do
  match args with
  | [kind, dir] => Tests.Waggle.probe kind dir
  | _ => throw (IO.userError "usage: waggle-wire-probe routine directory")
