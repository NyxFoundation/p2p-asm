import Lean
import Libp2pAsm.Asm.Woof.Ssz
import Libp2pAsm.Asm.Woof.Chunking
import Libp2pAsm.Asm.Woof.Verify
import CodecAsm.Codegen.Assembly
import Tests.Woof.Support

namespace Tests.Woof
open CodecAsm.Rv64
open LeanAsm.Rv64 (Image)
open Tests.Woof.Support (loadCase snapshot)

private def routine (name : String) : Except String SAsm.Stmt :=
  if name == "chunks" then Libp2pAsm.Asm.Woof.computeProofChunks
  else if name == "root" then Libp2pAsm.Asm.Woof.computeProofChunksRoot
  else if name == "verify" then Libp2pAsm.Asm.Woof.verifyProofChunkInclusion
  else if name.startsWith "decode-" then Libp2pAsm.Asm.Woof.decodeSsz (name.drop 7 |>.toString)
  else if name.startsWith "encode-" then Libp2pAsm.Asm.Woof.encodeSsz (name.drop 7 |>.toString)
  else .error "unknown WOOF routine"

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
  loop 200000000 0 initial (Array.replicate image.code.size false)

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

end Tests.Woof

def main (args : List String) : IO Unit := do
  match args with
  | [kind, dir] => Tests.Woof.probe kind dir
  | _ => throw (IO.userError "usage: woof-wire-probe routine directory")
