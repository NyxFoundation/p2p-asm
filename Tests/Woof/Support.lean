import CodecAsm.Asm.Snappy
import CodecAsm.Asm.Crypto.Sha2
import CodecAsm.Rv64.Execution
import CodecAsm.Rv64.State

/-! WOOF probe support: six regions at `(i+1) * 0x400000`, leaving room
for guarded 1 MiB proofs. r0 is workspace, r1 input, r2 output, r3 stack,
r4 read-only descriptors/constants, and r5 the native register dump. -/

namespace Tests.Woof.Support

open CodecAsm.Asm.Crypto.Sha2
open CodecAsm.Rv64

structure Case where
  start : State

/-- Load `case-0` from the case directory. -/
def loadCase (dir : System.FilePath) : IO Case := do
  let before ← IO.FS.readBinFile (dir / "case-0" / "before.bin")
  let sizes ← IO.FS.readBinFile (dir / "case-0" / "sizes.bin")
  let readWord (bytes : Array UInt8) (off : Nat) : Word :=
    (List.range 8).foldl (fun w i =>
      w ||| (BitVec.ofNat 64 bytes[off + i]!.toNat <<< (8 * i))) 0
  let mut regions : Array Region := #[]
  let mut offset := 256
  for i in List.range 6 do
    let size := (readWord sizes.data (8 * i)).toNat
    let writable := i == 0 || i == 2 || i == 3 || i == 5
    regions := regions.push ⟨BitVec.ofNat 64 ((i+1) * 0x400000),
      (before.extract offset (offset + size)).data, writable⟩
    offset := offset + size
  unless offset == before.size do
    throw (IO.userError "consume the complete case snapshot")
  let start : State := { pc := 0x10000, regs := Vector.ofFn (fun i => readWord before.data (i.val * 8)), memory := ⟨regions⟩ }
  return ⟨start⟩

def wordBytes (w : Word) : Array UInt8 :=
  ((List.range 8).map (fun i => ((w >>> (8 * i) : Word).toNat % 256).toUInt8)).toArray

/-- The 32-register dump followed by the region payloads: the after-state
wire form that the QEMU driver compares against the expected bytes. -/
def snapshot (s : State) : ByteArray :=
  let regs : Array UInt8 := (List.finRange 32).foldl (fun out (i : Fin 32) =>
    out ++ wordBytes (if i.val == 0 then (0 : Word) else s.regs[i])) #[]
  let regions : Array UInt8 := s.memory.regions.foldl (fun a r => a ++ r.bytes) #[]
  ⟨regs ++ regions⟩

end Tests.Woof.Support
