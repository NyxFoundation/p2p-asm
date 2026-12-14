import CodecAsm.Asm.Crypto.Link
import CryptoAsm.Asm.Crypto.Curve25519.Common

namespace Libp2pAsm.Asm.Waggle
open CodecAsm.Rv64 CodecAsm.Asm CodecAsm.Asm.Crypto.Util
open CodecAsm.Asm.Crypto.Link
open CryptoAsm.Asm.Crypto.Curve25519 (disjoint stackCheck)

/-- A descriptor is seven LE64 words: present mask, then three offset/length
pairs. Offsets borrow the input bytes; bit 0 is the required field. -/
def descriptorSize : Nat := 56

def leaveResults : SAsm.Stmt := sequence [block <|
  (saved.zipIdx.flatMap fun (r, i) =>
    [.LD r .x2 (imm (8*i)), .SD .x2 .x0 (imm (8*i))]) ++
  [.SD .x2 .x0 104, .ADDI .x2 .x2 112] ++
  ((Crypto.Sha2.cleared.filter (fun r => ![.x10, .x11, .x12].contains r)).map
    fun r => .ADDI r .x0 0), .ret]

def exitBody (scratch : Bool) : Part := .seq [
  if scratch then .asm (sequence [
    block [.ADDI .x7 .x0 64], wipe .x2 .x7, block [.ADDI .x2 .x2 64]])
  else .asm empty,
  .asm leaveResults]

/-- Callee 1 is a shared tail exit: it restores the root frame's return
address, rather than returning to the internal-call continuation. -/
def cleanup : Part := .call 1

def failed : Part := .seq [
  .asm (block [.ADDI .x11 .x0 0, .ADDI .x12 .x0 0]), cleanup]

def errorOwned (status : Nat) : Part := .seq [
  .asm (block [.ADDI .x10 .x0 (imm status)]), failed]

def rejectOwned (condition : SAsm.Cond) (status : Nat) : Part :=
  .ite condition (errorOwned status) (.asm empty)

def descriptorCheck (ptr len : Reg) : SAsm.Stmt := sequence [
  capacity len descriptorSize,
  block [.ADDI .x29 .x0 (imm descriptorSize)], range ptr .x29,
  block [.ANDI .x5 ptr 7], reject (.ne .x5 .x0) 4]

def stackDisjoint (ptr len : Reg) (depth : Nat) : SAsm.Stmt := sequence [
  stackCheck depth, block [.ADDI .x28 .x2 (BitVec.ofInt 12 (-Int.ofNat depth)),
    .ADDI .x31 .x0 (imm depth)], disjoint ptr len .x28 .x31]

end Libp2pAsm.Asm.Waggle
