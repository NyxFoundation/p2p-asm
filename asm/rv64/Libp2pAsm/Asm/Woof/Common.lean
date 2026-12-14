import Libp2pAsm.Asm.Waggle.Common

namespace Libp2pAsm.Asm.Woof
open CodecAsm.Rv64 CodecAsm.Asm CodecAsm.Asm.Crypto.Util
open CodecAsm.Asm.Crypto.Link
open CryptoAsm.Asm.Crypto.Curve25519 (disjoint)
open Libp2pAsm.Asm.Waggle (stackDisjoint leaveResults)

/-- Nine borrowed spans and a header-present word, all LE64. -/
def descriptorSize : Nat := 152

def constant (r : Reg) (n : Nat) : SAsm.Stmt :=
  block (if n < 2048 then [.ADDI r .x0 (imm n)] else load r n)

def done : Part := .call 0

def fail (status : Nat) : Part := .seq [
  .asm (block [.ADDI .x10 .x0 (imm status), .ADDI .x11 .x0 0, .ADDI .x12 .x0 0]), done]

def guard (c : SAsm.Cond) (status : Nat) : Part :=
  .ite c (fail status) (.asm empty)

def exitBody (scratch : Nat) : Part := .asm (sequence [
  if scratch == 0 then empty else sequence [
    constant .x7 scratch, wipe .x2 .x7,
    block [.ADDI .x2 .x2 (imm scratch)]],
  leaveResults])

/-- Geometry checks accumulate a failure before any memory access. -/
def invalid (condition : SAsm.Cond) : SAsm.Stmt :=
  .ite condition (block [.ADDI .x30 .x0 4]) empty

def checkRange (ptr len : Reg) : SAsm.Stmt :=
  .ite (.ne len .x0) (sequence [
    block [.ADDI .x5 .x0 (-1), .SUB .x5 .x5 ptr, .ADDI .x6 len (-1)],
    invalid (.ltu .x5 .x6)]) empty

def checkDisjoint (a n b m : Reg) : SAsm.Stmt :=
  .ite (.eq n .x0) empty (.ite (.eq m .x0) empty (
    .ite (.ltu a b)
      (sequence [block [.SUB .x5 b a], invalid (.ltu .x5 n)])
      (sequence [block [.SUB .x5 a b], invalid (.ltu .x5 m)])))

def checkStack (depth : Nat) : SAsm.Stmt := sequence [
  constant .x31 depth, invalid (.ltu .x2 .x31),
  block [.ANDI .x5 .x2 15], invalid (.ne .x5 .x0),
  block [.SUB .x28 .x2 .x31]]

def geometry (encode : Bool) : SAsm.Stmt :=
  let depth := if encode then 112 else 272
  sequence [
    block [.ADDI .x30 .x0 0], constant .x29 descriptorSize,
    checkRange .x12 .x29, block [.ANDI .x5 .x12 7],
    invalid (.ne .x5 .x0), checkRange .x10 .x11,
    checkStack depth, checkDisjoint .x10 .x11 .x28 .x31,
    checkDisjoint .x12 .x29 .x28 .x31,
    if encode then sequence [checkRange .x14 .x15,
      checkDisjoint .x10 .x11 .x14 .x15, checkDisjoint .x12 .x29 .x14 .x15,
      checkDisjoint .x14 .x15 .x28 .x31]
    else checkDisjoint .x10 .x11 .x12 .x29,
    reject (.ne .x30 .x0) 4]

def setup (encode : Bool) : SAsm.Stmt := sequence [
  capacity .x13 descriptorSize, geometry encode, enter,
  block [.ADDI .x8 .x10 0, .ADDI .x9 .x11 0,
    .ADDI .x19 (if encode then .x14 else .x12) 0,
    .ADDI .x20 .x15 0, .ADDI .x21 .x0 0, .ADDI .x22 .x0 0],
  if encode then block [.ADDI .x18 .x12 0, .LD .x22 .x12 0]
  else sequence [block [.ADDI .x2 .x2 (-160), .ADDI .x18 .x2 0],
    block ((List.range 20).map fun i => .SD .x18 .x0 (imm (i*8)))]]

def readWord (dst ptr : Reg) : SAsm.Stmt := block <|
  [.ADDI dst .x0 0] ++ ((List.range 4).flatMap fun i =>
    [.LBU .x6 ptr (imm i), .SLLI .x6 .x6 (BitVec.ofNat 6 (i*8)), .OR dst dst .x6])

def writeWord (src ptr : Reg) : SAsm.Stmt := block <|
  (List.range 4).flatMap fun i =>
    [.SRLI .x6 src (BitVec.ofNat 6 (i*8)), .SB ptr .x6 (imm i)]

end Libp2pAsm.Asm.Woof
