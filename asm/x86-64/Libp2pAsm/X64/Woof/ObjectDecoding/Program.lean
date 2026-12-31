module

public import Libp2pAsm.X64.Common.Program

/-! Single instruction source for the bounded, nonrecursive protobuf projection.
RDI is the context, RSI the cursor, RDX the input end, R8 the scratch base,
R9 the group depth. Six scratch words retain candidate spans until complete validation. R10 selects tag/payload/LEN decoding; RAX/RCX/R11 read varints.
No callee-saved register or machine-stack slot is used. -/

@[expose] public section

namespace Libp2pAsm.X64.Woof.ObjectDecoding

def symbol : String := "nyx_woof_v1_decode_object_pieces"
def label (name : String) : String := ".Lwoof_objects_decode_" ++ name
abbrev mark (name : String) : Directive := .label (label name)
abbrev jump (name : String) : Directive :=
  ins (.jmp (.rel (.sub (.label (label name)) .after_current_instruction)))
abbrev branch (cc : CondCode) (name : String) : Directive := ins (.jcc cc (label name))
abbrev indexed (base index : Reg64) : AddrExpr :=
  ⟨some (.reg base), some ⟨index, .W64⟩, .int64 0⟩

def zeroSlots : List Nat := [1, 4, 5, 6, 7, 8, 9] ++ (List.range 18).map (· + 14)

def header : Program :=
  [ins (.mov (.reg .r11) (.mem (at_ .rdi 0))),
   ins (.xor (.reg .r11) (.imm (.int64 1)))] ++
  zeroSlots.map (fun j => ins (.or (.reg .r11) (.mem (at_ .rdi (.ofNat (8 * j)))))) ++
  [ins (.test (.reg .r11) (.reg .r11)), branch .nz "value",
   ins (.mov (.reg .rax) (.mem (at_ .rdi 88))),
   ins (.cmp (.reg .rax) (.imm (.int64 2147483647))), branch .a "length",
   ins (.mov (.reg .rcx) (.mem (at_ .rdi 104))),
   ins (.cmp (.reg .rcx) (.imm (.int64 48))), branch .c "capacity",
   ins (.mov (.reg .rcx) (.mem (at_ .rdi 24))),
   ins (.cmp (.reg .rcx) (.imm (.int64 848))), branch .c "capacity"]

def ranges : Program :=
  [ins (.mov (.reg .rsi) (.mem (at_ .rdi 80))),
   ins (.mov (.reg .rdx) (.reg .rsi)),
   ins (.add (.reg .rdx) (.reg .rax)), branch .c "geometry",
   ins (.mov (.reg .r10) (.mem (at_ .rdi 96))),
   ins (.test (.reg .r10) (.imm (.int64 7))), branch .nz "geometry",
   ins (.mov (.reg .r11) (.reg .r10)),
   ins (.add (.reg .r11) (.imm (.int64 48))), branch .c "geometry",
   ins (.mov (.reg .r8) (.mem (at_ .rdi 16))),
   ins (.test (.reg .r8) (.imm (.int64 7))), branch .nz "geometry",
   ins (.mov (.reg .r9) (.reg .r8)),
   ins (.add (.reg .r9) (.imm (.int64 848))), branch .c "geometry"]

def disjoint : Program :=
  [ins (.cmp (.reg .rsi) (.reg .rdx)), branch .z "buffers",
   ins (.cmp (.reg .r10) (.reg .rdx)), branch .nc "input_scratch",
   ins (.cmp (.reg .rsi) (.reg .r11)), branch .c "geometry",
   mark "input_scratch",
   ins (.cmp (.reg .r8) (.reg .rdx)), branch .nc "buffers",
   ins (.cmp (.reg .rsi) (.reg .r9)), branch .c "geometry",
   mark "buffers",
   ins (.cmp (.reg .r10) (.reg .r9)), branch .nc "initialize",
   ins (.cmp (.reg .r8) (.reg .r11)), branch .c "geometry"]

def initialization : Program :=
  [mark "initialize",
   ins (.mov (.reg .r9) (.imm (.int64 0))),
   ins (.mov (.mem (at_ .r8 800)) (.imm (.int64 (-1)))),
   ins (.mov (.mem (at_ .r8 808)) (.imm (.int64 0))),
   ins (.mov (.mem (at_ .r8 816)) (.imm (.int64 (-1)))),
   ins (.mov (.mem (at_ .r8 824)) (.imm (.int64 0))),
   ins (.mov (.mem (at_ .r8 832)) (.imm (.int64 (-1)))),
   ins (.mov (.mem (at_ .r8 840)) (.imm (.int64 0))),
   mark "main",
   ins (.cmp (.reg .rsi) (.reg .rdx)), branch .z "finish",
   ins (.mov (.reg .r10) (.imm (.int64 0))), jump "varint"]

/-- Mode 0 reads a tag, mode 1 skips a VARINT, otherwise mode is the LEN tag. -/
def varint : Program :=
  [mark "varint",
   ins (.mov (.reg .rax) (.imm (.int64 0))),
   ins (.mov (.reg .rcx) (.imm (.int64 0))),
   mark "varint_loop",
   ins (.cmp (.reg .rsi) (.reg .rdx)), branch .z "malformed",
   ins (.movzx (w' := .W8) (.reg .r11) (.mem (at_ .rsi 0))),
   ins (.inc (.reg .rsi)),
   ins (.cmp (.reg .rcx) (.imm (.int64 63))), branch .nz "varint_byte",
   ins (.cmp (.reg .r11) (.imm (.int64 1))), branch .a "malformed",
   mark "varint_byte",
   ins (.cmp (.reg .r11) (.imm (.int64 128))), branch .c "varint_last",
   ins (.sub (.reg .r11) (.imm (.int64 128))),
   ins (.shl (.reg .r11) .cl),
   ins (.or (.reg .rax) (.reg .r11)),
   ins (.add (.reg .rcx) (.imm (.int64 7))), jump "varint_loop",
   mark "varint_last",
   ins (.shl (.reg .r11) .cl),
   ins (.or (.reg .rax) (.reg .r11)),
   ins (.test (.reg .r10) (.reg .r10)), branch .z "tag",
   ins (.cmp (.reg .r10) (.imm (.int64 1))), branch .z "main",
   jump "len"]

def tag : Program :=
  [mark "tag",
   ins (.mov (.reg .r11) (.imm (.int64 4294967296))),
   ins (.cmp (.reg .rax) (.reg .r11)), branch .nc "malformed",
   ins (.cmp (.reg .rax) (.imm (.int64 8))), branch .c "malformed",
   ins (.mov (.reg .r10) (.reg .rax)),
   ins (.and (.reg .rax) (.imm (.int64 7))),
   ins (.cmp (.reg .rax) (.imm (.int64 0))), branch .z "payload",
   ins (.cmp (.reg .rax) (.imm (.int64 1))), branch .z "fixed64",
   ins (.cmp (.reg .rax) (.imm (.int64 2))), branch .z "varint",
   ins (.cmp (.reg .rax) (.imm (.int64 3))), branch .z "group_start",
   ins (.cmp (.reg .rax) (.imm (.int64 4))), branch .z "group_end",
   ins (.cmp (.reg .rax) (.imm (.int64 5))), branch .nz "malformed",
   ins (.mov (.reg .rax) (.imm (.int64 4))), jump "skip",
   mark "fixed64",
   ins (.mov (.reg .rax) (.imm (.int64 8))), jump "skip",
   mark "payload",
   ins (.mov (.reg .r10) (.imm (.int64 1))), jump "varint"]

def groups : Program :=
  [mark "group_start",
   ins (.cmp (.reg .r9) (.imm (.int64 100))), branch .nc "resource",
   ins (.shr (.reg .r10) (.imm8 (.int64 3))),
   ins (.mov (.mem (indexed .r8 .r9)) (.reg .r10)),
   ins (.inc (.reg .r9)), jump "main",
   mark "group_end",
   ins (.test (.reg .r9) (.reg .r9)), branch .z "malformed",
   ins (.dec (.reg .r9)),
   ins (.shr (.reg .r10) (.imm8 (.int64 3))),
   ins (.mov (.reg .r11) (.mem (indexed .r8 .r9))),
   ins (.cmp (.reg .r10) (.reg .r11)), branch .nz "malformed", jump "main"]

def lengthDelimited : Program :=
  [mark "len",
   ins (.cmp (.reg .rax) (.imm (.int64 2147483647))), branch .a "malformed",
   ins (.mov (.reg .r11) (.reg .rdx)),
   ins (.sub (.reg .r11) (.reg .rsi)),
   ins (.cmp (.reg .r11) (.reg .rax)), branch .c "malformed",
   ins (.cmp (.reg .r10) (.imm (.int64 18))), branch .c "advance",
   ins (.cmp (.reg .r10) (.imm (.int64 34))), branch .a "advance",
   ins (.test (.reg .r9) (.reg .r9)), branch .nz "advance",
   ins (.sub (.reg .r10) (.imm (.int64 18))),
   ins (.shr (.reg .r10) (.imm8 (.int64 3))),
   ins (.add (.reg .r10) (.reg .r10)),
   ins (.mov (.reg .rcx) (.mem (at_ .rdi 80))),
   ins (.mov (.reg .r11) (.reg .rsi)),
   ins (.sub (.reg .r11) (.reg .rcx)),
   ins (.mov (.mem ⟨some (.reg .r8), some ⟨.r10, .W64⟩, .int64 800⟩) (.reg .r11)),
   ins (.mov (.mem ⟨some (.reg .r8), some ⟨.r10, .W64⟩, .int64 808⟩) (.reg .rax)),
   mark "advance",
   ins (.add (.reg .rsi) (.reg .rax)), jump "main",
   mark "skip",
   ins (.mov (.reg .r11) (.reg .rdx)),
   ins (.sub (.reg .r11) (.reg .rsi)),
   ins (.cmp (.reg .r11) (.reg .rax)), branch .c "malformed", jump "advance"]

def finish : Program :=
  [mark "finish",
   ins (.test (.reg .r9) (.reg .r9)),
   branch .nz "malformed",
   ins (.mov (.reg .r10) (.mem (at_ .r8 800))),
   ins (.cmp (.reg .r10) (.imm (.int64 (-1)))),
   branch .z "missing",
   ins (.mov (.reg .rax) (.mem (at_ .rdi 96))),
   ins (.mov (.reg .r11) (.mem (at_ .r8 800))),
   ins (.mov (.mem (at_ .rax 0)) (.reg .r11)),
   ins (.mov (.reg .r11) (.mem (at_ .r8 808))),
   ins (.mov (.mem (at_ .rax 8)) (.reg .r11)),
   ins (.mov (.reg .r11) (.mem (at_ .r8 816))),
   ins (.mov (.mem (at_ .rax 16)) (.reg .r11)),
   ins (.mov (.reg .r11) (.mem (at_ .r8 824))),
   ins (.mov (.mem (at_ .rax 24)) (.reg .r11)),
   ins (.mov (.reg .r11) (.mem (at_ .r8 832))),
   ins (.mov (.mem (at_ .rax 32)) (.reg .r11)),
   ins (.mov (.reg .r11) (.mem (at_ .r8 840))),
   ins (.mov (.mem (at_ .rax 40)) (.reg .r11)),
   ins (.mov (.reg .r10) (.imm (.int64 0))),
   ins (.mov (.reg .r11) (.mem (at_ .r8 816))),
   ins (.cmp (.reg .r11) (.imm (.int64 (-1)))),
   branch .z "pieces_presence",
   ins (.or (.reg .r10) (.imm (.int64 1))),
   mark "pieces_presence",
   ins (.mov (.reg .r11) (.mem (at_ .r8 832))),
   ins (.cmp (.reg .r11) (.imm (.int64 (-1)))),
   branch .z "success",
   ins (.or (.reg .r10) (.imm (.int64 2))),
   mark "success",
   ins (.mov (.reg .r11) (.mem (at_ .rdi 88))),
   ins (.mov (.reg .rax) (.imm (.int64 0))),
   jump "return"]

def reject (name : String) (status : Int64) : Program :=
  [mark name, ins (.mov (.reg .rax) (.imm (.int64 status))), jump "reject"]

def epilogue : Program :=
  [mark "reject",
   ins (.mov (.reg .r10) (.imm (.int64 0))),
   ins (.mov (.reg .r11) (.imm (.int64 0))),
   mark "return",
   ins (.mov (.mem (at_ .rdi 80)) (.reg .rax)),
   ins (.mov (.mem (at_ .rdi 88)) (.reg .r10)),
   ins (.mov (.mem (at_ .rdi 96)) (.reg .r11)), ins .ret]

def program : Program :=
  [.label symbol] ++ header ++ ranges ++ disjoint ++ initialization ++ varint ++ tag ++
  groups ++ lengthDelimited ++ finish ++ reject "value" 2 ++ reject "length" 1 ++
  reject "capacity" 5 ++ reject "geometry" 4 ++ reject "malformed" 6 ++
  reject "missing" 7 ++ reject "resource" 8 ++ epilogue

end Libp2pAsm.X64.Woof.ObjectDecoding
