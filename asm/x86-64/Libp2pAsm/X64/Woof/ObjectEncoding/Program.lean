module

public import Libp2pAsm.X64.Woof.ProofChunks.Program

/-! Validate all three input ranges before publishing a canonical protobuf body. -/

@[expose] public section
namespace Libp2pAsm.X64.Woof.ObjectEncoding

def symbol : String := "nyx_woof_v1_encode_object_pieces"
def label (name : String) : String := ".Lwoof_objects_encode_" ++ name
abbrev mark (name : String) : Directive := .label (label name)
abbrev jump (name : String) : Directive :=
  ins (.jmp (.rel (.sub (.label (label name)) .after_current_instruction)))
abbrev branch (cc : CondCode) (name : String) : Directive := ins (.jcc cc (label name))
abbrev byte (op : Operation .W8) : Directive := .instr (.regular .W64 .W8 op)

def zeroSlots : List Nat := (List.range 9).map (· + 1) ++ (List.range 13).map (· + 19)
def checkHeader : Program :=
  [ins (.mov (.reg .rsi) (.mem (at_ .rdi 0))),
   ins (.xor (.reg .rsi) (.imm (.int64 1)))] ++
  zeroSlots.map (fun j => ins (.or (.reg .rsi) (.mem (at_ .rdi (.ofNat (8*j))))))

def header : Program :=
  [ins (.test (.reg .rsi) (.reg .rsi)),
   branch .nz "value",
   ins (.mov (.reg .rax) (.mem (at_ .rdi 128))),
   ins (.cmp (.reg .rax) (.imm (.int64 3))),
   branch .a "value",
   ins (.mov (.reg .r8) (.imm (.int64 0)))]

def sizeArguments : Program :=
  [mark "size_object",
   ins (.mov (.reg .rsi) (.mem (at_ .rdi 88))),
   ins (.mov (.reg .r10) (.imm (.int64 0))),
   jump "count_start",
   mark "size_metadata",
   ins (.mov (.reg .r11) (.mem (at_ .rdi 128))),
   ins (.test (.reg .r11) (.imm (.int64 1))),
   branch .z "size_pieces",
   ins (.mov (.reg .rsi) (.mem (at_ .rdi 104))),
   ins (.mov (.reg .r10) (.imm (.int64 1))),
   jump "count_start",
   mark "size_pieces",
   ins (.mov (.reg .r11) (.mem (at_ .rdi 128))),
   ins (.test (.reg .r11) (.imm (.int64 2))),
   branch .z "capacity_check",
   ins (.mov (.reg .rsi) (.mem (at_ .rdi 120))),
   ins (.mov (.reg .r10) (.imm (.int64 2))),
   jump "count_start"]

def count : Program :=
  [mark "count_start",
   ins (.cmp (.reg .rsi) (.imm (.int64 2147483641))),
   branch .a "length",
   ins (.add (.reg .r8) (.reg .rsi)),
   ins (.add (.reg .r8) (.imm (.int64 2))),
   ins (.mov (.reg .r9) (.reg .rsi)),
   mark "count",
   ins (.cmp (.reg .r9) (.imm (.int64 128))),
   branch .c "count_done",
   ins (.shr (.reg .r9) (.imm8 (.int64 7))),
   ins (.inc (.reg .r8)),
   jump "count",
   mark "count_done",
   ins (.test (.reg .r10) (.reg .r10)),
   branch .z "size_metadata",
   ins (.cmp (.reg .r10) (.imm (.int64 1))),
   branch .z "size_pieces",
   jump "capacity_check"]

def capacity : Program :=
  [mark "capacity_check",
   ins (.cmp (.reg .r8) (.imm (.int64 2147483647))),
   branch .a "length",
   ins (.mov (.reg .rcx) (.mem (at_ .rdi 144))),
   ins (.cmp (.reg .rcx) (.reg .r8)),
   branch .c "capacity",
   ins (.mov (.reg .rdx) (.mem (at_ .rdi 136))),
   ins (.mov (.reg .r11) (.reg .rdx)),
   ins (.add (.reg .r11) (.reg .r8)),
   branch .c "geometry"]

def geometryArguments : Program :=
  [mark "geometry_object",
   ins (.mov (.reg .r9) (.mem (at_ .rdi 80))),
   ins (.mov (.reg .rsi) (.mem (at_ .rdi 88))),
   ins (.mov (.reg .r8) (.imm (.int64 0))),
   jump "geometry_input",
   mark "geometry_metadata",
   ins (.mov (.reg .rax) (.mem (at_ .rdi 128))),
   ins (.test (.reg .rax) (.imm (.int64 1))),
   branch .z "geometry_pieces",
   ins (.mov (.reg .r9) (.mem (at_ .rdi 96))),
   ins (.mov (.reg .rsi) (.mem (at_ .rdi 104))),
   ins (.mov (.reg .r8) (.imm (.int64 1))),
   jump "geometry_input",
   mark "geometry_pieces",
   ins (.mov (.reg .rax) (.mem (at_ .rdi 128))),
   ins (.test (.reg .rax) (.imm (.int64 2))),
   branch .z "write_object",
   ins (.mov (.reg .r9) (.mem (at_ .rdi 112))),
   ins (.mov (.reg .rsi) (.mem (at_ .rdi 120))),
   ins (.mov (.reg .r8) (.imm (.int64 2))),
   jump "geometry_input"]

def geometry : Program :=
  [mark "geometry_input",
   ins (.mov (.reg .r10) (.reg .r9)),
   ins (.add (.reg .r10) (.reg .rsi)),
   branch .c "geometry",
   ins (.test (.reg .rsi) (.reg .rsi)),
   branch .z "geometry_next",
   ins (.cmp (.reg .rdx) (.reg .r10)),
   branch .nc "geometry_next",
   ins (.cmp (.reg .r9) (.reg .r11)),
   branch .c "geometry",
   mark "geometry_next",
   ins (.test (.reg .r8) (.reg .r8)),
   branch .z "geometry_metadata",
   ins (.cmp (.reg .r8) (.imm (.int64 1))),
   branch .z "geometry_pieces",
   jump "write_object"]

def writeArguments : Program :=
  [mark "write_object",
   ins (.mov (.reg .r9) (.mem (at_ .rdi 80))),
   ins (.mov (.reg .rsi) (.mem (at_ .rdi 88))),
   ins (.mov (.reg .r8) (.imm (.int64 0))),
   ins (.mov (.reg .r10) (.imm (.int64 18))),
   jump "write",
   mark "write_metadata",
   ins (.mov (.reg .rax) (.mem (at_ .rdi 128))),
   ins (.test (.reg .rax) (.imm (.int64 1))),
   branch .z "write_pieces",
   ins (.mov (.reg .r9) (.mem (at_ .rdi 96))),
   ins (.mov (.reg .rsi) (.mem (at_ .rdi 104))),
   ins (.mov (.reg .r8) (.imm (.int64 1))),
   ins (.mov (.reg .r10) (.imm (.int64 26))),
   jump "write",
   mark "write_pieces",
   ins (.mov (.reg .rax) (.mem (at_ .rdi 128))),
   ins (.test (.reg .rax) (.imm (.int64 2))),
   branch .z "success",
   ins (.mov (.reg .r9) (.mem (at_ .rdi 112))),
   ins (.mov (.reg .rsi) (.mem (at_ .rdi 120))),
   ins (.mov (.reg .r8) (.imm (.int64 2))),
   ins (.mov (.reg .r10) (.imm (.int64 34))),
   jump "write"]

def writePrefix : Program :=
  [mark "write",
   byte (.mov (.mem (at_ .rdx 0)) (.reg (.low .r10 .W8))),
   ins (.inc (.reg .rdx)),
   ins (.mov (.reg .rax) (.reg .rsi)),
   mark "varint",
   ins (.mov (.reg .r10) (.reg .rax)),
   ins (.and (.reg .r10) (.imm (.int64 127))),
   ins (.shr (.reg .rax) (.imm8 (.int64 7))),
   ins (.test (.reg .rax) (.reg .rax)),
   branch .z "last",
   ins (.or (.reg .r10) (.imm (.int64 128))),
   byte (.mov (.mem (at_ .rdx 0)) (.reg (.low .r10 .W8))),
   ins (.inc (.reg .rdx)),
   jump "varint",
   mark "last",
   byte (.mov (.mem (at_ .rdx 0)) (.reg (.low .r10 .W8))),
   ins (.inc (.reg .rdx))]

def payload : Program :=
  [mark "copy",
   ins (.test (.reg .rsi) (.reg .rsi)),
   branch .z "field_done",
   ins (.movzx (w' := .W8) (.reg .r10) (.mem (at_ .r9 0))),
   byte (.mov (.mem (at_ .rdx 0)) (.reg (.low .r10 .W8))),
   ins (.inc (.reg .r9)),
   ins (.inc (.reg .rdx)),
   ins (.dec (.reg .rsi)),
   jump "copy",
   mark "field_done",
   ins (.test (.reg .r8) (.reg .r8)),
   branch .z "write_metadata",
   ins (.cmp (.reg .r8) (.imm (.int64 1))),
   branch .z "write_pieces",
   jump "success",
   mark "success",
   ins (.mov (.reg .rax) (.imm (.int64 0))),
   ins (.mov (.reg .rcx) (.reg .rdx)),
   ins (.mov (.reg .r11) (.mem (at_ .rdi 136))),
   ins (.sub (.reg .rcx) (.reg .r11)),
   ins (.mov (.reg .r8) (.mem (at_ .rdi 128))),
   jump "return"]

def rejectValue : Program :=
  [mark "value",
   ins (.mov (.reg .rax) (.imm (.int64 2))),
   jump "reject"]

def rejectLength : Program :=
  [mark "length",
   ins (.mov (.reg .rax) (.imm (.int64 1))),
   jump "reject"]

def rejectCapacity : Program :=
  [mark "capacity",
   ins (.mov (.reg .rax) (.imm (.int64 5))),
   jump "reject"]

def rejectGeometry : Program :=
  [mark "geometry",
   ins (.mov (.reg .rax) (.imm (.int64 4))),
   jump "reject"]

def epilogue : Program :=
  [mark "reject",
   ins (.mov (.reg .rcx) (.imm (.int64 0))),
   ins (.mov (.reg .r8) (.imm (.int64 0))),
   mark "return",
   ins (.mov (.mem (at_ .rdi 80)) (.reg .rax)),
   ins (.mov (.mem (at_ .rdi 88)) (.reg .rcx)),
   ins (.mov (.mem (at_ .rdi 96)) (.reg .r8)),
   ins .ret]

def program : Program := [.label symbol] ++ checkHeader ++
  header ++
  sizeArguments ++
  count ++
  capacity ++
  geometryArguments ++
  geometry ++
  writeArguments ++
  writePrefix ++
  payload ++
  rejectValue ++
  rejectLength ++
  rejectCapacity ++
  rejectGeometry ++
  epilogue

end Libp2pAsm.X64.Woof.ObjectEncoding
