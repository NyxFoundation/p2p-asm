module

public import Libp2pAsm.X64.Woof.ProofChunks.Program

/-! A leaf encoder: validate the complete extent before writing any byte. -/

@[expose] public section
namespace Libp2pAsm.X64.Woof.TopicEncoding

def symbol : String := "nyx_woof_v1_encode_topic_subscription"
def label (name : String) : String := ".Lwoof_topic_encode_" ++ name
abbrev mark (name : String) : Directive := .label (label name)
abbrev jump (name : String) : Directive :=
  ins (.jmp (.rel (.sub (.label (label name)) .after_current_instruction)))
abbrev branch (cc : CondCode) (name : String) : Directive := ins (.jcc cc (label name))
abbrev byte (op : Operation .W8) : Directive := .instr (.regular .W64 .W8 op)

def header : Program := ProofChunks.checkHeader ++
  [ins (.test (.reg .rsi) (.reg .rsi)), branch .nz "value",
   ins (.mov (.reg .rsi) (.mem (at_ .rdi 88))),
   ins (.cmp (.reg .rsi) (.imm (.int64 2147483641))), branch .a "length",
   ins (.lea .r8 (at_ .rsi 2)),
   ins (.mov (.reg .r9) (.reg .rsi)),
   mark "count", ins (.cmp (.reg .r9) (.imm (.int64 128))), branch .c "capacity_check",
   ins (.shr (.reg .r9) (.imm8 (.int64 7))), ins (.inc (.reg .r8)), jump "count",
   mark "capacity_check", ins (.mov (.reg .rcx) (.mem (at_ .rdi 104))),
   ins (.cmp (.reg .rcx) (.reg .r8)), branch .c "capacity"]

def geometry : Program :=
  [ins (.mov (.reg .r9) (.mem (at_ .rdi 80))),
   ins (.mov (.reg .r10) (.reg .r9)), ins (.add (.reg .r10) (.reg .rsi)), branch .c "geometry",
   ins (.mov (.reg .rdx) (.mem (at_ .rdi 96))),
   ins (.mov (.reg .r11) (.reg .rdx)), ins (.add (.reg .r11) (.reg .r8)), branch .c "geometry",
   ins (.test (.reg .rsi) (.reg .rsi)), branch .z "write",
   ins (.cmp (.reg .rdx) (.reg .r10)), branch .nc "write",
   ins (.cmp (.reg .r9) (.reg .r11)), branch .c "geometry"]

def writePrefix : Program :=
  [mark "write", byte (.mov (.mem (at_ .rdx 0)) (.imm (.int64 10))),
   ins (.inc (.reg .rdx)), ins (.mov (.reg .rax) (.reg .rsi)),
   mark "varint", ins (.mov (.reg .r10) (.reg .rax)),
   ins (.and (.reg .r10) (.imm (.int64 127))),
   ins (.shr (.reg .rax) (.imm8 (.int64 7))),
   ins (.test (.reg .rax) (.reg .rax)), branch .z "last",
   ins (.or (.reg .r10) (.imm (.int64 128))),
   byte (.mov (.mem (at_ .rdx 0)) (.reg (.low .r10 .W8))),
   ins (.inc (.reg .rdx)), jump "varint",
   mark "last", byte (.mov (.mem (at_ .rdx 0)) (.reg (.low .r10 .W8))),
   ins (.inc (.reg .rdx))]

def payload : Program :=
  [mark "copy", ins (.test (.reg .rsi) (.reg .rsi)), branch .z "success",
   ins (.movzx (w' := .W8) (.reg .r10) (.mem (at_ .r9 0))),
   byte (.mov (.mem (at_ .rdx 0)) (.reg (.low .r10 .W8))),
   ins (.inc (.reg .r9)), ins (.inc (.reg .rdx)), ins (.dec (.reg .rsi)), jump "copy",
   mark "success", ins (.mov (.reg .rax) (.imm (.int64 0))),
   ins (.mov (.reg .rcx) (.reg .r8)), ins (.mov (.reg .r8) (.mem (at_ .rdi 88))),
   jump "return"]

def reject (name : String) (status : Int64) : Program :=
  [mark name, ins (.mov (.reg .rax) (.imm (.int64 status))), jump "reject"]

def epilogue : Program :=
  [mark "reject", ins (.mov (.reg .rcx) (.imm (.int64 0))),
   ins (.mov (.reg .r8) (.imm (.int64 0))), mark "return",
   ins (.mov (.mem (at_ .rdi 80)) (.reg .rax)),
   ins (.mov (.mem (at_ .rdi 88)) (.reg .rcx)),
   ins (.mov (.mem (at_ .rdi 96)) (.reg .r8)), ins .ret]

def program : Program := [.label symbol] ++ header ++ geometry ++ writePrefix ++ payload ++
  reject "value" 2 ++ reject "length" 1 ++ reject "capacity" 5 ++ reject "geometry" 4 ++ epilogue

end Libp2pAsm.X64.Woof.TopicEncoding
