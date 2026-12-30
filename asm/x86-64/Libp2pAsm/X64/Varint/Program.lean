module

public import Libp2pAsm.X64.Common.Program

/-! A u64 LEB128 decoder. The symbol versions the ABI; the context has no header.
Words 10/11 carry a borrowed input span; words 10/11/12 return status/value/count.
All other words are opaque and preserved. Only caller-saved registers are used. -/

@[expose] public section

namespace Libp2pAsm.X64.Varint

def symbol : String := "nyx_p2p_v1_decode_varint"
def label (name : String) : String := ".Lp2p_varint_" ++ name
abbrev mark (name : String) : Directive := .label (label name)
abbrev jump (name : String) : Directive :=
  ins (.jmp (.rel (.sub (.label (label name)) .after_current_instruction)))
abbrev branch (cc : CondCode) (name : String) : Directive := ins (.jcc cc (label name))

def initialization : Program :=
  [.label symbol,
   ins (.mov (.reg .rsi) (.mem (at_ .rdi 80))),
   ins (.mov (.reg .rdx) (.mem (at_ .rdi 88))),
   ins (.mov (.reg .r8) (.reg .rsi)),
   ins (.add (.reg .rdx) (.reg .rsi))]

def varint : Program :=
  [mark "varint",
   ins (.mov (.reg .rax) (.imm (.int64 0))),
   ins (.mov (.reg .rcx) (.imm (.int64 0))),
   mark "loop",
   ins (.cmp (.reg .rsi) (.reg .rdx)), branch .z "malformed",
   ins (.movzx (w' := .W8) (.reg .r11) (.mem (at_ .rsi 0))),
   ins (.inc (.reg .rsi)),
   ins (.cmp (.reg .rcx) (.imm (.int64 63))), branch .nz "byte",
   ins (.cmp (.reg .r11) (.imm (.int64 1))), branch .a "malformed",
   mark "byte",
   ins (.cmp (.reg .r11) (.imm (.int64 128))), branch .c "last",
   ins (.sub (.reg .r11) (.imm (.int64 128))),
   ins (.shl (.reg .r11) .cl),
   ins (.or (.reg .rax) (.reg .r11)),
   ins (.add (.reg .rcx) (.imm (.int64 7))), jump "loop",
   mark "last",
   ins (.shl (.reg .r11) .cl),
   ins (.or (.reg .rax) (.reg .r11))]

def results : Program :=
  [mark "success",
   ins (.mov (.reg .r10) (.reg .rax)),
   ins (.mov (.reg .r11) (.reg .rsi)),
   ins (.sub (.reg .r11) (.reg .r8)),
   ins (.mov (.reg .rax) (.imm (.int64 0))), jump "return",
   mark "malformed",
   ins (.mov (.reg .rax) (.imm (.int64 1))),
   ins (.mov (.reg .r10) (.imm (.int64 0))),
   ins (.mov (.reg .r11) (.imm (.int64 0))),
   mark "return",
   ins (.mov (.mem (at_ .rdi 80)) (.reg .rax)),
   ins (.mov (.mem (at_ .rdi 88)) (.reg .r10)),
   ins (.mov (.mem (at_ .rdi 96)) (.reg .r11)), ins .ret]

def program : Program := initialization ++ varint ++ results

end Libp2pAsm.X64.Varint
