module

public import Libp2pAsm.X64.Common.Program

/-! Canonical full-width u64 LEB128 encoding. Word 10 is the value and word 11
points to ten writable bytes. Only the encoded prefix is written. The results
are status zero, encoded length and zero in words 10, 11 and 12 respectively. -/

@[expose] public section

namespace Libp2pAsm.X64.Varint.Encode

def symbol : String := "nyx_p2p_v1_encode_varint"
def label (name : String) : String := ".Lp2p_varint_encode_" ++ name
abbrev mark (name : String) : Directive := .label (label name)
abbrev jump (name : String) : Directive :=
  ins (.jmp (.rel (.sub (.label (label name)) .after_current_instruction)))
abbrev branch (cc : CondCode) (name : String) : Directive := ins (.jcc cc (label name))

def program : Program :=
  [.label symbol,
   ins (.mov (.reg .rsi) (.mem (at_ .rdi 80))),
   ins (.mov (.reg .rdx) (.mem (at_ .rdi 88))),
   ins (.mov (.reg .r10) (.imm (.int64 0))),
   mark "loop",
   ins (.mov (.reg .rax) (.reg .rsi)),
   ins (.and (.reg .rax) (.imm (.int64 127))),
   ins (.cmp (.reg .rsi) (.imm (.int64 128))), branch .c "last",
   ins (.or (.reg .rax) (.imm (.int64 128))),
   .instr (.regular .W64 .W8 (.mov (.mem (at_ .rdx 0)) (.reg .al))),
   ins (.inc (.reg .rdx)),
   ins (.inc (.reg .r10)),
   ins (.shr (.reg .rsi) (.imm8 (.int64 7))), jump "loop",
   mark "last",
   .instr (.regular .W64 .W8 (.mov (.mem (at_ .rdx 0)) (.reg .al))),
   ins (.inc (.reg .r10)),
   ins (.mov (.reg .rax) (.imm (.int64 0))),
   ins (.mov (.reg .r11) (.imm (.int64 0))),
   mark "return",
   ins (.mov (.mem (at_ .rdi 80)) (.reg .rax)),
   ins (.mov (.mem (at_ .rdi 88)) (.reg .r10)),
   ins (.mov (.mem (at_ .rdi 96)) (.reg .r11)), ins .ret]

end Libp2pAsm.X64.Varint.Encode
