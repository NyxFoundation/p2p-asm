module

public import Libp2pAsm.X64.Common.Program

/-! The sole instruction source for the Linux x86-64 proof-chunk entry point. -/

@[expose] public section

namespace Libp2pAsm.X64.Woof.ProofChunks

def symbol : String := "nyx_woof_v1_compute_proof_chunks"

/-- Scratch is unused; its two slots and all unused argument slots must be zero. -/
def zeroSlots : List Nat := List.range 9 |>.map (· + 1) |>.append ((List.range 18).map (· + 14))

def checkHeader : Program :=
  [ins (.mov (.reg .rsi) (.mem (at_ .rdi 0))),
   ins (.xor (.reg .rsi) (.imm (.int64 1)))] ++
  zeroSlots.map (fun j => ins (.or (.reg .rsi) (.mem (at_ .rdi (.ofNat (8 * j))))))

abbrev jump (label : String) : Directive :=
  ins (.jmp (.rel (.sub (.label label) .after_current_instruction)))

def program : Program :=
  [.label symbol] ++ checkHeader ++
  [ ins (.test (.reg .rsi) (.reg .rsi))
  , ins (.jcc .nz ".Lwoof_value")
  , ins (.mov (.reg .rsi) (.mem (at_ .rdi 88)))
  , ins (.cmp (.reg .rsi) (.imm (.int64 1048577)))
  , ins (.jcc .nc ".Lwoof_length")
  , ins (.mov (.reg .rcx) (.mem (at_ .rdi 104)))
  , ins (.cmp (.reg .rcx) (.imm (.int64 1024)))
  , ins (.jcc .c ".Lwoof_capacity")
  , ins (.mov (.reg .r8) (.mem (at_ .rdi 80)))
  , ins (.mov (.reg .r9) (.reg .r8))
  , ins (.add (.reg .r9) (.reg .rsi))
  , ins (.jcc .c ".Lwoof_geometry")
  , ins (.mov (.reg .rdx) (.mem (at_ .rdi 96)))
  , ins (.test (.reg .rdx) (.imm (.int64 7)))
  , ins (.jcc .nz ".Lwoof_geometry")
  , ins (.mov (.reg .r10) (.reg .rdx))
  , ins (.add (.reg .r10) (.imm (.int64 1024)))
  , ins (.jcc .c ".Lwoof_geometry")
  , ins (.test (.reg .rsi) (.reg .rsi))
  , ins (.jcc .z ".Lwoof_start")
  , ins (.cmp (.reg .rdx) (.reg .r9))
  , ins (.jcc .nc ".Lwoof_start")
  , ins (.cmp (.reg .r8) (.reg .r10))
  , ins (.jcc .c ".Lwoof_geometry")
  , .label ".Lwoof_start"
  , ins (.lea .r8 (at_ .rsi 63))
  , ins (.shr (.reg .r8) (.imm8 (.int64 6)))
  , ins (.mov (.reg .rcx) (.imm (.int64 64)))
  , ins (.mov (.reg .r9) (.imm (.int64 0)))
  , .label ".Lwoof_loop"
  , ins (.mov (.reg .rax) (.reg .rsi))
  , ins (.sub (.reg .rax) (.reg .r9))
  , ins (.cmp (.reg .rax) (.reg .r8))
  , ins (.jcc .c ".Lwoof_write")
  , ins (.mov (.reg .rax) (.reg .r8))
  , .label ".Lwoof_write"
  , ins (.mov (.mem (at_ .rdx 0)) (.reg .r9))
  , ins (.mov (.mem (at_ .rdx 8)) (.reg .rax))
  , ins (.add (.reg .r9) (.reg .rax))
  , ins (.add (.reg .rdx) (.imm (.int64 16)))
  , ins (.dec (.reg .rcx))
  , ins (.jcc .nz ".Lwoof_loop")
  , ins (.mov (.reg .rax) (.imm (.int64 0)))
  , ins (.mov (.reg .rcx) (.imm (.int64 64)))
  , jump ".Lwoof_return"
  , .label ".Lwoof_length"
  , ins (.mov (.reg .rax) (.imm (.int64 1)))
  , jump ".Lwoof_reject"
  , .label ".Lwoof_value"
  , ins (.mov (.reg .rax) (.imm (.int64 2)))
  , jump ".Lwoof_reject"
  , .label ".Lwoof_geometry"
  , ins (.mov (.reg .rax) (.imm (.int64 4)))
  , jump ".Lwoof_reject"
  , .label ".Lwoof_capacity"
  , ins (.mov (.reg .rax) (.imm (.int64 5)))
  , .label ".Lwoof_reject"
  , ins (.mov (.reg .rcx) (.imm (.int64 0)))
  , ins (.mov (.reg .r8) (.imm (.int64 0)))
  , .label ".Lwoof_return"
  , ins (.mov (.mem (at_ .rdi 80)) (.reg .rax))
  , ins (.mov (.mem (at_ .rdi 88)) (.reg .rcx))
  , ins (.mov (.mem (at_ .rdi 96)) (.reg .r8))
  , ins .ret
  ]

end Libp2pAsm.X64.Woof.ProofChunks
