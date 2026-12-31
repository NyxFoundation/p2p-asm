module

public import Libp2pAsm.X64.Woof.ProofChunks.Program

/-! SSE2 copies use the same eight-vector structure as snappy-asm's literal path.
The input and output bounds are checked by the caller before reaching this loop. -/

@[expose] public section
namespace Libp2pAsm.X64.Woof.BulkCopy

abbrev vectorLoad (d : Int64) : Directive :=
  .instr (.avx .W64 .W128 (.movdqu (.avx (.xmm .mm0)) (.mem (at_ .r9 d))))
abbrev vectorStore (d : Int64) : Directive :=
  .instr (.avx .W64 .W128 (.movdqu (.mem (at_ .rdx d)) (.avx (.xmm .mm0))))

def vectors : Program := (List.range 8).flatMap fun j =>
  [vectorLoad (.ofNat (16*j)), vectorStore (.ofNat (16*j))]

def entryCode (label : String → String) : Program :=
  let jump name := ins (.jmp (.rel (.sub (.label (label name)) .after_current_instruction)))
  [.label (label "copy"), jump "bulk", .label (label "byte"),
   ins (.movzx (w' := .W8) (.reg .r10) (.mem (at_ .r9 0))),
   .instr (.regular .W64 .W8 (.mov (.mem (at_ .rdx 0)) (.reg (.low .r10 .W8)))),
   ins (.inc (.reg .r9)), ins (.inc (.reg .rdx)), ins (.dec (.reg .rsi)), jump "copy"]

def code (label : String → String) (done : String) : Program :=
  let mark (name : String) : Directive := .label (label name)
  let jump name := ins (.jmp (.rel (.sub (.label (label name)) .after_current_instruction)))
  let branch cc name := ins (.jcc cc (label name))
  [mark "bulk", ins (.cmp (.reg .rsi) (.imm (.int64 128))), branch .c "short"] ++ vectors ++
  [ins (.add (.reg .r9) (.imm (.int64 128))),
   ins (.add (.reg .rdx) (.imm (.int64 128))),
   ins (.sub (.reg .rsi) (.imm (.int64 128))), jump "copy",
   mark "short", ins (.cmp (.reg .rsi) (.imm (.int64 16))), branch .c "tail",
   vectorLoad 0, vectorStore 0,
   ins (.add (.reg .r9) (.imm (.int64 16))),
   ins (.add (.reg .rdx) (.imm (.int64 16))),
   ins (.sub (.reg .rsi) (.imm (.int64 16))), jump "copy",
   mark "tail", ins (.test (.reg .rsi) (.reg .rsi)), branch .z done, jump "byte"]

end Libp2pAsm.X64.Woof.BulkCopy
