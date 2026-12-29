import Libp2pAsm.X64.Woof.TopicSubscription.Frame
import Libp2pAsm.X64.Woof.TopicSubscription.Scratch
import Libp2pAsm.Waggle.SubscriptionInvariant

namespace Libp2pAsm.X64.Woof.TopicSubscription

open Libp2pAsm.Waggle.Subscription (Cursor)
open ProofChunks (Kept Unwritten)
open Std.ExtHashMap

structure Input where
  context : List UInt8
  bytes : List UInt8
  address : BitVec 64

def Input.base (input : Input) : BitVec 64 := qwordAt input.context 10
def Input.scratch (input : Input) : BitVec 64 := qwordAt input.context 2

def Input.Valid (input : Input) : Prop :=
  input.context.length = 256 ∧ input.bytes.length = (qwordAt input.context 11).toNat ∧
    input.bytes.length < 2 ^ 31

def Input.memory (input : Input) (scratch : List UInt8) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (input.context.At input.address) ⋆
    (Eq (scratch.At input.scratch) ⋆ (Eq (input.bytes.At input.base) ⋆ R))

structure Core (input : Input) (R : Mem 64 → Prop) (initial : MachineData)
    (cursor : Cursor) (s : MachineData) : Prop where
  valid : cursor.Valid input.bytes.length
  kept : Kept initial s
  context : s.regs.rdi.toBitVec = input.address
  base : s.regs.r8.toBitVec = input.scratch
  offset : s.regs.rsi.toBitVec = input.base + BitVec.ofNat 64 cursor.offset
  stop : s.regs.rdx.toBitVec = input.base + BitVec.ofNat 64 input.bytes.length
  depth : s.regs.r9.toBitVec = BitVec.ofNat 64 cursor.groups.length
  scratch : ∃ S : List UInt8, S.length = 816 ∧
    input.memory S R s.dmem ∧ StackMatches S cursor.groups ∧ TopicMatches S cursor.topic

structure Framed (input : Input) (R : Mem 64 → Prop) (initial s : MachineData) : Prop where
  kept : Kept initial s
  context : s.regs.rdi.toBitVec = input.address
  scratch : ∃ S : List UInt8, S.length = 816 ∧ input.memory S R s.dmem

theorem Core.framed {input : Input} {R : Mem 64 → Prop} {initial s : MachineData}
    {cursor : Cursor} (hc : Core input R initial cursor s) : Framed input R initial s := by
  refine ⟨hc.kept, hc.context, ?_⟩
  rcases hc.scratch with ⟨S, hS, hm, _, _⟩
  exact ⟨S, hS, hm⟩

theorem Framed.after_unwritten {input : Input} {R : Mem 64 → Prop} {initial s t : MachineData}
    (hf : Framed input R initial s) (hu : Unwritten s t) : Framed input R initial t := by
  refine ⟨hf.kept.trans hu.1, ?_, ?_⟩
  · rw [hu.1.2.2.2]; exact hf.context
  · rw [hu.2]; exact hf.scratch

def working (s : MachineData) (rax rcx r10 r11 : UInt64) (f : StatusFlags) : MachineData :=
  { s with
    regs := { s.regs with rax, rcx, r10, r11 }
    status := f }

theorem Core.working {input : Input} {R : Mem 64 → Prop} {initial s : MachineData}
    {cursor : Cursor} (hc : Core input R initial cursor s) (rax rcx r10 r11 : UInt64)
    (f : StatusFlags) : Core input R initial cursor (working s rax rcx r10 r11 f) :=
  ⟨hc.valid, hc.kept, hc.context, hc.base, hc.offset, hc.stop, hc.depth, hc.scratch⟩

theorem Core.with_status {input : Input} {R : Mem 64 → Prop} {initial s : MachineData}
    {cursor : Cursor} (hc : Core input R initial cursor s) (f : StatusFlags) :
    Core input R initial cursor { s with status := f } :=
  hc.working s.regs.rax s.regs.rcx s.regs.r10 s.regs.r11 f

theorem Core.input_memory {input : Input} {R : Mem 64 → Prop} {initial s : MachineData}
    {cursor : Cursor} (hc : Core input R initial cursor s) :
    ∃ frame : Mem 64 → Prop, s.dmem =⋆ Eq (input.bytes.At input.base) ⋆ frame := by
  rcases hc.scratch with ⟨S, _, hm, _, _⟩
  unfold Input.memory at hm
  rw [sep_comm_l (Eq (S.At input.scratch)) (Eq (input.bytes.At input.base))] at hm
  exact ⟨_, swap hm⟩

theorem Core.after_varint {input : Input} {R : Mem 64 → Prop} {initial s t : MachineData}
    {cursor : Cursor} (hc : Core input R initial cursor s)
    (hs : varintSaved t = varintSaved s) (offset : Nat)
    (ho : cursor.offset ≤ offset) (hb : offset ≤ input.bytes.length)
    (ht : t.regs.rsi.toBitVec = input.base + BitVec.ofNat 64 offset) :
    Core input R initial { cursor with offset } t := by
  have hk := varint_unwritten hs
  have hr := varint_registers hs
  refine ⟨Libp2pAsm.Waggle.Subscription.valid_offset hc.valid offset ho hb,
    hc.kept.trans hk.1, ?_, ?_, ht, ?_, ?_, ?_⟩
  · rw [hk.1.2.2.2]; exact hc.context
  · rw [hr.2.1]; exact hc.base
  · rw [hr.1]; exact hc.stop
  · rw [hr.2.2.1]; exact hc.depth
  · rw [hk.2]
    exact hc.scratch

end Libp2pAsm.X64.Woof.TopicSubscription
