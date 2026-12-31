import Libp2pAsm.X64.Woof.ObjectDecoding.Core

namespace Libp2pAsm.X64.Woof.ObjectDecoding
open Libp2pAsm.Waggle.Objects (Projection Selection)

structure Ready (input : Input) (R : Mem 64 → Prop) (initial : MachineData)
    (projection : Projection) (s : MachineData) : Prop where
  valid : projection.Valid input.bytes.length
  kept : ProofChunks.Kept initial s
  context : s.regs.rdi.toBitVec = input.address
  base : s.regs.r8.toBitVec = input.scratch
  scratch : ∃ S : List UInt8, S.length = 848 ∧ input.memory S R s.dmem ∧
    SelectionMatches S projection.selection

theorem Ready.framed {input : Input} {R : Mem 64 → Prop} {initial s : MachineData}
    {projection : Projection} (hr : Ready input R initial projection s) :
    Framed input R initial s := by
  rcases hr.scratch with ⟨S, hS, hm, _⟩
  exact ⟨hr.kept, hr.context, S, hS, hm⟩

theorem selection_projection (selected : Selection) (span : Libp2pAsm.Waggle.Objects.Span)
    (h : selected.objectID = some span) :
    (Projection.mk span selected.metadata selected.pieces).selection = selected := by
  cases selected with
  | mk objectID metadata pieces => cases h; rfl

end Libp2pAsm.X64.Woof.ObjectDecoding
