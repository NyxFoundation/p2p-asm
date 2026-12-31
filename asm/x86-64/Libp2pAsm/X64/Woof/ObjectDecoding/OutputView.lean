import Libp2pAsm.X64.Woof.ObjectDecoding.OutputValues
import Libp2pAsm.Waggle.Wire

namespace Libp2pAsm.X64.Woof.ObjectDecoding
open Libp2pAsm.Waggle.Objects (Projection)
open Libp2pAsm.Waggle.Subscription (Span)

def spanView (offset length : BitVec 64) (bytes : List UInt8) : List UInt8 :=
  (bytes.drop offset.toNat).take length.toNat

def optionalView (offset length : BitVec 64) (bytes : List UInt8) : Option (List UInt8) :=
  if offset = BitVec.ofInt 64 (-1) then none else some (spanView offset length bytes)

def view (output bytes : List UInt8) : Libp2pAsm.Waggle.ObjectPieces :=
  ⟨spanView (qwordAt output 0) (qwordAt output 1) bytes,
   optionalView (qwordAt output 2) (qwordAt output 3) bytes,
   optionalView (qwordAt output 4) (qwordAt output 5) bytes⟩

theorem spanView_correct (bytes : List UInt8) (span : Span)
    (hb : span.offset + span.length ≤ bytes.length) (hl : bytes.length < 2^31) :
    spanView (spanOffset (some span)) (spanLength (some span)) bytes = span.read bytes := by
  simp only [spanView, spanOffset, spanLength, Span.read, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show span.offset < 2^64 by omega),
    Nat.mod_eq_of_lt (show span.length < 2^64 by omega)]

theorem optionalView_correct (bytes : List UInt8) (value : Option Span)
    (hb : ∀ span, value = some span → span.offset + span.length ≤ bytes.length)
    (hl : bytes.length < 2^31) :
    optionalView (spanOffset value) (spanLength value) bytes = value.map (·.read bytes) := by
  cases value with
  | none => simp [optionalView, spanOffset]
  | some span =>
    have hbound := hb span rfl
    have hn : spanOffset (some span) ≠ BitVec.ofInt 64 (-1) := by
      intro he
      have he' := congrArg BitVec.toNat he
      change span.offset % 2^64 = 18446744073709551615 at he'
      omega
    simp only [optionalView, hn, ↓reduceIte, spanView_correct bytes span hbound hl, Option.map_some]

theorem output_refines (output bytes : List UInt8) (p : Projection) (ho : output.length = 48)
    (hb : p.Valid bytes.length) (hl : bytes.length < 2^31) :
    view (outputSpans output p) bytes = p.read bytes := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := outputSpans_values p ho
  simp only [view, h0, h1, h2, h3, h4, h5]
  rw [spanView_correct bytes p.objectID (hb 0 (by decide) _ rfl) hl,
    optionalView_correct bytes p.metadata (hb 1 (by decide)) hl,
    optionalView_correct bytes p.pieces (hb 2 (by decide)) hl]
  rfl

end Libp2pAsm.X64.Woof.ObjectDecoding
