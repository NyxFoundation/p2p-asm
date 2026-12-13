import Std
import Libp2pAsm.Woof.Constants

/-! Snappy block format codec (the raw format, no frame headers): the SSZ
companion compression of the EIP-8529 draft and of libp2p, as used by the
devnet clients (lighthouse via the Rust `snap` crate, python-snappy via
google/snappy). Pure Lean, no theorem proofs (Phase 4, after the spec pins
are confirmed). The codec is generic and is kept inside the Woof library so
the pq layer owns its piece framing; it is a future codec-asm promotion
candidate (recorded in docs/implementation-status.md).

Decode rules follow the reference decoder: the varint preamble must stay
below 2^32, copy offsets must not point before the produced prefix, the
stream must be consumed exactly, and the produced output must equal the
declared length. Long-form literals carrying lengths below 61 are accepted
(google/snappy semantics; the Rust `snap` crate is stricter here, but the
encoders of real clients always emit canonical forms). The fuel of the
element loop starts at the input length because every element consumes at
least two bytes. -/

namespace Libp2pAsm.Woof

/- ## Errors -/

/-- Malformed snappy block-format streams. -/
inductive SnappyError where
  | truncated
  | offset
  | length

deriving instance BEq, DecidableEq, Repr for SnappyError

/- ## Decoding -/

/-- The varint preamble: seven bits per continuation byte, at most five
bytes, always below 2^32. Returns the declared decompressed length and the
consumed bytes. -/
def snappyLengthPreamble (bytes : List UInt8) : Except SnappyError (Nat × Nat) :=
  go bytes 0 0 0
where
  /-- Structural over the byte list; `continuations` rejects a preamble
  longer than five bytes. -/
  go : List UInt8 → Nat → Nat → Nat → Except SnappyError (Nat × Nat)
    | [], _, _, _ => .error .truncated
    | byte :: rest, shift, value, continuations =>
      let value := value + (byte.toNat % 128) * 2^shift
      if byte.toNat < 128 then
        if value ≥ 2^32 then .error .length
        else .ok (value, 1 + shift / 7)
      else if continuations ≥ 4 then .error .length
      else go rest (shift + 7) value (continuations + 1)

/-- A literal element: tag bits 2.. carry `length - 1` directly when below
60, and 60..63 carry the count of extra little-endian bytes that store
`length - 1`. Returns the length minus one and the consumed extra bytes. -/
private def readLiteralLength (tag : UInt8) (rest : List UInt8) :
    Except SnappyError (Nat × Nat) :=
  let minusOne := tag.toNat >>> 2
  if minusOne < 60 then .ok (minusOne, 0)
  else
    let extra := minusOne - 59
    if rest.length < extra then .error .truncated
    else
      let minusOne := (List.range extra).foldl (fun acc i =>
        acc + (rest.getD i 0).toNat * 2^(8 * i)) 0
      .ok (minusOne, extra)

/-- One step of the copy window: copies the remaining bytes of a window that
ends `offset` bytes behind the produced prefix. Overlapping copies (offset
below the remaining length) repeat the pattern, as the format requires. -/
private def copyStep (out : List UInt8) (offset : Nat) (remaining : Nat)
    (position : Nat) (acc : List UInt8) : List UInt8 :=
  match remaining with
  | 0 => acc
  | step + 1 =>
    let source := position - offset
    let byte :=
      if source < out.length then out.getD source 0
      else acc.getD (source - out.length) 0
    copyStep out offset step (position + 1) (acc ++ [byte])

/-- Copies `len` bytes onto the produced prefix from the window that ends
`offset` bytes behind it, rejecting offsets that point before the start or
past the produced prefix (the reference decoder's rule). -/
private def snappyCopyFrom (out : List UInt8) (offset : Nat) (len : Nat) :
    Except SnappyError (List UInt8) :=
  if offset == 0 || offset > out.length then .error .offset
  else .ok (out ++ copyStep out offset len out.length [])

/-- Decodes a snappy block-format stream. -/
def snappyDecode (input : List UInt8) : Except SnappyError (List UInt8) :=
  if input.isEmpty then .error .truncated
  else
    match snappyLengthPreamble input with
    | .error error => .error error
    | .ok (0, consumed) =>
      if (input.drop consumed).isEmpty then .ok []
      else .error .length
    | .ok (declared, consumed) =>
      elementLoop declared (input.drop consumed) input.length []
where
  /-- One element per step. The stream must be consumed exactly and the
  produced output must match the declared length; every element consumes at
  least two bytes, so a fuel of the input length suffices. -/
  elementLoop (declared : Nat) (remaining : List UInt8) (fuel : Nat)
      (out : List UInt8) : Except SnappyError (List UInt8) :=
    match remaining, fuel with
    | [], _ => if out.length == declared then .ok out else .error .truncated
    | _, 0 => .error .truncated
    | tag :: rest, fuel+1 =>
      match tag.toNat % 4 with
      | 0 =>
        match readLiteralLength tag rest with
        | .error error => .error error
        | .ok (minusOne, extra) =>
          let length := minusOne + 1
          if out.length + length > declared then .error .length
          else
            let rest1 := rest.drop extra
            if rest1.length < length then .error .truncated
            else
              let out := (List.range length).foldl
                (fun acc i => acc ++ [rest1.getD i 0]) out
              elementLoop declared (rest1.drop length) fuel out
      | 1 =>
        if rest.isEmpty then .error .truncated
        else
          let offset := (tag.toNat >>> 5) * 256 + rest.head!.toNat
          let len := 4 + ((tag.toNat >>> 2) % 8)
          if out.length + len > declared then .error .length
          else match snappyCopyFrom out offset len with
          | .error error => .error error
          | .ok copied => elementLoop declared (rest.drop 1) fuel copied
      | 2 =>
        if rest.length < 2 then .error .truncated
        else
          let offset := rest.head!.toNat + 256 * (rest.getD 1 0).toNat
          let len := 1 + (tag.toNat >>> 2)
          if out.length + len > declared then .error .length
          else match snappyCopyFrom out offset len with
          | .error error => .error error
          | .ok copied => elementLoop declared (rest.drop 2) fuel copied
      | _ =>
        if rest.length < 4 then .error .truncated
        else
          let offset := (List.range 4).foldl (fun acc i =>
            acc + (rest.getD i 0).toNat * 2^(8 * i)) 0
          let len := 1 + (tag.toNat >>> 2)
          if out.length + len > declared then .error .length
          else match snappyCopyFrom out offset len with
          | .error error => .error error
          | .ok copied => elementLoop declared (rest.drop 4) fuel copied

/- ## Encoding -/

/-- Little-endian varint; five bytes suffice below 2^32. -/
private def emitVarint (value : Nat) (out : List UInt8) : List UInt8 :=
  if value < 128 then out ++ [value.toUInt8]
  else emitVarint (value / 128) (out ++ [(value % 128 + 128).toUInt8])
  termination_by value
  decreasing_by omega

/-- Emits literal bytes in one or more elements, each carrying at most 60
bytes so every tag stays one byte long. -/
private def emitLiteral (input : List UInt8) (start : Nat) (len : Nat)
    (out : List UInt8) : List UInt8 :=
  if len ≤ 60 then
    if len == 0 then out
    else
      let out := out ++ [((len - 1) * 4).toUInt8]
      (List.range len).foldl (fun acc i => acc ++ [input.getD (start + i) 0]) out
  else
    let out := out ++ [(59 * 4).toUInt8]
    let out := (List.range 60).foldl (fun acc i =>
      acc ++ [input.getD (start + i) 0]) out
    emitLiteral input (start + 60) (len - 60) out
  termination_by len
  decreasing_by omega

/-- Type 1 copy: lengths 4..11 at offsets below 2,048 (tag plus the low
offset byte; the high three offset bits ride in the tag). -/
private def emitCopy1 (offset : Nat) (len : Nat) (out : List UInt8) : List UInt8 :=
  out ++ [((offset / 256) * 32 + (len - 4) * 4 + 1).toUInt8, (offset % 256).toUInt8]

/-- Type 2 copy: lengths 1..64 at offsets below 2^16. -/
private def emitCopy2 (offset : Nat) (len : Nat) (out : List UInt8) : List UInt8 :=
  out ++ [((len - 1) * 4 + 2).toUInt8, (offset % 256).toUInt8,
    (offset / 256).toUInt8]

/-- Type 4 copy: lengths 1..64 and 32-bit offsets. -/
private def emitCopy4 (offset : Nat) (len : Nat) (out : List UInt8) : List UInt8 :=
  out ++ [((len - 1) * 4 + 3).toUInt8] ++ (List.range 4).foldl
    (fun acc i => acc ++ [((offset / 2^(8 * i)) % 256).toUInt8]) []

/-- Copies `len` bytes from a match window, re-deriving the offset per copy
element because the window boundary advances with every emitted copy. -/
private def emitCopies (position : Nat) (candidate : Nat) (len : Nat)
    (out : List UInt8) : List UInt8 :=
  if len ≤ 64 then
    let offset := position - candidate
    if offset ≥ 2^16 then emitCopy4 offset len out
    else if len ≤ 11 && offset < 2048 then emitCopy1 offset len out
    else emitCopy2 offset len out
  else
    let offset := position - candidate
    let out :=
      if offset ≥ 2^16 then emitCopy4 offset 64 out
      else emitCopy2 offset 64 out
    emitCopies (position + 64) candidate (len - 64) out
  termination_by len
  decreasing_by omega

/-- The run of a match that starts with a four-byte seed, bounded by the
remaining payload and 64 bytes per copy element. Reads go through List
access with an out-of-range default, so a scan can never panic at runtime;
harness round-trips guard the results. -/
private def matchLength (input : List UInt8) (position : Nat) (candidate : Nat)
    (remaining : Nat) (len : Nat) : Nat :=
  match remaining with
  | 0 => len
  | step + 1 =>
    if input.getD (position + len) 0 == input.getD (candidate + len) 0 then
      matchLength input position candidate step (len + 1)
    else len

private def wordView (input : List UInt8) (i : Nat) : Nat :=
  (input.getD i 0).toNat + 256 * (input.getD (i + 1) 0).toNat
    + 256 * 256 * (input.getD (i + 2) 0).toNat
    + 256 * 256 * 256 * (input.getD (i + 3) 0).toNat

private def hashOf (input : List UInt8) (shift : Nat) (i : Nat) : Nat :=
  (wordView input i * 0x1e35a7bd) >>> shift

/-- Compresses a payload into the snappy block format with the reference
scheme: a hash table over four-byte words, greedy longest matches of 64
bytes per copy element, copy-1 for near short copies, and literals in
chunks of at most 60 bytes. -/
def snappyEncode (input : List UInt8) : List UInt8 :=
  encodeLoop input 19 (emitVarint input.length []) input.length 0 0
    (Std.HashMap.emptyWithCapacity 16384)
where
  encodeLoop (input : List UInt8) (shift : Nat)
      (out : List UInt8) (fuel : Nat) (position : Nat) (pending : Nat)
      (table : Std.HashMap Nat Nat) : List UInt8 :=
    match fuel with
    | 0 => emitLiteral input pending (input.length - pending) out
    | step + 1 =>
      if input.length - position < 4 then
        emitLiteral input pending (input.length - pending) out
      else
        let slot := hashOf input shift position
        match table.get? slot with
        | some candidate =>
          if candidate < position && wordView input candidate == wordView input position then
            let len := matchLength input position candidate
              (min (input.length - position) 64 - 4) 4
            let out := emitLiteral input pending (position - pending) out
            let out := emitCopies position candidate len out
            let table := (List.range len).foldl (fun (tab : Std.HashMap Nat Nat) k =>
              if position + k + 4 ≤ input.length then
                tab.insert (hashOf input shift (position + k)) (position + k)
              else tab) table
            encodeLoop input shift out step (position + len) (position + len) table
          else
            encodeLoop input shift out step (position + 1) pending
              (table.insert slot position)
        | none =>
          encodeLoop input shift out step (position + 1) pending
            (table.insert slot position)

end Libp2pAsm.Woof
