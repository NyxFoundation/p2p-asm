import Libp2pAsm.Asm.Woof.Common

namespace Libp2pAsm.Asm.Woof
structure Field where
  slot : Nat
  minimum : Nat
  maximum : Nat
  variableSize : Bool := false
  headerLimit : Bool := false
  check : Nat := 0
inductive Segment where
  | field (value : Field)
  | offset (value : Nat)
  | split

def fixed (slot size : Nat) : Segment := .field ⟨slot, size, size, false, false, 0⟩
def bits (slot : Nat) (headerLimit : Bool := false) : Segment :=
  .field ⟨slot, 1, 4097, true, headerLimit, 1⟩
def attestation (first : Nat) (headerLimit : Bool := false) : List Segment :=
  [.offset 134, fixed first 128, fixed (first+1) 2, bits (first+2) headerLimit]
def header (first : Nat) (headerLimit : Bool := false) : List Segment :=
  [fixed first 8, .offset 44, fixed (first+1) 32] ++ attestation (first+2) headerLimit
def signed (first : Nat) (headerLimit : Bool := false) : List Segment :=
  [.offset 2408, fixed first 2404] ++ header (first+1) headerLimit
def chunk (first : Nat) : List Segment :=
  [.field ⟨first, 1, 1, false, false, 2⟩, .offset 197, fixed (first+1) 192,
   .field ⟨first+2, 0, 16384, true, false, 0⟩]

def layout (kind : String) (withHeader : Bool) : Except String (List Segment) :=
  match kind with
  | "id" => .ok [fixed 0 48]
  | "metadata" => .ok [fixed 0 16]
  | "data" => .ok [fixed 0 128]
  | "attestation" => .ok (attestation 0)
  | "header" => .ok (header 0)
  | "signed" => .ok (signed 0)
  | "chunk" => .ok (chunk 0)
  | "piece" => .ok ([.offset 8, .split] ++
      (if withHeader then [.offset 4] ++ signed 0 true else []) ++ chunk 6)
  | _ => .error "unknown WOOF container"
end Libp2pAsm.Asm.Woof
