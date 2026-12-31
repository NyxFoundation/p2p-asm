import Libp2pAsm.Waggle.Wire
import Libp2pAsm.Waggle.ObjectsBounds

namespace Tests.Waggle.Objects
open Libp2pAsm.Waggle

private def check (name : String) (ok : Bool) : IO Unit := do
  unless ok do throw (IO.userError s!"FAIL: {name}")
  IO.println s!"PASS: {name}"

private def groups (depth : Nat) : List UInt8 :=
  List.replicate depth 43 ++ [18, 0] ++ List.replicate depth 44 ++ [18, 0]

private def expect (bytes : List UInt8) (value : ObjectPieces) : Bool :=
  decodeObjectPieces bytes == some value

private def error (bytes : List UInt8) (value : Objects.Error) : Bool :=
  match Objects.decode bytes with
  | .error actual => actual == value
  | .ok _ => false

def run : IO Unit := do
  check "should distinguish optional absence from present-empty fields"
    (expect [18, 0] ⟨[], none, none⟩ && expect [18, 0, 26, 0, 34, 0] ⟨[], some [], some []⟩)
  check "should select the last top-level value and ignore nested known fields"
    (expect [18, 1, 1, 26, 1, 2, 34, 1, 3, 18, 0, 26, 0, 34, 0] ⟨[], some [], some []⟩ &&
      expect [43, 18, 1, 255, 44, 18, 1, 171] ⟨[171], none, none⟩)
  check "should skip every valid unknown wire type including known numbers of another type"
    (expect ([16, 0, 41] ++ List.replicate 8 255 ++ [50, 0, 59, 60, 69] ++
      List.replicate 4 255 ++ [18, 0]) ⟨[], none, none⟩)
  check "should accept bounded nonminimal tags and lengths"
    (expect [146, 0, 128, 0] ⟨[], none, none⟩ &&
      expect ([40] ++ putVarint (2^64-1) [] ++ [18, 0]) ⟨[], none, none⟩)
  check "should reject absent required fields after checking their wrong wire types"
    (error [] .missing && error [26, 0] .missing && error [16, 0] .missing)
  check "should reject overflowing tags and lengths and malformed suffixes"
    (error (putVarint (2^32+18) [] ++ [0]) .malformed &&
      error ([18] ++ putVarint (2^31) []) .malformed &&
      error [18, 0, 0] .malformed && error [2, 0, 18, 0] .malformed &&
      error [18, 0, 43] .malformed && error [18, 0, 44] .malformed)
  check "should reject truncation and mismatched groups after a selected object"
    ([ [18], [18, 2, 1], [18, 0, 41, 0], [18, 0, 43, 52],
       [18, 0, 40, 128], [18, 0, 46], [18, 0, 47] ].all (fun b => error b .malformed))
  check "should distinguish the depth resource limit from a malformed message"
    (expect (groups 100) ⟨[], none, none⟩ && error (groups 101) .resource)
  check "should leave Snappy interpretation outside protobuf projection"
    (expect [18, 0, 34, 2, 255, 255] ⟨[], none, some [255, 255]⟩ &&
      expect [18, 0, 34, 2, 255, 255, 34, 1, 0] ⟨[], none, some [0]⟩)

end Tests.Waggle.Objects
