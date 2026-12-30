module

public import Libp2pAsm.X64.Varint.Program
public import Libp2pAsm.X64.Varint.Encode.Program
public import Kraken.X64.PrintATT

@[expose] public section
namespace Libp2pAsm.X64.Varint.Exports

def decode : String × Program := (symbol, program)
def encode : String × Program := (Encode.symbol, Encode.program)
def entries : List (String × Program) := [decode, encode]

def assembly (entry : String × Program) : String :=
  let (name, code) := entry
  String.intercalate "\n"
    [".text", s!".globl {name}", s!".type {name}, @function",
     Kraken.X64.toATT code, s!".size {name}, .-{name}",
     ".section .note.GNU-stack,\"\",@progbits"] ++ "\n"

def run (entry : String × Program) (args : List String) : IO UInt32 := do
  match args with
  | [] => IO.print (assembly entry); return 0
  | ["--list"] => IO.println (String.intercalate "\n" (entries.map (·.1))); return 0
  | _ => IO.eprintln "usage: emit-p2p[-encode] [--list]"; return 1

end Libp2pAsm.X64.Varint.Exports
