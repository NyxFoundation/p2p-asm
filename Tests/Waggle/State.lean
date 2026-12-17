import Tests.Waggle.Validation
import Tests.Waggle.Scheduling
import Tests.Waggle.Framing
import Libp2pAsm.Woof.Framing

namespace Tests.Waggle.State
open Libp2pAsm.Waggle Libp2pAsm.Woof

private def check (name : String) (condition : Bool) : IO Unit := do
  unless condition do throw (IO.userError s!"FAIL: {name}")
  IO.println s!"PASS: {name}"

private def membership : Bool := Id.run do
  let cfg : Config := {}
  let .ok connected := connect cfg {} 1 | return false
  let .ok a := subscribe cfg connected 1 4 [1] | return false
  let .ok b := subscribe cfg a 1 8 [2] | return false
  let c := closeStream b 1 4
  return (subscribe cfg b 1 8 [3]).toOption.isNone &&
    (subscribe cfg b 1 12 [2]).toOption.isNone &&
    peersSubscribedTo c [1] == [] && peersSubscribedTo c [2] == [1] &&
    (disconnect c 1).subscriptions.isEmpty &&
    (subscribe cfg {} 1 0 [1]).toOption.isNone

def run : IO Unit := do
  Tests.Waggle.Validation.run
  Tests.Waggle.Scheduling.run
  Tests.Waggle.Framing.run
  check "should bind subscriptions to dedicated streams and remove only the closed stream" membership
  check "should retain microsecond precision in request deadlines"
    (requestWaitUs {} 1 == 500016 && requestWaitUs {} 16384 == 762144)
  check "should reject declared Snappy size before attempting decompression"
    ((decodePieceSnappy (putVarint (MAX_PIECE_LENGTH+1) [])).toOption.isNone)
  check "should accept Go-compatible nonminimal Snappy length prefixes"
    ((snappyDecode 10 [128,128,128,128,128,128,128,128,128,0]).toOption == some [])
end Tests.Waggle.State
