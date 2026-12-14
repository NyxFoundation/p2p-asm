import QuicAsm.Tests.Connection.Loopback
import Tests.Waggle.Fixtures

namespace Tests.Waggle.Transport
open Libp2pAsm.Waggle Libp2pAsm.Woof

def streamId : Nat := 4

def lift {α : Type} {ε : Type} [Repr ε] (value : Except ε α) : IO α :=
  match value with
  | .ok result => pure result
  | .error error => throw (IO.userError s!"loopback: {repr error}")

private def installStream (c : QuicAsm.Spec.Connection.Conn) : QuicAsm.Spec.Connection.Conn :=
  {c with streams := c.streams ++ [QuicAsm.Spec.Connection.newStream streamId (c.role == .client) c.limits]}

/-- Use the authenticated QUIC loopback with an adapter-owned application stream.
The dependency's built-in multistream dispatcher supports ping only. -/
def start : IO QuicAsm.Tests.Connection.World := do
  let key ← lift (CryptoAsm.Spec.Identity.Certificate.hostPublic 1 QuicAsm.Tests.Connection.serverSecret)
  let peer ← lift (CryptoAsm.Spec.Identity.PublicKey.peerId 1 key)
  let limits := {QuicAsm.Tests.Connection.limits with maxSentPackets := 1024}
  let world ← lift (QuicAsm.Tests.Connection.handshake {
    client := {QuicAsm.Tests.Connection.newClient with limits}
    server := {QuicAsm.Tests.Connection.newServer with limits}, expectedPeer := peer
    toClient := [], toServer := []})
  unless world.authenticatedC && world.authenticatedS && world.confirmed && world.failed.isNone do
    throw (IO.userError "loopback authentication failed")
  return {world with client := installStream world.client, server := installStream world.server}

def connection (w : QuicAsm.Tests.Connection.World) (client : Bool) : QuicAsm.Spec.Connection.Conn :=
  if client then w.client else w.server

def putConnection (w : QuicAsm.Tests.Connection.World) (client : Bool) (c : QuicAsm.Spec.Connection.Conn) : QuicAsm.Tests.Connection.World :=
  if client then {w with client := c} else {w with server := c}

def write (w : QuicAsm.Tests.Connection.World) (client : Bool) (bytes : List UInt8) : IO QuicAsm.Tests.Connection.World := do
  let c := connection w client
  let some entry := c.streams.find? (·.id == streamId)
    | throw (IO.userError "missing application stream")
  let send ← lift (entry.send.append bytes false)
  let c := {c with streams := c.streams.map fun e => if e.id == streamId then {e with send} else e}
  let (c, actions) ← lift (QuicAsm.Spec.Connection.emitRound c)
  lift (QuicAsm.Tests.Connection.applySide (putConnection w client c) (if client then .client else .server) actions)

def tick (w : QuicAsm.Tests.Connection.World) : IO QuicAsm.Tests.Connection.World := do
  let next ← lift (QuicAsm.Tests.Connection.tick w)
  unless next.failed.isNone do throw (IO.userError "transport closed during exchange")
  return next

/-- Consume complete frames only, retaining partial prefixes and bodies in QUIC's
bounded receive buffer. Reject oversized declarations before copying a body. -/
def read (w : QuicAsm.Tests.Connection.World) (client : Bool) : IO (QuicAsm.Tests.Connection.World × List (List UInt8)) := do
  let c := connection w client
  let some entry := c.streams.find? (·.id == streamId)
    | throw (IO.userError "missing application stream")
  let mut receive := entry.receive
  let mut frames := []
  for _ in List.range 256 do
    let bytes := receive.delivery
    let length ← lift (QuicAsm.Spec.Multistream.lengthPrefix 9 0 0 bytes)
    let some (size, width) := length | break
    if size+width > maxMessageLength then throw (IO.userError "oversized frame")
    if bytes.length < size+width then break
    frames := frames ++ [bytes.take (size+width)]
    receive ← lift (receive.consume (size+width))
  let c := {c with streams := c.streams.map fun e =>
    if e.id == streamId then {e with receive} else e}
  return (putConnection w client c, frames)

def subscription : IO (List UInt8) := do
  let body := encodeTopicSubscription ⟨Fixtures.topic⟩
  let preamble ← lift (CodecAsm.Spec.Codec.UnsignedVarint.encode body.length)
  return preamble ++ body

def checkSubscription (bytes : List UInt8) : Bool :=
  match CodecAsm.Spec.Codec.UnsignedVarint.decode bytes with
  | .error _ => false
  | .ok preamble =>
    preamble.consumed + preamble.value == bytes.length &&
      (decodeTopicSubscription (bytes.drop preamble.consumed)).map (·.topicID) == some Fixtures.topic

def subscribe (w : QuicAsm.Tests.Connection.World) : IO QuicAsm.Tests.Connection.World := do
  let bytes ← subscription
  let w ← write w true bytes
  let mut w ← write w false bytes
  let mut gotClient := false
  let mut gotServer := false
  for _ in List.range 48 do
    w ← tick w
    let (next, clientFrames) ← read w true
    let (next, serverFrames) ← read next false
    unless (clientFrames ++ serverFrames).all checkSubscription do
      throw (IO.userError "invalid topic subscription")
    gotClient := gotClient || !clientFrames.isEmpty
    gotServer := gotServer || !serverFrames.isEmpty
    w := next
    if gotClient && gotServer then return w
  let states := [w.client, w.server].map fun c =>
    (c.streams.find? (·.id == streamId)).map fun e =>
      (e.send.queued, e.send.sent, e.receive.highest, e.receive.consumed)
  throw (IO.userError s!"subscription did not converge: {gotClient}/{gotServer}, {states}")

end Tests.Waggle.Transport
