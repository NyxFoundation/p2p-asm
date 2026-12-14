import Libp2pAsm.Waggle.Config
import Libp2pAsm.Waggle.Types

namespace Libp2pAsm.Waggle
abbrev PeerId := Nat
abbrev StreamId := Nat

inductive Error where
  | capacity | disconnected | duplicate | topic | stream | stale | clock | malformed
  deriving BEq, DecidableEq, Repr

structure Subscription where
  peer : PeerId
  stream : StreamId
  topic : TopicID
  deriving BEq, DecidableEq

structure MembershipState where
  connected : List PeerId := []
  subscriptions : List Subscription := []
  deriving BEq, DecidableEq

def connect (cfg : Config) (m : MembershipState) (peer : PeerId) :
    Except Error MembershipState := do
  if peer ≥ 2^64 then throw .malformed
  if m.connected.contains peer then return m
  if m.connected.length ≥ cfg.maxPeers then throw .capacity
  return {m with connected := m.connected ++ [peer]}

def subscribe (cfg : Config) (m : MembershipState) (peer : PeerId)
    (stream : StreamId) (topic : TopicID) : Except Error MembershipState := do
  if !m.connected.contains peer then throw .disconnected
  if stream ≥ 2^64 then throw .stream
  if topic.isEmpty || topic.length > cfg.maxTopicBytes then throw .topic
  if m.subscriptions.any (fun s => s.peer == peer && (s.stream == stream || s.topic == topic)) then
    throw .duplicate
  if m.subscriptions.length ≥ cfg.maxStreams then throw .capacity
  return {m with subscriptions := m.subscriptions ++ [⟨peer, stream, topic⟩]}

def closeStream (m : MembershipState) (peer : PeerId) (stream : StreamId) : MembershipState :=
  {m with subscriptions := m.subscriptions.filter fun s => s.peer != peer || s.stream != stream}

def disconnect (m : MembershipState) (peer : PeerId) : MembershipState :=
  {connected := m.connected.filter (· != peer),
   subscriptions := m.subscriptions.filter (·.peer != peer)}

def peersSubscribedTo (m : MembershipState) (topic : TopicID) : List PeerId :=
  (m.subscriptions.filter (·.topic == topic)).map (·.peer)

def topicStream (m : MembershipState) (peer : PeerId) (topic : TopicID) : Option StreamId :=
  (m.subscriptions.find? fun s => s.peer == peer && s.topic == topic).map (·.stream)

def streamTopic (m : MembershipState) (peer : PeerId) (stream : StreamId) : Option TopicID :=
  (m.subscriptions.find? fun s => s.peer == peer && s.stream == stream).map (·.topic)
end Libp2pAsm.Waggle
