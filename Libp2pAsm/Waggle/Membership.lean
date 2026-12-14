import Libp2pAsm.Waggle.Types

/-! Waggle topic membership: one stream per topic (spec §Topic Membership).
A peer opens a dedicated outbound stream per topic to subscribe and closes
it to unsubscribe; connected peers update their per-topic view on both
transitions. -/

namespace Libp2pAsm.Waggle

/-- A connected peer's id (a placeholder handle the runtime adapter owns). -/
abbrev PeerId := Nat

/-- A topic id = the fork digest + the EIP-8529 topic suffix bytes (opaque). -/
abbrev TopicId := List UInt8

/-- The waggle node's membership state for one fork digest. -/
structure MembershipState where
  subscribed : List (PeerId × TopicId)

/-- Subscribe a peer to a topic (the peer opened a topic stream). -/
def subscribe (m : MembershipState) (peer : PeerId) (topic : TopicId) : MembershipState :=
  { m with subscribed := (peer, topic) :: m.subscribed }

/-- Unsubscribe a peer from a topic (the peer closed the topic stream). -/
def unsubscribe (m : MembershipState) (peer : PeerId) (topic : TopicId) : MembershipState :=
  { m with subscribed :=
      m.subscribed.filter (fun (p, t) => p ≠ peer ∨ t ≠ topic) }

/-- The peers subscribed to a topic. -/
def peersSubscribedTo (m : MembershipState) (topic : TopicId) : List PeerId :=
  (m.subscribed.foldr (fun (p, t) acc =>
    if t == topic then p :: acc else acc) []).eraseDups

/-- Whether the peer is subscribed to the topic. -/
def isSubscribed (m : MembershipState) (peer : PeerId) (topic : TopicId) : Bool :=
  m.subscribed.any (fun (p, t) => p == peer ∧ t == topic)

end Libp2pAsm.Waggle
