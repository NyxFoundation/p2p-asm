import Std

/-! Waggle v1 constants and spec pins (libp2p/specs #732 draft).
The family plan keeps every pin-bound constant in this one module so that a
spec pin change stays a single-module diff. Pins are TBD: the wire shapes
here follow the #732 draft (r1) and the EIP-8529 draft as of 2026-12-13. -/

namespace Libp2pAsm.Waggle

/-- Protocol identifier from the #732 draft: the skeleton's `/waggle/1.0.0`
was the A6 open item; the draft primary source says `/waggle/1.0`. -/
def protocolId : List UInt8 := "/waggle/1.0".toUTF8.data.toList

end Libp2pAsm.Waggle
