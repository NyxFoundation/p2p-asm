import CodecAsm.Asm.Crypto.Util
import CodecAsm.Rv64.SAsm
import CryptoAsm.Asm.Identity.X509.Certificate
import QuicAsm.Asm.Tls.Codec
import QuicAsm.Asm.Tls.Encode
import QuicAsm.Asm.Tls.Schedule
import QuicAsm.Asm.Quic.Wire
import QuicAsm.Asm.Stream.Receive
import QuicAsm.Asm.Stream.Send
import QuicAsm.Asm.Stream.Id
import QuicAsm.Asm.Multistream.Negotiation
import QuicAsm.Asm.Ping.Protocol

namespace Libp2pAsm.Codegen

def protocolNames : List String :=
  ["x509-parse", "x509-signature-algorithm", "x509-key-algorithm", "time-validity",
   "tls-decode", "tls-encode", "tls-vector", "tls-admit", "tls-handshake-keys",
   "tls-application-keys", "tls-finished", "tls-hash", "tls-message-hash",
   "quic-packet-parse", "quic-frame-parse", "quic-transport-parse",
   "quic-packet-encode", "quic-frame-encode", "quic-transport-encode",
   "quic-packet-batch", "quic-frame-batch", "quic-frame-permission",
   "stream-id", "stream-ordinal", "stream-receive", "stream-consume", "stream-peek",
   "stream-append", "stream-reserve", "stream-settle", "stream-ack", "stream-stop",
   "multistream-feed", "multistream-emit", "multistream-timer", "ping-begin",
   "ping-feed", "ping-release", "ping-finish", "ping-cancel", "ping-timeout", "ping-quota"]

private def streams (name : String) : Option (Except String CodecAsm.Rv64.SAsm.Stmt) :=
  match name with
  | "stream-id" => some (.ok QuicAsm.Asm.Stream.validateId)
  | "stream-ordinal" => some (.ok QuicAsm.Asm.Stream.ordinal)
  | "stream-receive" => some (.ok QuicAsm.Asm.Stream.receive)
  | "stream-consume" => some (.ok QuicAsm.Asm.Stream.consume)
  | "stream-peek" => some (.ok QuicAsm.Asm.Stream.peek)
  | "stream-append" => some (.ok QuicAsm.Asm.Stream.append)
  | "stream-reserve" => some (.ok QuicAsm.Asm.Stream.reserve)
  | "stream-settle" => some (.ok QuicAsm.Asm.Stream.settle)
  | "stream-ack" => some (.ok QuicAsm.Asm.Stream.acknowledge)
  | "stream-stop" => some (.ok QuicAsm.Asm.Stream.stop)
  | "multistream-feed" => some QuicAsm.Asm.Multistream.feed
  | "multistream-emit" => some (.ok QuicAsm.Asm.Multistream.emit)
  | "multistream-timer" => some (.ok QuicAsm.Asm.Multistream.timer)
  | "ping-begin" => some (.ok QuicAsm.Asm.Ping.begin)
  | "ping-feed" => some (.ok QuicAsm.Asm.Ping.feed)
  | "ping-release" => some (.ok QuicAsm.Asm.Ping.release)
  | "ping-finish" => some (.ok QuicAsm.Asm.Ping.finish)
  | "ping-cancel" => some (.ok (QuicAsm.Asm.Ping.cancel false))
  | "ping-timeout" => some (.ok (QuicAsm.Asm.Ping.cancel true))
  | "ping-quota" => some (.ok QuicAsm.Asm.Ping.quota)
  | _ => none

/-- Public code emission, not a networking or authentication wrapper. -/
def protocolRoutine (name : String) : Option (Except String CodecAsm.Rv64.SAsm.Stmt) :=
  match name with
  | "x509-parse" => some CryptoAsm.Asm.Identity.X509.certificate
  | "x509-signature-algorithm" => some (.ok CryptoAsm.Asm.Identity.X509.Algorithm.signature)
  | "x509-key-algorithm" => some (.ok CryptoAsm.Asm.Identity.X509.Algorithm.publicKey)
  | "time-validity" => some (.ok CryptoAsm.Asm.Identity.Time.validity)
  | "tls-decode" => some QuicAsm.Asm.Tls.Codec.decode
  | "tls-encode" => some QuicAsm.Asm.Tls.Encode.encode
  | "tls-vector" => some (.ok QuicAsm.Asm.Tls.Encode.vector)
  | "tls-admit" => some (.ok QuicAsm.Asm.Tls.Codec.admitQuic)
  | "tls-handshake-keys" => some (QuicAsm.Asm.Tls.Schedule.derive .handshake)
  | "tls-application-keys" => some (QuicAsm.Asm.Tls.Schedule.derive .application)
  | "tls-finished" => some (QuicAsm.Asm.Tls.Schedule.derive .finished)
  | "tls-hash" => some (QuicAsm.Asm.Tls.Schedule.derive .hash)
  | "tls-message-hash" => some (QuicAsm.Asm.Tls.Schedule.derive .messageHash)
  | "quic-packet-parse" => some QuicAsm.Asm.Quic.Wire.packetParse
  | "quic-frame-parse" => some QuicAsm.Asm.Quic.Wire.frameParse
  | "quic-transport-parse" => some QuicAsm.Asm.Quic.Wire.transportParse
  | "quic-packet-encode" => some QuicAsm.Asm.Quic.Wire.packetEncode
  | "quic-frame-encode" => some QuicAsm.Asm.Quic.Wire.frameEncode
  | "quic-transport-encode" => some QuicAsm.Asm.Quic.Wire.transportEncode
  | "quic-packet-batch" => some (QuicAsm.Asm.Quic.Wire.batchParse true)
  | "quic-frame-batch" => some (QuicAsm.Asm.Quic.Wire.batchParse false)
  | "quic-frame-permission" => some QuicAsm.Asm.Quic.Wire.framePermission
  | _ => streams name

end Libp2pAsm.Codegen
