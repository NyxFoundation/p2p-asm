import CodecAsm.Asm.Arithmetic
import CryptoAsm.Asm.Crypto.SHA256
import CryptoAsm.Asm.Crypto.SHA512
import CryptoAsm.Asm.Crypto.HKDF
import QuicAsm.Asm.Crypto.TlsKdf
import CryptoAsm.Asm.Crypto.AES.Api
import CryptoAsm.Asm.Crypto.GCM.Api
import CryptoAsm.Asm.Crypto.Curve25519.X25519
import CryptoAsm.Asm.Crypto.Curve25519.Ed25519
import CryptoAsm.Asm.Crypto.Curve25519.Verify
import CryptoAsm.Asm.Crypto.Weierstrass.Ecdsa
import CryptoAsm.Asm.Codec.Der
import CryptoAsm.Asm.Identity.PublicKey
import CryptoAsm.Asm.Identity.Time
import QuicAsm.Asm.Crypto.Quic.Kdf
import QuicAsm.Asm.Crypto.Quic.Number
import QuicAsm.Asm.Crypto.Quic.Packet
import QuicAsm.Asm.Crypto.Quic.Retry
import CryptoAsm.Asm.Crypto.RSA.Api
import CodecAsm.Codegen.Assembly
import CodecAsm.Codegen.CodecProbe
import CodecAsm.Codegen.BufferProbe
import Libp2pAsm.Codegen.ClockProbe
import Libp2pAsm.Codegen.Protocols

open Libp2pAsm

private def usage : String :=
  "Usage: libp2p-asm-codegen (asm|hex) <routine>\n" ++
  "       libp2p-asm-codegen eval (add|min) <u64> <u64>\n" ++
  "       libp2p-asm-codegen eval-codec <routine> <value|hex> <capacity|length>\n" ++
  "       libp2p-asm-codegen eval-buffer <hex> <ref-offset> <slots> <write-flag>\n" ++
  "       libp2p-asm-codegen eval-clock <hex> <drift-ns> <sample-span-ns>\n" ++
  "Routines: add, min, quic-encode, quic-decode, uvarint-encode, uvarint-decode,\n" ++
  "          buffer-resolve, clock-check, sha256-compress, sha512-compress,\n" ++
  "          sha256, sha512, hmac-sha256, hkdf-extract, hkdf-expand, tls-label,\n" ++
  "          aes128-expand, aes128-block, aes128-hp, ghash, gcm-seal, gcm-open,\n" ++
  "          x25519-public, x25519-raw, x25519-shared, ed25519-public,\n" ++
  "          ed25519-sign, ed25519-verify, p256-public, p256-ecdh, p256-sign,\n" ++
  "          p256-verify, secp256k1-public, secp256k1-ecdh, secp256k1-sign,\n" ++
  "          secp256k1-verify, der-header, der-decode, protobuf-varint, public-key,\n" ++
  "          peer-id, time-decode, time-encode, quic-initial, quic-keys, quic-update,\n" ++
  "          quic-nonce, quic-number, quic-protect, quic-unprotect, quic-retry,\n" ++
  "          quic-retry-check, rsa-pkcs1-sha256, rsa-pss-rsae-sha256.\n" ++
  "Protocol leaves: " ++ String.intercalate ", " Codegen.protocolNames ++ "."

private def auxiliary (name : String) : Except String CodecAsm.Rv64.SAsm.Stmt :=
  match name with
  | "protobuf-varint" => .ok _root_.CodecAsm.Asm.Codec.ProtobufVarint.decode
  | "public-key" => CryptoAsm.Asm.Identity.PublicKey.decode
  | "peer-id" => .ok CryptoAsm.Asm.Identity.PublicKey.peerId
  | "time-decode" => .ok CryptoAsm.Asm.Identity.Time.decode
  | "time-encode" => .ok CryptoAsm.Asm.Identity.Time.encode
  | "quic-initial" => QuicAsm.Asm.Crypto.Quic.Kdf.derive .initial
  | "quic-keys" => QuicAsm.Asm.Crypto.Quic.Kdf.derive .keys
  | "quic-update" => QuicAsm.Asm.Crypto.Quic.Kdf.derive .update
  | "quic-nonce" => .ok QuicAsm.Asm.Crypto.Quic.nonce
  | "quic-number" => .ok QuicAsm.Asm.Crypto.Quic.reconstruct
  | "quic-protect" => QuicAsm.Asm.Crypto.Quic.Packet.protect
  | "quic-unprotect" => QuicAsm.Asm.Crypto.Quic.Packet.unprotect
  | "quic-retry" => QuicAsm.Asm.Crypto.Quic.Retry.generate
  | "quic-retry-check" => QuicAsm.Asm.Crypto.Quic.Retry.check
  | "rsa-pkcs1-sha256" => _root_.CryptoAsm.Asm.Crypto.RSA.rsaPkcs1Sha256
  | "rsa-pss-rsae-sha256" => _root_.CryptoAsm.Asm.Crypto.RSA.rsaPssRsaeSha256
  | _ => match Codegen.protocolRoutine name with
    | some body => body
    | none => match CodecAsm.Codegen.codecRoutine name with
      | some body => .ok body
      | none => .error "Unknown routine."

private def routine (name : String) : Except String CodecAsm.Rv64.SAsm.Stmt :=
  match name with
  | "add" => .ok CodecAsm.Asm.addWords
  | "min" => .ok CodecAsm.Asm.minWords
  | "buffer-resolve" => .ok CodecAsm.Asm.resolveBuffer
  | "clock-check" => .ok Libp2pAsm.Asm.checkClock
  | "sha256-compress" => .ok CryptoAsm.Asm.Crypto.SHA256.compress
  | "sha512-compress" => .ok CryptoAsm.Asm.Crypto.SHA512.compress
  | "sha256" => .ok CryptoAsm.Asm.Crypto.SHA256.hash
  | "sha512" => .ok CryptoAsm.Asm.Crypto.SHA512.hash
  | "hmac-sha256" => CryptoAsm.Asm.Crypto.HMAC.sha256
  | "hkdf-extract" => CryptoAsm.Asm.Crypto.HKDF.extract
  | "hkdf-expand" => CryptoAsm.Asm.Crypto.HKDF.expand
  | "tls-label" => .ok QuicAsm.Asm.Crypto.TlsKdf.encodeLabel
  | "aes128-expand" => .ok CryptoAsm.Asm.Crypto.AES.expand
  | "aes128-block" => .ok (CryptoAsm.Asm.Crypto.AES.encrypt false)
  | "aes128-hp" => .ok CryptoAsm.Asm.Crypto.AES.headerProtection
  | "ghash" => .ok CryptoAsm.Asm.Crypto.GCM.update
  | "gcm-seal" => .ok CryptoAsm.Asm.Crypto.GCM.seal
  | "gcm-open" => .ok CryptoAsm.Asm.Crypto.GCM.open
  | "x25519-public" => CryptoAsm.Asm.Crypto.Curve25519.X25519.publicKey
  | "x25519-raw" => CryptoAsm.Asm.Crypto.Curve25519.X25519.raw
  | "x25519-shared" => CryptoAsm.Asm.Crypto.Curve25519.X25519.sharedSecret
  | "ed25519-public" => CryptoAsm.Asm.Crypto.Curve25519.Ed25519.publicKey
  | "ed25519-sign" => CryptoAsm.Asm.Crypto.Curve25519.Ed25519.sign
  | "ed25519-verify" => CryptoAsm.Asm.Crypto.Curve25519.Verify.verify
  | "p256-public" => CryptoAsm.Asm.Crypto.Weierstrass.publicKey .p256
  | "p256-ecdh" => CryptoAsm.Asm.Crypto.Weierstrass.ecdh .p256
  | "p256-sign" => CryptoAsm.Asm.Crypto.Weierstrass.sign .p256
  | "p256-verify" => CryptoAsm.Asm.Crypto.Weierstrass.verify .p256
  | "secp256k1-public" => CryptoAsm.Asm.Crypto.Weierstrass.publicKey .secp256k1
  | "secp256k1-ecdh" => CryptoAsm.Asm.Crypto.Weierstrass.ecdh .secp256k1
  | "secp256k1-sign" => CryptoAsm.Asm.Crypto.Weierstrass.sign .secp256k1
  | "secp256k1-verify" => CryptoAsm.Asm.Crypto.Weierstrass.verify .secp256k1
  | "der-header" => .ok CryptoAsm.Asm.Codec.Der.encodeHeader
  | "der-decode" => .ok CryptoAsm.Asm.Codec.Der.decode
  | _ => auxiliary name

private def evalRoutine (name a b : String) : IO UInt32 := do
  unless name == "add" || name == "min" do return 2
  let .ok body := routine name | return 2
  let some lhs := _root_.CodecAsm.Codegen.parseWord a | return 2
  let some rhs := _root_.CodecAsm.Codegen.parseWord b | return 2
  let .ok code := body.lower | return 1
  let initial : _root_.CodecAsm.Rv64.State := { pc := 0x10000 }
  let state := ((initial.setReg .x10 lhs).setReg .x11 rhs).setReg .x8 0x11223344
  let .ok done := CodecAsm.Rv64.runUntil { base := 0x10000, code } 0 32 state | return 1
  let output := [done.state.getReg .x10, done.state.getReg .x11, done.state.getReg .x8]
  IO.println (_root_.CodecAsm.Codegen.hexBytes (_root_.CodecAsm.Codegen.wordBytes output))
  return 0

private def printProbe (result : Option ByteArray) : IO UInt32 := do
  let some bytes := result
    | (← IO.getStderr).putStrLn "Invalid probe input or execution."; return 2
  IO.println (_root_.CodecAsm.Codegen.hexBytes bytes)
  return 0

private def emit (format name : String) : IO UInt32 := do
  let .ok body := routine name
    | (← IO.getStderr).putStrLn "Unknown routine or invalid routine layout."; return 2
  let .ok code := body.lower
    | (← IO.getStderr).putStrLn "Assembly layout validation failed."; return 1
  let .ok bytes := CodecAsm.Rv64.encodeProgram code
    | (← IO.getStderr).putStrLn "Instruction encoding failed."; return 1
  match format with
  | "asm" => IO.print (_root_.CodecAsm.Codegen.assembly code); return 0
  | "hex" => IO.println (_root_.CodecAsm.Codegen.hexBytes bytes); return 0
  | _ => (← IO.getStderr).putStrLn usage; return 2

def main (args : List String) : IO UInt32 :=
  match args with
  | ["--help"] => do IO.println usage; return 0
  | ["eval", name, a, b] => evalRoutine name a b
  | ["eval-codec", name, argument, limit] => printProbe (_root_.CodecAsm.Codegen.evalCodec name argument limit)
  | ["eval-buffer", hex, offset, count, write] =>
    printProbe (_root_.CodecAsm.Codegen.evalBuffer hex offset count write)
  | ["eval-clock", hex, drift, span] => printProbe (_root_.Libp2pAsm.Codegen.evalClock hex drift span)
  | [format, name] => emit format name
  | _ => do (← IO.getStderr).putStrLn usage; return 2
