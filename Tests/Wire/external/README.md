---
title: マルチクライアント相互運用ハーネス
last_updated: 2026-12-13
tags:
  - testing
  - interop
  - waggle
  - woof
  - snappy
  - external
---

# マルチクライアント相互運用ハーネス

`python3 Tests/Wire/interop.py`

Libp2pAsm/Waggle・/Woof の wire codec を devnet 生態系の実クライアント実装と
バイト単位で照合する。各サブディレクトリはクライアントから借用した
シリアライザ・コード（生成物）を含む小さなドライバである。

| 実装 | 言語 | 借用元 | 対象 |
| --- | --- | --- | --- |
| `waggle-rust/` | Rust (prost 0.14) | [sigp/waggle-rs](https://github.com/sigp/waggle-rs) @8024c63 | `waggle.pb.rs` の生成型（TopicSubscription / ObjectPieces, fields 1..4）。生成コードは無改変 |
| `waggle-go/` | Go (protobuf-go v1.36.11) | [sukunrt/go-waggle](https://github.com/sukunrt/go-waggle) main | `pb/waggle.pb.go`（proto3 explicit presence, 同 schema）。生成コードは無改変 |
| `woof-rust/` | Rust | [kamilsa/lighthouse](https://github.com/kamilsa/lighthouse) branch `leanvm-proof-broadcast` @01554a2 | WOOF v1 の SSZ 型（AggregateId / ProofChunkMetadata / ProofChunk / AggregatePiece）。シリアライザはクライアント自身の `ethereum_ssz`・`ssz_types`（分岐がピンするリビジョンと同一）、snappy はクライアントの `snap` クレート |

構造体のフィールド定義はクライアントから逐語コピーし（Attribution は各
ファイル冒頭とこの README）、lighthouse 側の EthSpec / superstruct の
組み立て部分だけを最小化している（wire bytes に影響しない）。ライセンス:
waggle-rs は MIT、lighthouse 系は Apache-2.0。

## 実行

```sh
python3 Tests/Wire/interop.py     # 足りないハーネスを cargo/go でビルドしてから照合
```

- 結果は実装×メッセージ種のマトリクスとして出力し、encode はバイト完全一致、
  decode は他実装の出力を各自が復号して正規化再符号の一致を確認する。
- framed pieces: lighthouse が自身の `snap` で圧縮した SSZ piece を Lean 側の
  framing (`decodeAggregatePieceSnappy`) が復号し、 Lean が framing したものは
  harness から再確認する。
- クレートのビルドには Rust (cargo) と Go toolchain が必要。無い環境では
  `Tests/Wire/check.py`（oracle 差分）だけで継続できる。

## 借用元のピン

| リポ | リビジョン | 内容 |
| --- | --- | --- |
| sigp/waggle-rs | 8024c63 (r1 の protobuf) | `src/waggle.pb.rs` |
| sukunrt/go-waggle | main | `pb/waggle.pb.go` |
| kamilsa/lighthouse | branch `leanvm-proof-broadcast` 01554a2 | `consensus/types/src/pq/proof_chunk.rs`、`attestation/aggregate_and_proof.rs`（Pq）、`attestation/attestation.rs`（ProgressiveBitList） |
| sigp/ethereum_ssz | 974f78f（分岐のピン。tree_hash 側の内部依存は 258380e） | シリアライザ実装本体 |
| sigp/ssz_types | 8955d22（同） | FixedVector / VariableList |
| sigp/tree_hash | e5ea187 | Hash256 |
| rust-snappy (`snap`) | crates.io 1.x | lighthouse の snappy 実装本体 |

これらは test-only であり、lakefile の家族ピンには影響しない。
