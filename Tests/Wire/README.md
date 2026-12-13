---
title: waggle/WOOF wireの差分検査
last_updated: 2026-12-13
tags:
  - testing
  - differential
  - waggle
  - woof
  - ssz
---

# waggle/WOOF wireの差分検査

`python3 Tests/Wire/check.py`

Lean 側の wire codec（`Libp2pAsm/Waggle/Codec.lean` と `Libp2pAsm/Woof/Codec.lean`）を、
依存を持たない独立実装 `oracle.py` で検査する。前半は protobuf（waggle v1 ドラフト、
libp2p/specs #732）、後半は EIP-8529 ドラフトの SSZ レイアウトである。

- 入力は `lake build libp2p-asm-wire` で生成する stdin/stdout driver（1行1要求、
  `ok <hex>` / `err <name>` で応答）。
- 各ケースの期待値は oracle 側が独立に計算する。encode はバイト完全一致、decode は
  「値を復号して正規化再符号化」の一致で判定するため、正規化の揺れも検出する。
- 不正入力は変異（切断・末尾ゼロ・オフセット破壊・範囲外）で生成し、その結果も
  oracle が裁定する。変異が valid のままのケースは再符号の一致まで要求する。
- 固定ベクトル（ドラフト寸法）は `Tests/Wire.lean`（lake tests）が保持する。
  EIP-8529 本文の寸法（2,048 attesters で 2,843 バイト、型上限 6,683 バイト）と
  `AggregateID` 48バイト・`ProofChunkMetadata` 16バイト・`ProofChunk` の
  オフセット 197 を含む。

`--seed` で乱数系列を替えられる。レイアウト規約・判断事項は
[実装台帳](../../docs/implementation-status.md)の「waggle v1 / WOOF v1 wire層」を参照。
