---
title: Kraken 移行とリポジトリ分割の再構成計画
last_updated: 2026-12-12
tags:
  - planning
  - kraken
  - lean4
  - repo-split
  - p2p-asm
---

# Kraken 移行とリポジトリ分割の再構成計画

## 1. 目的と前提

[item 240][item-240] の再構成計画。オーナーの方向転換（2026-12-12 承認）を反映し、
**Kraken 土台への再構成が主、pq-devnet-5 対応層（waggle/WOOF）はその次、定理証明は別フェーズ** とする。

| 方針項目 | 内容 |
| --- | --- |
| 土台 | [Kraken][kraken]（AeneasVerif、Lean 製アセンブリ検証フレームワーク）に寄せる。ISA 意味論・semantics テスト基盤・証明自動化は Kraken 直利用、p2p-asm 固有部分は薄く |
| 分割 | 肥大化を避けるためリポジトリ分割（`crypto-asm`・`quic-asm` など）。本書 §6 が境界・依存・順序の提案 |
| スコープ | 計画 + baseline spike（§10 K-1）。**pq-devnet-5 層と定理証明は本スコープ外**（後フェーズで着手、実装しない） |
| 資産保全 | 暗号資産（仕様・ASM routine・既存証明）は捨てない。削除対象は LeanAsm 側の重複層に限る（§5・§8） |
| 成果物 | 本書の commit + spike。PR は開かない（オーナー承認運用） |

旧前提（現行構成を温存し waggle/WOOF を先行させる計画）は破棄済み。棚卸しは
土台比較の材料として残す（§2・§5）。

## 2. 現状棚卸し（土台比較の材料）

実測 2026-12-12、base = `origin/master` `5f7fd10`。

| レイヤ | ファイル数 | 行数 | 内容 | Kraken/分割での扱い（詳細 §4・§6） |
| --- | --- | --- | --- | --- |
| `Libp2pAsm/Spec/` | 81 | 8,268 | 実行可能な純 Lean 参照意味論（codec・crypto・TLS・QUIC・stream・multistream・Ping・identity・kernel・connection） | 維持・分割対象 |
| `Libp2pAsm/Asm/` | 117 | 8,077 | SAsm 命令列による実装 | 新規コードは Kraken 経路へ |
| `Libp2pAsm/Refinement/` | 169 | 11,749 | Spec と ASM の対応・ABI・資源上限証明 | 凍結（証明は後フェーズ。§5.3） |
| `Libp2pAsm/Rv64/` | 42 | 2,459 | LeanAsm 再エクスポート・ISA profile・メモリ/SAsm | LeanAsm 重複層（§8） |
| `Libp2pAsm/Codegen/` | 6 | 218 | RV64 GNU emit + x86-64 emit（PR #5 分） | Kraken の .S 経路へ寄せ |
| `Tests/` | 110 | 7,066 | テスト実行体・probe・proof audit | 維持。ASM 差分は Kraken テスト基盤と併用 |

- 実行基盤: Lean v4.33.0、LeanAsm `f8be877a`（master。PR #5 は `c55ebfef` に上げている）。
  ISA profile は 33 命令（`Rv64/Profile.lean` の `isaProfile`）。
- PR #5（x86-64 生成、OPEN・未マージ）: 96 個の既存 public routine の `--target x86_64 asm`、
  System V レジスタコンテキスト ABI、10,686 snapshot 差分緑。**定理証明なし**を明示。
- 接続状態機械と損失回復の接続統合は完了（[台帳][ledger] 2026-11-07）。
  全入力対応証明の在り処は §5.1。
- gossipsub の形式化は p2p-asm 内に存在しない（全履歴で 0 件。gossipsub FV の調査資産は
  別リポ [libp2p-fv][libp2p-fv]）。廃止対象の成立物はない（§7.2）。
- `lake build`: master で 660 ジョブ全成功（2026-12-12 実測）。axiom 監査
  （`Tests.Axioms`）も defaultTargets に含まれ、公理は propext/Quot.sound 系で閉じる。

## 3. Kraken 評価

### 3.1 Kraken とは

Lean で書かれたアセンブリ検証フレームワーク（Lean FRO × Google × INRIA 共同）。
`.S`（手書き）や `.o` からの逆アセンブルで得られる実アセンブリを検証対象にする。
2026-12 時点で x64 と aarch64 を提供、risc-v は計画中。検証リビジョンは
`7f5cad11`（本計画取得時点、pre-alpha・alpha リリース準備中）。

| Kraken の資産 | 内容 |
| --- | --- |
| 意味論 | `Kraken/X64`（user-mode 64bit、flags・部分レジスタ・ADX/BMI/BMI2 系）、`Kraken/AArch64` |
| 品質基盤 | Intel SDE との高頻度 fuzzing、Intel 機械可読意味論との soundness/completeness 照合（PR #306）、QEMU/SAIL/ACL2 の欠陥発見実績 |
| 自動化 | `grind` hom・`SymM`（Lean 上流へ還元済み）、`vcgen`/`mvcgen` 連接受託中 |
| 記法 | 埋め込み構文 `⸨prog\| ... ⸩` とアンチクォート。手書き `.S` / コンパイラ出力の検証 |
| 支援 | ABI（SysV/Win64/AAPCS64）・`Stack`・`Layout`・`LabelSet`・`PrintATT`/`PrintIntel`・`ToBytes` |
| 実績 | con-agua（Lean カーネルチェッカ、L 中間言語で 35 万命令超の verified .S）、BoringSSL（PR #281）、FFmpeg、**leanVM 検証（leanEthereum/leanVM#881）** |
| 依存 | lake manifest にパッケージ依存なし（Std のみ）。ライセンス MIT。リポジトリ 2.5MB |
| 制限 | exceptions/virtual memory/segment register/他モード/bss-data は範囲外（bss/data は alpha 目標）。mutable globals 不可 |

leanVM（pq-devnet-5 の集約証明の生成・検証主体）が Kraken を採用している点は、
本家の p2p 層と leanVM 層で実行・検証土台を一致できることを意味する。

### 3.2 ツールチェーン整合（実測）

Kraken は `leanprover/lean4:nightly-2026-09-21` をピンする。本計画は stable リリース
v4.33.0 / v4.34.0 で `lake build Kraken` を試みた（82 target）。結果はいずれも失敗:
`Kraken/SyntaxAffixed.lean:97` で `mkMarkdownDocComment` が未知、`Kraken/Layout.lean`
の構文解析エラーと `grind` 証明の失敗が再発。つまり **現行 p2p-asm のツールチェーン
v4.33.0 では Kraken はビルド不可** で、取り込みには Kraken のピン（nightly-2026-09-21）
への移行が必要である。spike（§10 K-1）で既存ツリー全ビルドを当該 nightly でやり直す。

### 3.3 取り込み方針: lake 依存（推奨）

| 選択肢 | 評価 |
| --- | --- |
| **lake git 依存（推奨）** | `[[require]] Kraken, rev = 7f5cad11…`。CI は Kraken の rev ピンで固定。Kraken は自前パッケージ依存ゼロなので衝突がない。alpha 後はピンを定期的に追従 |
| vendor 実装 | pre-alpha の API 乱れに追随できないため推奨しない。Kraken 側修正が必要になった場合の fallback（本家への backport 依頼と併用）として温存 |

ライセンス: Kraken MIT（`LICENSE`、Copyright 2026 AeneasVerif）。p2p-asm 家族の
現行ライセンス運用（元リポジトリのファイル単位管理、provenance 台帳）と矛盾しない。
LeanAsm（NyxFoundation 自前）は p2p-asm の凍結スタック用ピンとして残す（§5.3）。

## 4. 土台移行マップ（何を移植し、何を捨てるか）

原則: **ISA 意味論・テスト基盤・証明自動化は Kraken に寄せ、p2p-asm 固有の
プロトコル意味論（`Spec`）、資源政策（kernel/Limits）、差分テスト資産は維持、
Kraken が賄う領域の新規実装を p2p-asm 側で作らない。** 既存 RV64 証明スタックは
凍結（維持・非発展）で資産保全し、削除は行わない。

| p2p-asm 現行 | Kraken 相当 | 処置 |
| --- | --- | --- |
| `Rv64/`（LeanAsm 由来の Word・registers・Memory・State・Execution・Encoding） | `Kraken/X64/{Semantics,OmniSemantics,Mem,Layout,Stack}` | 新規コードは寄せない（Kraken利用）。現行コードは凍結（§5.3）。最終退役は Phase 3 開始時の判断点 A2 |
| `Rv64/{Profile.lean isaProfile, SAsm}`、`Codegen/Assembly`(RV64 emit) | Kraken 埋め込み構文 `.S`/`⸨prog⸩`、PrintATT/PrintIntel | 新規実装では使わない = **実質的な重複層**（§8 で新規コード側から退役） |
| `Codegen/X64`（PR #5: scalar x86-64 変換 + SysV 実行ランナー） | Kraken .S 検証経路 | Kraken へ一本化しつつ、**差分実行テスト資産（snapshot 比較）は維持**。変換器自体は凍結保守 |
| `Spec/*`（QUIC/TLS/stream/multistream/Ping/clock/Limits/connection 意味論） | — | 維持・発展（pure Lean、Kraken 非依存）。接続核は Kraken 実行前提に合わせ薄く見直し |
| `Spec/Crypto/*` + 各 ASM routine | leaf 実装の .S を Kraken へ（§5.3 (b)） | 維持（資産保全） |
| `Refinement/*`（RV64 対応証明） | Kraken vcgen/grind（Phase 3 で再構築） | 凍結。削除しない |
| Python/QEMU 差分テスト群 | `Kraken/{SemanticsTests,Fuzzer}` + SDE | 併用維持。既存 proof test 群は各単位の受け入れ条件として回す（§10） |

依存方向: `Spec は Kraken 非依存`、Kraken 依存は「実装層（.S と検証）」に限定する。
これにより Kraken の pre-alpha 変動を Spec・テストから遮断する。

## 5. 暗号コンポーネントの扱い（オーナー必須要求）

### 5.1 棚卸し（検証の内訳）

構成: `Spec/Crypto`（仕様）+ `Asm/{Crypto,Codec,Identity,Tls}`（routine）+
`Refinement`（対応）+ `Tests/{AsmCrypto,HashCrypto,Aead,Curve25519,Weierstrass,RSA,Der,Identity,Certificate*,QuicCrypto,Tls}`。
[台帳][ledger] の記載と README のテスト証拠から、**全入力 ASM 対応**（任意入力の
普遍的対応定理が成立）と「ベクトル+差分実行」の区別を明示する。

| 群 | 内訳 | 検証の現在地 | 全入力 ASM 対応 |
| --- | --- | --- | --- |
| Codec 脇系 | QUIC varint・unsigned varint・buffer resolver・protobuf uint64・DER header | `Refinement/{AsmCodec,AsmBuffer,AsmProtobuf,AsmDer}` | **あり**（4 codec + buffer 全入力、protobuf decode 256/encode、DER header encode 157 命令の普遍的上限含む） |
| 時計判定 | `Spec/Clock` + `Asm/Clock` | 全入力 ASM 対応・所有権・命令上限 | **あり** |
| SHA-256/512 | `Spec/{Crypto/SHA256,SHA512}`、`Asm/Crypto` | 公開ベクトル 22 件 + hashlib 比較、word 演算 14 補題、ASM 実行差分（85/63 ケースの QEMU 照合） | word 単位（関数全体の対応・命令上限・CT は残作業） |
| HMAC/HKDF/TLS label | `Spec/{HMAC,HKDF}`, `Asm/{HKDF,TlsKdf}` | RFC 4231 7 件・RFC 5869 A.1–3、173 ケース両 QEMU、snapshot/消去/アクセス列 | 関数全体は残作業 |
| AES-128/GCM | `Spec/Crypto/{AES,GCM}`, `Asm/{AES,GCM}` | **S-box 全 256 byte の回路対応**、counter・長さ・masked commit・nonce 単射補題、160 ケース両 QEMU | S-box + bounds。全体対応は残作業 |
| Curve25519（X25519/Ed25519） | `Spec/Spec…Curve25519`, `Asm/Curve25519` | RFC 7748（1,000 反復）・196 ケース両 QEMU、算術/形式補題 | 場所取り（全体対応なし） |
| Weierstrass（P-256/secp256k1・ECDSA） | `Spec/Weierstrass`, `Asm/Weierstrass` | 807 ケース両 QEMU、field/point 関係補題 54 組 | 場所取り |
| RSA（PKCS1/PSS 検証） | `Spec/RSA`, `Asm/RSA` | 241 ケース両 QEMU、補助定理 24 件 | 場所取り |
| X509/証明書 parser・認証 | `Spec/Identity/*`, `Asm/Identity/*` | parser 1,067 ケース両 QEMU（命令位置 6,732/7,916 実行）、認証経路 ASM（22,765,419 命令、quantum 2^24 超のため接続核の継続機構待ち） | なし（差分のみ） |
| TLS codec/schedule | `Spec/Tls`, `Asm/Tls` | Go 1.24.1 QUICConn + RFC 8448、7,482 ケース両 QEMU、leaf/transcript 補題 | codec leaf 一部 |

### 5.2 Kraken 移行での選択肢評価

| 選択肢 | 内容 | 長所 | 短所 |
| --- | --- | --- | --- |
| (a) 凍結・RV64 維持接続 | 暗号 routine は RV64/LeanAsm のまま、証明も現行のまま。Kraken 側プロトコル routine と ABI で接続 | 全入力対応証明が即座に継続有効 | 2 つの ISA 層（LeanAsm RV64 + Kraken x64）が常駐し、ABI・呼出・テスト基盤が二重化する。Kraken 化の主旨（重複層退役）と正面衝突する |
| (b) Kraken 意味論へ再マップ（推奨） | 暗号 routine も Kraken の .S/x64 意味論へ寄せ、**証明は後フェーズ**でも QEMU/x86-64 実行差分（既存 snapshot 資産）で動作維持 | 単一 ISA 層。PR #5 が既に全 routine × x86-64 変換 + 10,686 snapshot 差分で動作を示している。leanVM/con-agua と同じ経路 | 既存の RV64 対応定理は直接使いにくい（Phase 3 で Kraken 上に再確立）。Spine として凍結維持が必要（§5.3） |
| (c) 外部検証経路（BoringSSL 等） | 検証実績のある外部暗号実装へ境界を設けて委譲 | 短期的な検証労力ゼロ | 暗号資産を捨てる点で方針違反。外部 FFI/C コードへの依存で ASM 核の自己完結性を失い、pq-devnet-5 の検証対象から外れる |

### 5.3 推奨: (b)「Kraken 意味論へ再マップ + 凍結スタック残置」

1. **実行面は Kraken へ**: 暗号 leaf の実装目標を「Kraken 検証済み x64 .S」に置く。
   最初の対象は PR #5 が既に x86-64 変換と差分緑を持つ routine（varint・protobuf・
   SHA word・HKDF・AES/GCM・DER）で、同じ snapshot 資産を Kraken 経路の差分テストに
   再利用する。
2. **既存証明スタックは凍結維持（削除しない）**: `Refinement/{AsmBuffer,AsmCodec,
   AsmProtobuf,AsmDer,Crypto/*}` と `Rv64/` は現レビジョンで固定し、pq-devnet-5 と
   Kraken 化の影響対象外とする。資産保全（全入力対応 4 codec・protobuf・DER header・
   時計判定・S-box 256 byte ほか）の観点から、新規に「寄せ直し」の対象としない。
   Kraken 側で leaf 契約が再確立された単位から段階的に退かせるかどうかは Phase 3 の
   判断点 A2 とする。
3. **削除は LeanAsm 重複層の新規コード側に限定**: 新規プロトコル実装（waggle 前段含む）
   では SAsm AST・isaProfile・RV64 emit を作らない（§8）。既存証明が参照する LeanAsm
   層は凍結資産として残るため、「LeanAsm 側の重複層」の退役は新規コード側のみで実行する。

## 6. リポジトリ分割案

### 6.1 現存家族との重なりと帰属

NyxFoundation の現存リポジトリとの整理。

| リポジトリ | 内容 | 本計画での帰属 |
| --- | --- | --- |
| [LeanAsm][leanasm-repo] | RV64 検証基盤（上位の共通語彙） | p2p-asm/quic-asm/crypto-asm の凍結ピンとして維持。今後の新規実装では使わない |
| [leanSSZ][leanssz] | leanSpec 向け SSZ 型付き Merkle 化の Lean 検証ライブラリ | pq-devnet-5 層（WOOF 型・チャンク root）は **この帰属**。p2p-asm に SSZ を複製しない |
| [ssz-asm][ssz-asm] | RV64IM 向け SSZ macro-assembly（実験的） | SSZ の ASM 落とし込みの帰属候補。現行 LeanAsm ベースのため、Kraken 化後の再評価対象。p2p-asm は依存のみ |
| [goldilocks-asm][goldilocks-asm] | Goldilocks 体 macro-assembly | 帰属なし（関係なし） |
| [libp2p-fv][libp2p-fv] | gossipsub over QUIC の FV 研究スコープ・性質台帳 | 研究文脈のまま。p2p-asm 内に gossipsub コードはないため削除対象なし |
| [cl-asm][cl-asm] | RISC-V consensus-layer STF 試験設計 | 帰属なし（参照のみ） |

### 6.2 分割境界と内容マップ

| 対象リポジトリ（kebab-case・家族命名準拠） | 内容（移動する現行モジュール） | package namespace |
| --- | --- | --- |
| **crypto-asm**（新規） | `Spec/Crypto/{SHA256,SHA512,HMAC,HKDF,Crypto/AES,GCM,Curve25519,Weierstrass,RSA,Quic/*}`、`Asm/{Crypto,Codec/Der,Codec/ProtobufVarint}`、`Spec/Identity`（X509/証明書・PeerID）、`Refinement/{AsmCodec,AsmProtobuf,AsmDer,Crypto}`、`Refinement/Identity`、対応 Tests 群 | `CryptoAsm` |
| **quic-asm**（新規） | `Spec/Tls`、`Spec/Quic/{Wire,Recovery,Crypto}`、`Asm/{Tls,Quic,Stream}`、`Spec/Stream`、`Spec/Connection/*`、`Refinement/{Tls,Quic,Stream}`、`Tests/{Tls,Quic*,Streams,Connection,Recovery}`、`Spec/Multistream`（QUIC 上の stream 交渉） | `QuicAsm` |
| **p2p-asm**（本体・残置） | `Spec/Clock`、`Spec/{Limits,Kernel,Abi}`、`Asm/{Clock,Arithmetic,Buffer,Codec varint,Kernel}`、`Refinement/{Clock,Kernel,Registers,AsmBuffer}`、`Spec/Multiselect`…のうち共通部分、`Codegen`（共通）、event/ABI 前段、**waggle/WOOF 層（後フェーズ）**、Ping | `Libp2pAsm`（README の互換性注記どおり当面維持） |

分割で迷うものの帰属: varint/protobuf/DER は crypto-asm へ（暗号 leaf の入出力整形で
結合が最も深いため）、buffer resolver と clock は p2p-asm 本体（複数リポで共用の
基盤契約のため）に残す。証明書認証の接続（`Identity/Certificate/Authenticate`）は
quic-asm（TLS 認証接続）に置くが、X509/PeerID の語彙自体は crypto-asm から
quic-asm が参照する。

### 6.3 依存グラフ

```text
        LeanAsm（凍結・RV64 基盤＝現行証明スタックの土台だけに残す）
          ▲                     ▲
          │                     │
   crypto-asm ──────────────► quic-asm
   (CryptoAsm)              (QuicAsm)
          ▲                     ▲
          │                     │
          └──────► p2p-asm ◄────┘
              (Libp2pAsm: 核・varint・前段・multistream/Ping・[後フェーズ] waggle/WOOF)
```

- 依存は **p2p-asm → quic-asm → crypto-asm の片方向のみ**（循環禁止）。
- Kraken 採用は各リポジトリで独立: **新規に書くコードは最初から Kraken ベース**
  （.S + Kraken 検証）とし、凍結資産に Kraken を混入させない。
- Kraken 依存のツールチェーン（nightly-2026-09-21）は、Kraken を導入するリポジトリだけが
  引き受ける。分割により nightly への全面移行を p2p-asm 本体 1 ファミリに局所化する。

### 6.4 実行順序（推奨 1 つ）

**「先に分割、その後 Kraken 化」を 1 つの順序として進める。**

1. **crypto-asm の切り出し**（依存が最も少ない下流から）。凍結資産ごと移動し、
   lakes・CI・テスト緑を分割状態で確認。最初の Kraken 化（.S leaf 1 本）もここで。
2. **quic-asm の切り出し**（crypto-asm 完了後。TLS/QUIC が crypto-asm を require）。
3. **p2p-asm 本体の再編**（残置物の依存先を 1, 2 に付け替え、LeanAsm 重複層を新規
   コード側から退役）。
4. Kraken 化は各リポ内で **crypto-asm → quic-asm → p2p-asm** の順に継続する。

理由: 分割だけ先に進めれば、どの単位でも `lake build` と既存 proof test 群が緑のまま
検査でき、Kraken の nightly ツールチェーン移行が各リポごとの小さな変更になる
（大掛かりな一括 bump を避けられる）。逆順（先に Kraken 化してから分割）は
既存証明スタック凍結と工具移行が同時に走り、検証しづらい。

## 7. pq-devnet-5 対応層の骨格（本スコープ外・後フェーズの計画）

この節は「後のフェーズでやること」の留め書きであり、**現行スコープでは実装しない**。

### 7.1 waggle v1 / WOOF v1（定義のみ・証明は別フェーズ）

- waggle（トピック購読 = 専用 stream `/waggle/1.0.0` 表記の確認を待つ（§12 A6）、
  `TopicSubscription`/`ObjectPieces` ワイヤ、fork digest 単位の subscribe 切替）と
  WOOF（`SignedAggregateHeader`/`AggregateID`/`AggregatePiece`/`ProofChunkMetadata`、
  64 チャンク分割・包含証明 depth 6・tracking window・Push/Announce/Request/Serve）を
  **Lean 定義（構造・状態機械・ワイヤ形式）まで** 作る。REJECT/IGNORE の判定関数は
  署名・委員会判定を抽象判定（注入関数）として受け、consensus 側判定は対象外。
- SSZ は leanSSZ 帰属（§6.1）。Snappy とトピック名導出は新規小モジュール。
- 仕様ピン（waggle libp2p/specs#732 と EIPs PR-12792）は TBD。定数・表・topic 名は
  1 モジュールに集約し、ピン確定時の差分を 1 化する。

### 7.2 廃止対象

gossipsub `beacon_aggregate_and_proof` は p2p-asm 内にコードが無い。今後実装しない
方針（fork digest 上で subscribe/publish 禁止）を design.md の範囲改訂として記録する。
削除対象コードはゼロ。

## 8. 削除・置換対象リスト

| 区分 | 対象 | 処置 |
| --- | --- | --- |
| 退役（新規コード側のみ） | LeanAsm 重複層: `Rv64/SAsm`・`isaProfile` gating・RV64/x64 emit を新規プロトコル実装に使わない | Kraken の `.S`/埋め込み構文へ一本化。既存証明スタック・凍結資産への削除は行わない |
| 維持（凍結） | `Refinement/*`・`Rv64/`・既存 `Asm/*` routine とその差分テスト | 変更しない。Phase 3 の判断点 A2 まで退かせない |
| 追加 | Kraken lake 依存（`[[require]]` + smoke exe; 本 spike） | rev ピン `7f5cad11` |
| 追加（後フェーズ） | `crypto-asm` / `quic-asm` リポジトリ、waggle/WOOF 定義モジュール | §6・§7 のとおり |
| 改訂 | design.md §10 の M5 後候補（req/resp 併記で gossipsub 表記を waggle/WOOF に寄せ）・§11 参照ピン台帳 | Phase 2 の docs 単位で |
| 削除なし | Ping・multistream・stream・clock・kernel（waggle の土台） | 継続 |

## 9. リスク

| リスク | 明細 | 緩和 |
| --- | --- | --- |
| Kraken が pre-alpha | API 変動・rev ピン必須。stable ツールチェーン不可（§3.2 実測: v4.33/v4.34 で `SyntaxAffixed`・`Layout` が失敗） | rev `7f5cad11` ピン + smoke exe で毎ビルド接続性を確認。alpha 後にピン更新手順を定める |
| nightly-2026-09-21 全面移行 | 既存 660 ジョブが当該 nightly で通るかは spike 待ち（§10 K-1）。Std/Lean API の差で壊れる可能性 | spike 失敗時は blocker として報告し、本家の rev 更新（stable 対応版）または Kraken 側修正 pending とする。リポツールチェーンは Kraken 導入リポの範囲に局所化（§6.3） |
| x86-64 変換が未証明 | PR #5 は差分緑だが定理なし・scalar・レジスタコンテキスト ABI（memory sandbox でない）。**OPEN のまま** | Kraken 化で .S 検証経路に置き換える前提。それまで PR #5 変換器は凍結保守 |
| PR #5 未マージ + レビュー予算 | master と PR #5 で LeanAsm ピンが不整合（`f8be877` vs `c55ebfef`）。台帳記載の設計レビュー 3 回消費後の差分はパネル未レビュー | マージ時にピンを統一。本計画の単位ごとに lake build + 既存 proof test 群を通し、変更単位を小さく保つ |
| QEMU 依存 | 差分テストは qemu-riscv64/qemu-x86_64 要件。環境により未導入（PR #5 の検証記録にも註記） | Kraken の runner/SDE 経路へ並行移行できる構成にする |
| 分割作業 | ゴール移動・履歴の重複・CI 再構築 | §6.4 の順序（依存が少ない下流から分割）で、各単位を独立 PR 化。証明スタックは移動のみで改変しない |

## 10. マイルストーン（各単位の受け入れ条件）

| 単位 | 内容 | 受け入れ条件 | 状態 |
| --- | --- | --- | --- |
| K-1 baseline spike | Kraken を lake 依存（rev `7f5cad11`）に接続し、ツールチェーンを Kraken ピン（nightly-2026-09-21）に合わせ、smoke exe（`import Kraken`）で両レジトリの接続を確認 | 全 `lake build`（既存 660 ジョブ + Kraken）緑、`lake exe libp2p-asm-tests` 緑、axiom 監査緑 | 本ブランチで実施（結果は item 240 報告） |
| K-2 互換調整 | nightly 差分の Std/Lean API 修正が必要になった場合の最小対応 | 変更ファイル最小化・既存証明スタック非改変・上記受け入れ条件維持 | spike で不要と判明したら省く |
| K-3 Kraken で leaf 1 本 | 例: unsigned varint decode の x64 .S を Kraken で検証 + 既存差分テストと突合 | Kraken 検証成功、該当 routine の snapshot 差分緑 | 未着手 |
| K-4 crypto-asm split | §6.2 の crypto-asm 切り出し | 移動後の `lake build` + 対応 proof test 群緑（分割元・先両方） | 未着手 |
| K-5 quic-asm split | quic-asm 切り出し（crypto-asm 依存） | 同上 | 未着手 |
| K-6 p2p-asm 再編 | 残置依存の付け替え・重複層退役 | 全体ビルド + proof test 群緑 | 未着手 |
| K-7（後フェーズ） | waggle/WOOF Lean 定義（§7） | 定義 + ビルド緑（証明はしない） | 本スコープ外 |
| K-8（後フェーズ） | Kraken 上での証明再構築（vcgen/grind） | 別フェーズの計画を先に承認 | 本スコープ外 |

各単位の共通義務: 実装の前に受入れ条件を満たす範囲だけを変えること、
`sorry` や未証明 axiom の新設をしないこと、削除の対象を §8 のとおりに限定すること。

## 11. オーナー判断点

| id | 判断点 | 推奨 |
| --- | --- | --- |
| A1 | Kraken rev ピンの運用（現 `7f5cad11`。alpha リリース前の追随頻度） | 必要時のみ手動更新（K-1 はこの rev で固定） |
| A2 | 凍結スタック（LeanAsm 寄りの RV64 証明）の最終退役時期 | K-8（Kraken 上の証明再構築）の進捗を見てから判定。本計画では保守停止・削除なし |
| A3 | リポジトリ分割の namespace（§6.2 の `CryptoAsm`/`QuicAsm`、`Libp2pAsm` 維持） | このままで問題ないかの確認 |
| A4 | 対象 ISA を x64 に確定（Kraken risc-v 提供時の再評価） | x64 現行で確定。risc-v は Kraken 追随後の検討 |
| A5 | 分割と Kraken 化の順序（§6.4 の「先に分割、その後 Kraken 化」） | この順序の承認 |
| A6 | spike 失敗時の fallback（nightly 既存ツリーが壊れた場合）| blocker 報告後、Kraken 改 rev・vendor backport・本家 stable 対応待ちの 3 択 |
| 後フェーズ | protocol ID 表記（原典 `/waggle/1.0` vs 運用側記述 `/waggle/1.0.0`）、署名/委員会判定の抽象化境界、SSZ 帰属（leanSSZ vs ssz-asm） | §7 に留め書き。pq-devnet-5 層着手時の最初の判断 |

## 12. 参照・ピン台帳

| 参照 | リビジョン | 対象 | 状態 |
| --- | --- | --- | --- |
| [Kraken][kraken] | `7f5cad11d41b42308c103ff80b2f1d8855846be0`（2026-12-12 取得） | x64/aarch64 アセンブリ意味論・検証自動化 | spike でピン |
| LeanAsm | `f8be877a3018dd4338589a00f41d76d1b36a1876`（master）/ `c55ebefef6...`（PR #5 側ピン） | 凍結 RV64 証明スタック | 不変。マージ時に統一 |
| leanEthereum/leanVM#881 | — | leanVM の Kraken 採用実績 | 参照のみ |
| [con-agua][con-agua] | — | L 中間言語経路の実績 | 参照のみ |
| [waggle spec #732][waggle] | TBD（item 240 添付 r1） | 後フェーズの waggle 層 | 未ピン |
| [EIPs PR-12792（EIP-8529）][eip8529] | TBD | 後フェーズの WOOF 層 | 未ピン |
| consensus-specs `pq` | `2f2bf712`（暫定） | 後フェーズの定数出典 | 暫定 |
| [pq-devnet-5 spec][pq-devnet-5] | 2026-12-12 取得 | スコープ・tunable 項目 | スナップショット |

[ledger]: implementation-status.md
[kraken]: https://github.com/AeneasVerif/kraken
[libp2p-fv]: https://github.com/NyxFoundation/libp2p-fv
[leanasm-repo]: https://github.com/NyxFoundation/LeanAsm
[leanssz]: https://github.com/NyxFoundation/leanSSZ
[ssz-asm]: https://github.com/NyxFoundation/ssz-asm
[goldilocks-asm]: https://github.com/NyxFoundation/goldilocks-asm
[cl-asm]: https://github.com/NyxFoundation/cl-asm
[con-agua]: https://github.com/leanprover/con-agua
[waggle]: https://github.com/libp2p/specs/pull/732
[eip8529]: https://github.com/ethereum/EIPs/pull/12792
[pq-devnet-5]: https://notes.ethereum.org/@ethpandaops/pq-devnet-5
[item-240]: item:240
