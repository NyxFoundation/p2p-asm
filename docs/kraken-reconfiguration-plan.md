---
title: Kraken 移行とリポジトリ分割の再構成計画
last_updated: 2026-12-13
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
| 土台 | [Kraken][kraken]（AeneasVerif、Lean 製アセンブリ検証フレームワーク）に寄せる。ISA 意味論・semantics テスト基盤・証明自動化は Kraken 直利用、p2p-asm 固有部分は薄く。**ただし二本立て**: Kraken は x64/aarch64（risc-v 計画中）。RV64IM パスは当面 LeanAsm に保持し、Kraken は (i) 検証フレームワーク・semantics の土台と (ii) x86-64 パスの第一適用先とする。full 移行判定は risc-v 対応が着いた時点で再評価 |
| 分割 | 肥大化を避けるためのリポジトリ分割。境界は **PM-Verity 裁定**（2026-12-12）で確定済み: 新規3リポ `codec-asm`・`crypto-asm`・`quic-asm`、namespace `CodecAsm`/`CryptoAsm`/`QuicAsm`。本書 §6 は確定案の実装マップを実際の依存で検証した結果（3 件の blocker を含む） |
| 開発順序（最終確定） | **① リポジトリ分割 + Kraken 基盤初期構築（新規 repo は最初から Kraken: crypto-asm → codec-asm → quic-asm の順に下流から抽出。p2p-asm 内での中間再構成はしない）→ ② p2p-asm スリム化 + 残部の Kraken/x86-64 接続（LeanAsm RV64 併存）→ ③ Verity 統合**（§6.2・§6.4・§10）。各段階でビルド緑を維持 |
| スコープ | 計画 + spike。**pq-devnet-5 層と定理証明は本スコープ外**（後フェーズで着手、実装しない） |
| 資産保全 | 暗号資産（仕様・ASM routine・既存証明）は捨てない。削除対象は LeanAsm 側の重複層に限る（§5・§8） |
| 成果物 | 本書の commit + spike。PR は開かない（オーナー承認運用）。**Kraken での実装は確定的優位とオーナー認定済み（継続確定）。リポ・レイアウトは bitminetech/lantern 家族の構成を参考にする（コード・検証スタックは取り込まない。§6.5）** |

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

Kraken HEAD（`7f5cad11`）は `leanprover/lean4:nightly-2026-09-21` をピンし、stable
リリース v4.33.0 / v4.34.0 では `lake build Kraken` が失敗する（`SyntaxAffixed:97`
で `mkMarkdownDocComment` が未知、`Layout` の構文エラーと `grind` 失敗。実測済み）。
しかし家族内の **goldilocks-asm が既に Kraken を運用している**:
[goldilocks-asm][goldilocks-asm] は Lean **v4.35.0（stable）** + Kraken
**`58b530af382b0739e72531ff0a153f284b792873`** を Git 依存として固定し
（Kraken 側コードは無変更）、`Kraken.Tactics`・`Kraken.X64.{PrintATT,Semantics,Sep}`
だけを「v4.35.0 でビルドできるモジュール」に限定して import している。

### 3.3 取り込み方針: goldilocks-asm 型の lake 依存（確定）

依存パターンは **goldilocks-asm と同一** とする（独自の glue を新発明しない）。

| 要素 | goldilocks-asm 型のパターン |
| --- | --- |
| ツールチェーン | `leanprover/lean4:v4.35.0`（stable。nightly は使わない） |
| Kraken ピン | `58b530af382b0739e72531ff0a153f284b792873`。Lake が Git 依存として取得、内容無変更 |
| import 面 | 必要モジュールに限定（`Kraken.Tactics`・`Kraken.X64.Semantics`・`Kraken.X64.Sep`・`Kraken.X64.PrintATT`）。根元 `import Kraken` での全面引き込みをしない |
| 証明の付き方 | Kraken の `ProcSpec`・`SysV`・`Layout` 型をそのまま使う。Kraken 自己の意味論は信頼境界（goldilocks-asm と同一立場） |
| glue | リポ固有の薄い取り回し（region 契約など）は各リポ内に書く。**共有ラッパ層は作らない** |

Kraken の一次ラップ層の帰属についての推奨: **goldilocks-asm を依存に取り込まない**（その
Kraken 利用は verified-consensus/Goldilocks 固有であり、重複防止のための一次ラップ層は
作らない）。代わりに全 family リポが同一ピンの Kraken を直接 import し、ABI・呼出・
領域契約の「標準」は verity 内の `docs/asm-standard/ARCHITECTURE.md`（参照・ピン）に一元する。将来、同一のABI glue が3リポで複製された時点で、薄い wrapper を最下位リポ
（codec-asm, §6.3 B2(α)）に抽出する。ライセンス: Kraken MIT（Copyright 2026
AeneasVerif）、goldilocks-asm MIT（Copyright 2026 Nyx Foundation）。README での出典
記載は goldilocks-asm と同様にピンコミットで行い、provenance 台帳と矛盾しない。

## 4. 土台移行マップ（何を移植し、何を捨てるか）

原則: **ISA 意味論・テスト基盤・証明自動化は Kraken に寄せ、p2p-asm 固有の
プロトコル意味論（`Spec`）、資源政策（kernel/Limits）、差分テスト資産は維持、
Kraken が賄う領域の新規実装を p2p-asm 側で作らない。** 既存 RV64 証明スタックは
凍結（維持・非発展）で資産保全し、削除は行わない。対象 ISA は二本立て（§1）:
RV64IM の検証は当面 LeanAsm/RV64 現行のまま、Kraken は検証基盤と x86-64 パスの
第一適用先であり、risc-v 対応着陸時に full 移行を再評価する。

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

### 5.3 裁定: (a) 凍結・既存証明随伴を抽出直後の既定とし、(b) 再マップを抽出後の段階的課題に

確定裁定（2026-12-12、委任裁定）に沿う処置は次のとおり。(c) 外部経路の評価は継続する。

1. **資産は crypto-asm へ移籍（捨てない不変）**: `Spec/Crypto`・`Asm/Crypto`・証明書構造・
   DER/ASN.1・既存 `Refinement` 証明・Python/QEMU 差分資産は全て crypto-asm に移動する。
2. **移行直後の既定は (a)**: 凍結・LeanAsm RV64 のまま、既存証明を随伴させる。
   抽出単位の受け入れ条件（lake build + proof test 群緑）は (a) のままで成立する。
3. **(b) Kraken ISA 再マップは抽出後の段階的課題**: PR #5 が示すように同一 routine 集合の
   x86-64 変換と差分緑が既に存在し、Kraken 経路の差分テストに snapshot 資産を再利用できる。
   Kraken 検証済み .S leaf への置換は K-3 以降の単位で行う。full 移行時期は risc-v 対応と
   連動する二本立て判定（§1）に従う。
4. **削除は LeanAsm 重複層の新規コード側に限定**: 新規プロトコル実装では SAsm AST・
   isaProfile・RV64 emit を作らず、Kraken 検証 x86-64（当面）と LeanAsm RV64 凍結パスの
   二本立てを守る。既存証明スタックの削除は行わない。

## 6. リポジトリ分割（確定案の実装マップと検証結果）

### 6.1 確定境界（PM-Verity 裁定、2026-12-12）

新規リポジトリは NyxFoundation に public で3つ。kebab-case は既存家族
（`ssz-asm`・`goldilocks-asm`）と統一する。Lean package namespace はリポ名に対する
CamelCase（`CodecAsm`/`CryptoAsm`/`QuicAsm`）とし、p2p-asm の `Libp2pAsm` は README の
互換性注記どおり維持する。

| 対象リポジトリ | 内容（移動する現行モジュール） | namespace |
| --- | --- | --- |
| **codec-asm**（新規） | M1 層（QUIC varint・unsigned varint・buffer resolver・protobuf uint64）+ SAsm encode helpers（`Refinement/AsmCodec` 系）。既存の全入力証明は随伴 | `CodecAsm` |
| **crypto-asm**（新規） | M2a（SHA-256/512・HMAC・HKDF 一般）、M2b 汎用部（AES-128・GHASH・GCM）、M2c 全部（X25519・Ed25519・P-256・secp256k1・RSA 検証・DER/ASN.1・証明書構造・時刻）。**TLS label 展開は quic-asm 側** | `CryptoAsm` |
| **quic-asm**（新規） | M2b 的 QUIC 鍵（Initial/更新鍵・nonce・PN・packet protection・Retry）、M3 全部、接続状態機械、loopback tests、証明書チェーン認証 | `QuicAsm` |
| **p2p-asm**（本体・スリム化して残置） | ASM 核（M0 残部）、multistream/Ping（M4）、libp2p 認証（canonical PeerID/PublicKey protobuf）、M5 fixtures 接続 | `Libp2pAsm` |

現存家族との帰属に変更はない: SSZ は leanSSZ（型付き Merkle 化）/ ssz-asm（RV64 ASM
落とし込みの将来候補）に帰属し、p2p-asm に複製しない。gossipsub FV の調査資産は
[libp2p-fv][libp2p-fv] のままで、p2p-asm 側に gossipsub コードは存在しない。
[LeanAsm][leanasm-repo] は凍結スタックのピン先として全リポから参照される。

### 6.2 依存方向（裁定）

```text
        {LeanAsm, Kraken}
          ▲              ▲
          │              │
   crypto-asm      codec-asm
   (CryptoAsm)     (CodecAsm)
          ▲              ▲
          └──► quic-asm ◄┘
             (QuicAsm)
                 ▲
                 │
             p2p-asm (Libp2pAsm)
```

一方向・循環禁止: `p2p-asm → quic-asm → {crypto-asm, codec-asm} → {LeanAsm, Kraken}`。
開発順序（最終確定）:

1. **① リポジトリ分割 + Kraken 基盤初期構築** — 下流から crypto-asm → codec-asm →
   quic-asm。各 repo は goldilocks-asm 型の Kraken 依存と lantern 型レイアウト
   （§6.5）で立ち上げ、移行した module + proof tests が緑のうちに次へ進む。
   **p2p-asm 内での中間再構成はしない**（二重移行の回避）。
2. **② p2p-asm スリム化 + 残部の Kraken 併存接続** — 残った部分（ASM 核・M0 残部・
   M4 使い側・M5 fixtures）について Kraken/x86-64 接続と LeanAsm/RV64 併存構成を
   仕上げる。
3. **③ Verity への統合** — `docs/asm-standard/ARCHITECTURE.md` を verity に設置し、
   asm family を Verity プログラム（クライアント構成・ドキュメント・CI）へ接続する
   整備。具体的な接続形は②完了時にオーナーと確定する。

GitHub リポジトリの作成（空 repo・public・org 内）と remoting は PM-Verity が実行し、
worker はコード抽出・ビルド検証・PR までを担う（勝手に `gh repo create` はしない）。

### 6.3 実装マップの依存検証（blocker 一覧）

実際の import グラフを確定案に照合した結果、**次の3件が真正の blocker** である
（2026-12-12、base `5f7fd10` の `Libp2pAsm` 全 import 走査に基づく）。

**B1: quic-asm ↔ p2p-asm の循環（multistream/Ping/Limits）**

- 証拠: `Libp2pAsm/Spec/Connection/Conn.lean:3-6` が `Spec.Multistream.{Negotiation,`
  `Lifecycle}` と `Spec.Ping.{Protocol,Lifecycle}` を import。`Spec/Connection/Basic.lean`
  は `Spec.Limits` を import（`recoveryConfig`）。`Refinement/Stream/Framing.lean` は
  `Spec.Multistream.Negotiation` を import。逆方向の p2p-asm 残置側
  （`Codegen/Protocols.lean` とテスト probe）は `Asm.Tls/*`・`Asm.Quic.Wire`・
  `Asm.Stream/*`（quic-asm 帰属）を import する。
- 結果: quic-asm（接続核）→ p2p-asm（multistream/Ping）→ quic-asm（stream/接続）の
  循環が成立し、一方向制約を破る。
- 選択肢: (i) `Spec/Asm/Refinement` の multistream・Ping モジュール族と `Spec.Limits` を
  quic-asm 側に収める（p2p-asm には M4 の「使い側」のみ残す）。(ii) 接続核から
  multistream/ping の結合を剥がし、p2p-asm 上層で再結成する（`Conn.lean` の再構成 =
  裁定が避けた中間再構成に近い）。
- 推奨: (i)。loopback tests（ping 往復込み）も quic-asm に自然に随伴する。

**B2: 凍結スタック・共通 ASM 基盤が横断層になる**

- 証拠: 新規3リポ全てが凍結基盤を import する。`Rv64/Execution`・`Rv64/Logic/*`
  （例: `Refinement/AsmDer/Encode*` が `Rv64.Logic.Parser*` ×6、`Refinement/AsmBuffer/`
  `Programs` が `Rv64.Logic.WordMemory/RelocationTrace/Complete` ×3、
  `Refinement/Quic/{Wire.Machine,Recovery.Instructions}` が `Rv64.Execution` +
  `Refinement.Registers` ×4、`Refinement/Identity` が `Rv64.Logic.Parser*`）、
  `Refinement.AsmCodec.EncodeArithmetic` / `Refinement.AsmProtobuf.ReadBounds`
 （DER・AsmBuffer 証明が参照）、`Asm.Basic`（Asm.Buffer・Asm.Crypto が参照）、
  `Spec.Abi.Buffer`。さらに汎用 helper が Crypto/Quic 名前空間に混在する:
  `Asm/Crypto/Util.lean`（SAsm frame/imm helpers。`Asm.Codec.ProtobufVarint`・
  `Asm.Crypto.TlsKdf`・`Rv64.Logic.Parser*` からも import）、`Asm/Crypto/Link.lean`、
  `Asm/Crypto/Quic/Common.lean`（span descriptor。`Asm/Identity/X509/Common` からも
  import）。
- 結果: 共通基盤に帰属先がないと、新規リポ → p2p-asm の辺が発生して循環になるほか、
  C→Z（`Asm.Codec.ProtobufVarint → Asm.Crypto.Util`）と Z→Q（`Asm.Identity.X509.Common`
  `→ Asm.Crypto.Quic.Common`）の辺は共通層の帰属がないことに由来する。
- 選択肢: (α) 凍結 RV64 基盤（`Rv64/*`・`Refinement/{Registers, AsmCodec encode
  helpers, AsmProtobuf}`・`Asm/Basic`・`Spec/Abi`）と汎用 helper（`Util`・`Link`・span
  descriptor）を codec-asm に同居させ、**codec-asm を最下位ノードとする**。(β)
  共通基盤を LeanAsm 上流へ寄与する（1 回の上流 PR・LeanAsm 側のスコープ承認要）。
- 推奨: (α)。移動が 1 リポで完結し、抽出順序の調整（基盤込みの codec-asm を先に）も
  「下流から」原則と整合する。

**B3: 証明書構造と canonical PublicKey/PeerID の結合**

- 証拠: `Spec/Identity/Certificate/Types.lean`・`Asm/Identity/Certificate/Common.lean` が
  `Spec/Asm Identity.PublicKey` を import。`Refinement/Identity/{PeerProgram,Progress}`
  も同様。
- 結果: 裁定（証明書構造 → crypto-asm / canonical PublicKey・PeerID protobuf →
  p2p-asm）のままだと crypto-asm → p2p-asm の辺が生じる。証明書の鍵文法
  （subjectPublicKeyInfo）が libp2p canonical PublicKey の解析に依存するため。
- 選択肢: (i) `Identity/{PublicKey, Peer*}` モジュール群を crypto-asm に収める
  （PeerID を key codec の一部とする。チェーン認証の「使い側」は裁定どおり
  quic-asm（接続認証）と p2p-asm（M5 fixture 接続）に残す）。(ii) 証明書側の鍵文法を
  汎用解析に再切断する（コード改変が必要）。
- 推奨: (i)。

軽微な調整（blocker ではない。帰属の明示で解消）:
- `Refinement/Crypto/Composition.lean → Spec.Crypto.TlsKdf` は quic-asm 帰属（M2→M3 の組成）。
- `Refinement/Crypto/Quic/*`（QUIC 鍵の対応証明）は quic-asm 帰属（裁定の M2b QUIC 鍵と一括）。
- `Asm/Identity/X509/Common → Asm.Crypto.Quic.Common` は B2(α) で span descriptor 基盤へ帰属替え。
- `Tests/Streams` は multistream/Ping（M4）のテストとして p2p-asm 残置、QUIC stream 前段の
  試験は quic-asm 側に分けて置く。

B1=(i)・B2=(α)・B3=(i) の解消が承認されれば、裁定の分割は循環ゼロで実装できる
（全辺が「新規3リポ間」と「下層リポ → {LeanAsm, Kraken}」に収束することを import 走査で
確認済み）。

### 6.5 リポジトリ内レイアウト（lantern 家族構成を参考・コードは取り込まない）

bitminetech/lantern 家族のリポジトリ構成をレイアウトの参考にする。**コード・検証
スタックは取り込まない**。asm-libp2p の conn / gossip / mux / score といったファイル
分割粒度は、後フェーズの waggle 関連モジュールの粒度参考にするのみ（waggle 層の
分割設計時に再考、本計画では読み込まない）。

各新規リポ（codec-asm / crypto-asm / quic-asm）とスリム化した p2p-asm は同型構成:

```text
<repo>/
  asm/          ISA 別サブディレクトリ
    rv64/       LeanAsm 系の凍結パス（現行 Refinement/asm 資産の随伴先）
    x86-64/     Kraken 第一適用先（Kraken 検証 .S・PR #5 系の差分資産）
  lean/         Spec（純 Lean 参照意味論）と証明資産（現行 Tests/ の proof 資産の帰属先）
  platform/     ホスト ABI・ランナー、実行基盤の薄いアダプタ
  tests/        テスト実行体・差分 snapshot・ベクトル
  bench/        命令数・資源測定
  docs/         リポ固有設計・契約（家族標準 ARCHITECTURE.md は verity を参照）
```

`asm/rv64` は LeanAsm 凍結パスの資産（現行レイアウトで言う Rv64/・Refinement の
証明随伴物）を受け、Lean package namespace はリポごとの裁定（`CodecAsm`/`CryptoAsm`/
`QuicAsm`/`Libp2pAsm`）を維持するためディレクトリ名と独立にする。Kraken は x86-64
先行適用（`asm/x86-64`）であり、risc-v 対応着陸までは rv64 フォルダへの full 再編はしない
（§1 の二本立て）。

**家族標準は既存リポ `NyxFoundation/verity` の中に置く**（新規リポは3つのみ）:
`docs/asm-standard/ARCHITECTURE.md`（verity 側。frontmatter 必須。正確なパスは docs/
配下のこの位置とする）。bitminetech/asm-standard が private であるため、同内容を
verity 内のこの文書で家族標準とし、各 family リポ（codec-asm / crypto-asm / quic-asm /
p2p-asm）の README は `NyxFoundation/verity@<sha>/docs/asm-standard/ARCHITECTURE.md`
をコミットでピンして参照する。README ピンの更新は worker の抽出 PR 内で行う。目次案:

1. 目的と適用範囲（各リポがピンする単一標準・家族マップ）
2. ABI（呼出規約・一ポインタ C ABI・System V frame・Kraken SysV/Win64/AAPCS64 との対応）
3. registers 配列入口（32-word レジスタコンテキスト、a0 の意味、エントリ署名と呼出規則）
4. メモリ契約（領域/resolveBuffer・所有権・世代・権限 flags・design.md §5.3 の集約）
5. Limits（唯一の設定元・整合検査・§5.4 の集約）
6. ISA 対応範囲（rv64 = LeanAsm 33 命令 profile の凍結 / x86-64 = Kraken 経路・PR #5 変換の
   未証明性 / risc-v 対応着陸時の再評価点）
7. 検証の単位（leaf 契約・全入力対応・差分 snapshot・Kraken 検証 .S・proof test 群の組合せ）
8. 変更手順（標準変更時の各リポ追随・レビュー運用）

### 6.4 実行順序（裁定と blocker 解消の位置づけ）

1. **base 帰属の確定**（B2(α) の承認）。blocker 解消の承認が抽出作業の先行条件である。
2. **crypto-asm の切り出し**。GitHub リポ作成は PM-Verity。凍結資産ごと移動し
   lake build + proof test 群緑。
3. **codec-asm の切り出し**（基盤込みの場合は基盤を含む）。
4. **quic-asm の切り出し**（crypto-asm・codec-asm を require。B1(α) 承認済み前提）。
5. **p2p-asm スリム化**（残置の依存付け替え。ASM 核・M4 使い側・M5 fixtures・
   後フェーズの waggle/WOOF 定義のみ残す）。
6. Kraken ベースの立ち上げは各新リポの抽出時に行い、p2p-asm 内での中間再構成はしない。

## 7. pq-devnet-5 対応層の骨格（本スコープ外・後フェーズの計画）

この節は「後のフェーズでやること」の留め書きであり、**現行スコープでは実装しない**。

### 7.1 waggle v1 / WOOF v1（定義のみ・証明は別フェーズ）

**実施記録（2026-12-13）**: 本項のうち Lean 定義とワイヤ形式（符号化・復号）は Phase 2 として
実装済み（`Libp2pAsm/{Waggle,Woof}/{Types,Constants,Codec,Snappy,Framing}.lean`。実装台帳の
「waggle v1 / WOOF v1 wire層」および `Tests/Wire/` を参照）。定理証明は本計画どおり
仕様ピン（#732 / EIPs PR #12792）確定後の Phase 4 に留保したまま、wire 層の差分テストで緑を維持している。
マージ前のオーナー要件（2026-12-12）として devnet 生態系の実クライアント4実装
（sigp/waggle-rs・sukunrt/go-waggle・kamilsa/lighthouse `leanvm-proof-broadcast` 分岐・
本リポ）とのバイト相互運用 54/54 件と snappy block format codec（純 Lean、
将来の codec-asm 昇格第一候補）を追加実装した（`Tests/Wire/external/README.md`、実装台帳参照）。
状態機械・Push/Announce/Request/Serve（Phase 3）と証明（Phase 4）は未着手。

- waggle（トピック購読 = 専用 stream `/waggle/1.0` 表記の確認を待つ（§12 A6）、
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
| 退役（新規コード側のみ） | LeanAsm 重複層の新規使用: 新規プロトコル実装では `Rv64/SAsm`・`isaProfile` gating・RV64/ x64 emit を作らない | Kraken 検証 x86-64 と LeanAsm RV64 凍結パスの二本立てを守り、既存証明スタック・凍結資産の削除は行わない |
| 維持（凍結・移動のみ） | `Refinement/*`・`Rv64/*`・既存 `Asm/*` routine と差分テスト、ASM 基盤 helpers | crypto-asm への資産移籍は「捨てない」不変。移動で改変しない（B2(α) 承認後は基盤も codec-asm へ） |
| 追加 | Kraken lake 依存（`[[require]]` + smoke exe; 本 spike） | rev ピン `7f5cad11` |
| 追加（抽出単位） | `codec-asm`・`crypto-asm`・`quic-asm` リポジトリ（GitHub 作成は PM-Verity、抽出と PR は worker） | §6.1・§6.2 の裁定 |
| 追加（後フェーズ） | waggle/WOOF 定義モジュール（p2p-asm 残置側） | §7 |
| 改訂 | design.md §10 の M5 後候補（req/resp 併記で gossipsub 表記を waggle/WOOF に寄せ）・§11 参照ピン台帳 | docs 単位で |
| 削除なし | Ping・multistream・stream・clock・kernel・PeerID 語彙（B3(i) 承認なら Peer* と PublicKey は crypto-asm 移籍） | 継続 |

## 9. リスク

| リスク | 明細 | 緩和 |
| --- | --- | --- |
| Kraken が pre-alpha | API 変動・rev ピン必須。Kraken HEAD（7f5cad11）は stable ツールチェーン不可（§3.2 実測）だが、家族ピン 58b530af は v4.35.0 stable で運用実績がある（goldilocks-asm・本 spike） | 家族ピン（58b530af）を Kraken 依存の一次標準とし、smoke exe で毎ビルド接続性を確認。alpha 後にピン更新手順を定める |
| nightly 全面移行の回避 | Kraken HEAD 追随だと nightly が必要になるが、家族ピンにより stable v4.35.0 のままで済む（§10.1 実測: v4.33→v4.35 差分は互換修正ゼロで通過） | family は Kraken 58b530af に統一。Kraken HEAD 追随は alpha 後の定期手順とする |
| x86-64 変換が未証明 | PR #5 は差分緑だが定理なし・scalar・レジスタコンテキスト ABI（memory sandbox でない）。**OPEN のまま** | Kraken 化で .S 検証経路に置き換える前提。それまで PR #5 変換器は凍結保守 |
| PR #5 未マージ + レビュー予算 | master と PR #5 で LeanAsm ピンが不整合（`f8be877` vs `c55ebfef`）。台帳記載の設計レビュー 3 回消費後の差分はパネル未レビュー | マージ時にピンを統一。本計画の単位ごとに lake build + 既存 proof test 群を通し、変更単位を小さく保つ |
| QEMU 依存 | 差分テストは qemu-riscv64/qemu-x86_64 要件。環境により未導入（PR #5 の検証記録にも註記） | Kraken の runner/SDE 経路へ並行移行できる構成にする |
| 分割作業 | ゴール移動・履歴の重複・CI 再構築 | §6.4 の順序（依存が少ない下流から分割）で、各単位を独立 PR 化。証明スタックは移動のみで改変しない |

## 10. マイルストーン（各単位の受け入れ条件）

| 単位 | 内容 | 受け入れ条件 | 状態 |
| --- | --- | --- | --- |
| K-1 baseline spike（本ブランチ実施済み） | goldilocks-asm 型 Kraken 依存（v4.35.0 + `58b530af`）+ smoke exe | 全 `lake build`（660 ジョブ）緑、`lake exe libp2p-asm-tests` 緑（93 PASS）、axiom 監査緑、smoke 緑 | **完了**（§10.1） |
| K-2 Kraken で leaf 1 本 | 例: unsigned varint decode の x64 .S を Kraken で検証 + 既存差分テストと突合 | Kraken 検証成功、該当 routine の snapshot 差分緑 | 未着手 |
| ①-1 crypto-asm 抽出 | crypto-asm 立ち上げ（goldilocks 型 Kraken 依存 + lantern 型レイアウト）+ 資産移動 | 移動後の `lake build` + 対応 proof test 群緑（分割元・先両方） | 未着手（blocker 3件の承認が先行条件） |
| ①-2 codec-asm 抽出 | codec-asm 立ち上げ（B2 承認なら凍結基盤込み） | 同上 | 未着手 |
| ①-3 quic-asm 抽出 | quic-asm 立ち上げ（crypto-asm・codec-asm を require。B1 承認前提） | 同上 | 未着手 |
| ② p2p-asm スリム化 | 残置（ASM 核・M0 残部・M4 使い側・M5 fixtures）の依存付け替え + Kraken/x86-64 接続と LeanAsm/RV64 併存の整備 | 全体ビルド + proof test 群緑、新規3リポへの一方向依存確認 | 未着手 |
| ③ Verity 統合 | `docs/asm-standard/ARCHITECTURE.md` 設置 + asm family を Verity プログラムに接続 | 接続形は②完了時にオーナーと確定 | 未着手 |
| （後フェーズ） | waggle/WOOF Lean 定義（§7） | 定義 + ビルド緑（証明はしない） | **wire層のみ完了**（Phase 2、2026-12-13。`lake build` 緑、`libp2p-asm-tests` 161 PASS、`Tests/Wire/check.py` 526/526、axioms・smoke 緑。証明はピン後 Phase 4）。定義の精細は実装台帳参照 |
| （後フェーズ） | Kraken 上での証明再構築 / (b) ISA 再マップ | 別フェーズの計画を先に承認 | 本スコープ外 |

各単位の共通義務: 実装の前に受入れ条件を満たす範囲だけを変えること、
`sorry` や未証明 axiom の新設をしないこと、削除の対象を §8 のとおりに限定すること。

### 10.1 K-1 spike の結果（2026-12-12 実測、`feat/kraken-foundation`）

- **goldilocks-asm 型パターン（最終状態）**: `lean-toolchain = leanprover/lean4:v4.35.0`
  + Kraken Git 依存 `58b530af382b0739e72531ff0a153f284b792873` + smoke exe
  （`Tests/KrakenSmoke.lean`、goldilocks と同一の 4 モジュール import 面）。
  `lake build` 660 ジョブ全成功、`lake exe libp2p-asm-tests` 93 PASS（FAIL なし）、
  `lake exe libp2p-asm-kraken-smoke` 緑。axiom 監査（`Tests.Axioms`）は defaultTargets
  に含まれ、公理依存は propext/Quot.sound のまま。
- **予備検証（参考）**: Kraken HEAD `7f5cad11` + nightly-2026-09-21 でも全ビルド
  （1,107 ジョブ = 本リポ 660 + Kraken 83 + smoke ほか）成功、同一テスト群 93 PASS。
  stable では Kraken HEAD は不可（§3.2 実測）であり、家族ピン（goldilocks 型
  v4.35.0 + 58b530af）を採用する。
- **ツールチェーン互換の注記**: 現リポは Lean v4.33.0 から v4.35.0 への差分の影響を受けず
  （追加の互換修正なし）。goldilocks-asm が lakefile で課す `autoImplicit = false` を
  本リポに同時適用はしない（`Spec/Crypto/Basic.lean` 等の auto-bound implicit 依存で
  失敗するため。新規リポでは採用する家族標準として asm-standard に記載する）。

## 11. オーナー判断点

| id | 判断点 | 推奨 |
| --- | --- | --- |
| A1 | **blocker 3件の解消**（§6.3: B1=(i) multistream/Ping/Limits を quic-asm へ、B2=(α) 凍結基盤込みで codec-asm を最下位に、B3=(i) PublicKey/Peer* を crypto-asm へ） | 推奨通りの一括承認。これが抽出作業の先行条件 |
| A2 | Kraken rev ピンの運用（現 `7f5cad11`。alpha 前の追随頻度） | 必要時のみ手動更新（K-1 はこの rev で固定） |
| A3 | 凍結スタックの最終退役時期 | K-9 進捗を見てから判定。本計画では保守停止・削除なし |
| A4 | namespace 確認（`CodecAsm`/`CryptoAsm`/`QuicAsm`、`Libp2pAsm` 維持） | 確定案のままで問題ないかの確認 |
| A5 | GitHub リポジトリ作成と remoting の実行タイミング（codec-asm / crypto-asm / quic-asm の3件のみ。①の段階） | いずれも PM-Verity が作成（worker は `gh repo create` を実行しない）。家族標準は新規リポではなく `NyxFoundation/verity@<sha>/docs/asm-standard/ARCHITECTURE.md` に置き、各 README をコミットでピン（README 更新は worker） |
| A6 | spike 失敗時の fallback（nightly 既存ツリーが壊れた場合） | blocker 報告後、Kraken 改 rev・vendor backport・本家 stable 対応待ちの 3 択（K-1 結果で確認済み: 成功なら不要） |
| 後フェーズ | protocol ID 表記（原典 `/waggle/1.0` vs 運用側記述 `/waggle/1.0.0`）、署名/委員会判定の抽象化境界、SSZ 帰属（leanSSZ vs ssz-asm） | §7 に留め書き。pq-devnet-5 層着手時の最初の判断 |

## 12. 参照・ピン台帳

| 参照 | リビジョン | 対象 | 状態 |
| --- | --- | --- | --- |
| [Kraken][kraken] | **`58b530af382b0739e72531ff0a153f284b792873`**（goldilocks-asm 家族ピン、v4.35.0 対応面） | x64 semantics・Tactics・Sep・PrintATT の限定 import | ✓ spike でピン |
| Kraken HEAD 参考ピン | `7f5cad11d41b42308c103ff80b2f1d8855846be0`（nightly-2026-09-21 必須。実測で全ビルド成功） | 将来の追随候補。alpha 後に再評価 | 参考 |
| bitminetech/lantern 家族 | — | リポ・レイアウトと分割粒度の参考（コード・検証スタックは取り込まない） | 参考のみ（§6.5） |
| NyxFoundation/verity `docs/asm-standard/ARCHITECTURE.md` | verity 側の family revision でピン | 家族標準（目次案 §6.5）。各 README から `verity@<sha>` でコミットピン | 配置場所確定（§6.5 目次案） |
| LeanAsm | `f8be877a3018dd4338589a00f41d76d1b36a1876`（master）/ `c55ebefef6...`（PR #5 側ピン） | 凍結 RV64 証明スタック | 不変。マージ時に統一 |
| [goldilocks-asm][goldilocks-asm] | 依存に取り込まない（ Kraken 依存パターンと Kraken ピンの家族標準の先行例として従う） | x86-64 in-Lean 実装 + Kraken 検証 + ハード実行のパターン | 参照のみ |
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
[goldilocks-asm]: https://github.com/NyxFoundation/goldilocks-asm
[item-240]: item:240

## 13. 抽出確定（2026-12-12、オーナー承認の反映）

Phase 1 の blocker 3件と DAG 修正はオーナー承認済み（2026-12-12）。抽出の確定配置:

| 確定 | 内容 |
| --- | --- |
| B1 | `Spec/Multistream`・`Spec/Ping`・`Spec/Limits`（と対応する Asm/Refinement/Tests）は quic-asm 帰属。p2p-asm は M4 使い側（M5 fixtures・CLI）を残す |
| B2 | 凍結基盤（`Rv64/**`・`Asm/{Basic,Arithmetic}`・`Refinement/{Arithmetic,Registers}`・`Spec/Abi/Buffer`）と汎用 helper（`Asm/Crypto/{Util,Link}`・`Asm/Crypto/Quic/Common` span descriptor）は codec-asm に同梱。**依存グラフに `crypto-asm → codec-asm` の辺を追加**。最終 DAG: `p2p-asm → quic-asm → {crypto-asm, codec-asm}`、`crypto-asm → codec-asm`、下流 LeanAsm/Kraken |
| B3 | `Spec/Identity/PublicKey`・`Asm/Identity/{PublicKey}`・`Refinement/Identity/{Peer*,Progress}` は crypto-asm 帰属。証明書チェーン認証（`Identity/Certificate/Authenticate` と `Asm/Identity/Certificate/Authenticate`）は quic-asm 帰属。p2p-asm 残置は認証利用面（M5 fixtures・CLI） |
| 順序 | crypto-asm → codec-asm → quic-asm → p2p-asm スリム化。p2p-asm 本体の build/tests は抽出中も緑維持（重複は②末尾のスリム化差分で解消、branch+PR）。新規 3 リポは初回内容を直接 master に push（のちは branch+PR） |
| レイアウト実装 | lantern 型の top-level ディレクトリを Lake の `srcDir` 持ち lean_lib で実装: `lean/<Ns>/{Spec,Refinement,Tests}`（lean_lib srcDir=lean）、`asm/rv64/<Ns>/Asm/**`（lean_lib srcDir=asm/rv64）、`platform/`・`tests/`（Python 差分）・`bench/`・`docs/`を同型配置。namespace/モジュール名は `CodecAsm`/`CryptoAsm`/`QuicAsm` へ機械置換 |
