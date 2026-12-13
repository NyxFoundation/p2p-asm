---
title: 実装・検証の台帳
last_updated: 2026-12-13
tags:
  - implementation
  - testing
  - formal-verification
---

# 実装・検証の台帳

## 完了判定

ゴールは[設計書](design.md)のM0〜M5全体である。
以下の部分実装だけで完了とはしない。未実装の機能に対する入口や成功を返すstubは設けない。
現時点のコードは研究・開発用であり、公開ネットワークへ接続する完成品ではない。

| 段階 | 実装・実行 | 形式的検証 | 残る作業 |
| --- | --- | --- | --- |
| M0 | 命令部分集合、領域メモリ、SAsm、エンコード、全33命令のQEMU照合、Limits検査、時計判定の仕様・ASM | レジスタ補題、flatten長、加算の実fetch、fetch/trace/frame/storeの論理、既定Limits、時計全入力のASM対応・所有権・上限 | Linux event ABI、資源制限の実強制、VC合成、ISA対応 |
| M1 | 2種類のvarintと領域参照を仕様・ASMで実装、正常／異常／境界を照合 | 全62／63ビット域の仕様往復、任意の適切な配置／戻り先・包含programにおける4 Codecとbuffer resolverの全入力ASM対応・ABI・メモリ・命令上限 | 登録・解放ライフサイクルの所有権 |
| M2a | SHA-256/SHA-512、HMAC/HKDF、TLS labelの独立仕様・ASM・公開ベクトルを統合 | SHA word演算14件、長さ・構成の補題12件、公理監査 | 全関数のASM対応・所有権・命令上限・定数時間性 |
| M2b | AES-128、GHASH、GCM、QUIC Initial／更新鍵・nonce・packet number・パケット保護・Retryの仕様・ASM | 全256 byteのS-box回路対応、counter・長さ・masked commit・nonce単射の補題 | 全関数の対応・所有権・上限・定数時間性 |
| M2c | X25519、Ed25519、P-256、secp256k1、DER header・証明書構造／時刻、PublicKey protobuf、canonical Peer ID、RSA署名検証の仕様・ASM | Curve25519・Weierstrassの算術／形式補題、protobuf uint64とDER header encode/decodeの全入力ASM対応・ABI・所有範囲・命令上限 | 全関数の対応・所有権・上限・定数時間性、証明書認証 |
| M3 | TLS鍵スケジュール／handshake codec、QUIC packet/frame/TP parser・builder・batch・permission、損失回復の20 APIをライブラリへ統合し再検査 | TLSの構成・境界・実命令断片、wire境界・frame permission、回復の算術・不変量補題18件 | 双方向QUIC/TLSの状態統合、輻輳タイマーの接続統合、障害注入 |
| M4 | stream受信／送信、multistream、Pingの20 leafをライブラリへ統合し再検査 | 算術・状態不変量とstream ordinal 16命令leafの対応 | 接続への統合、資源回収、全体refinement・資源・CT証明 |
| M5 | Go/Rust対向fixtureを固定し、fixture同士の認証・双方向Pingを16組で確認 | ASM核との対応は未成立 | Linux/RV64 ASM核との両方向実通信、台帳全体の監査 |

## レビュー予算の処理

設計レビューは3回で予算を消費した。最新指摘は設計書§12で解消または不採用し、その後の実装差分はパネル未レビューである。
応答なし・HTTP 500・タイムアウトのレビュアーは承認ではない。リポジトリにリモートがなく、作業はlocal-onlyのためGitHub PRは作成しない。未達は本台帳が記録する。

| 最新指摘 | 処理 |
| --- | --- |
| 切り詰めUDPの受信レート上限がない | 解消。§5.4で切り詰め・不正・認証失敗も受信窓へ計上し、飽和時は読み取りを抑制する |
| 壁時計の「許容外」が未定義 | 解消。`Limits.maxWallClockDriftNs` を有限必須とし、無限許容は禁止 |
| 長さ検査前の減算underflow | 解消。§5.3は `length ≤ capacity` 成功後だけ減算する |
| 2^64近傍の範囲検査overflow | 解消。同じ順序と、最終バイトが表現可能な非ラップ条件 |
| 送信トークン枯渇で永久停止 | 解消。§5.2は接続失敗、世代枯渇スロットの退役、空きなしの即時エラー |
| would-blockの予約が非有界 | 解消。`maxPendingSends`、`maxSendWaitNs`、`maxSendAttempts`。期限は延長しない |
| 壁時計異常で全接続を停止 | 解消。壁時計は処理中と新規認証、単調時計異常だけ全接続 |
| 未対応protocol IDの動作が不明 | 解消。§2・§8の長さ付き `na\n`。処理したふりはしない |
| チャンク分割で§6.2が見えない | 不採用。全文に定義があり、レビュー分割の制約 |
| ホストの乱数・送信結果・時刻を信頼 | 不採用。合意した環境契約であり、ホスト侵害への耐性は主張しない |
| 切り詰めUDPの有用部分も受け入れるべき | 不採用。欠損データは全体をdropし、損失回復はQUICが担う |
| AES-256-GCM、ChaCha20、X25519、P-384をMUSTとすべき | 不採用。RFC 8446 §9.1で前三者はSHOULD、P-384はMUSTではない |

証明書認証の統合は完了した（`Spec/Identity.Certificate` が `Spec/Connection.Tls` の
ClientHello／ServerHello 双方の認証と CertificateVerify 照合で動作する）。
接続状態機械も完了した（次節）。損失回復の接続統合も完了した（`Spec.Quic.Recovery`
の reserve/successful/beginAck/resume/-beginLoss-beginDiscard-discardOne/timer/firePto
が `Conn` の emit・ACK・タイマー経路を権威として駆動する。RTT標本・輻輳窓・増幅制限・
鍵破棄も接続を通じて動作する）。予算消費後も残る実装上の未達は、資源カーネルの
統合、ASM核による相互運用、全体のrefinement・資源・定数時間性証明である。
なお Recovery 台帳の保持上限（history 枠の解放）は長寿命接続での未達として残す。

## 接続状態機械（2026-11-07完了）

`Spec/Connection.Basic`、`Spec/Connection.Tls`、`Spec/Connection.Conn` を追加した。

- 3パケット番号空間（Initial／Handshake／Application）、鍵フェーズ更新、
  ACK台帳、ACK以外受信の抑制、重複パケットの合併。
- TLS: ClientHello／ServerHello、EncryptedExtensions、CertificateRequest、
  Certificate、双方のCertificateVerify（役割文脈を含む）、 Finished、
  application secret導出（ServerFinishedまでのtranscript hash）、
  libp2p証明書の自己署名・ホスト署名・Peer ID照合、HRR書き換え。
- QUIC: datagramの併合読み取り、Initial 1200バイト詰め（varint幅成長を含む）、
  変換保護、HP mask、PN再構築、HANDSHAKE_DONE、PATH CHALLENGE/RESPONSE、
  PADDING最小長（HPサンプル要件）、stream frameのFIN/OFF/LENの正確な解釈。
- イベントループ: dial/listener、entropy要求、send結果、受信、クロック、
  ping、close。multistreamの順方向交渉（header→proposal→selected）、
  ping往復、資源上限の適用。
- ループバック試験（`Tests/Connection/Loopback.lean`）: 相互認証、確認、収束、
  ping往復、静穏化を1シナリオで検証。`Tests/Main.lean` で全体81 PASS。

## waggle v1 / WOOF v1 wire層（2026-12-13完了・証明は保留）

waggle v1（libp2p/specs #732 ドラフト r1）と WOOF v1（EIPs PR #12792 / EIP-8529 ドラフト）の
メッセージ型のwire層（符号化・復号）を `Libp2pAsm/Waggle/` と `Libp2pAsm/Woof/`
に実装した。**両仕様ともドラフトで、ピンはTBD。本Phase（Phase 2）に定理証明・Refinementは含まない。**
証明は仕様ピン確定後のPhase 4（家族計画 [kraken-reconfiguration-plan.md](kraken-reconfiguration-plan.md)）で行う。
本ユニットの完了条件は、wire codec・ベクトルテスト・差分ハーネスの実装と、既存全検査（lake、smoke、axioms、QEMU差分）の緑維持である。
gossipsub／req-resp／discv5／ENR／snappy／ピアスコアリングは対象外。`pieces` の SSZ-snappy
圧縮は opaque bytes として透過に扱い、snappy FFI はここでは統合しない。

### 対象型と配置

- `Waggle/Types.lean`: `TopicSubscription`、`ObjectPieces`（protobuf wire shape）。
- `Waggle/Constants.lean`: `protocolId`。骨格の `/waggle/1.0.0` は原典（#732）の `/waggle/1.0` に修正した（計画 A6 の確認点）。
- `Waggle/Codec.lean`: 両メッセージの符号化・復号。field number はドラフト schema どおり（TopicSubscription = field 1、ObjectPieces = fields 2..4）、wire type はすべて length-delimited (2)。
- `Woof/Types.lean`: EIP-8529 忠実に拡張。骨格の `AggregateHeader` は `aggregate.data` を欠く簡略形だったため、署名対象の原典定義（`AggregationBits`／`AttestationData`／`CommitteeBits` を含む `Attestation` 全体）を持つ形に置換。`ProofChunkMetadata` の have/request を SSZ bitvector として `List Bool` で表現。
- `Woof/Constants.lean`（ピン確定時の差分を1化する集約点）: `totalProofChunks`=64、`proofChunkInclusionProofDepth`=6、`maxProofChunkSize`=16384、`xmssSignatureSize`=2404、`maxSignedAggregateHeaderSize`=6683、`maxCommitteesPerSlotPQ`=16。
- `Woof/Codec.lean`: 定義済みレイアウトのバイト直接符号化（汎用SSZ実装は作らない）。
- codec-asm から import したのは protobuf uint64 `ProtobufVarint.decode`（長さ prefix の受信）と multiformats `UnsignedVarint.encode`（最小LEB128の送信）。protobuf の最小符号化と byte 同一のため流用可。

### snappy block format（相互運用で発覚・追加実装）

実クライアントの `pieces` は SSZ-snappy（block format）で圧縮されるため、
純 Lean の snappy block format codec を `Woof/Snappy.lean` に実装した（decode+encode、証明なしは Phase 4 注記のまま）。
配置は pq 層に置いた（`Woof/` 配下）がモジュール自体は generic であり、codec-asm 昇格の
第一候補である（length-delimited bytes helper と同様、docs/kraken-reconfiguration-plan.md §7.1）。
framing 判定は `Woof/Framing.lean`: snappy header の宣言長を `maxPieceLength`
（EIP-8529 ドラフトの 23,276 バイト。外側 offset 2本＋list 内部 offset 1本を含む内訳
= 8 + 4 + 6,683 + 197 + 16,384）で復号前に検査し、復号後に SSZ 復号する。
`chunk.index < 64` の REJECT はアプリ層（Phase 3）のままにしつつ、
`decodeAggregatePieceSnappy ... strict` と `proofChunkIndexInRange` を
オプションの検証 shim として提供した（利用可否の判断は検証側に委譲し、
既定の wire codec は uint8 のまま）。

### AggregatePiece のレイアウト訂正（2026-12-13・相互運用照合の結果）

`signed_header` は `List[SignedAggregateHeader, 1]`（要素は可変長）のため、
list 自身が内部に 4バイトの要素 offset（値 4）を1本持つ。
初版の wire codec はこの内部 offset を欠いていたが、lighthouse 実装との照合で
発覚し、Lean・oracle・ベクトルを訂正した。EIP-8529 の max_piece_length に
内包されていた +4 と整合する。

### snappy の規約注記

- decode は参照実装の規則に倣う: preamble varint は 2^32 未満（≤5 バイト）、
  copy offset は生成済み prefix 内、入力は消費し尽くし、出力長は宣言長と一致。
- 非正準な長形式 literal（長さ 61 未満を 60..63 形式で書く）は google/snappy に合わせ受理する。
  Rust `snap` クレートはここが厳しいが、実クライアントの圧縮器は常に正準形を出すため
  相互運用に影響しない。
- 圧縮器は参照実装と同じ greedy 方式（4バイト語の hash 表、64バイト毎の copy、
  copy-1 は近距離短長、literal は 60 バイト以下ずつ）。バイト一致は要求しない。

### SSZ レイアウト規則（根拠注記）

- 直列化はフィールド順の連結で、可変部の offset（uint32 LE）は**可変フィールドの位置**に置き換わる（SSZ 直列化の規則。EIP-7916 により `ProgressiveBitlist`／`ProgressiveList` の直列化は `Bitlist[N]`／`List[type,N]` と同一）。
- ビット詰めは **LSB-first**（byte の bit i が要素 i*8+j）。bitlist は終端ビット（残り最上位セットビット）つき、bitvector は終端なし。`ProofChunkMetadata` の根拠はこの SSZ 規約。
- 複号側はSSZ規約の検査（offset 値の一致、終端ビットの存在、固定長の一致、ByteList 上限、未使用バイトの排除）を実装する。
- 対象レイアウト:
  - `AggregateID` = 48B = slot(u64 LE) + aggregator_index(u64 LE) + header_root(32B)。
  - `ProofChunkMetadata` = 16B = have(Bitvector[64]) + request(Bitvector[64])。
  - `Attestation` = [offset(4)=134][data:128][committee_bits:2][aggregation bits]。
  - `AggregateHeader` = [aggregator_index:8][offset(4)=44][proof_chunks_root:32][attestation]。
  - `SignedAggregateHeader` = [offset(4)=2408][signature:2404][AggregateHeader]。符号化・複号とも総長 ≤ 6683 を強制。
  - `ProofChunk` = [index:1][offset(4)=197][inclusion proof:192][chunk ≤ 16384]。
  - `AggregatePiece` = [offset(4)=8][offset(4)][signed_header?][chunk]。
- 寸法の相互検証: aggregation bits 2,048 bits の `SignedAggregateHeader` が 2,843 バイト、32,768 bits が 6,683 バイトで、EIP-8529 ドラフト本文に記載の値と一致することをテストで固定した（`Tests/Wire.lean`）。

### 判断事項（ピン確定時に再確認）

| 判断 | 内容 |
| --- | --- |
| protobuf unknown field | ドラフトに定義のない field number / wire type は拒否。proto2 syntax の `required`／`optional` に従い objectID 欠落をエラー化（proto3 相互運用では skip が既定のため原典確認点） |
| 非最短長さ varint | decode は protobuf 規定どおり受理（例: 長さ0の `0x80 0x00`）。encode は最小表現のみ |
| 空ペイロード | タグ付き zero-length フィールドは「存在かつ空」として正格に復号。実装は presence とバイト長（0）を区別 |
| committee_bits 幅 | consensus-specs pq preset `2f2bf712` の `MAX_COMMITTEES_PER_SLOT_PQ = 16`（mainnet）を暫定採用。minimal preset では値が異なるため Constants.lean で1カ所化 |
| chunk index の範囲 | wire層は uint8。EIP の REJECT（index < TOTAL_PROOF_CHUNKS）はアプリ層検証として Phase 3 以降に置く |
| topic 名導出 | `forkTopic` は骨格のまま（fork digest を含むトピック名導出は後フェーズの小モジュール） |
| 昇格候補（codec-asm） | length-delimited bytes field の局所実装（`fieldTag`／`appendField`／`fieldList`）は codec-asm に載せていない。waggle v1 が 2 メッセージを超えて広がる時点で昇格を提出 |
| 昇格候補（SSZ側） | `uint64LE`／`packBits`／offset書き込みなどの primitives は汎用 SSZ（leanSSZ／ssz-asm 帰属）に置かず、WOOF レイアウト用の局所実装のまま。ssz-asm 立ち上げ時に昇格検討 |

### 実行した検査（本ユニット分）

| 検査 | 現行の証拠 |
| --- | --- |
| `lake build` | 全ジョブ成功（wire層は `Tests.Main` の import 経由で既定ビルド対象。骨格の feature flag 注記を更新） |
| `lake exe libp2p-asm-tests` | 161 PASS（既存93 + wire 68）で FAIL なし。
| `python3 Tests/Wire/check.py` | 526/526: Lean driver（`libp2p-asm-wire`）対 独立oracle（`Tests/Wire/oracle.py`）。符号化の完全一致、decode後の 正規化再符号一致、malformed 変異（切り詰め・0ビット終端・オフセット破壊・境界超過）、非最短 varint 受理、境界（空pieces、16,384／16,385、6,683 ちょうど／1バイト超過）を含む |
| `lake env lean Tests/Axioms.lean` | wire層の codec / snappy / framing を監査対象に追加。定理の新設はゼロで、公理は従来の閉集合のまま |
| `lake exe libp2p-asm-kraken-smoke` | 緑 |
| `python3 tests/native/clocks.py` | 509ケースで既存差分経路も緑（wire層改修による波及なしの確認） |
| `python3 Tests/Wire/interop.py` | 54/54: devnet 生態系の実クライアント4実装とのバイト相互運用。Lean + sigp/waggle-rs（Rust・prost 生成型そのまま）+ sukunrt/go-waggle（Go・protobuf-go 生成型そのまま）+ kamilsa/lighthouse `leanvm-proof-broadcast` 分岐（WOOF 型をクライアント自身の `ethereum_ssz`・`ssz_types` で直列化、snappy はクライアントの `snap` クレート）。encode はバイト完全一致、decode は相互復号。ハーネスと借用コードの帰属は `Tests/Wire/external/README.md` |
| snappy 相互運用 | Lean の snappy block codec は python-snappy（google/snappy C 実装）の圧縮結果を復号し、Lean 圧縮結果は python-snappy と lighthouse の `snap` の両方が復号する。圧縮器の選択はフォーマット上の自由（google 参照実装とバイト一致は要求しない）。`Tests/Wire/check.py` の snappy cross-checks 14件 |

## 並列作業員の状況

2026-11-07に証明書認証（feat/streams）と資源カーネル（feat/aead）の作業員がワークスペースのクレジット枯渇で停止した。
認証側はM0〜M1部分凍結（Auth／CertificateVerify／発行のEd25519経路が独立oracle・Spec・全snapshot・GNU・両QEMUで一致。完全な認証は22,765,419命令でquantum 2^24を超えるため、接続核の継続機構が必須）、カーネル側はM1部分凍結（Limits 758・registry・queue 86・request 144・init 16、GNU＋両QEMU。Requests cleanupは未検査）まで到達した。
クレジット回復まで本体で実装を継続する。部分凍結成果物は検証の経過記録であり、完了とは扱わない。

## 現行Codecの契約

- QUIC: RFC 9000 §16。1/2/4/8バイト、値は `0 ≤ n < 2^62`。
  最小幅で出力し、受信時は合法な非最小幅も受理する。
- multiformats: unsigned LEB128、最大9バイト、値は `0 ≤ n < 2^63`。
  非最小表現と9バイト目の継続を拒否する。
- encoder: `a0=value, a1=buffer, a2=capacity` →
  `a0=status, a1=written, a2=0`。失敗時は書き込まない。
- decoder: `a0=buffer, a1=length` →
  `a0=status, a1=value, a2=consumed`。失敗時のvalue/consumedは0。
- status: 0=成功、1=切断／出力容量不足、2=整数overflow、3=非最小unsigned varint。
- ポインタ・長さに対応する領域の所有権・権限は呼び出し側の前提であり、
  未検査の外部整数をこの内部leaf ABIのポインタとして渡してよいわけではない。
- モデルテストのfuel=512とは別に、実fetch／runUntilの普遍的対応定理がある。
  任意の適切なコード配置・戻り先で、QUIC encode/decodeは128/64命令、
  unsigned encode/decodeは160/128命令以内。成功／エラー、ABI保存、外国領域の保持、
  実行途中のstore範囲も含む。詳細は
  [証明契約](../Libp2pAsm/Refinement/AsmCodec/README.md) を参照する。
  包含programの実fetchに対応し、戻るまでleafの外へ出ない。戻り先はleaf外かつ整列済みとし、
  メモリ・コードの非ラップ／分離などの構造的前提を明示する。

## 領域参照の内部ABI

`Asm.resolveBuffer` はcore所有の登録表を参照する。登録表そのものをネットワークから受け取らない。
slotとreferenceはそれぞれ4つのLE64フィールドで、8バイト境界に配置する。
slotはgeneration/base/capacity/flags、referenceはslot/generation/offset/lengthである。
flagsのbit 0がactive、bit 1がwritable。それ以外のbitは不正として拒否する。
長さ検査に成功してから `capacity - length` を計算する。非空領域とone-past-endの
表現可能性を要求するため、空ビューのアドレスもwrapしない。

入口は `a0=table, a1=reference, a2=slot count, a3=write (0/1)`、
出口は `a0=status, a1=address, a2=length`。エラーは両結果を0にする。
statusは1=未知slot、2=失効、3=範囲外、4=不正登録情報、5=読み取り専用。
実際のmapping・寿命・コードとの分離は登録処理の前提であり、アドレスを解決しただけで
OSのmappingや所有権を作り出したという保証ではない。登録・解放のライフサイクルは未実装。

## 実行した検査

`README.md` の手順で再実行できる。

| 検査 | 現行の証拠 |
| --- | --- |
| `lake build` | 成功 |
| `lake exe libp2p-asm-tests` | レジスタ・メモリ・エンコーダ、RFC 9000ベクトル、幅境界、切断位置、varint差分・buffer guards |
| 公理監査 | `Tests/Axioms.lean` と `Refinement/Codec/Axioms.lean`。現行の依存はpropext、Quot.sound、Classical.choiceの範囲 |
| `tests/native/check.py` | 加算68＋最小値68ケースでモデル・独立計算・QEMUを照合 |
| `tests/native/codecs.py` | QUIC 539＋unsigned 662ケースで仕様・モデル・QEMU・guard bytesを照合 |
| `tests/native/buffers.py` | 285ケースで世代・権限・生ABIの不正flags・64ビット境界を照合 |
| `tests/native/isa.py` | 全33命令を693ケースで独立算術・モデル・GNU・QEMUと照合。保存レジスタとメモリguardも確認 |
| `tests/native/clocks.py` | 509ケースでsigned UTC・128-bit経過差・障害／回復を仕様・独立Python・GNU/QEMU・直接encode/QEMUと照合 |
| `Tests/AsmCrypto/check.py` | SHA圧縮85/63ケース、パディング済みhashlibメッセージ各17件、保存レジスタ・guard・消去を両QEMU経路で照合 |
| `Tests/HashCrypto/check.py` | 173ケース、最大HKDF出力8160バイト、TLS labelの7..255バイト制約、全snapshot・消去・失敗原子性を両QEMU経路で照合 |
| `Tests/Aead/check.py` | 160ケース。NIST・cryptography 49.0.0・仕様・実命令・両QEMU経路。失敗時出力保持、tag全byte、保存・消去・アクセス列 |
| `Tests/Curve25519/check.py` と追加2 suite | 196ケース、113トレース組、392 QEMU実行。別途RFC 7748の1,000回反復をSpec・cryptography・両QEMUで照合。全snapshot・消去・アクセス列 |
| `Tests/Der/check.py` | decode 400＋encode 144ケース、うち383をGo ASN.1とも照合。仕様・実命令・両QEMU、全snapshot・headerアクセス範囲 |
| `Tests/Identity/check.py` | protobuf uint64 35＋公開鍵129＋Peer ID 23ケース。125をgo-libp2pとも照合。仕様・実命令・両QEMU、全snapshot・消去・アクセス範囲 |
| `Tests/Weierstrass/check.py` と追加suite | 807ケース、54トレース組、1,614 QEMU実行。P-256／secp256k1の有限体・点・鍵交換・署名、全snapshot・消去・範囲 |
| `Tests/QuicCrypto/check.py` と追加suite | 541ケース、228トレース組、1,538 QEMU実行。RFC9001 A.1–A.4、鍵更新後の元HP鍵保持、全snapshot・消去・範囲 |
| `Tests/CertificateTime/check.py` | decode 297＋encode 229＋有効期間700ケース。Python datetime／Int・Lean Std/Nat仕様・実命令・両QEMU。アドレス上端は別途モデル2件 |
| `Tests/CertificateAlgorithms/check.py` | signature 1,251＋public-key 173ケース。構造的ASN.1仕様と独立したASM認識、GNU／両QEMU・全snapshot |
| `Tests/RSA/check.py` | 241ケース・482 QEMU実行、補助定理24件。PKCS1/PSS SHA256、独立Nat／Python pow／cryptography、全snapshot・消去・範囲 |
| `Tests/Certificate/check.py` | 1,067ケース・2,134 QEMU実行。リンク済みparserの命令位置6,732/7,916（85.04%）を実行。独立構造parser／datetime・Spec・実命令、全snapshot・アクセス・消去。暗号学的認証の検査ではない |
| `Tests/Tls/check.py` と `audit.py` | 本体で7,482ケース・59トレース組・15,082 QEMU実行。Go1.24.1 QUICConnとRFC8448の鍵スケジュール／handshake bytes、36補助定理。TLS FSMは含まない |
| `Tests/QuicWire/check.py` | 5,126ケース・10,252 QEMU実行。quic-go0.59.0と377 codecケース、全snapshot・範囲・消去、123定理の自動公理監査 |
| `Tests/Recovery/audit.py` | 308遷移・616 QEMU実行。18定理のkernel検査・公理監査。PN空間・ACK台帳・RTT/輻輳・パス単位の増幅制限。FSM統合は含まない |
| `Tests/Streams/check.py --native` | 5,469ケース・10,938 QEMU実行。独立Python・Spec・実命令、20 leafの全snapshot・範囲、239定理の自動公理監査。接続統合ではない |
| `Tests/Pipeline/check.py` | Initial鍵導出→unprotect→packet/frame parse→TLS decodeをleafの実lower命令列で連結。5段階1,088,869命令、独立Pythonモデルと全バッファ・スタック消去・保存レジスタ一致。FSM・認証判定は含まない |
| `Tests/ParserProof/Axioms.lean` | 587定理の推移的公理監査。protobuf decode 256、DER decode 129／header encode 157命令の普遍的上限・実fetch・ABI・所有範囲 |
| 公開codegen | 新規42 routineのlower/encodeを単体検査。7系列のCLI生成byteがQEMU検査済み成果物と完全一致 |
| 暗号の参照仕様 | SHA公開ベクトル22件、RFC 4231の7件、RFC 5869 A.1–A.3、追加709件のhashlib/hmac比較 |
| 生成バイト比較 | 各nativeケースでGNUの配置後 `.text.protocol` とLeanエンコーダの全バイトを比較 |
| `tests/interop/check_peers.py` | Go v0.51.0／Rust 0.57.1同士の16組。IPv4/IPv6、両identity・両役割、双方向3 Ping。ASM核の試験ではない |

テスト結果は全入力の形式証明ではない。証明書parser以外のカバレッジや、リポジトリ全体の80%達成は未測定である。
上に明示した定理の対象と、その前提を超えて一般化しない。
命令数・所有メモリの導出上限、定数時間性、相互運用、障害注入、レビューゲートは
未完了の項目として管理し、テスト成功だけで検証済みへ変更しない。
