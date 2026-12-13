//! Interop harness for the WOOF v1 wire types of EIP-8529 as implemented by
//! the lighthouse `leanvm-proof-broadcast` branch (kamilsa/lighthouse
//! @01554a2, consensus/types/src/{attestation,pq}). The serializer is the
//! client's own `ethereum_ssz` / `ssz_types` stack at the branch's pinned
//! revisions, and the snappy block codec is the client's own `snap` crate.
//! The structs below copy the client's field definitions verbatim (Slot =
//! u64, Hash256 from tree_hash); only the fork's EthSpec/superstruct
//! plumbing is reduced away, which does not affect wire bytes.

pub mod woof_types {
    use ssz::{BitVector, Decode, Encode, ProgressiveBitList};
    use ssz_derive::{Decode, Encode};
    use ssz_types::{FixedVector, VariableList};
    use tree_hash::Hash256;
    use typenum::{U1, U16, U6, U64};

    pub type TotalProofChunks = U64;
    pub type MaxProofChunkSize = typenum::U16384;

    /// `TOTAL_PROOF_CHUNKS`, `PROOF_CHUNK_INCLUSION_PROOF_DEPTH` and
    /// `MAX_PROOF_CHUNK_SIZE` as in the client's pq/proof_chunk.rs.
    pub const TOTAL_PROOF_CHUNKS: usize = 64;
    pub const PROOF_CHUNK_INCLUSION_PROOF_DEPTH: usize = 6;
    pub const MAX_PROOF_CHUNK_SIZE: usize = 16384;

    /// The client's `XmssSignature`: `ByteVector[2404]` with the raw-byte
    /// fixed-size SSZ encoding of crypto/xmss (a 2404-byte newtype; the
    /// impl_bytes_traits! shape without the typenum alias).
    #[derive(Debug, Clone, PartialEq)]
    pub struct XmssSignature(pub [u8; 2404]);

    impl ssz::Encode for XmssSignature {
        fn is_ssz_fixed_len() -> bool {
            true
        }
        fn ssz_fixed_len() -> usize {
            2404
        }
        fn ssz_bytes_len(&self) -> usize {
            2404
        }
        fn ssz_append(&self, buf: &mut Vec<u8>) {
            buf.extend_from_slice(&self.0);
        }
    }

    impl ssz::Decode for XmssSignature {
        fn is_ssz_fixed_len() -> bool {
            true
        }
        fn ssz_fixed_len() -> usize {
            2404
        }
        fn from_ssz_bytes(bytes: &[u8]) -> Result<Self, ssz::DecodeError> {
            if bytes.len() != 2404 {
                return Err(ssz::DecodeError::InvalidByteLength {
                    len: bytes.len(),
                    expected: 2404,
                });
            }
            let mut array = [0u8; 2404];
            array.copy_from_slice(bytes);
            Ok(Self(array))
        }
    }

    /// Fork's Checkpoint (fixed container).
    #[derive(Debug, Clone, PartialEq, Encode, Decode)]
    pub struct Checkpoint {
        pub epoch: u64,
        pub root: Hash256,
    }

    /// Fork's AttestationData (fixed container, 128 bytes).
    #[derive(Debug, Clone, PartialEq, Encode, Decode)]
    pub struct AttestationData {
        pub slot: u64,
        pub index: u64,
        pub beacon_block_root: Hash256,
        pub source: Checkpoint,
        pub target: Checkpoint,
    }

    /// Fork's `Attestation` Pq variant: aggregation_bits
    /// (ProgressiveBitList), data, committee_bits (BitVector of the pq
    /// preset MAX_COMMITTEES_PER_SLOT_PQ = 16 for mainnet).
    #[derive(Debug, Clone, PartialEq, Encode, Decode)]
    pub struct Attestation {
        pub aggregation_bits: ProgressiveBitList,
        pub data: AttestationData,
        pub committee_bits: BitVector<U16>,
    }

    pub type CommitteeBits = BitVector<U16>;

    /// Fork's `AggregateHeader` = `AggregateAndProofPq`.
    #[derive(Debug, Clone, PartialEq, Encode, Decode)]
    pub struct AggregateHeader {
        pub aggregator_index: u64,
        pub aggregate: Attestation,
        pub proof_chunks_root: Hash256,
    }

    /// Fork's `SignedAggregateHeader` = `SignedAggregateAndProofPq`.
    #[derive(Debug, Clone, PartialEq, Encode, Decode)]
    pub struct SignedAggregateHeader {
        pub message: AggregateHeader,
        pub signature: XmssSignature,
    }

    /// Fork's `AggregateId`.
    #[derive(Debug, Clone, PartialEq, Encode, Decode)]
    pub struct AggregateId {
        pub slot: u64,
        pub aggregator_index: u64,
        pub header_root: Hash256,
    }

    /// Fork's `ProofChunk`.
    #[derive(Debug, Clone, PartialEq, Encode, Decode)]
    pub struct ProofChunk {
        pub index: u8,
        pub chunk: VariableList<u8, MaxProofChunkSize>,
        pub chunk_inclusion_proof: FixedVector<Hash256, U6>,
    }

    /// Fork's `ProofChunkMetadata` (BitVector[64] each).
    #[derive(Debug, Clone, PartialEq, Encode, Decode)]
    pub struct ProofChunkMetadata {
        pub have: BitVector<U64>,
        pub request: BitVector<U64>,
    }

    /// Fork's `AggregatePiece` (signed_header list limit 1).
    #[derive(Debug, Clone, PartialEq, Encode, Decode)]
    pub struct AggregatePiece {
        pub signed_header: VariableList<SignedAggregateHeader, U1>,
        pub chunk: ProofChunk,
    }
}


use self::woof_types::*;
use ssz::{BitVector, Decode, Encode};
use ssz::ProgressiveBitList;
use snap::raw::{Decoder, Encoder};
use ssz_types::{FixedVector, VariableList};
use std::collections::HashMap;
use std::io::{BufRead, Write};
use tree_hash::Hash256;
use typenum::{U1, U16, U6, U64};

fn unhex(s: &str) -> Vec<u8> {
    (0..s.len() / 2)
        .map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap())
        .collect()
}

fn hexof(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{:02x}", b)).collect()
}

fn hash256(hex: &str) -> Hash256 {
    let bytes = unhex(hex);
    if bytes.len() != 32 {
        panic!("bad root");
    }
    Hash256::from_slice(&bytes)
}

fn attestation_data(args: &HashMap<&str, &str>) -> AttestationData {
    AttestationData {
        slot: args.get("dslot").unwrap().parse().unwrap(),
        index: args.get("dindex").unwrap().parse().unwrap(),
        beacon_block_root: hash256(args.get("bb").unwrap()),
        source: Checkpoint {
            epoch: args.get("dse").unwrap().parse().unwrap(),
            root: hash256(args.get("sr").unwrap()),
        },
        target: Checkpoint {
            epoch: args.get("dte").unwrap().parse().unwrap(),
            root: hash256(args.get("tr").unwrap()),
        },
    }
}

fn bitindices(text: Option<&str>) -> Vec<usize> {
    match text {
        None => vec![],
        Some(t) if t.is_empty() => vec![],
        Some(t) => t.split(',').filter_map(|p| p.parse().ok()).collect(),
    }
}

fn committee_bits(indices: &[usize]) -> BitVector<U16> {
    let mut bits = BitVector::<U16>::new();
    for index in indices {
        bits.set(*index, true).unwrap();
    }
    bits
}

fn signed_header(args: &HashMap<&str, &str>) -> SignedAggregateHeader {
    let width: usize = args.get("abitsw").unwrap().parse().unwrap();
    let indices = bitindices(args.get("abits").copied());
    let mut aggregation_bits = ProgressiveBitList::with_capacity(width);
    for index in indices {
        aggregation_bits.set(index, true).unwrap();
    }
    let mut signature = XmssSignature([0u8; 2404]);
    let sig = unhex(args.get("sig").unwrap());
    for (i, b) in sig.into_iter().enumerate() {
        signature.0[i] = b;
    }
    SignedAggregateHeader {
        message: AggregateHeader {
            aggregator_index: args.get("aggindex").unwrap().parse().unwrap(),
            aggregate: woof_types::Attestation {
                aggregation_bits,
                data: attestation_data(args),
                committee_bits: committee_bits(&bitindices(args.get("cbits").copied())),
            },
            proof_chunks_root: hash256(args.get("proot").unwrap()),
        },
        signature,
    }
}

fn proof_chunk(args: &HashMap<&str, &str>) -> ProofChunk {
    let proof_bytes = unhex(args.get("proof").unwrap());
    let branch: Vec<Hash256> = (0..6)
        .map(|i| Hash256::from_slice(&proof_bytes[i * 32..(i + 1) * 32]))
        .collect();
    ProofChunk {
        index: args.get("idx").unwrap().parse().unwrap(),
        chunk: VariableList::new(unhex(args.get("chunk").unwrap())).unwrap(),
        chunk_inclusion_proof: FixedVector::new(branch).unwrap(),
    }
}

fn aggregate_piece(args: &HashMap<&str, &str>) -> AggregatePiece {
    let header = if args.contains_key("noheader") {
        let mut list = VariableList::<SignedAggregateHeader, U1>::new(vec![]).unwrap();
        list
    } else {
        VariableList::new(vec![signed_header(args)]).unwrap()
    };
    AggregatePiece {
        signed_header: header,
        chunk: proof_chunk(args),
    }
}

fn decode_reencode<T: Encode + Decode>(
    payload: &[u8],
    encode: impl Fn(T) -> Vec<u8>,
) -> String {
    match T::from_ssz_bytes(payload) {
        Ok(value) => format!("ok {}", hexof(&encode(value))),
        Err(_) => "err decode".to_string(),
    }
}

fn main() {
    let stdin = std::io::stdin();
    for line in stdin.lock().lines() {
        let line = line.unwrap();
        let text = line.trim().to_string();
        if text.is_empty() {
            continue;
        }
        let tokens: Vec<&str> = text.split_whitespace().collect();
        let mut args: HashMap<&str, &str> = HashMap::new();
        for token in &tokens[1..] {
            if let Some(eq) = token.find('=') {
                args.insert(&token[..eq], &token[eq + 1..]);
            }
        }
        let response = match tokens[0] {
            "aggid.enc" => {
                let value = AggregateId {
                    slot: args.get("slot").unwrap().parse().unwrap(),
                    aggregator_index: args.get("index").unwrap().parse().unwrap(),
                    header_root: hash256(args.get("root").unwrap()),
                };
                format!("ok {}", hexof(&value.as_ssz_bytes()))
            }
            "aggid.dec" => decode_reencode(
                &unhex(args.get("hex").unwrap()),
                |v: AggregateId| v.as_ssz_bytes(),
            ),
            "meta.enc" => {
                let mut have = BitVector::<U64>::new();
                for index in bitindices(args.get("have").copied()) {
                    have.set(index, true).unwrap();
                }
                let mut request = BitVector::<U64>::new();
                for index in bitindices(args.get("request").copied()) {
                    request.set(index, true).unwrap();
                }
                let value = ProofChunkMetadata { have, request };
                format!("ok {}", hexof(&value.as_ssz_bytes()))
            }
            "meta.dec" => decode_reencode(
                &unhex(args.get("hex").unwrap()),
                |v: ProofChunkMetadata| v.as_ssz_bytes(),
            ),
            "shdr.enc" => format!("ok {}", hexof(&signed_header(&args).as_ssz_bytes())),
            "ahdr.enc" => {
                let mut full_args = args.clone();
                full_args.entry("sig").or_insert_with(|| Box::leak("d3".repeat(2404).into_boxed_str()));
                format!("ok {}", hexof(&signed_header(&full_args).message.as_ssz_bytes()))
            }
            "ahdr.dec" => match AggregateHeader::from_ssz_bytes(&unhex(args.get("hex").unwrap())) {
                Ok(value) => format!("ok {}", hexof(&value.as_ssz_bytes())),
                Err(_) => "err decode".to_string(),
            },
            "shdr.dec" => decode_reencode(
                &unhex(args.get("hex").unwrap()),
                |v: SignedAggregateHeader| v.as_ssz_bytes(),
            ),
            "chunk.enc" => format!("ok {}", hexof(&proof_chunk(&args).as_ssz_bytes())),
            "chunk.dec" => decode_reencode(
                &unhex(args.get("hex").unwrap()),
                |v: ProofChunk| v.as_ssz_bytes(),
            ),
            "piece.enc" => {
                let piece = aggregate_piece(&args);
                format!("ok {}", hexof(&piece.as_ssz_bytes()))
            }
            "piece.dec" => match AggregatePiece::from_ssz_bytes(&unhex(args.get("hex").unwrap())) {
                Ok(value) => format!("ok {}", hexof(&value.as_ssz_bytes())),
                Err(error) => format!("err {:?}", error),
            },
            "snap.enc" => {
                let payload = unhex(args.get("hex").unwrap());
                format!("ok {}", hexof(&Encoder::new().compress_vec(&payload).unwrap()))
            }
            "snap.dec" => {
                let payload = unhex(args.get("hex").unwrap());
                format!("ok {}", hexof(&Decoder::new().decompress_vec(&payload).unwrap_or_default()))
            }
            _ => "err badargs".to_string(),
        };
        println!("{}", response);
    }
}
