package main

type Root = [32]byte

type Checkpoint struct {
	Epoch uint64
	Root  Root
}
type AttestationData struct {
	Slot            uint64
	Index           uint64
	BeaconBlockRoot Root
	Source          Checkpoint
	Target          Checkpoint
}
type Attestation struct {
	AggregationBits []byte          `ssz-index:"0" ssz-type:"progressive-bitlist" ssz-max:"32768"`
	Data            AttestationData `ssz-index:"1"`
	CommitteeBits   [2]byte         `ssz-index:"3" ssz-type:"bitvector" ssz-bitsize:"16"`
}
type AggregateHeader struct {
	AggregatorIndex uint64
	Aggregate       Attestation
	ProofChunksRoot Root
}
type SignedAggregateHeader struct {
	Message   AggregateHeader
	Signature [2404]byte
}
type AggregateID struct {
	Slot            uint64
	AggregatorIndex uint64
	HeaderRoot      Root
}
type Metadata struct {
	Have    [8]byte `ssz-type:"bitvector" ssz-bitsize:"64"`
	Request [8]byte `ssz-type:"bitvector" ssz-bitsize:"64"`
}
type ProofChunk struct {
	Index  uint8
	Chunk  []byte `ssz-max:"16384"`
	Branch [6]Root
}
type AggregatePiece struct {
	Header []SignedAggregateHeader `ssz-max:"1"`
	Chunk  ProofChunk
}
