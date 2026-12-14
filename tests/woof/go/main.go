package main

import (
	"bufio"
	"bytes"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"os"

	dynssz "github.com/pk910/dynamic-ssz"
)

var ssz = dynssz.NewDynSsz(nil)

type Request struct {
	Op   string `json:"op"`
	Kind string `json:"kind"`
	Wire string `json:"wire"`
}
type Response struct {
	OK       bool       `json:"ok"`
	Wire     string     `json:"wire,omitempty"`
	Root     string     `json:"root,omitempty"`
	Chunks   []string   `json:"chunks,omitempty"`
	Branches [][]string `json:"branches,omitempty"`
}

func container(kind string) (any, error) {
	switch kind {
	case "id":
		return new(AggregateID), nil
	case "metadata":
		return new(Metadata), nil
	case "data":
		return new(AttestationData), nil
	case "attestation":
		return new(Attestation), nil
	case "header":
		return new(AggregateHeader), nil
	case "signed":
		return new(SignedAggregateHeader), nil
	case "chunk":
		return new(ProofChunk), nil
	case "piece":
		return new(AggregatePiece), nil
	}
	return nil, errors.New("unknown container")
}
func policy(value any, size int) bool {
	switch v := value.(type) {
	case *ProofChunk:
		return v.Index < 64
	case *SignedAggregateHeader:
		return size <= 6683
	case *AggregatePiece:
		return size <= 23276 && v.Chunk.Index < 64
	}
	return true
}
func wireOracle(kind string, wire []byte) Response {
	value, err := container(kind)
	if err != nil || ssz.UnmarshalSSZ(value, wire) != nil || !policy(value, len(wire)) {
		return Response{}
	}
	encoded, err := ssz.MarshalSSZ(value)
	if err != nil || !bytes.Equal(encoded, wire) {
		return Response{}
	}
	root, err := ssz.HashTreeRoot(value)
	if err != nil {
		return Response{}
	}
	return Response{OK: true, Wire: hex.EncodeToString(encoded), Root: hex.EncodeToString(root[:])}
}
func branch(levels [][]Root, index int) []string {
	result := make([]string, 6)
	for depth := range result {
		node := levels[depth][(index>>depth)^1]
		result[depth] = hex.EncodeToString(node[:])
	}
	return result
}
func proofOracle(proof []byte) Response {
	if len(proof) > 1<<20 {
		return Response{}
	}
	size := (len(proof) + 63) / 64
	result := Response{OK: true, Chunks: make([]string, 64), Branches: make([][]string, 64)}
	var leaves [64]Root
	for i := range leaves {
		chunk := proof[min(i*size, len(proof)):min((i+1)*size, len(proof))]
		leaves[i] = sha256.Sum256(chunk)
		result.Chunks[i] = hex.EncodeToString(chunk)
	}
	root, err := ssz.HashTreeRoot(&leaves)
	if err != nil {
		return Response{}
	}
	levels := [][]Root{leaves[:]}
	for count := 64; count > 1; count /= 2 {
		next := make([]Root, count/2)
		for i := range next {
			pair := append(append([]byte{}, levels[len(levels)-1][i*2][:]...), levels[len(levels)-1][i*2+1][:]...)
			next[i] = sha256.Sum256(pair)
		}
		levels = append(levels, next)
	}
	if root != levels[6][0] {
		panic("SSZ vector root disagrees with inclusion tree")
	}
	result.Root = hex.EncodeToString(root[:])
	for i := range leaves {
		result.Branches[i] = branch(levels, i)
	}
	return result
}
func respond(request Request) Response {
	wire, err := hex.DecodeString(request.Wire)
	if err != nil || len(wire) > (1<<20)+1 {
		return Response{}
	}
	if request.Op == "chunks" {
		return proofOracle(wire)
	}
	if request.Op == "ssz" {
		return wireOracle(request.Kind, wire)
	}
	return Response{}
}
func main() {
	scanner := bufio.NewScanner(os.Stdin)
	scanner.Buffer(make([]byte, 4096), 3<<20)
	writer := bufio.NewWriter(os.Stdout)
	defer writer.Flush()
	for scanner.Scan() {
		var request Request
		result := Response{}
		if json.Unmarshal(scanner.Bytes(), &request) == nil {
			result = respond(request)
		}
		encoded, err := json.Marshal(result)
		if err != nil {
			panic(err)
		}
		fmt.Fprintln(writer, string(encoded))
	}
	if err := scanner.Err(); err != nil {
		fmt.Fprintln(os.Stderr, "invalid oracle request stream")
		os.Exit(1)
	}
}
