// Test-only oracle using Google's protobuf wire parser and encoder.
package main

import (
	"bufio"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"os"

	"google.golang.org/protobuf/encoding/protowire"
)

type request struct {
	Op     string    `json:"op"`
	Kind   string    `json:"kind"`
	Wire   string    `json:"wire"`
	Fields []*string `json:"fields"`
}

type response struct {
	OK         bool      `json:"ok"`
	Wire       string    `json:"wire,omitempty"`
	Descriptor [7]uint64 `json:"descriptor"`
	Fields     []*string `json:"fields,omitempty"`
}

func schema(kind string) (protowire.Number, int) {
	if kind == "topic" {
		return 1, 1
	}
	return 2, 3
}

func encode(r request) response {
	first, count := schema(r.Kind)
	if len(r.Fields) != count || r.Fields[0] == nil {
		return response{}
	}
	var wire []byte
	for i, field := range r.Fields {
		if field == nil {
			continue
		}
		payload, err := hex.DecodeString(*field)
		if err != nil {
			return response{}
		}
		wire = protowire.AppendTag(wire, first+protowire.Number(i), protowire.BytesType)
		wire = protowire.AppendBytes(wire, payload)
	}
	return response{OK: true, Wire: hex.EncodeToString(wire)}
}

func decode(r request) response {
	wire, err := hex.DecodeString(r.Wire)
	if err != nil {
		return response{}
	}
	first, count := schema(r.Kind)
	result := response{OK: true, Fields: make([]*string, count)}
	for offset := 0; offset < len(wire); {
		number, kind, n := protowire.ConsumeTag(wire[offset:])
		if n < 0 || kind != protowire.BytesType || number < first || int(number-first) >= count {
			return response{}
		}
		i := int(number - first)
		if result.Fields[i] != nil {
			return response{}
		}
		offset += n
		payload, m := protowire.ConsumeBytes(wire[offset:])
		if m < 0 || uint64(len(payload)) > 0xffffffff {
			return response{}
		}
		value := hex.EncodeToString(payload)
		result.Fields[i] = &value
		result.Descriptor[0] |= 1 << i
		result.Descriptor[1+2*i] = uint64(offset + m - len(payload))
		result.Descriptor[2+2*i] = uint64(len(payload))
		offset += m
	}
	result.OK = result.Fields[0] != nil
	return result
}

func main() {
	scanner := bufio.NewScanner(os.Stdin)
	scanner.Buffer(make([]byte, 4096), 4*1024*1024)
	out := bufio.NewWriter(os.Stdout)
	defer out.Flush()
	for scanner.Scan() {
		var r request
		result := response{}
		if json.Unmarshal(scanner.Bytes(), &r) == nil && (r.Kind == "topic" || r.Kind == "pieces") {
			if r.Op == "enc" {
				result = encode(r)
			} else if r.Op == "dec" {
				result = decode(r)
			}
		}
		data, _ := json.Marshal(result)
		fmt.Fprintln(out, string(data))
	}
	if scanner.Err() != nil {
		fmt.Fprintln(os.Stderr, "oracle input failed")
		os.Exit(1)
	}
}
