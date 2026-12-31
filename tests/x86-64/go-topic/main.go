// The oracle uses ordinary protobuf unmarshalling, without the legacy S-1 policy.
package main

import (
	"bufio"
	"encoding/hex"
	"fmt"
	"os"

	"google.golang.org/protobuf/proto"
	"google.golang.org/protobuf/reflect/protodesc"
	"google.golang.org/protobuf/reflect/protoreflect"
	"google.golang.org/protobuf/types/descriptorpb"
	"google.golang.org/protobuf/types/dynamicpb"
)

func descriptor() (protoreflect.MessageDescriptor, error) {
	file, err := protodesc.NewFile(&descriptorpb.FileDescriptorProto{
		Name: proto.String("waggle-topic.proto"), Syntax: proto.String("proto2"),
		MessageType: []*descriptorpb.DescriptorProto{{
			Name: proto.String("TopicSubscription"),
			Field: []*descriptorpb.FieldDescriptorProto{{
				Name: proto.String("topicID"), Number: proto.Int32(1),
				Type:  descriptorpb.FieldDescriptorProto_TYPE_BYTES.Enum(),
				Label: descriptorpb.FieldDescriptorProto_LABEL_REQUIRED.Enum(),
			}},
		}},
	}, nil)
	if err != nil {
		return nil, err
	}
	return file.Messages().ByName("TopicSubscription"), nil
}

func decode(schema protoreflect.MessageDescriptor, data []byte) (int, []byte) {
	message := dynamicpb.NewMessage(schema)
	// AllowPartial distinguishes absent required fields from malformed records.
	if err := (proto.UnmarshalOptions{AllowPartial: true}).Unmarshal(data, message); err != nil {
		return 6, nil
	}
	field := schema.Fields().ByNumber(1)
	if !message.Has(field) {
		return 7, nil
	}
	return 0, message.Get(field).Bytes()
}

func encode(schema protoreflect.MessageDescriptor, data []byte) (int, []byte, error) {
	message := dynamicpb.NewMessage(schema)
	message.Set(schema.Fields().ByNumber(1), protoreflect.ValueOfBytes(data))
	wire, err := (proto.MarshalOptions{Deterministic: true}).Marshal(message)
	return 0, wire, err
}

func run() error {
	if len(os.Args) == 2 && (os.Args[1] == "objects-decode" || os.Args[1] == "objects-encode") {
		return runObjects(os.Args[1] == "objects-encode")
	}
	encoding := len(os.Args) == 2 && os.Args[1] == "encode"
	if len(os.Args) > 1 && !encoding {
		return fmt.Errorf("usage: go-topic [encode|objects-decode|objects-encode]")
	}
	schema, err := descriptor()
	if err != nil {
		return err
	}
	scanner := bufio.NewScanner(os.Stdin)
	scanner.Buffer(make([]byte, 65536), 2<<20)
	output := bufio.NewWriter(os.Stdout)
	for scanner.Scan() {
		line := scanner.Text()
		if line == "-" {
			line = ""
		}
		data, err := hex.DecodeString(line)
		if err != nil {
			return err
		}
		status, topic := decode(schema, data)
		if encoding {
			status, topic, err = encode(schema, data)
			if err != nil {
				return err
			}
		}
		if _, err := fmt.Fprintf(output, "%d %x\n", status, topic); err != nil {
			return err
		}
	}
	if err := scanner.Err(); err != nil {
		return err
	}
	return output.Flush()
}

func main() {
	if err := run(); err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
}
