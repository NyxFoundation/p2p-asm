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

func objectsDescriptor() (protoreflect.MessageDescriptor, error) {
	fields := make([]*descriptorpb.FieldDescriptorProto, 0, 3)
	for i, name := range []string{"objectID", "piecesMetadata", "pieces"} {
		label := descriptorpb.FieldDescriptorProto_LABEL_OPTIONAL
		if i == 0 {
			label = descriptorpb.FieldDescriptorProto_LABEL_REQUIRED
		}
		fields = append(fields, &descriptorpb.FieldDescriptorProto{
			Name: proto.String(name), Number: proto.Int32(int32(i + 2)),
			Type: descriptorpb.FieldDescriptorProto_TYPE_BYTES.Enum(), Label: label.Enum(),
		})
	}
	file, err := protodesc.NewFile(&descriptorpb.FileDescriptorProto{
		Name: proto.String("waggle-objects.proto"), Syntax: proto.String("proto2"),
		MessageType: []*descriptorpb.DescriptorProto{{Name: proto.String("ObjectPieces"), Field: fields}},
	}, nil)
	if err != nil {
		return nil, err
	}
	return file.Messages().ByName("ObjectPieces"), nil
}

func objectsResult(schema protoreflect.MessageDescriptor, data []byte, encoding bool) (string, error) {
	message := dynamicpb.NewMessage(schema)
	if err := (proto.UnmarshalOptions{AllowPartial: true}).Unmarshal(data, message); err != nil {
		return "6", nil
	}
	if !message.Has(schema.Fields().ByNumber(2)) {
		return "7", nil
	}
	if encoding {
		wire, err := (proto.MarshalOptions{Deterministic: true}).Marshal(message)
		return "0 " + hex.EncodeToString(wire), err
	}
	result := "0"
	for _, number := range []protoreflect.FieldNumber{2, 3, 4} {
		field := schema.Fields().ByNumber(number)
		value := "absent"
		if message.Has(field) {
			value = hex.EncodeToString(message.Get(field).Bytes())
			if value == "" {
				value = "-"
			}
		}
		result += " " + value
	}
	return result, nil
}

func runObjects(encoding bool) error {
	schema, err := objectsDescriptor()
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
		result, err := objectsResult(schema, data, encoding)
		if err != nil {
			return err
		}
		if _, err := fmt.Fprintln(output, result); err != nil {
			return err
		}
	}
	if err := scanner.Err(); err != nil {
		return err
	}
	return output.Flush()
}
