// Interop harness for the sukunrt/go-waggle protobuf messages
// (pb/waggle.pb.go, copied verbatim from sukunrt/go-waggle commit
// 407c855/main), driven by Tests/Wire/interop.py.
package main

import (
	"bufio"
	"fmt"
	"os"
	"strings"

	pb "github.com/woof-interop/waggle-go/pb"
	"google.golang.org/protobuf/proto"
)

func unhex(s string) []byte {
	out := make([]byte, len(s)/2)
	for i := 0; i < len(s)/2; i++ {
		v := 0
		fmt.Sscanf(s[2*i:2*i+2], "%02x", &v)
		out[i] = byte(v)
	}
	return out
}

func hexof(b []byte) string { return fmt.Sprintf("%x", b) }

func main() {
	scanner := bufio.NewScanner(os.Stdin)
	for scanner.Scan() {
		text := strings.TrimSpace(scanner.Text())
		if text == "" {
			continue
		}
		fields := strings.Fields(text)
		args := map[string]string{}
		for _, f := range fields[1:] {
			if i := strings.Index(f, "="); i >= 0 {
				args[f[:i]] = f[i+1:]
			}
		}
		var response string
		switch fields[0] {
		case "sub.enc":
			m := &pb.TopicSubscription{TopicID: unhex(args["topic"])}
			buf, err := proto.Marshal(m)
			if err != nil {
				response = "err encode"
			} else {
				response = "ok " + hexof(buf)
			}
		case "sub.dec":
			payload := unhex(args["hex"])
			m := &pb.TopicSubscription{}
			if err := proto.Unmarshal(payload, m); err != nil {
				response = "err decode"
			} else {
				buf, _ := proto.Marshal(m)
				response = "ok " + hexof(buf)
			}
		case "pieces.enc":
			m := &pb.ObjectPieces{
				ObjectID:       unhex(args["object"]),
				PiecesMetadata: nil,
				Pieces:         nil,
			}
			if v, present := args["meta"]; present {
				m.PiecesMetadata = unhex(v)
			}
			if v, present := args["pieces"]; present {
				m.Pieces = unhex(v)
			}
			buf, err := proto.Marshal(m)
			if err != nil {
				response = "err encode"
			} else {
				response = "ok " + hexof(buf)
			}
		case "pieces.dec":
			payload := unhex(args["hex"])
			m := &pb.ObjectPieces{}
			if err := proto.Unmarshal(payload, m); err != nil {
				response = "err decode"
			} else {
				buf, _ := proto.Marshal(m)
				response = "ok " + hexof(buf)
			}
		default:
			response = "err badargs"
		}
		fmt.Println(response)
	}
}
