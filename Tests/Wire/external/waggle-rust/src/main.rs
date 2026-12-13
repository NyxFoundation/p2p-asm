//! Interop harness for the sigp/waggle-rs protobuf messages (TopicSubscription
//! and ObjectPieces, field numbers 1..4, proto2-explicit semantics), driven by
//! Tests/Wire/interop.py. The wire types come verbatim from sigp/waggle-rs
//! commit 8024c63 (the prost-generated waggle.pb.rs); this binary only feeds
//! hex lines to the generated serializers.

mod pb;

use self::pb::waggle_pb::{ObjectPieces, TopicSubscription};
use prost::Message;
use bytes::Bytes;
use std::collections::HashMap;
use std::io::{BufRead, Write};

fn unhex(s: &str) -> Bytes {
    (0..s.len() / 2)
        .map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap())
        .collect::<Vec<u8>>()
        .into()
}

fn hexof(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{:02x}", b)).collect()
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
            "sub.enc" => match args.get("topic") {
                Some(topic) => {
                    let message = TopicSubscription { topic_id: unhex(topic).to_vec() };
                    let mut buf = Vec::new();
                    message.encode(&mut buf).unwrap();
                    format!("ok {}", hexof(&buf))
                }
                None => "err badargs".to_string(),
            },
            "sub.dec" => match args.get("hex") {
                Some(hex) => {
                    let payload = unhex(hex);
                    match TopicSubscription::decode(payload.as_ref()) {
                        Ok(value) => {
                            let mut buf = Vec::new();
                            value.encode(&mut buf).unwrap();
                            format!("ok {}", hexof(&buf))
                        }
                        Err(_) => "err decode".to_string(),
                    }
                }
                None => "err badargs".to_string(),
            },
            "pieces.enc" => {
                let object = args.get("object").map(|v| unhex(v)).unwrap_or_default();
                let meta = args.get("meta").map(|v| unhex(v));
                let pieces = args.get("pieces").map(|v| unhex(v));
                let message = ObjectPieces {
                    object_id: object,
                    pieces_metadata: meta,
                    pieces,
                };
                let mut buf = Vec::new();
                message.encode(&mut buf).unwrap();
                format!("ok {}", hexof(&buf))
            }
            "pieces.dec" => match args.get("hex") {
                Some(hex) => {
                    let payload = unhex(hex);
                    match ObjectPieces::decode(payload.as_ref()) {
                        Ok(value) => {
                            let mut buf = Vec::new();
                            value.encode(&mut buf).unwrap();
                            format!("ok {}", hexof(&buf))
                        }
                        Err(_) => "err decode".to_string(),
                    }
                }
                None => "err badargs".to_string(),
            },
            _ => "err badargs".to_string(),
        };
        println!("{}", response);
    }
}
