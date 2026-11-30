//! Small real programs, checked against independent host implementations.

use super::*;
use std::net::Ipv4Addr;

#[test]
fn ipv4_parser_agrees_with_the_standard_library() {
	let source = include_str!("../../../../../../examples/ipv4/main.wx");
	let mut cases: Vec<Vec<u8>> = [
		"",
		".",
		"0.0.0.0",
		"255.255.255.255",
		"127.0.0.1",
		"192.168.1.1",
		"1.2.3",
		"1.2.3.4.5",
		"1..3.4",
		"01.2.3.4",
		"1.2.3.256",
		"1.2.3.000",
		"1.2.3.4 ",
		" 1.2.3.4",
		"+1.2.3.4",
		"1.2.3.-1",
		"1.2.3.4\0",
		"1.2.3.４",
	]
	.into_iter()
	.map(|text| text.as_bytes().to_vec())
	.collect();
	cases.push(vec![255]);
	let mut random = 0x1234_5678u32;
	let mut next = || {
		random ^= random << 13;
		random ^= random >> 17;
		random ^= random << 5;
		random
	};
	for _ in 0..2048 {
		let octets = next().to_be_bytes();
		let valid = Ipv4Addr::from(octets).to_string().into_bytes();
		cases.push(valid.clone());
		// Mutate valid addresses, retaining dots and digit boundaries often.
		for replacement in [b'.', b'0', b'9', b' ', 0, 255] {
			let mut mutated = valid.clone();
			let at = next() as usize % mutated.len();
			mutated[at] = replacement;
			cases.push(mutated);
		}
	}

	for policy in [None, Some(mir::inline::Policy::DEFAULT)] {
		let (mut store, instance) = instantiate_with_policy(source, policy);
		let memory = instance.get_memory(&mut store, "memory").unwrap();
		let parse = instance
			.get_typed_func::<(u32, u32), (i32, u32, u32)>(
				&mut store,
				"parse_bytes",
			)
			.unwrap();
		let memory64 = instance.get_memory(&mut store, "memory64").unwrap();
		let parse64 = instance
			.get_typed_func::<(u64, u64), (i32, u32, u64)>(
				&mut store,
				"parse_bytes64",
			)
			.unwrap();
		let format = instance
			.get_typed_func::<(u32, u32), u32>(&mut store, "format_bytes")
			.unwrap();
		let format64 = instance
			.get_typed_func::<(u32, u64), u64>(&mut store, "format_bytes64")
			.unwrap();
		for text in &cases {
			memory.write(&mut store, 4096, text).unwrap();
			let (ok, address, at) = parse
				.call(&mut store, (4096, text.len() as u32))
				.unwrap_or_else(|error| panic!("{text:?}: {error:?}"));
			let expected = std::str::from_utf8(text)
				.ok()
				.and_then(|text| text.parse::<Ipv4Addr>().ok())
				.map(u32::from);
			assert_eq!(
				(ok != 0).then_some(address),
				expected,
				"input: {text:?}"
			);
			assert!(at <= text.len() as u32, "input: {text:?}");
			memory64.write(&mut store, 4096, text).unwrap();
			let (ok, address, at) = parse64
				.call(&mut store, (4096, text.len() as u64))
				.unwrap_or_else(|error| panic!("memory64 {text:?}: {error:?}"));
			assert_eq!(
				(ok != 0).then_some(address),
				expected,
				"memory64 input: {text:?}"
			);
			assert!(at <= text.len() as u64, "memory64 input: {text:?}");
			if let Some(address) = expected {
				let expected_text = Ipv4Addr::from(address).to_string();
				memory.write(&mut store, 8191, &[0xcc; 17]).unwrap();
				let len = format.call(&mut store, (address, 8192)).unwrap();
				assert_eq!(len as usize, expected_text.len());
				let mut output = [0; 17];
				memory.read(&store, 8191, &mut output).unwrap();
				assert_eq!(output[0], 0xcc);
				assert_eq!(
					&output[1..1 + len as usize],
					expected_text.as_bytes()
				);
				assert!(output[1 + len as usize..].iter().all(|&b| b == 0xcc));

				memory64.write(&mut store, 8191, &[0xcc; 17]).unwrap();
				let len = format64.call(&mut store, (address, 8192)).unwrap();
				assert_eq!(len as usize, expected_text.len());
				memory64.read(&store, 8191, &mut output).unwrap();
				assert_eq!(output[0], 0xcc);
				assert_eq!(
					&output[1..1 + len as usize],
					expected_text.as_bytes()
				);
				assert!(output[1 + len as usize..].iter().all(|&b| b == 0xcc));
			}
		}
	}
	eprintln!(
		"checked {} inputs in 32/64-bit memories under both inlining policies",
		cases.len()
	);
}
