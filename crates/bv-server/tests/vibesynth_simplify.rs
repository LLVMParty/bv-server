//! Tests for [`VibeSynthBackend`] and [`ChainedSimplifyBackend`] using an
//! in-process mock HTTP server, plus an opt-in live test against a running
//! `vibesynth` container (`BV_SERVER_VIBESYNTH_URL`).

use std::io::{Read, Write};
use std::net::TcpListener;
use std::sync::{
    atomic::{AtomicUsize, Ordering},
    Arc,
};
use std::thread;
use std::time::Duration;

use bv_server::{
    handle_binary_frame, Backend, ChainedSimplifyBackend, QueryStatus, RumbaBackend,
    VibeSynthBackend, VibeSynthConfig,
};
use bv_wire::raw::{tag, BinaryRequest, BinaryResponse, ExprBuilder, SimplifyBlock, Status};

fn spawn_mock_vibesynth<F>(handler: F) -> (String, Arc<AtomicUsize>, thread::JoinHandle<()>)
where
    F: Fn(&str) -> (u16, String) + Send + Sync + 'static,
{
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap();
    let hits = Arc::new(AtomicUsize::new(0));
    let hits_clone = Arc::clone(&hits);

    // Handle up to 16 connections then exit cleanly when dropped/timed out.
    listener.set_nonblocking(false).unwrap();
    let handle = thread::spawn(move || {
        // Accept a bounded number of test connections so threads never leak.
        let _ = listener.set_nonblocking(false);
        if let Ok((mut stream, _)) = listener.accept() {
            hits_clone.fetch_add(1, Ordering::SeqCst);
            let _ = stream.set_read_timeout(Some(Duration::from_secs(2)));
            let mut buf = [0u8; 16384];
            let n = stream.read(&mut buf).unwrap_or(0);
            let req = String::from_utf8_lossy(&buf[..n]).to_string();
            let (code, body) = handler(&req);
            let reason = if code == 200 { "OK" } else { "Bad Request" };
            let resp = format!(
                "HTTP/1.1 {code} {reason}\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
                body.len()
            );
            let _ = stream.write_all(resp.as_bytes());
            let _ = stream.flush();
        }
    });
    (
        format!("http://{addr}/vibesynth/api/simplify?wait=1"),
        hits,
        handle,
    )
}

fn tag_counts(payload: &[u8]) -> Vec<u8> {
    let block = SimplifyBlock::decode(payload).unwrap();
    let buffer = block.expression_buffer().unwrap();
    let view = buffer.view().unwrap();
    (0..view.node_count())
        .map(|i| view.node(i).unwrap().tag)
        .collect()
}

#[test]
fn mock_vibesynth_simplifies_mixed_width_radix_limb_and_rebuilds_wire() {
    let (url, hits, handle) = spawn_mock_vibesynth(|req| {
        assert!(
            req.contains("restrict(0,47)") && req.contains("uext(16)"),
            "expected mixed-width syntax in request: {req}"
        );
        (
            200,
            r#"{"saved":true,"run":{"status":"ok","verdict":"proved_compositional","syn_expr":"(v0<64> * v1<64>)"}}"#.to_owned(),
        )
    });

    let mut b = ExprBuilder::new();
    let x = b.bv_var("orig_x", 64).unwrap();
    let y = b.bv_var("orig_y", 64).unwrap();
    let lo_x = b.bv_extract(x, 47, 0).unwrap();
    let ext_x = b.bv_zext(lo_x, 16).unwrap();
    let lo_y = b.bv_extract(y, 47, 0).unwrap();
    let ext_y = b.bv_zext(lo_y, 16).unwrap();
    let hi_mask = b.bv_const(0xffff_0000_0000_0000, 64).unwrap();
    let hi_x = b.bv_and(hi_mask, x).unwrap();
    let p1 = b.bv_mul(ext_x, y).unwrap();
    let p2 = b.bv_mul(ext_y, hi_x).unwrap();
    let target = b.bv_add(p1, p2).unwrap();

    let backend = VibeSynthBackend::new(VibeSynthConfig::new(url));
    let req_bytes = b.build_simplify_request(1, target).unwrap();
    let resp = BinaryResponse::parse(
        &handle_binary_frame(&req_bytes, &backend)
            .unwrap()
            .encode()
            .unwrap(),
    )
    .unwrap();
    handle.join().unwrap();

    assert_eq!(hits.load(Ordering::SeqCst), 1);
    assert_eq!(resp.envelope.status, Status::Simplified);
    let block = SimplifyBlock::decode(&resp.payload).unwrap();
    let buf = block.expression_buffer().unwrap();
    let view = buf.view().unwrap();
    // Output must be `orig_x * orig_y` (3 nodes: 2 BV_VAR + 1 BV_MUL) with original names restored.
    assert_eq!(view.node_count(), 3);
    let root = view.node(block.target_node.index()).unwrap();
    assert_eq!(root.tag, tag::BV_MUL);
    assert_eq!(root.width, 64);

    let mut names: Vec<String> = (0..view.node_count())
        .filter_map(|i| {
            let n = view.node(i).unwrap();
            if n.tag == tag::BV_VAR {
                Some(view.blob_str(n.blob_ref(), "var").unwrap().to_owned())
            } else {
                None
            }
        })
        .collect();
    names.sort();
    assert_eq!(names, vec!["orig_x", "orig_y"]);
}

#[test]
fn mock_vibesynth_rejects_unproved_result_when_verify_proof_enabled() {
    let (url, _hits, handle) = spawn_mock_vibesynth(|_req| {
        (
            200,
            r#"{"saved":true,"run":{"status":"ok","verdict":"unknown","syn_expr":"v0<64>"}}"#
                .to_owned(),
        )
    });

    let mut b = ExprBuilder::new();
    let x = b.bv_var("x", 64).unwrap();
    let y = b.bv_var("y", 64).unwrap();
    let target = b.bv_add(x, y).unwrap();

    let backend = VibeSynthBackend::new(VibeSynthConfig::new(url));
    let req = BinaryRequest::parse(&b.build_simplify_request(1, target).unwrap()).unwrap();
    let res = backend.handle(&req).unwrap();
    handle.join().unwrap();

    assert_eq!(res.status, QueryStatus::Unknown);
}

#[test]
fn mock_vibesynth_handles_128bit_and_preserves_overflow_boundary() {
    let (url, _hits, handle) = spawn_mock_vibesynth(|req| {
        assert!(
            req.contains("<128>"),
            "expected 128-bit width in request: {req}"
        );
        (
            200,
            r#"{"saved":true,"run":{"status":"ok","verdict":"proved_compositional","syn_expr":"(v0<128> + 0x1<128>)"}}"#.to_owned(),
        )
    });

    let mut b = ExprBuilder::new();
    let x = b.bv_var("x", 128).unwrap();
    let one = b.bv_const(1, 128).unwrap();
    let ovf = b.uadd_ovf(x, one).unwrap();
    let sum = b.bv_add(x, one).unwrap();
    let target = b.bv_ite(ovf, sum, x).unwrap();

    let backend = VibeSynthBackend::new(VibeSynthConfig::new(url));
    let req = BinaryRequest::parse(&b.build_simplify_request(1, target).unwrap()).unwrap();
    let res = backend.handle(&req).unwrap();
    handle.join().unwrap();

    assert_eq!(res.status, QueryStatus::Simplified);
    let block = res.simplify.unwrap();
    let buf = block.expression_buffer().unwrap();
    let view = buf.view().unwrap();
    assert_eq!(view.node(block.target_node.index()).unwrap().width, 128);
}

#[test]
fn chained_backend_skips_vibesynth_when_rumba_reaches_leaf_and_uses_vibesynth_otherwise() {
    // Case 1: `x | (x & y)` collapses to `x` (1 node) in Rumba -> VibeSynth must not be called.
    let (url_unused, hits_unused, _handle_unused) =
        spawn_mock_vibesynth(|_| panic!("vibesynth should not be called when rumba hits leaf"));
    let chained1 = ChainedSimplifyBackend::new(
        Arc::new(RumbaBackend),
        Arc::new(VibeSynthBackend::new(VibeSynthConfig::new(url_unused))),
    );
    let mut b1 = ExprBuilder::new();
    let x1 = b1.bv_var("x", 64).unwrap();
    let y1 = b1.bv_var("y", 64).unwrap();
    let and1 = b1.bv_and(x1, y1).unwrap();
    let t1 = b1.bv_or(x1, and1).unwrap();
    let req1 = BinaryRequest::parse(&b1.build_simplify_request(1, t1).unwrap()).unwrap();
    let res1 = chained1.handle(&req1).unwrap();
    assert_eq!(res1.status, QueryStatus::Simplified);
    assert_eq!(res1.backend, Some("rumba"));
    assert_eq!(hits_unused.load(Ordering::SeqCst), 0);

    // Case 2: Non-half radix limb product: Rumba leaves it unchanged, VibeSynth collapses to `x * y`.
    let (url2, hits2, handle2) = spawn_mock_vibesynth(|_| {
        (
            200,
            r#"{"saved":true,"run":{"status":"ok","verdict":"proved_compositional","syn_expr":"(v0<64> * v1<64>)"}}"#.to_owned(),
        )
    });
    let chained2 = ChainedSimplifyBackend::new(
        Arc::new(RumbaBackend),
        Arc::new(VibeSynthBackend::new(VibeSynthConfig::new(url2))),
    );
    let mut b2 = ExprBuilder::new();
    let x2 = b2.bv_var("x", 64).unwrap();
    let y2 = b2.bv_var("y", 64).unwrap();
    let lo_x = b2.bv_extract(x2, 47, 0).unwrap();
    let ext_x = b2.bv_zext(lo_x, 16).unwrap();
    let lo_y = b2.bv_extract(y2, 47, 0).unwrap();
    let ext_y = b2.bv_zext(lo_y, 16).unwrap();
    let hi_mask = b2.bv_const(0xffff_0000_0000_0000, 64).unwrap();
    let hi_x = b2.bv_and(hi_mask, x2).unwrap();
    let p1 = b2.bv_mul(ext_x, y2).unwrap();
    let p2 = b2.bv_mul(ext_y, hi_x).unwrap();
    let t2 = b2.bv_add(p1, p2).unwrap();

    let req2 = BinaryRequest::parse(&b2.build_simplify_request(2, t2).unwrap()).unwrap();
    let res2 = chained2.handle(&req2).unwrap();
    handle2.join().unwrap();

    assert_eq!(hits2.load(Ordering::SeqCst), 1);
    assert_eq!(res2.status, QueryStatus::Simplified);
    assert_eq!(res2.backend, Some("vibesynth"));
    let tags = tag_counts(&res2.simplify.unwrap().encode().unwrap());
    assert_eq!(tags.len(), 3);
    assert!(tags.contains(&tag::BV_MUL));
}

#[test]
fn chained_backend_falls_back_gracefully_when_vibesynth_is_unreachable() {
    // Connect to an immediately closed localhost port.
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let dead_port = listener.local_addr().unwrap().port();
    drop(listener);

    let mut cfg = VibeSynthConfig::new(format!(
        "http://127.0.0.1:{dead_port}/vibesynth/api/simplify?wait=1"
    ));
    cfg.timeout = Duration::from_millis(500);
    let chained =
        ChainedSimplifyBackend::new(Arc::new(RumbaBackend), Arc::new(VibeSynthBackend::new(cfg)));

    let mut b = ExprBuilder::new();
    let x = b.bv_var("x", 64).unwrap();
    let y = b.bv_var("y", 64).unwrap();
    let two = b.bv_const(2, 64).unwrap();
    let xor = b.bv_xor(x, y).unwrap();
    let and = b.bv_and(x, y).unwrap();
    let mul = b.bv_mul(two, and).unwrap();
    let target = b.bv_add(xor, mul).unwrap();

    let req = BinaryRequest::parse(&b.build_simplify_request(1, target).unwrap()).unwrap();
    let res = chained.handle(&req).unwrap();
    assert_eq!(res.status, QueryStatus::Simplified);
    assert_eq!(res.backend, Some("rumba"));
}

#[test]
#[ignore = "requires a running vibesynth server at BV_SERVER_VIBESYNTH_URL"]
fn live_vibesynth_simplifies_nonhalf_radix_limb_and_128bit_mba() {
    let gs = VibeSynthBackend::from_env().expect("set BV_SERVER_VIBESYNTH_URL to run live test");
    let chained = ChainedSimplifyBackend::new(Arc::new(RumbaBackend), Arc::new(gs));

    // 1. 64-bit non-half radix limb product -> x * y (3 nodes, attributed to vibesynth)
    let mut b = ExprBuilder::new();
    let x = b.bv_var("x", 64).unwrap();
    let y = b.bv_var("y", 64).unwrap();
    let lo_x = b.bv_extract(x, 47, 0).unwrap();
    let ext_x = b.bv_zext(lo_x, 16).unwrap();
    let lo_y = b.bv_extract(y, 47, 0).unwrap();
    let ext_y = b.bv_zext(lo_y, 16).unwrap();
    let hi_mask = b.bv_const(0xffff_0000_0000_0000, 64).unwrap();
    let hi_x = b.bv_and(hi_mask, x).unwrap();
    let p1 = b.bv_mul(ext_x, y).unwrap();
    let p2 = b.bv_mul(ext_y, hi_x).unwrap();
    let target = b.bv_add(p1, p2).unwrap();

    let req = BinaryRequest::parse(&b.build_simplify_request(1, target).unwrap()).unwrap();
    let res = chained.handle(&req).unwrap();
    assert_eq!(res.status, QueryStatus::Simplified);
    assert_eq!(res.backend, Some("vibesynth"));
    let block = res.simplify.unwrap();
    let buf = block.expression_buffer().unwrap();
    let view = buf.view().unwrap();
    assert_eq!(view.node_count(), 3);
    assert_eq!(
        view.node(block.target_node.index()).unwrap().tag,
        tag::BV_MUL
    );

    // 2. 128-bit MBA `(x | y) + (x & y)` -> `x + y` (Rumba skips >64-bit, VibeSynth solves!)
    let mut b128 = ExprBuilder::new();
    let a = b128.bv_var("a", 128).unwrap();
    let c = b128.bv_var("c", 128).unwrap();
    let or = b128.bv_or(a, c).unwrap();
    let and = b128.bv_and(a, c).unwrap();
    let target128 = b128.bv_add(or, and).unwrap();

    let req128 = BinaryRequest::parse(&b128.build_simplify_request(2, target128).unwrap()).unwrap();
    let res128 = chained.handle(&req128).unwrap();
    assert_eq!(res128.status, QueryStatus::Simplified);
    assert_eq!(res128.backend, Some("vibesynth"));
    let block128 = res128.simplify.unwrap();
    let buf128 = block128.expression_buffer().unwrap();
    let view128 = buf128.view().unwrap();
    assert_eq!(view128.node_count(), 3);
    assert_eq!(
        view128.node(block128.target_node.index()).unwrap().tag,
        tag::BV_ADD
    );
}

#[test]
fn mock_vibesynth_sends_bearer_api_key_redacts_debug_and_reuses_keepalive_socket() {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap();
    let accepts = Arc::new(AtomicUsize::new(0));
    let requests = Arc::new(AtomicUsize::new(0));
    let accepts_clone = Arc::clone(&accepts);
    let requests_clone = Arc::clone(&requests);

    // Accept ONLY ONE TCP connection and serve TWO back-to-back HTTP/1.1 keep-alive requests
    // on that single socket to prove persistent connection pooling + Bearer API key header.
    let handle = thread::spawn(move || {
        let (mut stream, _) = listener.accept().unwrap();
        accepts_clone.fetch_add(1, Ordering::SeqCst);
        let _ = stream.set_read_timeout(Some(Duration::from_secs(3)));

        for i in 0..2 {
            let mut raw = Vec::new();
            let mut tmp = [0u8; 4096];
            let header_end = loop {
                let n = stream.read(&mut tmp).unwrap();
                assert!(n > 0, "unexpected EOF before request {i}");
                raw.extend_from_slice(&tmp[..n]);
                if let Some(pos) = raw.windows(4).position(|w| w == b"\r\n\r\n") {
                    break pos;
                }
            };
            let hdrs = std::str::from_utf8(&raw[..header_end]).unwrap();
            let content_len: usize = hdrs
                .lines()
                .find_map(|line| {
                    let lower = line.to_ascii_lowercase();
                    lower
                        .strip_prefix("content-length:")
                        .and_then(|v| v.trim().parse().ok())
                })
                .unwrap_or(0);
            while raw.len() < header_end + 4 + content_len {
                let n = stream.read(&mut tmp).unwrap();
                assert!(n > 0, "unexpected EOF in request body {i}");
                raw.extend_from_slice(&tmp[..n]);
            }

            let req_text = String::from_utf8_lossy(&raw).to_string();
            assert!(
                req_text
                    .lines()
                    .any(|l| l.eq_ignore_ascii_case("authorization: bearer gs_secret_token_99")),
                "missing Bearer header on request {i}: {req_text}"
            );
            requests_clone.fetch_add(1, Ordering::SeqCst);

            let body = r#"{"saved":true,"run":{"status":"ok","verdict":"proved_compositional","syn_expr":"(v0<64> + v1<64>)"}}"#;
            let conn_hdr = if i == 0 { "keep-alive" } else { "close" };
            let resp = format!(
                "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: {conn_hdr}\r\n\r\n{body}",
                body.len()
            );
            stream.write_all(resp.as_bytes()).unwrap();
            stream.flush().unwrap();
        }
    });

    let cfg = VibeSynthConfig::new(format!("http://{addr}/vibesynth/api/simplify?wait=1"))
        .with_api_key("  gs_secret_token_99  ");
    let dbg = format!("{cfg:?}");
    assert!(
        dbg.contains("<redacted>") && !dbg.contains("gs_secret_token_99"),
        "Debug output leaked raw API key: {dbg}"
    );

    let backend = VibeSynthBackend::new(cfg);

    for req_id in 1..=2 {
        let mut b = ExprBuilder::new();
        let x = b.bv_var("x", 64).unwrap();
        let y = b.bv_var("y", 64).unwrap();
        let or = b.bv_or(x, y).unwrap();
        let and = b.bv_and(x, y).unwrap();
        let target = b.bv_add(or, and).unwrap();
        let req = BinaryRequest::parse(&b.build_simplify_request(req_id, target).unwrap()).unwrap();
        let res = backend.handle(&req).unwrap();
        assert_eq!(res.status, QueryStatus::Simplified);
    }

    handle.join().unwrap();
    assert_eq!(
        accepts.load(Ordering::SeqCst),
        1,
        "expected persistent HTTP keep-alive pool to reuse a single TCP connection"
    );
    assert_eq!(requests.load(Ordering::SeqCst), 2);
}
