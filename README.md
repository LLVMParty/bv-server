# bv-server

bv-server is a bit-vector expression service for binary analysis. Tools that lift machine code, for symbolic execution, deobfuscation, or IR experiments, send `QF_BV` expressions as a compact DAG, and the server solves, optimizes, or simplifies them.

It targets projects where client projects need bit-vector queries but should avoid embedding solver build systems. A client constructs a flat binary DAG, sends a length-prefixed request, and receives a model, unsat core, optimum value, or simplified expression. The server owns the solver and simplifier integrations.

## Clients

- C++: header-only C++17 package under `cpp/`.
- Python: dependency-free package under `python/`, installable with pip's `#subdirectory=python` support.
- Rust: `bv-wire` crate with an idiomatic `Context`/term/`Client` API; protocol internals are isolated for the server.

## Backends

- Solve and optimize: [`z3`](https://docs.rs/z3/latest/z3/), [`binbit`](https://github.com/bint-disasm/binbit), and the standalone `qfbvsmtrs` crate.
- Simplify: [Rumba](https://github.com/thalium/rumba) for supported 64-bit-or-smaller MBA expression islands, optionally chained with a local or remote VibeSynth HTTP/HTTPS service (`BV_SERVER_VIBESYNTH_URL` + optional `BV_SERVER_VIBESYNTH_API_KEY`, supporting up to 128-bit arithmetic, shifts, rotates, extracts/concats/extends, comparisons, `ite`, and polynomial/ARX MBAs with independent `mba_proof` verification over pooled persistent keep-alive connections).
- Text compatibility: SMT-LIB `QF_BV` scripts are parsed into the same binary IR used by binary clients.

The binary protocol is the main API. SMT-LIB support exists for tooling compatibility and test reuse.

## Expression format

Expressions are stored as one contiguous binary buffer:

- nodes are fixed-size records in topological order;
- children are typed integer references into the node array;
- symbol names and wide constants live in a blob table;
- the buffer contains no pointers.

This layout makes requests cheap to copy, send, validate, hash, cache, and replay. The server validates the buffer and translates the flat DAG into backend-specific terms.

Scope is limited to quantifier-free bit-vectors and Booleans. That covers the formulas commonly emitted by lifters, binary-analysis tools, and symbolic-execution engines.

## Build

```sh
cargo build --workspace
```

## Run the server

```sh
cargo run -p bv-server -- 127.0.0.1:9123
```

If no address is provided, the server listens on `127.0.0.1:9123`. Clients use `BV_SERVER_ADDRESS=<host>:<port>` as their default connection target, falling back to `127.0.0.1:9123` when the variable is unset.

Requests use length-prefixed frames:

```text
u32 little-endian payload length
payload bytes
```

Payload formats:

- binary `BVSQ` request produced by `bv-wire` or one of the clients;
- SMT-LIB script as UTF-8 text.

## Request recording

The server records every handled binary request/response pair to a local SQLite corpus for replay and regression testing. SMT-LIB requests are recorded after successful lowering to the same binary wire request used by binary clients.

Default database:

```text
~/.bv-server/recordings.db
```

Override the database with `BV_SERVER_RECORD_DB`:

```sh
BV_SERVER_RECORD_DB=/tmp/bv-recordings.db cargo run -p bv-server -- 127.0.0.1:9123
```

Set `BV_SERVER_RECORD_DB` to an empty value to disable recording:

```sh
BV_SERVER_RECORD_DB= cargo run -p bv-server -- 127.0.0.1:9123
```

Rows are deduplicated by the BLAKE3 hash of the canonical binary request, with request and response `request_id` fields zeroed so equivalent requests share one entry. Existing rows are left unchanged.

The `backend` column names the backend that produced the response: the winner of the solver race (`z3`, `binbit`, `qfbvsmtrs`) or the simplifier (`rumba`). It is NULL for error responses, requests rejected before reaching a backend, and rows recorded before the column existed. For example:

```sh
sqlite3 ~/.bv-server/recordings.db "SELECT backend, count(*) FROM recordings GROUP BY backend"
```

To import the old file-tree corpus from `~/.smt-server/requests` into the SQLite database:

```sh
cargo run -p bv-server -- migrate-recordings
```

Custom migration paths are supported:

```sh
cargo run -p bv-server -- migrate-recordings /path/to/requests /tmp/bv-recordings.db
```

## Upgrading from smt-server

This project used to be called smt-server, and its wire format used the magics `SMTQ` (request), `SMTR` (response) and `SMT\0` (expression buffer). The current magics are `BVSQ`, `BVSR` and `BV\0\0`; the protocol is otherwise unchanged.

- **Old clients keep working.** The server accepts `SMTQ` requests and answers them with `SMTR` responses (and `SMT\0` expression buffers). Clients from this repository send only the new magics, so they need a bv-server, not an old smt-server.
- **Recordings carry over.** On startup, if `~/.bv-server/recordings.db` does not exist but `~/.smt-server/recordings.db` does, the server copies the old database into place; the old file is left unchanged. Any database opened by the server is then upgraded once (tracked by `PRAGMA user_version`): rows are rewritten to the new magics and re-keyed, so old and new clients share recordings and cache entries.
- **Environment variables** were renamed from `SMT_SERVER_*` to `BV_SERVER_*`. `SMT_SERVER_RECORD_DB` is still honoured, with a deprecation warning, when `BV_SERVER_RECORD_DB` is unset; the others (`SMT_SERVER_ADDRESS`, `SMT_SERVER_TEXT_QFBVSMTRS_BUDGET_MS`) must be renamed.
- **Package names:** `smt-wire` → `bv-wire` (Rust crate; Python package and module `bv_wire`; C++ header `<bv_wire/bv_wire.hpp>`, namespace `bv_wire`, CMake package `bv_wire`), `smt-qfbv-smtlib` → `bv-smtlib`, `smt_z3_server.py` → `bv_z3_server.py`. The C++ base exception `smt_error` is now `bv_error`.

## Python client example

The Python client can be installed with `pip install 'git+https://github.com/LLVMParty/bv-server.git#subdirectory=python'` or used directly by adding `python/` to `PYTHONPATH`.

```python
import bv_wire as bv

ctx = bv.Context()
x = ctx.bv_var("x", 8)
ctx.assert_(ctx.bv_eq(x, 42))

with bv.Client() as client:
    response = client.solve(ctx)  # want_model=True by default

print(response.status)       # Status.SAT
if response.model is not None:
    for var, value in response.model.items():
        print(f"{var.name} = {hex(int(value))}")

# Dump a self-contained SMT-LIB script for debugging or external solvers.
print(ctx.to_smt2())          # includes check-sat/get-model by default
```

## Simplification example

`SIMPLIFY` requests send one expression root and return a typed term in a fresh result context:

```python
import bv_wire as bv

ctx = bv.Context()
x = ctx.bv_var("x", 64)
target = x + 0

with bv.Client() as client:
    simplified = client.simplify(target)

if simplified.term is not None:
    print(simplified.term.to_smt2())  # full expansion by default
```

`str(term)` still prints a one-layer debug view; use `term.to_smt2(depth=0)` for the same depth-limited form explicitly.

## SMT-LIB text example

A text frame can contain an SMT-LIB script:

```smt2
(set-logic QF_BV)
(declare-const x (_ BitVec 8))
(assert (= x #x2a))
(check-sat)
(get-value (x))
```

The text frontend supports declarations, assertions, named assertions, `check-sat`, `check-sat-assuming`, `get-model`, `get-value`, `get-unsat-core`, `let`, and common bit-vector operations. It rejects stateful incremental commands such as `push` and `pop`.

```python
with bv.Client() as client:
    print(client.smt2(script))
```

The full Python walkthrough is in `python/example.py`.

## Rust client

```rust
use bv_wire::{Client, Context, Status};

let ctx = Context::new();
let x = ctx.bv_var("x", 8).unwrap();
ctx.assert_(&ctx.bv_eq(&x, 42u64).unwrap()).unwrap();

let mut client = Client::connect_default().unwrap();
let response = client.solve(&ctx).unwrap();
println!("{:?}", response.status);
if response.status == Status::Sat {
    if let Some(model) = response.model {
        println!("x = {:?}", model.get_bv(&x));
    }
}
```

A matching Rust walkthrough is in `crates/bv-wire/examples/example.rs`.

## C++ client

The C++ helper is a dependency-free C++17 header:

```cpp
#include <bv_wire/bv_wire.hpp>

bv_wire::Context ctx;
auto x = ctx.bv_var("x", 8);
ctx.assert_(ctx.bv_eq(x, 42u));

bv_wire::Client client;
auto response = client.solve(ctx);
```

A matching C++ walkthrough is in `cpp/tests/example.cpp`. On Windows/MSVC the header requests `Ws2_32.lib` automatically. With MinGW, link with `-lws2_32` when using `Client`.

## Standalone qfbvsmtrs CLI

```sh
cargo run -p qfbvsmtrs -- path/to/query.smt2
```

If no path is supplied, `qfbvsmtrs` reads SMT-LIB from stdin. The default SAT backend is `splr` (CDCL). `varisat` and the internal DPLL solver are selectable through `Config::with_sat_backend`.

Benchmark runner:

```sh
cargo run -p qfbvsmtrs --bin qfbvsmtrs_bench -- path/to/query.smt2
```

## Test

```sh
cargo test --workspace
cargo clippy --workspace --all-targets -- -D warnings
python3 python/tests/test_python_client.py
cmake -S cpp -B target/cpp-cmake
cmake --build target/cpp-cmake
```

See `docs/qfbvsmtrs-validation.md` for maintainer validation gates and corpus-running notes.

## Repository layout

- `crates/bv-wire` — Rust high-level client API plus server-side wire-format internals and validators.
- `crates/qfbvsmtrs` — standalone pure-Rust `QF_BV` bit-blasting solver crate and CLI.
- `crates/bv-server` — TCP server, Rumba simplifier integration, solver backend integration, SMT-LIB frontend.
- `python` — Python client package and tests.
- `cpp` — C++17 header-only package, CMake target, and tests.
- `docs/architecture.md` — current crate/server/backend architecture.
- `docs/client-api.md` — Python, C++, and Rust client API notes.
- `docs/bv-wire-protocol.md` — binary wire protocol reference.
- `docs/smtlib-frontend.md` — shared QF_BV SMT-LIB frontend behavior.
- `docs/qfbvsmtrs-design.md` — pure-Rust solver design.
- `docs/qfbvsmtrs-validation.md` — validation gates and latest corpus status.
