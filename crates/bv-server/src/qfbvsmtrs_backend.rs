use std::collections::HashMap;
use std::sync::mpsc::{self, RecvTimeoutError};
use std::time::{Duration, Instant};

use bv_wire::raw::{
    tag, BinaryRequest, BlobRef, Command, ModelBlock, ModelEntry, OptimizationValueBlock,
    ScalarValue, SimplifyBlock, Sort, UnsatCoreBlock, WireError,
};

use crate::backend::{Backend, QueryResult, SolveContext};

#[derive(Debug, Clone, Default)]
pub struct QfbvsmtrsBackend;

impl Backend for QfbvsmtrsBackend {
    fn name(&self) -> &'static str {
        "qfbvsmtrs"
    }

    fn supports_qfbvsmtrs_text_fallback(&self) -> bool {
        true
    }

    fn handle(&self, request: &BinaryRequest) -> bv_wire::Result<QueryResult> {
        match request.envelope.command {
            Command::Simplify => Ok(QueryResult::simplified(SimplifyBlock {
                expression: request.expression.clone(),
                target_node: request
                    .target_ref()
                    .ok_or_else(|| WireError::invalid("simplify request", "missing target_node"))?,
            })),
            Command::Solve | Command::Minimize | Command::Maximize => solve(request),
        }
    }

    fn handle_with_context(
        &self,
        request: &BinaryRequest,
        context: &SolveContext,
    ) -> bv_wire::Result<QueryResult> {
        if context.is_cancelled() {
            return Ok(QueryResult::unknown(
                "qfbvsmtrs request cancelled before start",
            ));
        }
        match request.envelope.command {
            Command::Simplify => self.handle(request),
            Command::Solve | Command::Minimize | Command::Maximize => {
                solve_with_context(request, context)
            }
        }
    }
}

fn scalar_to_wire(value: &qfbvsmtrs::ScalarValue) -> bv_wire::Result<ScalarValue> {
    match value {
        qfbvsmtrs::ScalarValue::Bool(value) => Ok(ScalarValue::bool(*value)),
        qfbvsmtrs::ScalarValue::Bv { width, bytes } => ScalarValue::bv(*width, bytes.clone()),
    }
}

fn model_to_wire_for_request(
    model: &qfbvsmtrs::Model,
    request: &BinaryRequest,
) -> bv_wire::Result<ModelBlock> {
    let mut values = HashMap::<(String, Sort, u32), ScalarValue>::new();
    for entry in &model.entries {
        let value = scalar_to_wire(&entry.value)?;
        let key = (entry.name.clone(), value_sort(&value), value.width);
        if let Some(existing) = values.insert(key, value.clone()) {
            if existing != value {
                return Err(WireError::invalid(
                    "qfbvsmtrs model",
                    format!("inconsistent values for symbol {:?}", entry.name),
                ));
            }
        }
    }

    let expr = request.expression_view()?;
    let mut entries = Vec::new();
    for index in 0..expr.node_count() {
        let node = expr.node(index)?;
        let (sort, width, name) = match node.tag {
            tag::BV_VAR => (
                Sort::Bv,
                node.width,
                expr.blob_str(BlobRef::from_payload(node.payload), "BV variable")?,
            ),
            tag::BOOL_VAR => (
                Sort::Bool,
                0,
                expr.blob_str(BlobRef::from_payload(node.payload), "Bool variable")?,
            ),
            _ => continue,
        };
        let key = (name.to_owned(), sort, width);
        if let Some(value) = values.get(&key).cloned() {
            entries.push(ModelEntry {
                node_ref: bv_wire::raw::NodeRef::new(sort, index)?,
                value,
            });
        }
    }
    Ok(ModelBlock { entries })
}

fn value_sort(value: &ScalarValue) -> Sort {
    if value.width == 0 {
        Sort::Bool
    } else {
        Sort::Bv
    }
}

fn solve(request: &BinaryRequest) -> bv_wire::Result<QueryResult> {
    let request = request.clone();
    let (worker, _rx) = spawn_worker(request, None)?;
    join_worker(worker)
}

fn solve_with_context(
    request: &BinaryRequest,
    context: &SolveContext,
) -> bv_wire::Result<QueryResult> {
    let cancellation = qfbvsmtrs::CancellationToken::new();
    let (worker, rx) = spawn_worker(request.clone(), Some(cancellation.clone()))?;
    loop {
        if context.is_cancelled() {
            cancellation.cancel();
        }
        match rx.recv_timeout(Duration::from_millis(5)) {
            Ok(()) | Err(RecvTimeoutError::Disconnected) => return join_worker(worker),
            Err(RecvTimeoutError::Timeout) => {}
        }
    }
}

type WorkerHandle = (
    std::thread::JoinHandle<bv_wire::Result<QueryResult>>,
    mpsc::Receiver<()>,
);

fn spawn_worker(
    request: BinaryRequest,
    cancellation: Option<qfbvsmtrs::CancellationToken>,
) -> bv_wire::Result<WorkerHandle> {
    let (tx, rx) = mpsc::sync_channel(1);
    let handle = std::thread::Builder::new()
        .name("qfbvsmtrs-backend".to_owned())
        .stack_size(qfbvsmtrs::DEFAULT_WORKER_STACK_BYTES)
        .spawn(move || {
            let result = solve_on_worker(&request, cancellation);
            let _ = tx.send(());
            result
        })
        .map_err(|err| bv_wire::WireError::invalid("qfbvsmtrs worker", err.to_string()))?;
    Ok((handle, rx))
}

fn join_worker(
    worker: std::thread::JoinHandle<bv_wire::Result<QueryResult>>,
) -> bv_wire::Result<QueryResult> {
    match worker.join() {
        Ok(result) => result,
        Err(_) => Ok(QueryResult::unknown("qfbvsmtrs worker panicked")),
    }
}

fn solve_on_worker(
    request: &BinaryRequest,
    cancellation: Option<qfbvsmtrs::CancellationToken>,
) -> bv_wire::Result<QueryResult> {
    let start = Instant::now();
    let total_budget = (request.envelope.budget_ms != 0)
        .then(|| Duration::from_millis(u64::from(request.envelope.budget_ms)));
    let deadline = total_budget.map(|budget| start + budget);
    let query =
        match qfbvsmtrs::query_from_wire_with_limits(request, deadline, cancellation.as_ref()) {
            Ok(query) => query,
            Err(qfbvsmtrs::Error::Timeout) => {
                let reason = if cancellation
                    .as_ref()
                    .is_some_and(qfbvsmtrs::CancellationToken::is_cancelled)
                {
                    "qfbvsmtrs: cancelled"
                } else {
                    "qfbvsmtrs: budget exhausted"
                };
                return Ok(QueryResult::unknown(reason));
            }
            Err(err) => return Ok(QueryResult::unknown(format!("qfbvsmtrs: {err}"))),
        };
    let budget = match deadline {
        Some(deadline) => match deadline.checked_duration_since(Instant::now()) {
            Some(remaining) if !remaining.is_zero() => Some(remaining),
            _ => return Ok(QueryResult::unknown("qfbvsmtrs: budget exhausted")),
        },
        None => None,
    };
    let has_cancellation = cancellation.is_some();
    let mut config = qfbvsmtrs::Config::default()
        .with_budget(budget)
        .with_cancellation_token(cancellation);
    if budget.is_some() || has_cancellation {
        // SPLR's library timeout can be conservative under some workloads.
        // The server adapter uses the polling DPLL backend for budgeted
        // qfbvsmtrs requests so request deadlines are hard-bounded in-process.
        config = config.with_sat_backend(qfbvsmtrs::SatBackendKind::Dpll);
    }
    let mut solver = qfbvsmtrs::Solver::new(config);
    let result = match solver.solve(&query) {
        Ok(result) => result,
        Err(err) => return Ok(QueryResult::unknown(format!("qfbvsmtrs: {err}"))),
    };

    match result.status {
        qfbvsmtrs::SolveStatus::Sat => {
            let model = if let Some(model) = &result.model {
                match model_to_wire_for_request(model, request) {
                    Ok(model) => Some(model),
                    Err(err) => return Ok(QueryResult::unknown(format!("qfbvsmtrs model: {err}"))),
                }
            } else {
                None
            };
            if let Some(optimum) = result.optimum {
                Ok(QueryResult::sat_optimization(OptimizationValueBlock {
                    optimum: scalar_to_wire(&optimum)?,
                    model,
                }))
            } else {
                Ok(QueryResult::sat(model))
            }
        }
        qfbvsmtrs::SolveStatus::Unsat => Ok(QueryResult::unsat(
            result.core.map(|names| UnsatCoreBlock { names }),
        )),
        qfbvsmtrs::SolveStatus::Unknown => {
            Ok(QueryResult::unknown(result.message.unwrap_or_else(|| {
                "qfbvsmtrs returned unknown".to_owned()
            })))
        }
        qfbvsmtrs::SolveStatus::Simplified => Ok(QueryResult::unknown(
            "qfbvsmtrs returned SIMPLIFIED for a solve request",
        )),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::backend::CancellationToken;
    use bv_wire::raw::ExprBuilder;

    fn build_xorshift32_diamond_request(rounds: usize, budget_ms: u32) -> BinaryRequest {
        let mut builder = ExprBuilder::new();
        let v0 = builder.bv_var("v0", 8).unwrap();
        let mut x = builder.bv_var("x", 32).unwrap();
        let c13 = builder.bv_const(13, 32).unwrap();
        let c17 = builder.bv_const(17, 32).unwrap();
        let c5 = builder.bv_const(5, 32).unwrap();
        for _ in 0..rounds {
            let s1 = builder.bv_shl(x, c13).unwrap();
            x = builder.bv_xor(s1, x).unwrap();
            let s2 = builder.bv_lshr(x, c17).unwrap();
            x = builder.bv_xor(s2, x).unwrap();
            let s3 = builder.bv_shl(x, c5).unwrap();
            x = builder.bv_xor(s3, x).unwrap();
        }
        let low8 = builder.bv_extract(x, 7, 0).unwrap();
        let mixed = builder.bv_xor(v0, low8).unwrap();
        let zext = builder.bv_zext(mixed, 24).unwrap();
        let c7 = builder.bv_const(7, 32).unwrap();
        let masked = builder.bv_and(zext, c7).unwrap();
        let diff = builder.bv_sub(zext, masked).unwrap();
        let c8 = builder.bv_const(8, 32).unwrap();
        let eq = builder.bv_eq(diff, c8).unwrap();
        let expression = builder.to_bytes().unwrap();
        BinaryRequest::new(
            1,
            Command::Solve,
            0,
            budget_ms,
            expression,
            vec![eq],
            Vec::new(),
            Vec::new(),
            None,
        )
        .unwrap()
    }

    #[test]
    fn xorshift32_diamond_dag_lowers_and_respects_budget() {
        // 32 rounds = 96 chained BvXor diamond stages (> 2^96 tree paths if unmemoized).
        let request = build_xorshift32_diamond_request(32, 50);
        let start = Instant::now();
        let query = qfbvsmtrs::query_from_wire(&request).expect("wire lowering must succeed");
        assert!(
            start.elapsed() < Duration::from_secs(1),
            "query_from_wire took {:?}",
            start.elapsed()
        );
        assert!(query.arena.len() > 100);

        let cancel = CancellationToken::new();
        let ctx = SolveContext::new(cancel);
        let solve_start = Instant::now();
        let result = QfbvsmtrsBackend
            .handle_with_context(&request, &ctx)
            .expect("backend must return cleanly");
        assert!(
            solve_start.elapsed() < Duration::from_secs(2),
            "QfbvsmtrsBackend exceeded budget: {:?}",
            solve_start.elapsed()
        );
        let _ = result;
    }

    #[test]
    fn query_from_wire_with_limits_honors_cancellation_and_deadline() {
        let request = build_xorshift32_diamond_request(8, 100);
        let cancelled = qfbvsmtrs::CancellationToken::new();
        cancelled.cancel();
        let err =
            qfbvsmtrs::query_from_wire_with_limits(&request, None, Some(&cancelled)).unwrap_err();
        assert!(matches!(err, qfbvsmtrs::Error::Timeout));

        let expired = Instant::now() - Duration::from_millis(1);
        let err =
            qfbvsmtrs::query_from_wire_with_limits(&request, Some(expired), None).unwrap_err();
        assert!(matches!(err, qfbvsmtrs::Error::Timeout));
    }
}
