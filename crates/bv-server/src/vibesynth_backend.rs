//! VibeSynth HTTP simplification backend for `bv-server`.
//!
//! Translates `bv-wire` DAG expressions into VibeSynth's width-annotated pure
//! bit-vector syntax (supporting 1..=128-bit arithmetic, bitwise ops, shifts,
//! rotates, extracts, concats, zero/sign extends, comparisons, and `ite`),
//! delegates simplification + proof replay to a local or remote `vibesynth`
//! service over persistent pooled HTTP/HTTPS connections, and parses the
//! verified canonical output back into `bv-wire`.
//!
//! Unsupported operators (`BV_SELECT`, `BV_SMOD`, overflow predicates, or
//! widths > 128) are abstracted as opaque boundary variables and recursively
//! simplified, matching the island-extraction design of [`crate::RumbaBackend`].

use std::collections::{HashMap, HashSet};
use std::fmt;
use std::sync::Arc;
use std::time::Duration;

use bv_wire::raw::{
    tag, BinaryRequest, Command, ExprBuilder, ExprView, NodeRef, RawNode, SimplifyBlock, Sort,
    WireError,
};

use crate::backend::{Backend, QueryResult, SolveContext};

const MAX_VIBESYNTH_WIDTH: u32 = 128;
const DEFAULT_MAX_SERIALIZED_BYTES: usize = 64 * 1024;
const DEFAULT_TIMEOUT_MS: u64 = 15_000;

/// Configuration for [`VibeSynthBackend`].
#[derive(Clone)]
pub struct VibeSynthConfig {
    /// Full HTTP/HTTPS endpoint URL, e.g. `https://mba.ogilvie.pl/vibesynth/api/simplify?wait=1`
    /// or `http://127.0.0.1:18473/vibesynth/api/simplify?wait=1`.
    pub endpoint_url: String,
    /// Optional Bearer API key bypassing remote rate and queue limits.
    pub api_key: Option<String>,
    /// Simplifier profile name (`default`, `readable`, `deep`).
    pub profile: String,
    /// Require independent `mba_proof` verification before accepting an output.
    pub verify_proof: bool,
    /// Request timeout.
    pub timeout: Duration,
    /// Cap on serialized expression string length to avoid exponential DAG blowup.
    pub max_serialized_bytes: usize,
}

impl fmt::Debug for VibeSynthConfig {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("VibeSynthConfig")
            .field("endpoint_url", &self.endpoint_url)
            .field("api_key", &self.api_key.as_ref().map(|_| "<redacted>"))
            .field("profile", &self.profile)
            .field("verify_proof", &self.verify_proof)
            .field("timeout", &self.timeout)
            .field("max_serialized_bytes", &self.max_serialized_bytes)
            .finish()
    }
}

impl VibeSynthConfig {
    pub fn new(endpoint_url: impl Into<String>) -> Self {
        Self {
            endpoint_url: endpoint_url.into(),
            api_key: None,
            profile: "default".to_owned(),
            verify_proof: true,
            timeout: Duration::from_millis(DEFAULT_TIMEOUT_MS),
            max_serialized_bytes: DEFAULT_MAX_SERIALIZED_BYTES,
        }
    }

    pub fn with_api_key(mut self, api_key: impl Into<String>) -> Self {
        let key = api_key.into();
        let trimmed = key.trim();
        self.api_key = if trimmed.is_empty() {
            None
        } else {
            Some(trimmed.to_owned())
        };
        self
    }

    /// Reads configuration from environment variables when `BV_SERVER_VIBESYNTH_URL` is set.
    ///
    /// Recognized variables:
    /// - `BV_SERVER_VIBESYNTH_URL` (required to enable; `http://` or `https://`)
    /// - `BV_SERVER_VIBESYNTH_API_KEY` (optional Bearer key bypassing remote rate limits)
    /// - `BV_SERVER_VIBESYNTH_PROFILE` (default `"default"`)
    /// - `BV_SERVER_VIBESYNTH_VERIFY_PROOF` (`"0"` / `"false"` disables; default `true`)
    /// - `BV_SERVER_VIBESYNTH_TIMEOUT_MS` (default `15000`)
    pub fn from_env() -> Option<Self> {
        let url = std::env::var("BV_SERVER_VIBESYNTH_URL").ok()?;
        let url = url.trim();
        if url.is_empty() {
            return None;
        }
        let mut cfg = Self::new(url.to_owned());
        if let Ok(key) = std::env::var("BV_SERVER_VIBESYNTH_API_KEY") {
            let k = key.trim();
            if !k.is_empty() {
                cfg.api_key = Some(k.to_owned());
            }
        }
        if let Ok(profile) = std::env::var("BV_SERVER_VIBESYNTH_PROFILE") {
            let p = profile.trim();
            if !p.is_empty() {
                cfg.profile = p.to_owned();
            }
        }
        if let Ok(vp) = std::env::var("BV_SERVER_VIBESYNTH_VERIFY_PROOF") {
            let v = vp.trim().to_ascii_lowercase();
            if matches!(v.as_str(), "0" | "false" | "no") {
                cfg.verify_proof = false;
            }
        }
        if let Ok(ms) = std::env::var("BV_SERVER_VIBESYNTH_TIMEOUT_MS") {
            if let Ok(parsed) = ms.trim().parse::<u64>() {
                if parsed > 0 {
                    cfg.timeout = Duration::from_millis(parsed);
                }
            }
        }
        Some(cfg)
    }
}

/// Simplification backend backed by a local or remote `vibesynth` HTTP/HTTPS service.
///
/// Shares a persistent keep-alive / HTTP/2 TLS connection pool across worker threads
/// so remote calls pay only 1 network RTT without repeated TCP/TLS handshakes.
#[derive(Debug, Clone)]
pub struct VibeSynthBackend {
    config: VibeSynthConfig,
    client: reqwest::blocking::Client,
}

impl VibeSynthBackend {
    pub fn new(config: VibeSynthConfig) -> Self {
        let client = reqwest::blocking::Client::builder()
            .tcp_nodelay(true)
            .pool_idle_timeout(Duration::from_secs(90))
            .pool_max_idle_per_host(16)
            .connect_timeout(Duration::from_secs(10))
            .build()
            .unwrap_or_else(|_| reqwest::blocking::Client::new());
        Self { config, client }
    }

    pub fn from_env() -> Option<Self> {
        VibeSynthConfig::from_env().map(Self::new)
    }

    pub fn config(&self) -> &VibeSynthConfig {
        &self.config
    }
}

impl Backend for VibeSynthBackend {
    fn name(&self) -> &'static str {
        "vibesynth"
    }

    fn handle(&self, request: &BinaryRequest) -> bv_wire::Result<QueryResult> {
        self.handle_with_context(request, &SolveContext::default())
    }

    fn handle_with_context(
        &self,
        request: &BinaryRequest,
        context: &SolveContext,
    ) -> bv_wire::Result<QueryResult> {
        if request.envelope.command != Command::Simplify {
            return Ok(QueryResult::unknown("vibesynth only supports SIMPLIFY"));
        }
        if context.is_cancelled() {
            return Ok(QueryResult::unknown(
                "vibesynth request cancelled before start",
            ));
        }
        let target = request
            .target_ref()
            .ok_or_else(|| WireError::invalid("simplify request", "missing target_node"))?;
        let view = request.expression_view()?;

        let effective_timeout = effective_timeout(self.config.timeout, request);
        let mut simplifier =
            VibeSynthSimplifier::new(view, &self.client, &self.config, effective_timeout, context);
        match simplifier.process_root(target) {
            Ok(Some(root)) => {
                let block = SimplifyBlock {
                    expression: simplifier.builder.to_bytes()?,
                    target_node: root,
                };
                Ok(QueryResult::simplified(block))
            }
            Ok(None) => Ok(QueryResult::unknown(
                "vibesynth declined or did not simplify",
            )),
            Err(err) => Ok(QueryResult::unknown(format!("vibesynth error: {err}"))),
        }
    }
}

/// Chains a fast primary simplifier (e.g. [`crate::RumbaBackend`]) with a
/// deeper fallback simplifier (e.g. [`VibeSynthBackend`]).
///
/// The primary backend runs first. If it already collapses the expression to a
/// single leaf node, the secondary backend is skipped. Otherwise the secondary
/// backend runs on the primary's output and its result is adopted whenever it
/// strictly reduces the reachable DAG node count.
#[derive(Clone)]
pub struct ChainedSimplifyBackend {
    primary: Arc<dyn Backend>,
    secondary: Arc<dyn Backend>,
}

impl ChainedSimplifyBackend {
    pub fn new(primary: Arc<dyn Backend>, secondary: Arc<dyn Backend>) -> Self {
        Self { primary, secondary }
    }
}

impl Backend for ChainedSimplifyBackend {
    fn name(&self) -> &'static str {
        "chained-simplify"
    }

    fn handle(&self, request: &BinaryRequest) -> bv_wire::Result<QueryResult> {
        self.handle_with_context(request, &SolveContext::default())
    }

    fn handle_with_context(
        &self,
        request: &BinaryRequest,
        context: &SolveContext,
    ) -> bv_wire::Result<QueryResult> {
        if request.envelope.command != Command::Simplify {
            return Ok(QueryResult::unknown(
                "chained-simplify only supports SIMPLIFY",
            ));
        }

        let primary_res = self
            .primary
            .handle_with_context(request, context)?
            .attributed_to(self.primary.name());

        let (best_block, best_nodes, best_backend) = match primary_res.simplify.clone() {
            Some(block) if primary_res.status == crate::backend::QueryStatus::Simplified => {
                let nodes = count_reachable_nodes(&block).unwrap_or(usize::MAX);
                // Already reduced to a single leaf (var or constant): no need for HTTP call.
                if nodes <= 1 {
                    return Ok(primary_res);
                }
                (
                    block,
                    nodes,
                    primary_res.backend.unwrap_or(self.primary.name()),
                )
            }
            _ => {
                let secondary_res = self
                    .secondary
                    .handle_with_context(request, context)?
                    .attributed_to(self.secondary.name());
                return Ok(secondary_res);
            }
        };

        if context.is_cancelled() {
            return Ok(primary_res);
        }

        // Feed the primary's already-simplified expression into the secondary backend.
        let mut next_request = request.clone();
        next_request.expression = best_block.expression.clone();
        next_request.envelope.target_node = best_block.target_node.raw();

        if let Ok(sec_res) = self.secondary.handle_with_context(&next_request, context) {
            if sec_res.status == crate::backend::QueryStatus::Simplified {
                if let Some(sec_block) = sec_res.simplify.clone() {
                    if let Ok(sec_nodes) = count_reachable_nodes(&sec_block) {
                        if sec_nodes < best_nodes {
                            return Ok(QueryResult::simplified(sec_block)
                                .attributed_to(sec_res.backend.unwrap_or(self.secondary.name())));
                        }
                    }
                }
            }
        }

        Ok(QueryResult::simplified(best_block).attributed_to(best_backend))
    }
}

fn effective_timeout(default_timeout: Duration, request: &BinaryRequest) -> Duration {
    let mut timeout = default_timeout;
    if request.envelope.budget_ms > 0 {
        timeout = timeout.min(Duration::from_millis(u64::from(request.envelope.budget_ms)));
    }
    timeout.max(Duration::from_millis(250))
}

fn count_reachable_nodes(block: &SimplifyBlock) -> bv_wire::Result<usize> {
    let buf = block.expression_buffer()?;
    let view = buf.view()?;
    let mut visited = HashSet::new();
    let mut stack = vec![block.target_node];
    while let Some(r) = stack.pop() {
        if !visited.insert(r) {
            continue;
        }
        let node = view.node(r.index())?;
        for off in 0..u32::from(node.arity) {
            let idx = node
                .children
                .checked_add(off)
                .ok_or(WireError::IntegerOverflow("child array index"))?;
            stack.push(view.child_ref(idx)?);
        }
    }
    Ok(visited.len())
}

// ---------------------------------------------------------------------------
// Island lowering: bv-wire -> VibeSynth syntax -> HTTP -> bv-wire
// ---------------------------------------------------------------------------

enum IslandLeaf {
    BvNamed { name: String, width: u32 },
    BoolNamed { name: String },
    Boundary(NodeRef),
}

struct VibeSynthSimplifier<'a> {
    view: ExprView<'a>,
    client: &'a reqwest::blocking::Client,
    config: &'a VibeSynthConfig,
    timeout: Duration,
    context: &'a SolveContext,
    builder: ExprBuilder,
    memo: HashMap<NodeRef, NodeRef>,
    did_simplify: bool,
}

impl<'a> VibeSynthSimplifier<'a> {
    fn new(
        view: ExprView<'a>,
        client: &'a reqwest::blocking::Client,
        config: &'a VibeSynthConfig,
        timeout: Duration,
        context: &'a SolveContext,
    ) -> Self {
        Self {
            view,
            client,
            config,
            timeout,
            context,
            builder: ExprBuilder::new(),
            memo: HashMap::new(),
            did_simplify: false,
        }
    }

    fn process_root(&mut self, target: NodeRef) -> bv_wire::Result<Option<NodeRef>> {
        let root = self.process(target)?;
        if self.did_simplify {
            Ok(Some(root))
        } else {
            Ok(None)
        }
    }

    fn process(&mut self, reference: NodeRef) -> bv_wire::Result<NodeRef> {
        if let Some(&cached) = self.memo.get(&reference) {
            return Ok(cached);
        }
        let result = self.process_uncached(reference)?;
        self.memo.insert(reference, result);
        Ok(result)
    }

    fn process_uncached(&mut self, reference: NodeRef) -> bv_wire::Result<NodeRef> {
        let node = self.view.node(reference.index())?;
        let is_compound = node.arity > 0;
        let width_ok = if reference.is_bv() {
            (1..=MAX_VIBESYNTH_WIDTH).contains(&node.width)
        } else {
            true
        };
        if !self.context.is_cancelled() && is_compound && width_ok && is_supported_tag(node.tag) {
            if let Some(simplified) = self.try_vibesynth_island(reference, &node)? {
                self.did_simplify = true;
                return Ok(simplified);
            }
        }
        self.copy_node(&node)
    }

    fn try_vibesynth_island(
        &mut self,
        reference: NodeRef,
        root_node: &RawNode,
    ) -> bv_wire::Result<Option<NodeRef>> {
        let mut ser = Serializer::new(self.view, self.config.max_serialized_bytes);
        let expr_str = match ser.serialize(reference)? {
            Some(s) => s,
            None => return Ok(None),
        };
        let default_width = if reference.is_bv() {
            root_node.width
        } else {
            1
        };

        let syn_expr = match call_vibesynth_http(
            self.client,
            &self.config.endpoint_url,
            self.config.api_key.as_deref(),
            &expr_str,
            default_width,
            &self.config.profile,
            self.config.verify_proof,
            self.timeout,
        ) {
            Ok(Some(s)) => s,
            Ok(None) | Err(_) => return Ok(None),
        };

        // Resolve opaque boundaries before parsing so every vN maps cleanly.
        let mut resolved = Vec::with_capacity(ser.leaves.len());
        for leaf in ser.leaves {
            match leaf {
                IslandLeaf::BvNamed { name, width } => {
                    let r = self.builder.bv_var(&name, width)?;
                    resolved.push(TypedRef { node: r, width });
                }
                IslandLeaf::BoolNamed { name } => {
                    let r = self.builder.bool_var(&name)?;
                    resolved.push(TypedRef { node: r, width: 0 });
                }
                IslandLeaf::Boundary(orig) => {
                    let orig_node = self.view.node(orig.index())?;
                    let r = self.process(orig)?;
                    let w = if orig.is_bv() { orig_node.width } else { 0 };
                    resolved.push(TypedRef { node: r, width: w });
                }
            }
        }

        let parsed =
            match parse_vibesynth_expr(&syn_expr, default_width, &resolved, &mut self.builder) {
                Ok(t) => t,
                Err(_) => return Ok(None),
            };

        let final_ref = if reference.is_bv() {
            let bv = parsed.as_bv(&mut self.builder)?;
            if bv.width != root_node.width {
                return Ok(None);
            }
            bv.node
        } else {
            parsed.as_bool(&mut self.builder)?
        };
        Ok(Some(final_ref))
    }

    fn src_child(&self, node: &RawNode, offset: u32) -> bv_wire::Result<NodeRef> {
        let index = node
            .children
            .checked_add(offset)
            .ok_or(WireError::IntegerOverflow("child array index"))?;
        self.view.child_ref(index)
    }

    fn processed_child(&mut self, node: &RawNode, offset: u32) -> bv_wire::Result<NodeRef> {
        let child = self.src_child(node, offset)?;
        self.process(child)
    }

    fn copy_node(&mut self, node: &RawNode) -> bv_wire::Result<NodeRef> {
        let width = node.width;
        match node.tag {
            tag::BV_VAR => {
                let name = self
                    .view
                    .blob_str(node.blob_ref(), "BV variable")?
                    .to_owned();
                self.builder.bv_var(&name, width)
            }
            tag::BV_CONST => {
                if width <= 64 {
                    self.builder.bv_const(node.payload & mask_u64(width), width)
                } else {
                    let bytes = self.view.blob_ref(node.blob_ref())?.to_vec();
                    self.builder.bv_const_wide(&bytes, width)
                }
            }
            tag::BV_NOT => {
                let c = self.processed_child(node, 0)?;
                self.builder.bv_not(c)
            }
            tag::BV_NEG => {
                let c = self.processed_child(node, 0)?;
                self.builder.bv_neg(c)
            }
            tag::BV_AND => self.copy_nary(node, ExprBuilder::bv_and),
            tag::BV_OR => self.copy_nary(node, ExprBuilder::bv_or),
            tag::BV_XOR => self.copy_nary(node, ExprBuilder::bv_xor),
            tag::BV_ADD => self.copy_nary(node, ExprBuilder::bv_add),
            tag::BV_MUL => self.copy_nary(node, ExprBuilder::bv_mul),
            tag::BV_SUB => self.copy_binary(node, ExprBuilder::bv_sub),
            tag::BV_UDIV => self.copy_binary(node, ExprBuilder::bv_udiv),
            tag::BV_UREM => self.copy_binary(node, ExprBuilder::bv_urem),
            tag::BV_SDIV => self.copy_binary(node, ExprBuilder::bv_sdiv),
            tag::BV_SREM => self.copy_binary(node, ExprBuilder::bv_srem),
            tag::BV_SMOD => self.copy_binary(node, ExprBuilder::bv_smod),
            tag::BV_SHL => self.copy_binary(node, ExprBuilder::bv_shl),
            tag::BV_LSHR => self.copy_binary(node, ExprBuilder::bv_lshr),
            tag::BV_ASHR => self.copy_binary(node, ExprBuilder::bv_ashr),
            tag::BV_EXTRACT => {
                let c = self.processed_child(node, 0)?;
                self.builder
                    .bv_extract(c, u32::from(node.aux_hi), node.aux_lo)
            }
            tag::BV_CONCAT => {
                let hi = self.processed_child(node, 0)?;
                let lo = self.processed_child(node, 1)?;
                self.builder.bv_concat(hi, lo)
            }
            tag::BV_ZEXT => {
                let c = self.processed_child(node, 0)?;
                self.builder.bv_zext(c, node.aux_hi)
            }
            tag::BV_SEXT => {
                let c = self.processed_child(node, 0)?;
                self.builder.bv_sext(c, node.aux_hi)
            }
            tag::BV_ITE => {
                let c = self.processed_child(node, 0)?;
                let t = self.processed_child(node, 1)?;
                let e = self.processed_child(node, 2)?;
                self.builder.bv_ite(c, t, e)
            }
            tag::BV_SELECT => {
                let pairs = u32::from(node.aux_hi);
                let mut sels = Vec::with_capacity(pairs as usize);
                let mut vals = Vec::with_capacity(pairs as usize);
                for i in 0..pairs {
                    sels.push(self.processed_child(node, 2 * i)?);
                    vals.push(self.processed_child(node, 2 * i + 1)?);
                }
                let def = self.processed_child(node, 2 * pairs)?;
                self.builder.bv_select(&sels, &vals, def)
            }
            tag::BOOL_TRUE => self.builder.bool_true(),
            tag::BOOL_FALSE => self.builder.bool_false(),
            tag::BOOL_VAR => {
                let name = self
                    .view
                    .blob_str(node.blob_ref(), "Bool variable")?
                    .to_owned();
                self.builder.bool_var(&name)
            }
            tag::BOOL_NOT => {
                let c = self.processed_child(node, 0)?;
                self.builder.bool_not(c)
            }
            tag::BOOL_AND => self.copy_binary(node, ExprBuilder::bool_and),
            tag::BOOL_OR => self.copy_binary(node, ExprBuilder::bool_or),
            tag::BOOL_IMPLIES => self.copy_binary(node, ExprBuilder::bool_implies),
            tag::BV_EQ => self.copy_binary(node, ExprBuilder::bv_eq),
            tag::BV_ULT => self.copy_binary(node, ExprBuilder::bv_ult),
            tag::BV_ULE => self.copy_binary(node, ExprBuilder::bv_ule),
            tag::BV_SLT => self.copy_binary(node, ExprBuilder::bv_slt),
            tag::BV_SLE => self.copy_binary(node, ExprBuilder::bv_sle),
            tag::UADD_OVF => self.copy_binary(node, ExprBuilder::uadd_ovf),
            tag::SADD_OVF => self.copy_binary(node, ExprBuilder::sadd_ovf),
            tag::USUB_OVF => self.copy_binary(node, ExprBuilder::usub_ovf),
            tag::SSUB_OVF => self.copy_binary(node, ExprBuilder::ssub_ovf),
            tag::UMUL_OVF => self.copy_binary(node, ExprBuilder::umul_ovf),
            tag::SMUL_OVF => self.copy_binary(node, ExprBuilder::smul_ovf),
            tag::NEG_OVF => {
                let c = self.processed_child(node, 0)?;
                self.builder.neg_ovf(c)
            }
            tag::SDIV_OVF => self.copy_binary(node, ExprBuilder::sdiv_ovf),
            other => Err(WireError::invalid(
                "vibesynth simplify",
                format!("unsupported node tag {other}"),
            )),
        }
    }

    fn copy_nary(
        &mut self,
        node: &RawNode,
        op: fn(&mut ExprBuilder, NodeRef, NodeRef) -> bv_wire::Result<NodeRef>,
    ) -> bv_wire::Result<NodeRef> {
        let arity = u32::from(node.arity);
        if arity == 0 {
            return Err(WireError::invalid(
                "vibesynth",
                "n-ary node with 0 children",
            ));
        }
        let mut acc = self.processed_child(node, 0)?;
        for off in 1..arity {
            let child = self.processed_child(node, off)?;
            acc = op(&mut self.builder, acc, child)?;
        }
        Ok(acc)
    }

    fn copy_binary(
        &mut self,
        node: &RawNode,
        op: fn(&mut ExprBuilder, NodeRef, NodeRef) -> bv_wire::Result<NodeRef>,
    ) -> bv_wire::Result<NodeRef> {
        let a = self.processed_child(node, 0)?;
        let b = self.processed_child(node, 1)?;
        op(&mut self.builder, a, b)
    }
}

fn is_supported_tag(t: u8) -> bool {
    matches!(
        t,
        tag::BV_VAR
            | tag::BV_CONST
            | tag::BV_NOT
            | tag::BV_NEG
            | tag::BV_AND
            | tag::BV_OR
            | tag::BV_XOR
            | tag::BV_ADD
            | tag::BV_SUB
            | tag::BV_MUL
            | tag::BV_UDIV
            | tag::BV_UREM
            | tag::BV_SDIV
            | tag::BV_SREM
            | tag::BV_SHL
            | tag::BV_LSHR
            | tag::BV_ASHR
            | tag::BV_EXTRACT
            | tag::BV_CONCAT
            | tag::BV_ZEXT
            | tag::BV_SEXT
            | tag::BV_ITE
            | tag::BOOL_TRUE
            | tag::BOOL_FALSE
            | tag::BOOL_VAR
            | tag::BOOL_NOT
            | tag::BOOL_AND
            | tag::BOOL_OR
            | tag::BOOL_IMPLIES
            | tag::BV_EQ
            | tag::BV_ULT
            | tag::BV_ULE
            | tag::BV_SLT
            | tag::BV_SLE
    )
}

struct Serializer<'a> {
    view: ExprView<'a>,
    max_bytes: usize,
    leaves: Vec<IslandLeaf>,
    by_ref: HashMap<NodeRef, usize>,
    by_bv_name: HashMap<(String, u32), usize>,
    by_bool_name: HashMap<String, usize>,
    buf: String,
    overflowed: bool,
}

impl<'a> Serializer<'a> {
    fn new(view: ExprView<'a>, max_bytes: usize) -> Self {
        Self {
            view,
            max_bytes,
            leaves: Vec::new(),
            by_ref: HashMap::new(),
            by_bv_name: HashMap::new(),
            by_bool_name: HashMap::new(),
            buf: String::new(),
            overflowed: false,
        }
    }

    fn serialize(&mut self, root: NodeRef) -> bv_wire::Result<Option<String>> {
        self.emit(root)?;
        if self.overflowed {
            Ok(None)
        } else {
            Ok(Some(std::mem::take(&mut self.buf)))
        }
    }

    fn push_str(&mut self, s: &str) {
        if self.overflowed {
            return;
        }
        if self.buf.len().saturating_add(s.len()) > self.max_bytes {
            self.overflowed = true;
            return;
        }
        self.buf.push_str(s);
    }

    fn src_child(&self, node: &RawNode, off: u32) -> bv_wire::Result<NodeRef> {
        let idx = node
            .children
            .checked_add(off)
            .ok_or(WireError::IntegerOverflow("child array index"))?;
        self.view.child_ref(idx)
    }

    fn emit(&mut self, reference: NodeRef) -> bv_wire::Result<()> {
        if self.overflowed {
            return Ok(());
        }
        let node = self.view.node(reference.index())?;
        if reference.is_bv() && (node.width == 0 || node.width > MAX_VIBESYNTH_WIDTH) {
            self.overflowed = true;
            return Ok(());
        }
        if !is_supported_tag(node.tag) {
            let w = if reference.is_bv() { node.width } else { 1 };
            let id = self.intern_boundary(reference);
            self.push_str(&format!("v{id}<{w}>"));
            return Ok(());
        }

        match node.tag {
            tag::BV_VAR => {
                let name = self
                    .view
                    .blob_str(node.blob_ref(), "BV variable")?
                    .to_owned();
                let id = self.intern_bv_var(reference, name, node.width);
                self.push_str(&format!("v{id}<{}>", node.width));
            }
            tag::BOOL_VAR => {
                let name = self
                    .view
                    .blob_str(node.blob_ref(), "Bool variable")?
                    .to_owned();
                let id = self.intern_bool_var(reference, name);
                self.push_str(&format!("v{id}<1>"));
            }
            tag::BV_CONST => {
                let hex = format_bv_const_hex(&self.view, &node)?;
                self.push_str(&format!("0x{hex}<{}>", node.width));
            }
            tag::BOOL_TRUE => self.push_str("1<1>"),
            tag::BOOL_FALSE => self.push_str("0<1>"),
            tag::BV_NOT => {
                self.push_str("(~ ");
                let c = self.src_child(&node, 0)?;
                self.emit(c)?;
                self.push_str(")");
            }
            tag::BV_NEG => {
                self.push_str("(- ");
                let c = self.src_child(&node, 0)?;
                self.emit(c)?;
                self.push_str(")");
            }
            tag::BOOL_NOT => {
                self.push_str("(! ");
                let c = self.src_child(&node, 0)?;
                self.emit(c)?;
                self.push_str(")");
            }
            tag::BV_AND => self.emit_nary(&node, " & ")?,
            tag::BV_OR => self.emit_nary(&node, " | ")?,
            tag::BV_XOR => self.emit_nary(&node, " ^ ")?,
            tag::BV_ADD => self.emit_nary(&node, " + ")?,
            tag::BV_MUL => self.emit_nary(&node, " * ")?,
            tag::BV_SUB => self.emit_bin(&node, " - ")?,
            tag::BV_UDIV => self.emit_bin(&node, " / ")?,
            tag::BV_UREM => self.emit_bin(&node, " % ")?,
            tag::BV_SDIV => self.emit_bin(&node, " /s ")?,
            tag::BV_SREM => self.emit_bin(&node, " %s ")?,
            tag::BV_SHL => self.emit_bin(&node, " << ")?,
            tag::BV_LSHR => self.emit_bin(&node, " >> ")?,
            tag::BV_ASHR => self.emit_bin(&node, " >>s ")?,
            tag::BV_CONCAT => self.emit_bin(&node, " ++ ")?,
            tag::BOOL_AND => self.emit_bin(&node, " & ")?,
            tag::BOOL_OR => self.emit_bin(&node, " | ")?,
            tag::BOOL_IMPLIES => {
                let a = self.src_child(&node, 0)?;
                let b = self.src_child(&node, 1)?;
                self.push_str("((! ");
                self.emit(a)?;
                self.push_str(") | ");
                self.emit(b)?;
                self.push_str(")");
            }
            tag::BV_EQ => self.emit_bin(&node, " == ")?,
            tag::BV_ULT => self.emit_bin(&node, " <u ")?,
            tag::BV_ULE => self.emit_bin(&node, " <=u ")?,
            tag::BV_SLT => self.emit_bin(&node, " <s ")?,
            tag::BV_SLE => self.emit_bin(&node, " <=s ")?,
            tag::BV_EXTRACT => {
                let c = self.src_child(&node, 0)?;
                self.push_str(&format!("(restrict({},{}) ", node.aux_lo, node.aux_hi));
                self.emit(c)?;
                self.push_str(")");
            }
            tag::BV_ZEXT => {
                let c = self.src_child(&node, 0)?;
                self.push_str(&format!("(uext({}) ", node.aux_hi));
                self.emit(c)?;
                self.push_str(")");
            }
            tag::BV_SEXT => {
                let c = self.src_child(&node, 0)?;
                self.push_str(&format!("(sext({}) ", node.aux_hi));
                self.emit(c)?;
                self.push_str(")");
            }
            tag::BV_ITE => {
                let c = self.src_child(&node, 0)?;
                let t = self.src_child(&node, 1)?;
                let e = self.src_child(&node, 2)?;
                self.push_str("(");
                self.emit(c)?;
                self.push_str(" ? ");
                self.emit(t)?;
                self.push_str(" : ");
                self.emit(e)?;
                self.push_str(")");
            }
            _ => unreachable!("checked by is_supported_tag"),
        }
        Ok(())
    }

    fn emit_bin(&mut self, node: &RawNode, op: &str) -> bv_wire::Result<()> {
        let a = self.src_child(node, 0)?;
        let b = self.src_child(node, 1)?;
        self.push_str("(");
        self.emit(a)?;
        self.push_str(op);
        self.emit(b)?;
        self.push_str(")");
        Ok(())
    }

    fn emit_nary(&mut self, node: &RawNode, op: &str) -> bv_wire::Result<()> {
        let arity = u32::from(node.arity);
        if arity == 0 {
            return Err(WireError::invalid(
                "vibesynth",
                "n-ary node with 0 children",
            ));
        }
        if arity == 1 {
            let c = self.src_child(node, 0)?;
            return self.emit(c);
        }
        for _ in 1..arity {
            self.push_str("(");
        }
        let first = self.src_child(node, 0)?;
        self.emit(first)?;
        for off in 1..arity {
            self.push_str(op);
            let child = self.src_child(node, off)?;
            self.emit(child)?;
            self.push_str(")");
        }
        Ok(())
    }

    fn intern_bv_var(&mut self, reference: NodeRef, name: String, width: u32) -> usize {
        if let Some(&id) = self.by_ref.get(&reference) {
            return id;
        }
        let key = (name.clone(), width);
        if let Some(&id) = self.by_bv_name.get(&key) {
            self.by_ref.insert(reference, id);
            return id;
        }
        let id = self.leaves.len();
        self.leaves.push(IslandLeaf::BvNamed { name, width });
        self.by_ref.insert(reference, id);
        self.by_bv_name.insert(key, id);
        id
    }

    fn intern_bool_var(&mut self, reference: NodeRef, name: String) -> usize {
        if let Some(&id) = self.by_ref.get(&reference) {
            return id;
        }
        if let Some(&id) = self.by_bool_name.get(&name) {
            self.by_ref.insert(reference, id);
            return id;
        }
        let id = self.leaves.len();
        self.leaves
            .push(IslandLeaf::BoolNamed { name: name.clone() });
        self.by_ref.insert(reference, id);
        self.by_bool_name.insert(name, id);
        id
    }

    fn intern_boundary(&mut self, reference: NodeRef) -> usize {
        if let Some(&id) = self.by_ref.get(&reference) {
            return id;
        }
        let id = self.leaves.len();
        self.leaves.push(IslandLeaf::Boundary(reference));
        self.by_ref.insert(reference, id);
        id
    }
}

fn format_bv_const_hex(view: &ExprView<'_>, node: &RawNode) -> bv_wire::Result<String> {
    if node.width <= 64 {
        let val = node.payload & mask_u64(node.width);
        Ok(format!("{val:x}"))
    } else {
        let bytes = view.blob_ref(node.blob_ref())?;
        // Little-endian bytes -> big-endian lowercase hex without redundant leading zeros.
        let mut out = String::with_capacity(bytes.len() * 2);
        let mut started = false;
        for &b in bytes.iter().rev() {
            if !started {
                if b == 0 {
                    continue;
                }
                out.push_str(&format!("{b:x}"));
                started = true;
            } else {
                out.push_str(&format!("{b:02x}"));
            }
        }
        if out.is_empty() {
            out.push('0');
        }
        Ok(out)
    }
}

fn mask_u64(width: u32) -> u64 {
    if width >= 64 {
        u64::MAX
    } else {
        (1u64 << width) - 1
    }
}

// ---------------------------------------------------------------------------
// Recursive-descent parser: VibeSynth canonical output -> bv-wire ExprBuilder
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy)]
struct TypedRef {
    node: NodeRef,
    /// `0` means `Sort::Bool`, `1..=128` means `Sort::Bv(width)`.
    width: u32,
}

impl TypedRef {
    fn as_bv(self, builder: &mut ExprBuilder) -> bv_wire::Result<TypedRef> {
        if self.node.sort() == Sort::Bv {
            return Ok(self);
        }
        let one = builder.bv_const(1, 1)?;
        let zero = builder.bv_const(0, 1)?;
        let ite = builder.bv_ite(self.node, one, zero)?;
        Ok(TypedRef {
            node: ite,
            width: 1,
        })
    }

    fn as_bool(self, builder: &mut ExprBuilder) -> bv_wire::Result<NodeRef> {
        if self.node.sort() == Sort::Bool {
            return Ok(self.node);
        }
        if self.width != 1 {
            return Err(WireError::invalid(
                "vibesynth parse",
                format!("expected 1-bit condition, got width {}", self.width),
            ));
        }
        let one = builder.bv_const(1, 1)?;
        builder.bv_eq(self.node, one)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum Tok {
    Int(u128, Option<u32>),
    Ident(String, Option<u32>),
    LParen,
    RParen,
    Question,
    Colon,
    Pipe,
    Caret,
    Amp,
    Eq,
    Ne,
    Ult,
    Ule,
    Ugt,
    Uge,
    Slt,
    Sle,
    Sgt,
    Sge,
    Shl,
    Lsr,
    Asr,
    Rol,
    Ror,
    Concat,
    Plus,
    Minus,
    Star,
    Udiv,
    Sdiv,
    Urem,
    Srem,
    Pow,
    Tilde,
    Bang,
    Uext(u16),
    Sext(u16),
    Restrict(u32, u32),
    Eof,
}

struct Lexer<'a> {
    src: &'a [u8],
    pos: usize,
}

impl<'a> Lexer<'a> {
    fn new(input: &'a str) -> Self {
        Self {
            src: input.as_bytes(),
            pos: 0,
        }
    }

    fn peek(&self) -> Option<u8> {
        self.src.get(self.pos).copied()
    }

    fn skip_ws(&mut self) {
        while let Some(b) = self.peek() {
            if b.is_ascii_whitespace() {
                self.pos += 1;
            } else {
                break;
            }
        }
    }

    fn read_size_tag(&mut self) -> bv_wire::Result<Option<u32>> {
        if self.peek() != Some(b'<') {
            return Ok(None);
        }
        let mut p = self.pos + 1;
        while p < self.src.len() && self.src[p].is_ascii_digit() {
            p += 1;
        }
        if p == self.pos + 1 || p >= self.src.len() || self.src[p] != b'>' {
            return Ok(None);
        }
        let s = std::str::from_utf8(&self.src[self.pos + 1..p])
            .map_err(|_| WireError::invalid("vibesynth parse", "invalid utf8 width"))?;
        let w: u32 = s
            .parse()
            .map_err(|_| WireError::invalid("vibesynth parse", "invalid width tag"))?;
        if w == 0 || w > MAX_VIBESYNTH_WIDTH {
            return Err(WireError::invalid(
                "vibesynth parse",
                format!("unsupported width <{w}>"),
            ));
        }
        self.pos = p + 1;
        Ok(Some(w))
    }

    fn read_u32_paren(&mut self, name: &str) -> bv_wire::Result<u32> {
        self.skip_ws();
        if self.peek() != Some(b'(') {
            return Err(WireError::invalid(
                "vibesynth parse",
                format!("{name} requires '('"),
            ));
        }
        self.pos += 1;
        self.skip_ws();
        let val = self.read_number_u128()?;
        self.skip_ws();
        if self.peek() != Some(b')') {
            return Err(WireError::invalid(
                "vibesynth parse",
                format!("{name} requires ')'"),
            ));
        }
        self.pos += 1;
        u32::try_from(val).map_err(|_| WireError::invalid("vibesynth parse", "operand too large"))
    }

    fn read_restrict_args(&mut self) -> bv_wire::Result<(u32, u32)> {
        self.skip_ws();
        if self.peek() != Some(b'(') {
            return Err(WireError::invalid(
                "vibesynth parse",
                "restrict requires '('",
            ));
        }
        self.pos += 1;
        self.skip_ws();
        let lo = self.read_number_u128()?;
        self.skip_ws();
        if self.peek() != Some(b',') {
            return Err(WireError::invalid(
                "vibesynth parse",
                "restrict requires ','",
            ));
        }
        self.pos += 1;
        self.skip_ws();
        let hi = self.read_number_u128()?;
        self.skip_ws();
        if self.peek() != Some(b')') {
            return Err(WireError::invalid(
                "vibesynth parse",
                "restrict requires ')'",
            ));
        }
        self.pos += 1;
        let lo = u32::try_from(lo)
            .map_err(|_| WireError::invalid("vibesynth parse", "restrict lo overflow"))?;
        let hi = u32::try_from(hi)
            .map_err(|_| WireError::invalid("vibesynth parse", "restrict hi overflow"))?;
        Ok((lo, hi))
    }

    fn read_number_u128(&mut self) -> bv_wire::Result<u128> {
        let start = self.pos;
        if self.src.get(self.pos..self.pos + 2) == Some(b"0x")
            || self.src.get(self.pos..self.pos + 2) == Some(b"0X")
        {
            self.pos += 2;
            let digits_start = self.pos;
            while let Some(b) = self.peek() {
                if b.is_ascii_hexdigit() {
                    self.pos += 1;
                } else {
                    break;
                }
            }
            let s = std::str::from_utf8(&self.src[digits_start..self.pos])
                .map_err(|_| WireError::invalid("vibesynth parse", "bad hex"))?;
            u128::from_str_radix(s, 16)
                .map_err(|_| WireError::invalid("vibesynth parse", format!("bad hex 0x{s}")))
        } else {
            while let Some(b) = self.peek() {
                if b.is_ascii_digit() {
                    self.pos += 1;
                } else {
                    break;
                }
            }
            let s = std::str::from_utf8(&self.src[start..self.pos])
                .map_err(|_| WireError::invalid("vibesynth parse", "bad int"))?;
            s.parse::<u128>()
                .map_err(|_| WireError::invalid("vibesynth parse", format!("bad int {s}")))
        }
    }

    fn next_token(&mut self) -> bv_wire::Result<Tok> {
        self.skip_ws();
        let Some(b) = self.peek() else {
            return Ok(Tok::Eof);
        };
        match b {
            b'(' => {
                self.pos += 1;
                Ok(Tok::LParen)
            }
            b')' => {
                self.pos += 1;
                Ok(Tok::RParen)
            }
            b'?' => {
                self.pos += 1;
                Ok(Tok::Question)
            }
            b':' => {
                self.pos += 1;
                Ok(Tok::Colon)
            }
            b'|' => {
                self.pos += 1;
                Ok(Tok::Pipe)
            }
            b'^' => {
                self.pos += 1;
                Ok(Tok::Caret)
            }
            b'&' => {
                self.pos += 1;
                Ok(Tok::Amp)
            }
            b'~' => {
                self.pos += 1;
                Ok(Tok::Tilde)
            }
            b'-' => {
                self.pos += 1;
                Ok(Tok::Minus)
            }
            b'+' => {
                self.pos += 1;
                if self.peek() == Some(b'+') {
                    self.pos += 1;
                    Ok(Tok::Concat)
                } else {
                    Ok(Tok::Plus)
                }
            }
            b'*' => {
                self.pos += 1;
                if self.peek() == Some(b'*') {
                    self.pos += 1;
                    Ok(Tok::Pow)
                } else {
                    Ok(Tok::Star)
                }
            }
            b'/' => {
                self.pos += 1;
                if self.peek() == Some(b's') {
                    self.pos += 1;
                    Ok(Tok::Sdiv)
                } else {
                    Ok(Tok::Udiv)
                }
            }
            b'%' => {
                self.pos += 1;
                if self.peek() == Some(b's') {
                    self.pos += 1;
                    Ok(Tok::Srem)
                } else {
                    Ok(Tok::Urem)
                }
            }
            b'=' => {
                self.pos += 1;
                if self.peek() == Some(b'=') {
                    self.pos += 1;
                }
                Ok(Tok::Eq)
            }
            b'!' => {
                self.pos += 1;
                if self.peek() == Some(b'=') {
                    self.pos += 1;
                    Ok(Tok::Ne)
                } else {
                    Ok(Tok::Bang)
                }
            }
            b'<' => {
                self.pos += 1;
                if self.peek() == Some(b'<') {
                    self.pos += 1;
                    return Ok(Tok::Shl);
                }
                let eq = self.peek() == Some(b'=');
                if eq {
                    self.pos += 1;
                }
                let signed = self.peek() == Some(b's');
                if signed || self.peek() == Some(b'u') {
                    self.pos += 1;
                }
                Ok(match (signed, eq) {
                    (true, true) => Tok::Sle,
                    (true, false) => Tok::Slt,
                    (false, true) => Tok::Ule,
                    (false, false) => Tok::Ult,
                })
            }
            b'>' => {
                self.pos += 1;
                if self.peek() == Some(b'>') {
                    self.pos += 1;
                    if self.peek() == Some(b's') {
                        self.pos += 1;
                        return Ok(Tok::Asr);
                    }
                    return Ok(Tok::Lsr);
                }
                let eq = self.peek() == Some(b'=');
                if eq {
                    self.pos += 1;
                }
                let signed = self.peek() == Some(b's');
                if signed || self.peek() == Some(b'u') {
                    self.pos += 1;
                }
                Ok(match (signed, eq) {
                    (true, true) => Tok::Sge,
                    (true, false) => Tok::Sgt,
                    (false, true) => Tok::Uge,
                    (false, false) => Tok::Ugt,
                })
            }
            b'0'..=b'9' => {
                let val = self.read_number_u128()?;
                let width = self.read_size_tag()?;
                Ok(Tok::Int(val, width))
            }
            b'"' => {
                self.pos += 1;
                let mut name = String::new();
                while let Some(c) = self.peek() {
                    self.pos += 1;
                    if c == b'"' {
                        let width = self.read_size_tag()?;
                        return Ok(Tok::Ident(name, width));
                    }
                    if c == b'\\' {
                        if let Some(esc) = self.peek() {
                            self.pos += 1;
                            name.push(esc as char);
                        }
                    } else {
                        name.push(c as char);
                    }
                }
                Err(WireError::invalid("vibesynth parse", "unterminated string"))
            }
            c if c.is_ascii_alphabetic() || c == b'_' || c > 127 => {
                let start = self.pos;
                while let Some(ch) = self.peek() {
                    if ch.is_ascii_alphanumeric() || ch == b'_' || ch > 127 {
                        self.pos += 1;
                    } else {
                        break;
                    }
                }
                let ident = std::str::from_utf8(&self.src[start..self.pos])
                    .map_err(|_| WireError::invalid("vibesynth parse", "invalid utf8 ident"))?;
                match ident {
                    "rol" => Ok(Tok::Rol),
                    "ror" => Ok(Tok::Ror),
                    "uext" => {
                        let n = self.read_u32_paren("uext")?;
                        let n = u16::try_from(n)
                            .map_err(|_| WireError::invalid("vibesynth parse", "uext overflow"))?;
                        Ok(Tok::Uext(n))
                    }
                    "sext" => {
                        let n = self.read_u32_paren("sext")?;
                        let n = u16::try_from(n)
                            .map_err(|_| WireError::invalid("vibesynth parse", "sext overflow"))?;
                        Ok(Tok::Sext(n))
                    }
                    "restrict" => {
                        let (lo, hi) = self.read_restrict_args()?;
                        Ok(Tok::Restrict(lo, hi))
                    }
                    _ => {
                        let width = self.read_size_tag()?;
                        Ok(Tok::Ident(ident.to_owned(), width))
                    }
                }
            }
            other => Err(WireError::invalid(
                "vibesynth parse",
                format!("unexpected character {:?}", other as char),
            )),
        }
    }
}

fn parse_vibesynth_expr(
    input: &str,
    default_width: u32,
    leaves: &[TypedRef],
    builder: &mut ExprBuilder,
) -> bv_wire::Result<TypedRef> {
    let mut lex = Lexer::new(input);
    let first = lex.next_token()?;
    let mut parser = Parser {
        lex,
        cur: first,
        default_width,
        leaves,
        builder,
    };
    let val = parser.parse_ternary()?;
    if parser.cur != Tok::Eof {
        return Err(WireError::invalid(
            "vibesynth parse",
            format!("trailing token {:?}", parser.cur),
        ));
    }
    Ok(val)
}

struct Parser<'a, 'b> {
    lex: Lexer<'a>,
    cur: Tok,
    default_width: u32,
    leaves: &'b [TypedRef],
    builder: &'b mut ExprBuilder,
}

impl<'a, 'b> Parser<'a, 'b> {
    fn bump(&mut self) -> bv_wire::Result<Tok> {
        let next = self.lex.next_token()?;
        Ok(std::mem::replace(&mut self.cur, next))
    }

    fn make_const(&mut self, value: u128, width: u32) -> bv_wire::Result<TypedRef> {
        let node = if width <= 64 {
            self.builder.bv_const(value as u64, width)?
        } else {
            let nbytes = (width as usize).div_ceil(8);
            let le = value.to_le_bytes();
            let mut bytes = vec![0u8; nbytes];
            let copy_len = nbytes.min(le.len());
            bytes[..copy_len].copy_from_slice(&le[..copy_len]);
            self.builder.bv_const_wide(&bytes, width)?
        };
        Ok(TypedRef { node, width })
    }

    fn align_bv(&mut self, a: TypedRef, b: TypedRef) -> bv_wire::Result<(TypedRef, TypedRef)> {
        let a = a.as_bv(self.builder)?;
        let b = b.as_bv(self.builder)?;
        if a.width == b.width {
            return Ok((a, b));
        }
        if a.width < b.width {
            let diff = u16::try_from(b.width - a.width)
                .map_err(|_| WireError::invalid("vibesynth parse", "width align overflow"))?;
            let ext = self.builder.bv_zext(a.node, diff)?;
            Ok((
                TypedRef {
                    node: ext,
                    width: b.width,
                },
                b,
            ))
        } else {
            let diff = u16::try_from(a.width - b.width)
                .map_err(|_| WireError::invalid("vibesynth parse", "width align overflow"))?;
            let ext = self.builder.bv_zext(b.node, diff)?;
            Ok((
                a,
                TypedRef {
                    node: ext,
                    width: a.width,
                },
            ))
        }
    }

    fn parse_ternary(&mut self) -> bv_wire::Result<TypedRef> {
        let cond = self.parse_or()?;
        if self.cur == Tok::Question {
            self.bump()?;
            let then_v = self.parse_ternary()?;
            if self.cur != Tok::Colon {
                return Err(WireError::invalid("vibesynth parse", "expected ':' in ?:"));
            }
            self.bump()?;
            let else_v = self.parse_ternary()?;
            let c = cond.as_bool(self.builder)?;
            if then_v.node.sort() == Sort::Bool && else_v.node.sort() == Sort::Bool {
                let r = self.builder.bool_ite(c, then_v.node, else_v.node)?;
                return Ok(TypedRef { node: r, width: 0 });
            }
            let (t, e) = self.align_bv(then_v, else_v)?;
            let r = self.builder.bv_ite(c, t.node, e.node)?;
            return Ok(TypedRef {
                node: r,
                width: t.width,
            });
        }
        Ok(cond)
    }

    fn parse_or(&mut self) -> bv_wire::Result<TypedRef> {
        let mut lhs = self.parse_xor()?;
        while self.cur == Tok::Pipe {
            self.bump()?;
            let rhs = self.parse_xor()?;
            let (a, b) = self.align_bv(lhs, rhs)?;
            lhs = TypedRef {
                node: self.builder.bv_or(a.node, b.node)?,
                width: a.width,
            };
        }
        Ok(lhs)
    }

    fn parse_xor(&mut self) -> bv_wire::Result<TypedRef> {
        let mut lhs = self.parse_and()?;
        while self.cur == Tok::Caret {
            self.bump()?;
            let rhs = self.parse_and()?;
            let (a, b) = self.align_bv(lhs, rhs)?;
            lhs = TypedRef {
                node: self.builder.bv_xor(a.node, b.node)?,
                width: a.width,
            };
        }
        Ok(lhs)
    }

    fn parse_and(&mut self) -> bv_wire::Result<TypedRef> {
        let mut lhs = self.parse_eq()?;
        while self.cur == Tok::Amp {
            self.bump()?;
            let rhs = self.parse_eq()?;
            let (a, b) = self.align_bv(lhs, rhs)?;
            lhs = TypedRef {
                node: self.builder.bv_and(a.node, b.node)?,
                width: a.width,
            };
        }
        Ok(lhs)
    }

    fn parse_eq(&mut self) -> bv_wire::Result<TypedRef> {
        let mut lhs = self.parse_cmp()?;
        while matches!(self.cur, Tok::Eq | Tok::Ne) {
            let op = self.bump()?;
            let rhs = self.parse_cmp()?;
            let (a, b) = self.align_bv(lhs, rhs)?;
            let node = match op {
                Tok::Eq => self.builder.bv_eq(a.node, b.node)?,
                Tok::Ne => self.builder.bv_ne(a.node, b.node)?,
                _ => unreachable!(),
            };
            lhs = TypedRef { node, width: 0 };
        }
        Ok(lhs)
    }

    fn parse_cmp(&mut self) -> bv_wire::Result<TypedRef> {
        let mut lhs = self.parse_shift()?;
        while matches!(
            self.cur,
            Tok::Ult | Tok::Ule | Tok::Ugt | Tok::Uge | Tok::Slt | Tok::Sle | Tok::Sgt | Tok::Sge
        ) {
            let op = self.bump()?;
            let rhs = self.parse_shift()?;
            let (a, b) = self.align_bv(lhs, rhs)?;
            let node = match op {
                Tok::Ult => self.builder.bv_ult(a.node, b.node)?,
                Tok::Ule => self.builder.bv_ule(a.node, b.node)?,
                Tok::Ugt => self.builder.bv_ugt(a.node, b.node)?,
                Tok::Uge => self.builder.bv_uge(a.node, b.node)?,
                Tok::Slt => self.builder.bv_slt(a.node, b.node)?,
                Tok::Sle => self.builder.bv_sle(a.node, b.node)?,
                Tok::Sgt => self.builder.bv_sgt(a.node, b.node)?,
                Tok::Sge => self.builder.bv_sge(a.node, b.node)?,
                _ => unreachable!(),
            };
            lhs = TypedRef { node, width: 0 };
        }
        Ok(lhs)
    }

    fn parse_shift(&mut self) -> bv_wire::Result<TypedRef> {
        let mut lhs = self.parse_add()?;
        while matches!(
            self.cur,
            Tok::Shl | Tok::Lsr | Tok::Asr | Tok::Rol | Tok::Ror | Tok::Concat
        ) {
            let op = self.bump()?;
            let rhs = self.parse_add()?;
            if op == Tok::Concat {
                let a = lhs.as_bv(self.builder)?;
                let b = rhs.as_bv(self.builder)?;
                let node = self.builder.bv_concat(a.node, b.node)?;
                lhs = TypedRef {
                    node,
                    width: a.width + b.width,
                };
                continue;
            }
            let (a, b) = self.align_bv(lhs, rhs)?;
            let node = match op {
                Tok::Shl => self.builder.bv_shl(a.node, b.node)?,
                Tok::Lsr => self.builder.bv_lshr(a.node, b.node)?,
                Tok::Asr => self.builder.bv_ashr(a.node, b.node)?,
                Tok::Rol => self.build_rotate(a.node, b.node, a.width, true)?,
                Tok::Ror => self.build_rotate(a.node, b.node, a.width, false)?,
                _ => unreachable!(),
            };
            lhs = TypedRef {
                node,
                width: a.width,
            };
        }
        Ok(lhs)
    }

    fn build_rotate(
        &mut self,
        x: NodeRef,
        amount: NodeRef,
        width: u32,
        left: bool,
    ) -> bv_wire::Result<NodeRef> {
        let w_const = self.make_const(u128::from(width), width)?.node;
        let rem = self.builder.bv_urem(amount, w_const)?;
        let inv = self.builder.bv_sub(w_const, rem)?;
        let zero = self.make_const(0, width)?.node;
        let is_zero = self.builder.bv_eq(rem, zero)?;
        let rotated = if left {
            let hi = self.builder.bv_shl(x, rem)?;
            let lo = self.builder.bv_lshr(x, inv)?;
            self.builder.bv_or(hi, lo)?
        } else {
            let lo = self.builder.bv_lshr(x, rem)?;
            let hi = self.builder.bv_shl(x, inv)?;
            self.builder.bv_or(lo, hi)?
        };
        self.builder.bv_ite(is_zero, x, rotated)
    }

    fn parse_add(&mut self) -> bv_wire::Result<TypedRef> {
        let mut lhs = self.parse_mul()?;
        while matches!(self.cur, Tok::Plus | Tok::Minus) {
            let op = self.bump()?;
            let rhs = self.parse_mul()?;
            let (a, b) = self.align_bv(lhs, rhs)?;
            let node = match op {
                Tok::Plus => self.builder.bv_add(a.node, b.node)?,
                Tok::Minus => self.builder.bv_sub(a.node, b.node)?,
                _ => unreachable!(),
            };
            lhs = TypedRef {
                node,
                width: a.width,
            };
        }
        Ok(lhs)
    }

    fn parse_mul(&mut self) -> bv_wire::Result<TypedRef> {
        let mut lhs = self.parse_pow()?;
        while matches!(
            self.cur,
            Tok::Star | Tok::Udiv | Tok::Sdiv | Tok::Urem | Tok::Srem
        ) {
            let op = self.bump()?;
            let rhs = self.parse_pow()?;
            let (a, b) = self.align_bv(lhs, rhs)?;
            let node = match op {
                Tok::Star => self.builder.bv_mul(a.node, b.node)?,
                Tok::Udiv => self.builder.bv_udiv(a.node, b.node)?,
                Tok::Sdiv => self.builder.bv_sdiv(a.node, b.node)?,
                Tok::Urem => self.builder.bv_urem(a.node, b.node)?,
                Tok::Srem => self.builder.bv_srem(a.node, b.node)?,
                _ => unreachable!(),
            };
            lhs = TypedRef {
                node,
                width: a.width,
            };
        }
        Ok(lhs)
    }

    fn parse_pow(&mut self) -> bv_wire::Result<TypedRef> {
        let lhs = self.parse_unary()?;
        if self.cur == Tok::Pow {
            self.bump()?;
            if let Tok::Int(exp, _) = self.cur {
                self.bump()?;
                let base = lhs.as_bv(self.builder)?;
                if exp == 0 {
                    return self.make_const(1, base.width);
                }
                let mut result = None;
                let mut factor = base.node;
                let mut e = exp;
                while e > 0 {
                    if e & 1 == 1 {
                        result = Some(match result {
                            None => factor,
                            Some(acc) => self.builder.bv_mul(acc, factor)?,
                        });
                    }
                    e >>= 1;
                    if e > 0 {
                        factor = self.builder.bv_mul(factor, factor)?;
                    }
                }
                return Ok(TypedRef {
                    node: result.unwrap_or(base.node),
                    width: base.width,
                });
            }
            return Err(WireError::invalid(
                "vibesynth parse",
                "non-constant exponent in **",
            ));
        }
        Ok(lhs)
    }

    fn parse_unary(&mut self) -> bv_wire::Result<TypedRef> {
        match self.cur.clone() {
            Tok::Tilde => {
                self.bump()?;
                let inner = self.parse_unary()?.as_bv(self.builder)?;
                let node = self.builder.bv_not(inner.node)?;
                Ok(TypedRef {
                    node,
                    width: inner.width,
                })
            }
            Tok::Minus => {
                self.bump()?;
                let inner = self.parse_unary()?.as_bv(self.builder)?;
                let node = self.builder.bv_neg(inner.node)?;
                Ok(TypedRef {
                    node,
                    width: inner.width,
                })
            }
            Tok::Bang => {
                self.bump()?;
                let inner = self.parse_unary()?;
                let b = inner.as_bool(self.builder)?;
                let node = self.builder.bool_not(b)?;
                Ok(TypedRef { node, width: 0 })
            }
            Tok::Uext(n) => {
                self.bump()?;
                let inner = self.parse_unary()?.as_bv(self.builder)?;
                let node = self.builder.bv_zext(inner.node, n)?;
                Ok(TypedRef {
                    node,
                    width: inner.width + u32::from(n),
                })
            }
            Tok::Sext(n) => {
                self.bump()?;
                let inner = self.parse_unary()?.as_bv(self.builder)?;
                let node = self.builder.bv_sext(inner.node, n)?;
                Ok(TypedRef {
                    node,
                    width: inner.width + u32::from(n),
                })
            }
            Tok::Restrict(lo, hi) => {
                self.bump()?;
                let inner = self.parse_unary()?.as_bv(self.builder)?;
                let node = self.builder.bv_extract(inner.node, hi, lo)?;
                Ok(TypedRef {
                    node,
                    width: hi - lo + 1,
                })
            }
            _ => self.parse_primary(),
        }
    }

    fn parse_primary(&mut self) -> bv_wire::Result<TypedRef> {
        match self.bump()? {
            Tok::LParen => {
                let inner = self.parse_ternary()?;
                if self.cur != Tok::RParen {
                    return Err(WireError::invalid("vibesynth parse", "expected ')'"));
                }
                self.bump()?;
                Ok(inner)
            }
            Tok::Int(val, width_opt) => {
                let w = width_opt.unwrap_or(self.default_width);
                self.make_const(val, w)
            }
            Tok::Ident(name, _width_opt) => {
                let idx_str = name.strip_prefix('v').ok_or_else(|| {
                    WireError::invalid("vibesynth parse", format!("unexpected variable {name:?}"))
                })?;
                let idx: usize = idx_str.parse().map_err(|_| {
                    WireError::invalid("vibesynth parse", format!("unexpected variable {name:?}"))
                })?;
                self.leaves.get(idx).copied().ok_or_else(|| {
                    WireError::invalid(
                        "vibesynth parse",
                        format!("variable index v{idx} out of range"),
                    )
                })
            }
            other => Err(WireError::invalid(
                "vibesynth parse",
                format!("unexpected token {other:?}"),
            )),
        }
    }
}

// ---------------------------------------------------------------------------
// Persistent pooled HTTP/HTTPS + minimal JSON client for vibesynth
// ---------------------------------------------------------------------------

fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

#[allow(clippy::too_many_arguments)]
fn call_vibesynth_http(
    client: &reqwest::blocking::Client,
    endpoint_url: &str,
    api_key: Option<&str>,
    expr: &str,
    bitwidth: u32,
    profile: &str,
    verify_proof: bool,
    timeout: Duration,
) -> Result<Option<String>, String> {
    let body = format!(
        "{{\"expr\":{},\"bitwidth\":{},\"profile\":{},\"verify_proof\":{},\"wait\":true,\"source\":\"bv-server\"}}",
        json_escape(expr),
        bitwidth,
        json_escape(profile),
        if verify_proof { "true" } else { "false" }
    );

    let mut req = client
        .post(endpoint_url)
        .timeout(timeout)
        .header("Content-Type", "application/json");
    if let Some(key) = api_key {
        if !key.is_empty() {
            req = req.header("Authorization", format!("Bearer {key}"));
        }
    }

    let resp = req
        .body(body)
        .send()
        .map_err(|e| format!("http request failed: {e}"))?;
    if resp.status().as_u16() != 200 {
        return Ok(None);
    }
    let body_str = resp
        .text()
        .map_err(|e| format!("read response body: {e}"))?;

    let root = parse_json(&body_str)?;
    let run = root.get("run").ok_or("missing run field")?;
    let status = run.get_str("status").unwrap_or("");
    if status != "ok" {
        return Ok(None);
    }
    if verify_proof {
        let verdict = run.get_str("verdict").unwrap_or("");
        if verdict != "proved_compositional" && verdict != "proved" {
            return Ok(None);
        }
    }
    let syn_expr = run.get_str("syn_expr").unwrap_or("");
    if syn_expr.is_empty() {
        return Ok(None);
    }
    Ok(Some(syn_expr.to_owned()))
}

#[derive(Debug)]
enum JsonVal {
    Other,
    Str(String),
    Obj(Vec<(String, JsonVal)>),
}

impl JsonVal {
    fn get(&self, key: &str) -> Option<&JsonVal> {
        match self {
            JsonVal::Obj(entries) => entries.iter().find(|(k, _)| k == key).map(|(_, v)| v),
            _ => None,
        }
    }

    fn get_str(&self, key: &str) -> Option<&str> {
        match self.get(key)? {
            JsonVal::Str(s) => Some(s.as_str()),
            _ => None,
        }
    }
}

fn parse_json(s: &str) -> Result<JsonVal, String> {
    let mut p = JsonParser {
        src: s.as_bytes(),
        pos: 0,
    };
    p.parse_value()
}

struct JsonParser<'a> {
    src: &'a [u8],
    pos: usize,
}

impl<'a> JsonParser<'a> {
    fn skip_ws(&mut self) {
        while self.pos < self.src.len() && self.src[self.pos].is_ascii_whitespace() {
            self.pos += 1;
        }
    }

    fn parse_value(&mut self) -> Result<JsonVal, String> {
        self.skip_ws();
        let b = *self.src.get(self.pos).ok_or("unexpected EOF in JSON")?;
        match b {
            b'{' => self.parse_obj(),
            b'[' => self.parse_arr(),
            b'"' => self.parse_string().map(JsonVal::Str),
            b't' if self.src[self.pos..].starts_with(b"true") => {
                self.pos += 4;
                Ok(JsonVal::Other)
            }
            b'f' if self.src[self.pos..].starts_with(b"false") => {
                self.pos += 5;
                Ok(JsonVal::Other)
            }
            b'n' if self.src[self.pos..].starts_with(b"null") => {
                self.pos += 4;
                Ok(JsonVal::Other)
            }
            b'-' | b'0'..=b'9' => {
                while self.pos < self.src.len()
                    && matches!(
                        self.src[self.pos],
                        b'-' | b'+' | b'.' | b'e' | b'E' | b'0'..=b'9'
                    )
                {
                    self.pos += 1;
                }
                Ok(JsonVal::Other)
            }
            _ => Err(format!("unexpected JSON byte {}", b as char)),
        }
    }

    fn parse_obj(&mut self) -> Result<JsonVal, String> {
        self.pos += 1; // '{'
        let mut entries = Vec::new();
        self.skip_ws();
        if self.src.get(self.pos) == Some(&b'}') {
            self.pos += 1;
            return Ok(JsonVal::Obj(entries));
        }
        loop {
            self.skip_ws();
            let key = self.parse_string()?;
            self.skip_ws();
            if self.src.get(self.pos) != Some(&b':') {
                return Err("expected ':' in JSON object".to_owned());
            }
            self.pos += 1;
            let val = self.parse_value()?;
            entries.push((key, val));
            self.skip_ws();
            match self.src.get(self.pos) {
                Some(b',') => self.pos += 1,
                Some(b'}') => {
                    self.pos += 1;
                    return Ok(JsonVal::Obj(entries));
                }
                _ => return Err("expected ',' or '}' in JSON object".to_owned()),
            }
        }
    }

    fn parse_arr(&mut self) -> Result<JsonVal, String> {
        self.pos += 1; // '['
        self.skip_ws();
        if self.src.get(self.pos) == Some(&b']') {
            self.pos += 1;
            return Ok(JsonVal::Other);
        }
        loop {
            let _ = self.parse_value()?;
            self.skip_ws();
            match self.src.get(self.pos) {
                Some(b',') => self.pos += 1,
                Some(b']') => {
                    self.pos += 1;
                    return Ok(JsonVal::Other);
                }
                _ => return Err("expected ',' or ']' in JSON array".to_owned()),
            }
        }
    }

    fn parse_string(&mut self) -> Result<String, String> {
        if self.src.get(self.pos) != Some(&b'"') {
            return Err("expected '\"'".to_owned());
        }
        self.pos += 1;
        let mut out = String::new();
        while self.pos < self.src.len() {
            let b = self.src[self.pos];
            self.pos += 1;
            match b {
                b'"' => return Ok(out),
                b'\\' => {
                    let esc = *self.src.get(self.pos).ok_or("EOF in escape")?;
                    self.pos += 1;
                    match esc {
                        b'"' => out.push('"'),
                        b'\\' => out.push('\\'),
                        b'/' => out.push('/'),
                        b'n' => out.push('\n'),
                        b'r' => out.push('\r'),
                        b't' => out.push('\t'),
                        b'b' => out.push('\u{0008}'),
                        b'f' => out.push('\u{000C}'),
                        b'u' => {
                            if self.pos + 4 > self.src.len() {
                                return Err("truncated \\u escape".to_owned());
                            }
                            let hex = std::str::from_utf8(&self.src[self.pos..self.pos + 4])
                                .map_err(|_| "bad \\u escape")?;
                            let code =
                                u32::from_str_radix(hex, 16).map_err(|_| "invalid \\u hex")?;
                            self.pos += 4;
                            if let Some(ch) = char::from_u32(code) {
                                out.push(ch);
                            }
                        }
                        other => out.push(other as char),
                    }
                }
                c => out.push(c as char),
            }
        }
        Err("unterminated JSON string".to_owned())
    }
}
