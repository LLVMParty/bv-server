use std::path::PathBuf;
use std::sync::Arc;

use bv_server::{
    default_legacy_recording_tree, init_recording, migrate_recording_tree, recording_db_path,
    serve_tcp, Backend, BinbitBackend, ChainedSimplifyBackend, CommandRouterBackend,
    QfbvsmtrsBackend, RacingBackend, RumbaBackend, ServerConfig, VibeSynthBackend, Z3Backend,
};

fn main() -> std::io::Result<()> {
    let mut args = std::env::args().skip(1);
    let arg = args.next();
    if arg.as_deref() == Some("migrate-recordings") {
        migrate_recordings_command(args)?;
        return Ok(());
    }
    let addr = arg.unwrap_or_else(|| "127.0.0.1:9123".to_owned());
    let solver = Arc::new(
        RacingBackend::new(vec![
            Arc::new(Z3Backend),
            Arc::new(BinbitBackend),
            Arc::new(QfbvsmtrsBackend),
        ])
        .with_default_budget_ms(30_000),
    );
    let (simplifier, simplifier_desc): (Arc<dyn Backend>, String) =
        if let Some(gs) = VibeSynthBackend::from_env() {
            let auth_tag = if gs.config().api_key.is_some() {
                ", api_key=configured"
            } else {
                ""
            };
            let desc = format!(
                "rumba + vibesynth simplifier ({}{auth_tag})",
                gs.config().endpoint_url
            );
            (
                Arc::new(ChainedSimplifyBackend::new(
                    Arc::new(RumbaBackend),
                    Arc::new(gs),
                )),
                desc,
            )
        } else {
            (Arc::new(RumbaBackend), "rumba simplifier".to_owned())
        };
    let backend = Arc::new(CommandRouterBackend::new(simplifier, solver));
    eprintln!(
        "bv-server listening on {addr} with {simplifier_desc} + racing solver (z3 crate + binbit + qfbvsmtrs)"
    );
    init_recording();
    serve_tcp(addr, ServerConfig::new(backend))
}

fn migrate_recordings_command(mut args: impl Iterator<Item = String>) -> std::io::Result<()> {
    let source = args
        .next()
        .map(PathBuf::from)
        .or_else(default_legacy_recording_tree);
    let db = args.next().map(PathBuf::from).or_else(recording_db_path);
    if args.next().is_some() {
        return Err(std::io::Error::new(
            std::io::ErrorKind::InvalidInput,
            "usage: bv-server migrate-recordings [SOURCE_DIR] [DB_PATH]",
        ));
    }

    let source = source.ok_or_else(|| {
        std::io::Error::new(
            std::io::ErrorKind::NotFound,
            "could not determine default legacy recording directory; pass SOURCE_DIR explicitly",
        )
    })?;
    let db = db.ok_or_else(|| {
        std::io::Error::new(
            std::io::ErrorKind::NotFound,
            "recording database disabled; pass DB_PATH explicitly",
        )
    })?;
    let report = migrate_recording_tree(&source, &db)?;

    eprintln!(
        "bv-server: migrated {} recording(s), {} duplicate(s), {} skipped ({} scanned)",
        report.inserted,
        report.duplicates,
        report.skipped(),
        report.scanned
    );
    Ok(())
}
