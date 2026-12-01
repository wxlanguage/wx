mod actor;
mod backend;
mod call;
mod completion;
mod convert;
mod diagnostics;
mod documents;
mod hover;
mod incremental;
mod projects;
mod query;
mod rename;
mod requests;
mod semantic_tokens;
mod signature_help;
mod snapshot;
mod state;
pub mod task;
mod trace;

#[cfg(test)]
mod tests;

pub use backend::{Backend, build_service, build_service_incremental};
#[cfg(not(target_arch = "wasm32"))]
pub use backend::{run_stdio, run_stdio_incremental};
