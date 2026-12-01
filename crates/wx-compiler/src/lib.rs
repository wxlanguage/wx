pub mod ast;
pub mod backend;
#[cfg(test)]
mod backend_tests;
pub mod codegen;
pub mod diagnostics;
pub mod incremental;
mod index;
pub mod mir;
pub mod opt;
pub mod symbols;
#[cfg(test)]
pub mod testing;
pub mod tir;
pub mod vfs;
pub mod wasm;
