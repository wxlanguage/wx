//! Incremental compilation building blocks.
//!
//! Developed alongside the existing whole-program pipeline so each layer
//! (stable fingerprinting, canonical item identities, per-file declaration
//! extraction, and the query database) can be designed and validated cleanly
//! before replacing the legacy stages.

pub mod ast_hash;
pub mod body;
pub mod cache;
pub mod db;
pub mod file_decls;
pub mod fingerprint;
pub mod ids;
pub mod impls;
pub mod loader;
pub mod lower;
pub mod module_tree;
pub mod resolve;
pub mod signatures;
pub mod types;

pub use ast_hash::{hash_item_body, hash_item_signature};
pub use body::{BodyDiag, BodyErrorKind, CheckedBody};
pub use cache::{CacheConfig, CacheLoadError, CacheStats};
pub use db::{Database, DepNode, QueryStats, Revision};
pub use file_decls::{
	AstDefLoc, AstIdMap, DeclEntry, ExportDecl, ExternalModDecl, FileDecls,
	ImplHeader, ImportExternalName, PackageInstanceDecl, UseDecl, UseTarget,
	extract_file_decls,
};
pub use fingerprint::{
	Fingerprint, StableHash, StableHasher, StableHashingContext, fingerprint_of,
};
pub use ids::{
	DefId, DefInterner, DefKey, DefKind, DefNameKey, DefParent, FileId,
	FileInterner, FileKey, PackageId, PackageInterner, PackageKey,
};
pub use impls::{ImplBucketKey, IndexedImpl, PackageImplIndex};
pub use loader::{LoadError, load_core, load_package};
pub use lower::{
	InstanceId, InstanceInterner, InstanceKey, LowerError, LoweredFunction,
};
pub use module_tree::{FileModule, ModuleTreeError, PackageModuleTree};
pub use resolve::{LocalBinding, NameResolution, ScopeLocalDecls};
pub use signatures::{
	FieldSig, ItemSignature, ParamSig, SigError, SignatureResult,
};
pub use types::{TypeData, TypeId, TypeInterner};
