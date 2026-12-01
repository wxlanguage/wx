//! Bounded, single-file binary persistence for [`Database`].
//!
//! Solves two CLI pain points together:
//! 1. **Cold-start reuse**: Saves verified query results (`file_decls`,
//!    `package_module_tree`, `scope_local_decls`, `resolve_in_scope`,
//!    `package_impls`, `package_impl_bucket`, `reachable_impl_bucket`) along
//!    with their dependency [`Fingerprint`]s so a fresh CLI process skips
//!    parsing and extracting unchanged packages (including embedded `core`).
//! 2. **No trashed `target/` directory**: Everything lives in one bounded
//!    binary blob keyed by compiler/core fingerprint and schema version, with
//!    generation-based LRU eviction enforced against [`CacheConfig::max_bytes`].

use rustc_hash::FxHashMap;
use string_interner::symbol::{Symbol, SymbolU32};

use crate::ast::{ExprId, Ownership};
use crate::mir::{
	self, BinaryOp, Body, Case, CompareOp, ConvertOp, ExprKind, FunctionFlags,
	FunctionId, GlobalId, LabelId, LoadAccess, Local, LocalIndex, MemoryId,
	Mutability, SignatureIndex, StaticEntryId, StoreAccess, UnaryOp, ValueType,
};
use crate::vfs::{AbsolutePath, CORE_FILES};

use super::body::{BodyDiag, BodyErrorKind, CheckedBody};
use super::db::{Database, DepNode, Memo, Revision};
use super::file_decls::{
	DeclEntry, ExportDecl, ExternalModDecl, FileDecls, ImplHeader,
	ImportExternalName, PackageInstanceDecl, UseDecl, UseTarget,
};
use super::fingerprint::{Fingerprint, StableHasher};
use super::ids::{
	DefId, DefKey, DefKind, DefNameKey, DefParent, FileId, FileKey, PackageId,
	PackageKey,
};
use super::impls::{ImplBucketKey, IndexedImpl, PackageImplIndex};
use super::lower::{InstanceId, InstanceKey, LoweredFunction};
use super::module_tree::{FileModule, ModuleTreeError, PackageModuleTree};
use super::resolve::{LocalBinding, NameResolution, ScopeLocalDecls};
use super::signatures::{
	FieldSig, ItemSignature, ParamSig, SigError, SignatureResult,
};
use super::types::{TypeData, TypeId};

const MAGIC: [u8; 4] = *b"WXIC";
const FORMAT_VERSION: u32 = 4;

/// Configuration for saving a bounded incremental cache.
#[derive(Clone, Copy)]
#[cfg_attr(any(debug_assertions, test), derive(Debug))]
pub struct CacheConfig {
	/// Hard upper bound on the serialized cache size in bytes. Least-recently
	/// used entries are evicted first to stay within this budget.
	pub max_bytes: usize,
}

impl Default for CacheConfig {
	fn default() -> Self {
		Self {
			// 32 MiB default cap — plenty for large workspaces, never unbounded.
			max_bytes: 32 * 1024 * 1024,
		}
	}
}

/// Summary returned by [`Database::save_cache`].
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(any(debug_assertions, test), derive(Debug))]
pub struct CacheStats {
	pub entries_saved: usize,
	pub entries_evicted: usize,
	pub bytes_written: usize,
}

/// Reason a persisted cache blob could not be loaded (callers should treat
/// all of these as a clean cache miss and rebuild).
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(any(debug_assertions, test), derive(Debug))]
pub enum CacheLoadError {
	InvalidMagic,
	UnsupportedVersion(u32),
	CompilerVersionMismatch,
	CorruptData,
}

/// Deterministic fingerprint of this compiler build and its embedded `core/`.
fn compiler_fingerprint() -> Fingerprint {
	let mut h = StableHasher::new();
	h.write_str(env!("CARGO_PKG_VERSION"));
	h.write_len(CORE_FILES.len());
	for &(path, source) in CORE_FILES {
		h.write_str(path);
		h.write_str(source);
	}
	h.finish()
}

// --- Compact binary writer & reader ---

struct Writer {
	buf: Vec<u8>,
}

impl Writer {
	fn new() -> Self {
		Self { buf: Vec::new() }
	}

	fn write_u8(&mut self, v: u8) {
		self.buf.push(v);
	}

	fn write_bool(&mut self, v: bool) {
		self.write_u8(u8::from(v));
	}

	fn write_u32(&mut self, v: u32) {
		self.buf.extend_from_slice(&v.to_le_bytes());
	}

	fn write_u64(&mut self, v: u64) {
		self.buf.extend_from_slice(&v.to_le_bytes());
	}

	fn write_fp(&mut self, fp: Fingerprint) {
		self.buf.extend_from_slice(&fp.to_le_bytes());
	}

	fn write_str(&mut self, s: &str) {
		self.write_u32(
			u32::try_from(s.len()).expect("string length exceeds u32"),
		);
		self.buf.extend_from_slice(s.as_bytes());
	}

	fn write_sym(&mut self, sym: SymbolU32) {
		self.write_u32(sym.to_usize() as u32);
	}

	fn write_opt_sym(&mut self, sym: Option<SymbolU32>) {
		match sym {
			None => self.write_u8(0),
			Some(s) => {
				self.write_u8(1);
				self.write_sym(s);
			}
		}
	}

	fn write_pkg(&mut self, id: PackageId) {
		self.write_u32(u32::from(id));
	}

	fn write_file(&mut self, id: FileId) {
		self.write_u32(u32::from(id));
	}

	fn write_def(&mut self, id: DefId) {
		self.write_u32(u32::from(id));
	}

	fn write_opt_def(&mut self, id: Option<DefId>) {
		match id {
			None => self.write_u8(0),
			Some(d) => {
				self.write_u8(1);
				self.write_def(d);
			}
		}
	}

	fn write_ty(&mut self, id: TypeId) {
		self.write_u32(u32::from(id));
	}

	fn write_inst(&mut self, id: InstanceId) {
		self.write_u32(u32::from(id));
	}

	fn write_opt_ty(&mut self, id: Option<TypeId>) {
		match id {
			None => self.write_u8(0),
			Some(t) => {
				self.write_u8(1);
				self.write_ty(t);
			}
		}
	}

	fn write_opt_fp(&mut self, fp: Option<Fingerprint>) {
		match fp {
			None => self.write_u8(0),
			Some(fp) => {
				self.write_u8(1);
				self.write_fp(fp);
			}
		}
	}

	fn write_bucket(&mut self, bucket: ImplBucketKey) {
		match bucket {
			ImplBucketKey::Inherent { target } => {
				self.write_u8(0);
				self.write_def(target);
			}
			ImplBucketKey::Trait { trait_def, target } => {
				self.write_u8(1);
				self.write_def(trait_def);
				self.write_def(target);
			}
		}
	}

	fn write_dep_node(&mut self, node: DepNode) {
		match node {
			DepNode::FileText(f) => {
				self.write_u8(0);
				self.write_file(f);
			}
			DepNode::FilePresence(f) => {
				self.write_u8(1);
				self.write_file(f);
			}
			DepNode::PackageEntry(p) => {
				self.write_u8(2);
				self.write_pkg(p);
			}
			DepNode::PackageDeps(p) => {
				self.write_u8(3);
				self.write_pkg(p);
			}
			DepNode::Parse(f) => {
				self.write_u8(4);
				self.write_file(f);
			}
			DepNode::FileDecls(f, d) => {
				self.write_u8(5);
				self.write_file(f);
				self.write_def(d);
			}
			DepNode::FilePublicDecls(f, d) => {
				self.write_u8(6);
				self.write_file(f);
				self.write_def(d);
			}
			DepNode::PackageModuleTree(p) => {
				self.write_u8(7);
				self.write_pkg(p);
			}
			DepNode::ScopeLocalDecls(d) => {
				self.write_u8(8);
				self.write_def(d);
			}
			DepNode::ResolveInScope(d, s) => {
				self.write_u8(9);
				self.write_def(d);
				self.write_sym(s);
			}
			DepNode::ItemSignatureFp(d) => {
				self.write_u8(10);
				self.write_def(d);
			}
			DepNode::ItemBodyFp(d) => {
				self.write_u8(11);
				self.write_def(d);
			}
			DepNode::PackageImpls(p) => {
				self.write_u8(12);
				self.write_pkg(p);
			}
			DepNode::PackageImplBucket(p, b) => {
				self.write_u8(13);
				self.write_pkg(p);
				self.write_bucket(b);
			}
			DepNode::ReachableImplBucket(p, b) => {
				self.write_u8(14);
				self.write_pkg(p);
				self.write_bucket(b);
			}
			DepNode::Signature(d) => {
				self.write_u8(15);
				self.write_def(d);
			}
			DepNode::CheckBody(d) => {
				self.write_u8(16);
				self.write_def(d);
			}
			DepNode::LowerFunction(inst) => {
				self.write_u8(17);
				self.write_inst(inst);
			}
		}
	}

	fn write_deps(&mut self, deps: &[(DepNode, Fingerprint)]) {
		self.write_u32(deps.len() as u32);
		for &(node, fp) in deps {
			self.write_dep_node(node);
			self.write_fp(fp);
		}
	}

	fn write_sym_slice(&mut self, syms: &[SymbolU32]) {
		self.write_u32(syms.len() as u32);
		for &s in syms {
			self.write_sym(s);
		}
	}

	fn write_use_decl(&mut self, u: &UseDecl) {
		self.write_def(u.scope);
		self.write_bool(u.is_pub);
		self.write_sym_slice(&u.path);
		match u.target {
			UseTarget::Glob => self.write_u8(0),
			UseTarget::Name { alias } => {
				self.write_u8(1);
				self.write_opt_sym(alias);
			}
		}
	}
}

struct Reader<'a> {
	bytes: &'a [u8],
	pos: usize,
}

struct Remap {
	syms: Vec<SymbolU32>,
	pkgs: Vec<PackageId>,
	files: Vec<FileId>,
	defs: Vec<DefId>,
	types: Vec<TypeId>,
	instances: Vec<InstanceId>,
}

impl<'a> Reader<'a> {
	fn new(bytes: &'a [u8]) -> Self {
		Self { bytes, pos: 0 }
	}

	fn read_bytes(&mut self, len: usize) -> Result<&'a [u8], CacheLoadError> {
		let end = self
			.pos
			.checked_add(len)
			.ok_or(CacheLoadError::CorruptData)?;
		let slice = self
			.bytes
			.get(self.pos..end)
			.ok_or(CacheLoadError::CorruptData)?;
		self.pos = end;
		Ok(slice)
	}

	fn read_u8(&mut self) -> Result<u8, CacheLoadError> {
		Ok(self.read_bytes(1)?[0])
	}

	fn read_bool(&mut self) -> Result<bool, CacheLoadError> {
		match self.read_u8()? {
			0 => Ok(false),
			1 => Ok(true),
			_ => Err(CacheLoadError::CorruptData),
		}
	}

	fn read_u32(&mut self) -> Result<u32, CacheLoadError> {
		let b: [u8; 4] = self.read_bytes(4)?.try_into().unwrap();
		Ok(u32::from_le_bytes(b))
	}

	fn read_u64(&mut self) -> Result<u64, CacheLoadError> {
		let b: [u8; 8] = self.read_bytes(8)?.try_into().unwrap();
		Ok(u64::from_le_bytes(b))
	}

	fn read_fp(&mut self) -> Result<Fingerprint, CacheLoadError> {
		let b: [u8; 16] = self.read_bytes(16)?.try_into().unwrap();
		Ok(Fingerprint::from_le_bytes(b))
	}

	fn read_str(&mut self) -> Result<&'a str, CacheLoadError> {
		let len = self.read_u32()? as usize;
		let bytes = self.read_bytes(len)?;
		std::str::from_utf8(bytes).map_err(|_| CacheLoadError::CorruptData)
	}

	fn read_sym(&mut self, remap: &Remap) -> Result<SymbolU32, CacheLoadError> {
		let idx = self.read_u32()? as usize;
		remap
			.syms
			.get(idx)
			.copied()
			.ok_or(CacheLoadError::CorruptData)
	}

	fn read_opt_sym(
		&mut self,
		remap: &Remap,
	) -> Result<Option<SymbolU32>, CacheLoadError> {
		match self.read_u8()? {
			0 => Ok(None),
			1 => Ok(Some(self.read_sym(remap)?)),
			_ => Err(CacheLoadError::CorruptData),
		}
	}

	fn read_pkg(&mut self, remap: &Remap) -> Result<PackageId, CacheLoadError> {
		let idx = self.read_u32()? as usize;
		remap
			.pkgs
			.get(idx)
			.copied()
			.ok_or(CacheLoadError::CorruptData)
	}

	fn read_file(&mut self, remap: &Remap) -> Result<FileId, CacheLoadError> {
		let idx = self.read_u32()? as usize;
		remap
			.files
			.get(idx)
			.copied()
			.ok_or(CacheLoadError::CorruptData)
	}

	fn read_def(&mut self, remap: &Remap) -> Result<DefId, CacheLoadError> {
		let idx = self.read_u32()? as usize;
		remap
			.defs
			.get(idx)
			.copied()
			.ok_or(CacheLoadError::CorruptData)
	}

	fn read_opt_def(
		&mut self,
		remap: &Remap,
	) -> Result<Option<DefId>, CacheLoadError> {
		match self.read_u8()? {
			0 => Ok(None),
			1 => Ok(Some(self.read_def(remap)?)),
			_ => Err(CacheLoadError::CorruptData),
		}
	}

	fn read_ty(&mut self, remap: &Remap) -> Result<TypeId, CacheLoadError> {
		let idx = self.read_u32()? as usize;
		remap
			.types
			.get(idx)
			.copied()
			.ok_or(CacheLoadError::CorruptData)
	}

	fn read_inst(
		&mut self,
		remap: &Remap,
	) -> Result<InstanceId, CacheLoadError> {
		let idx = self.read_u32()? as usize;
		remap
			.instances
			.get(idx)
			.copied()
			.ok_or(CacheLoadError::CorruptData)
	}

	fn read_opt_ty(
		&mut self,
		remap: &Remap,
	) -> Result<Option<TypeId>, CacheLoadError> {
		match self.read_u8()? {
			0 => Ok(None),
			1 => Ok(Some(self.read_ty(remap)?)),
			_ => Err(CacheLoadError::CorruptData),
		}
	}

	fn read_opt_fp(&mut self) -> Result<Option<Fingerprint>, CacheLoadError> {
		match self.read_u8()? {
			0 => Ok(None),
			1 => Ok(Some(self.read_fp()?)),
			_ => Err(CacheLoadError::CorruptData),
		}
	}

	fn read_bucket(
		&mut self,
		remap: &Remap,
	) -> Result<ImplBucketKey, CacheLoadError> {
		match self.read_u8()? {
			0 => Ok(ImplBucketKey::Inherent {
				target: self.read_def(remap)?,
			}),
			1 => Ok(ImplBucketKey::Trait {
				trait_def: self.read_def(remap)?,
				target: self.read_def(remap)?,
			}),
			_ => Err(CacheLoadError::CorruptData),
		}
	}

	fn read_dep_node(
		&mut self,
		remap: &Remap,
	) -> Result<DepNode, CacheLoadError> {
		Ok(match self.read_u8()? {
			0 => DepNode::FileText(self.read_file(remap)?),
			1 => DepNode::FilePresence(self.read_file(remap)?),
			2 => DepNode::PackageEntry(self.read_pkg(remap)?),
			3 => DepNode::PackageDeps(self.read_pkg(remap)?),
			4 => DepNode::Parse(self.read_file(remap)?),
			5 => DepNode::FileDecls(
				self.read_file(remap)?,
				self.read_def(remap)?,
			),
			6 => DepNode::FilePublicDecls(
				self.read_file(remap)?,
				self.read_def(remap)?,
			),
			7 => DepNode::PackageModuleTree(self.read_pkg(remap)?),
			8 => DepNode::ScopeLocalDecls(self.read_def(remap)?),
			9 => DepNode::ResolveInScope(
				self.read_def(remap)?,
				self.read_sym(remap)?,
			),
			10 => DepNode::ItemSignatureFp(self.read_def(remap)?),
			11 => DepNode::ItemBodyFp(self.read_def(remap)?),
			12 => DepNode::PackageImpls(self.read_pkg(remap)?),
			13 => DepNode::PackageImplBucket(
				self.read_pkg(remap)?,
				self.read_bucket(remap)?,
			),
			14 => DepNode::ReachableImplBucket(
				self.read_pkg(remap)?,
				self.read_bucket(remap)?,
			),
			15 => DepNode::Signature(self.read_def(remap)?),
			16 => DepNode::CheckBody(self.read_def(remap)?),
			17 => DepNode::LowerFunction(self.read_inst(remap)?),
			_ => return Err(CacheLoadError::CorruptData),
		})
	}

	fn read_deps(
		&mut self,
		remap: &Remap,
	) -> Result<Box<[(DepNode, Fingerprint)]>, CacheLoadError> {
		let len = self.read_u32()? as usize;
		let mut deps = Vec::with_capacity(len.min(1024));
		for _ in 0..len {
			let node = self.read_dep_node(remap)?;
			let fp = self.read_fp()?;
			deps.push((node, fp));
		}
		Ok(deps.into_boxed_slice())
	}

	fn read_sym_slice(
		&mut self,
		remap: &Remap,
	) -> Result<Box<[SymbolU32]>, CacheLoadError> {
		let len = self.read_u32()? as usize;
		let mut out = Vec::with_capacity(len.min(1024));
		for _ in 0..len {
			out.push(self.read_sym(remap)?);
		}
		Ok(out.into_boxed_slice())
	}

	fn read_use_decl(
		&mut self,
		remap: &Remap,
	) -> Result<UseDecl, CacheLoadError> {
		let scope = self.read_def(remap)?;
		let is_pub = self.read_bool()?;
		let path = self.read_sym_slice(remap)?;
		let target = match self.read_u8()? {
			0 => UseTarget::Glob,
			1 => UseTarget::Name {
				alias: self.read_opt_sym(remap)?,
			},
			_ => return Err(CacheLoadError::CorruptData),
		};
		Ok(UseDecl {
			scope,
			is_pub,
			path,
			target,
		})
	}
}

fn def_kind_from_u8(tag: u8) -> Result<DefKind, CacheLoadError> {
	Ok(match tag {
		0 => DefKind::Module,
		1 => DefKind::Struct,
		2 => DefKind::Enum,
		3 => DefKind::Trait,
		4 => DefKind::TypeSet,
		5 => DefKind::TypeAlias,
		6 => DefKind::Function,
		7 => DefKind::Const,
		8 => DefKind::Global,
		9 => DefKind::Memory,
		10 => DefKind::PackageType,
		11 => DefKind::PackageConst,
		12 => DefKind::PackageInstance,
		13 => DefKind::ImportBlock,
		14 => DefKind::TraitImpl,
		15 => DefKind::InherentImpl,
		16 => DefKind::Field,
		17 => DefKind::Variant,
		_ => return Err(CacheLoadError::CorruptData),
	})
}

const ENTRY_FILE_DECLS: u8 = 0;
const ENTRY_PACKAGE_MODULE_TREE: u8 = 1;
const ENTRY_SCOPE_LOCAL_DECLS: u8 = 2;
const ENTRY_RESOLVE_IN_SCOPE: u8 = 3;
const ENTRY_PACKAGE_IMPLS: u8 = 4;
const ENTRY_PACKAGE_IMPL_BUCKET: u8 = 5;
const ENTRY_REACHABLE_IMPL_BUCKET: u8 = 6;
const ENTRY_ITEM_SIGNATURE_FP: u8 = 7;
const ENTRY_ITEM_BODY_FP: u8 = 8;
const ENTRY_SIGNATURE: u8 = 9;
const ENTRY_CHECK_BODY: u8 = 10;
const ENTRY_LOWER_FUNCTION: u8 = 11;

struct EncodedEntry {
	last_used_gen: u64,
	fingerprint: Fingerprint,
	bytes: Vec<u8>,
}

impl Database {
	/// Serializes this database's interners and cached query memos into a
	/// single bounded binary blob, evicting least-recently-used entries if
	/// needed to stay within `config.max_bytes`.
	pub fn save_cache(&mut self, config: CacheConfig) -> (Vec<u8>, CacheStats) {
		let current_gen = self.cache_generation;
		self.cache_generation += 1;

		let mut w = Writer::new();
		// Header:
		w.buf.extend_from_slice(&MAGIC);
		w.write_u32(FORMAT_VERSION);
		w.write_fp(compiler_fingerprint());
		w.write_u64(current_gen);

		// Dictionary: strings, packages, files, defs.
		let string_count = self.strings.len();
		w.write_u32(string_count as u32);
		for idx in 0..string_count {
			let sym = SymbolU32::try_from_usize(idx).unwrap();
			w.write_str(self.strings.resolve(sym).unwrap());
		}

		let pkg_keys = self.packages.keys();
		w.write_u32(pkg_keys.len() as u32);
		for key in pkg_keys {
			match key {
				PackageKey::Core => w.write_u8(0),
				PackageKey::Local(path) => {
					w.write_u8(1);
					w.write_str(path.as_str());
				}
			}
		}

		let file_keys = self.files.keys();
		w.write_u32(file_keys.len() as u32);
		for key in file_keys {
			match key {
				FileKey::Core(path) => {
					w.write_u8(0);
					w.write_str(path.as_str());
				}
				FileKey::Local(path) => {
					w.write_u8(1);
					w.write_str(path.as_str());
				}
			}
		}

		let def_keys = self.defs.keys();
		w.write_u32(def_keys.len() as u32);
		for &key in def_keys {
			match key.parent {
				DefParent::Package(p) => {
					w.write_u8(0);
					w.write_pkg(p);
				}
				DefParent::Def(d) => {
					w.write_u8(1);
					w.write_def(d);
				}
			}
			w.write_u8(key.kind as u8);
			match key.name {
				DefNameKey::PackageRoot => w.write_u8(0),
				DefNameKey::Named(s) => {
					w.write_u8(1);
					w.write_sym(s);
				}
				DefNameKey::TraitImpl {
					trait_leaf,
					target_leaf,
				} => {
					w.write_u8(2);
					w.write_sym(trait_leaf);
					w.write_sym(target_leaf);
				}
				DefNameKey::InherentImpl { target_leaf } => {
					w.write_u8(3);
					w.write_sym(target_leaf);
				}
				DefNameKey::Unnamed => w.write_u8(4),
			}
			w.write_u32(key.disambiguator);
		}

		// Topologically ordered type dictionary:
		let all_types = self.types.types();
		w.write_u32(all_types.len() as u32);
		for ty in all_types {
			encode_type_data(&mut w, ty);
		}

		// Monomorphized instance dictionary:
		let all_instances = self.instances.keys();
		w.write_u32(all_instances.len() as u32);
		for inst in all_instances {
			w.write_def(inst.def);
			w.write_u32(inst.args.len() as u32);
			for &arg in &inst.args {
				w.write_ty(arg);
			}
		}

		// Encode all persistable entries individually so we can apply LRU
		// eviction against `config.max_bytes`.
		let mut entries = Vec::new();
		self.collect_encoded_entries(&mut entries);

		// Most-recently-used first, deterministic tie-breaker by fingerprint.
		entries.sort_unstable_by(|a, b| {
			b.last_used_gen
				.cmp(&a.last_used_gen)
				.then_with(|| a.fingerprint.cmp(&b.fingerprint))
		});

		// Reserve 4 bytes for `entry_count`.
		let count_offset = w.buf.len();
		w.write_u32(0);

		let mut entries_saved = 0usize;
		let mut entries_evicted = 0usize;
		for entry in entries {
			if w.buf.len() + entry.bytes.len() <= config.max_bytes {
				w.buf.extend_from_slice(&entry.bytes);
				entries_saved += 1;
			} else {
				entries_evicted += 1;
			}
		}

		let count_bytes = (entries_saved as u32).to_le_bytes();
		w.buf[count_offset..count_offset + 4].copy_from_slice(&count_bytes);

		let stats = CacheStats {
			entries_saved,
			entries_evicted,
			bytes_written: w.buf.len(),
		};
		(w.buf, stats)
	}

	fn collect_encoded_entries(&self, out: &mut Vec<EncodedEntry>) {
		for (&(file, root), memo) in &self.file_decls {
			let mut w = Writer::new();
			w.write_u8(ENTRY_FILE_DECLS);
			w.write_u64(memo.last_used_gen);
			w.write_fp(memo.fingerprint);
			w.write_deps(&memo.deps);
			w.write_file(file);
			w.write_def(root);
			encode_file_decls(&mut w, &memo.value.0);
			out.push(EncodedEntry {
				last_used_gen: memo.last_used_gen,
				fingerprint: memo.fingerprint,
				bytes: w.buf,
			});
		}

		for (&pkg, memo) in &self.package_module_trees {
			let mut w = Writer::new();
			w.write_u8(ENTRY_PACKAGE_MODULE_TREE);
			w.write_u64(memo.last_used_gen);
			w.write_fp(memo.fingerprint);
			w.write_deps(&memo.deps);
			w.write_pkg(pkg);
			encode_module_tree(&mut w, &memo.value);
			out.push(EncodedEntry {
				last_used_gen: memo.last_used_gen,
				fingerprint: memo.fingerprint,
				bytes: w.buf,
			});
		}

		for (&scope, memo) in &self.scope_local_decls {
			let mut w = Writer::new();
			w.write_u8(ENTRY_SCOPE_LOCAL_DECLS);
			w.write_u64(memo.last_used_gen);
			w.write_fp(memo.fingerprint);
			w.write_deps(&memo.deps);
			w.write_def(scope);
			encode_scope_local_decls(&mut w, &memo.value);
			out.push(EncodedEntry {
				last_used_gen: memo.last_used_gen,
				fingerprint: memo.fingerprint,
				bytes: w.buf,
			});
		}

		for (&(scope, name), memo) in &self.resolved_names {
			let mut w = Writer::new();
			w.write_u8(ENTRY_RESOLVE_IN_SCOPE);
			w.write_u64(memo.last_used_gen);
			w.write_fp(memo.fingerprint);
			w.write_deps(&memo.deps);
			w.write_def(scope);
			w.write_sym(name);
			match memo.value {
				NameResolution::Found { def, is_pub } => {
					w.write_u8(0);
					w.write_def(def);
					w.write_bool(is_pub);
				}
				NameResolution::NotFound => w.write_u8(1),
				NameResolution::Ambiguous => w.write_u8(2),
				NameResolution::Cycle => w.write_u8(3),
			}
			out.push(EncodedEntry {
				last_used_gen: memo.last_used_gen,
				fingerprint: memo.fingerprint,
				bytes: w.buf,
			});
		}

		for (&pkg, memo) in &self.package_impls {
			let mut w = Writer::new();
			w.write_u8(ENTRY_PACKAGE_IMPLS);
			w.write_u64(memo.last_used_gen);
			w.write_fp(memo.fingerprint);
			w.write_deps(&memo.deps);
			w.write_pkg(pkg);
			w.write_u32(memo.value.entries.len() as u32);
			for entry in &memo.value.entries {
				w.write_bucket(entry.bucket);
				w.write_def(entry.impl_def);
			}
			out.push(EncodedEntry {
				last_used_gen: memo.last_used_gen,
				fingerprint: memo.fingerprint,
				bytes: w.buf,
			});
		}

		for (&(pkg, bucket), memo) in &self.package_impl_buckets {
			let mut w = Writer::new();
			w.write_u8(ENTRY_PACKAGE_IMPL_BUCKET);
			w.write_u64(memo.last_used_gen);
			w.write_fp(memo.fingerprint);
			w.write_deps(&memo.deps);
			w.write_pkg(pkg);
			w.write_bucket(bucket);
			w.write_u32(memo.value.len() as u32);
			for &def in &memo.value {
				w.write_def(def);
			}
			out.push(EncodedEntry {
				last_used_gen: memo.last_used_gen,
				fingerprint: memo.fingerprint,
				bytes: w.buf,
			});
		}

		for (&(pkg, bucket), memo) in &self.reachable_impl_buckets {
			let mut w = Writer::new();
			w.write_u8(ENTRY_REACHABLE_IMPL_BUCKET);
			w.write_u64(memo.last_used_gen);
			w.write_fp(memo.fingerprint);
			w.write_deps(&memo.deps);
			w.write_pkg(pkg);
			w.write_bucket(bucket);
			w.write_u32(memo.value.len() as u32);
			for &def in &memo.value {
				w.write_def(def);
			}
			out.push(EncodedEntry {
				last_used_gen: memo.last_used_gen,
				fingerprint: memo.fingerprint,
				bytes: w.buf,
			});
		}

		for (&def, memo) in &self.item_signature_fps {
			let mut w = Writer::new();
			w.write_u8(ENTRY_ITEM_SIGNATURE_FP);
			w.write_u64(memo.last_used_gen);
			w.write_fp(memo.fingerprint);
			w.write_deps(&memo.deps);
			w.write_def(def);
			w.write_opt_fp(memo.value);
			out.push(EncodedEntry {
				last_used_gen: memo.last_used_gen,
				fingerprint: memo.fingerprint,
				bytes: w.buf,
			});
		}

		for (&def, memo) in &self.item_body_fps {
			let mut w = Writer::new();
			w.write_u8(ENTRY_ITEM_BODY_FP);
			w.write_u64(memo.last_used_gen);
			w.write_fp(memo.fingerprint);
			w.write_deps(&memo.deps);
			w.write_def(def);
			w.write_opt_fp(memo.value);
			out.push(EncodedEntry {
				last_used_gen: memo.last_used_gen,
				fingerprint: memo.fingerprint,
				bytes: w.buf,
			});
		}

		for (&def, memo) in &self.signatures {
			let mut w = Writer::new();
			w.write_u8(ENTRY_SIGNATURE);
			w.write_u64(memo.last_used_gen);
			w.write_fp(memo.fingerprint);
			w.write_deps(&memo.deps);
			w.write_def(def);
			encode_signature_result(&mut w, &memo.value);
			out.push(EncodedEntry {
				last_used_gen: memo.last_used_gen,
				fingerprint: memo.fingerprint,
				bytes: w.buf,
			});
		}

		for (&def, memo) in &self.checked_bodies {
			let mut w = Writer::new();
			w.write_u8(ENTRY_CHECK_BODY);
			w.write_u64(memo.last_used_gen);
			w.write_fp(memo.fingerprint);
			w.write_deps(&memo.deps);
			w.write_def(def);
			encode_checked_body(&mut w, &memo.value);
			out.push(EncodedEntry {
				last_used_gen: memo.last_used_gen,
				fingerprint: memo.fingerprint,
				bytes: w.buf,
			});
		}

		for (&inst, memo) in &self.lowered_functions {
			let mut w = Writer::new();
			w.write_u8(ENTRY_LOWER_FUNCTION);
			w.write_u64(memo.last_used_gen);
			w.write_fp(memo.fingerprint);
			w.write_deps(&memo.deps);
			w.write_inst(inst);
			encode_lowered_function(&mut w, &memo.value);
			out.push(EncodedEntry {
				last_used_gen: memo.last_used_gen,
				fingerprint: memo.fingerprint,
				bytes: w.buf,
			});
		}
	}

	/// Loads a previously saved cache blob into this database, remapping all
	/// interned symbols, packages, files, and `DefId`s cleanly.
	///
	/// Loaded memos are marked [`Revision::DISK_UNVERIFIED`] and verified
	/// lazily against current input fingerprints when queried.
	pub fn load_cache(
		&mut self,
		bytes: &[u8],
	) -> Result<usize, CacheLoadError> {
		let mut r = Reader::new(bytes);

		if r.read_bytes(4)? != MAGIC {
			return Err(CacheLoadError::InvalidMagic);
		}
		let version = r.read_u32()?;
		if version != FORMAT_VERSION {
			return Err(CacheLoadError::UnsupportedVersion(version));
		}
		let saved_compiler_fp = r.read_fp()?;
		if saved_compiler_fp != compiler_fingerprint() {
			return Err(CacheLoadError::CompilerVersionMismatch);
		}
		let saved_gen = r.read_u64()?;

		// Remap dictionary into live interners:
		let sym_count = r.read_u32()? as usize;
		let mut syms = Vec::with_capacity(sym_count.min(4096));
		for _ in 0..sym_count {
			let s = r.read_str()?;
			syms.push(self.strings.get_or_intern(s));
		}

		let pkg_count = r.read_u32()? as usize;
		let mut pkgs = Vec::with_capacity(pkg_count.min(256));
		for _ in 0..pkg_count {
			let key = match r.read_u8()? {
				0 => PackageKey::Core,
				1 => PackageKey::Local(AbsolutePath::new(r.read_str()?)),
				_ => return Err(CacheLoadError::CorruptData),
			};
			pkgs.push(self.packages.intern(key));
		}

		let file_count = r.read_u32()? as usize;
		let mut files = Vec::with_capacity(file_count.min(1024));
		for _ in 0..file_count {
			let key = match r.read_u8()? {
				0 => FileKey::Core(AbsolutePath::new(r.read_str()?)),
				1 => FileKey::Local(AbsolutePath::new(r.read_str()?)),
				_ => return Err(CacheLoadError::CorruptData),
			};
			files.push(self.files.intern(key));
		}

		let def_count = r.read_u32()? as usize;
		let mut defs = Vec::with_capacity(def_count.min(4096));
		for _ in 0..def_count {
			let parent = match r.read_u8()? {
				0 => {
					let idx = r.read_u32()? as usize;
					let p = pkgs
						.get(idx)
						.copied()
						.ok_or(CacheLoadError::CorruptData)?;
					DefParent::Package(p)
				}
				1 => {
					let idx = r.read_u32()? as usize;
					let d = defs
						.get(idx)
						.copied()
						.ok_or(CacheLoadError::CorruptData)?;
					DefParent::Def(d)
				}
				_ => return Err(CacheLoadError::CorruptData),
			};
			let kind = def_kind_from_u8(r.read_u8()?)?;
			let name = match r.read_u8()? {
				0 => DefNameKey::PackageRoot,
				1 => {
					let idx = r.read_u32()? as usize;
					DefNameKey::Named(
						syms.get(idx)
							.copied()
							.ok_or(CacheLoadError::CorruptData)?,
					)
				}
				2 => {
					let t_idx = r.read_u32()? as usize;
					let target_idx = r.read_u32()? as usize;
					DefNameKey::TraitImpl {
						trait_leaf: syms
							.get(t_idx)
							.copied()
							.ok_or(CacheLoadError::CorruptData)?,
						target_leaf: syms
							.get(target_idx)
							.copied()
							.ok_or(CacheLoadError::CorruptData)?,
					}
				}
				3 => {
					let target_idx = r.read_u32()? as usize;
					DefNameKey::InherentImpl {
						target_leaf: syms
							.get(target_idx)
							.copied()
							.ok_or(CacheLoadError::CorruptData)?,
					}
				}
				4 => DefNameKey::Unnamed,
				_ => return Err(CacheLoadError::CorruptData),
			};
			let disambiguator = r.read_u32()?;
			let id = self.defs.intern(
				DefKey {
					parent,
					kind,
					name,
					disambiguator,
				},
				&self.packages,
				&self.strings,
			);
			defs.push(id);
		}

		let type_count = r.read_u32()? as usize;
		let mut types = Vec::with_capacity(type_count.min(4096));
		for _ in 0..type_count {
			let data = decode_type_data(&mut r, &defs, &types)?;
			let id = self.types.intern(data, &self.defs);
			types.push(id);
		}

		let inst_count = r.read_u32()? as usize;
		let mut instances = Vec::with_capacity(inst_count.min(4096));
		for _ in 0..inst_count {
			let def_idx = r.read_u32()? as usize;
			let def = defs
				.get(def_idx)
				.copied()
				.ok_or(CacheLoadError::CorruptData)?;
			let args_len = r.read_u32()? as usize;
			let mut args = Vec::with_capacity(args_len.min(64));
			for _ in 0..args_len {
				let ty_idx = r.read_u32()? as usize;
				let ty = types
					.get(ty_idx)
					.copied()
					.ok_or(CacheLoadError::CorruptData)?;
				args.push(ty);
			}
			let id = self.instances.intern(
				InstanceKey {
					def,
					args: args.into_boxed_slice(),
				},
				&self.defs,
				&self.types,
			);
			instances.push(id);
		}

		let remap = Remap {
			syms,
			pkgs,
			files,
			defs,
			types,
			instances,
		};

		let entry_count = r.read_u32()? as usize;
		let mut loaded = 0usize;
		for _ in 0..entry_count {
			let tag = r.read_u8()?;
			let last_used_gen = r.read_u64()?;
			let fingerprint = r.read_fp()?;
			let deps = r.read_deps(&remap)?;

			match tag {
				ENTRY_FILE_DECLS => {
					let file = r.read_file(&remap)?;
					let root = r.read_def(&remap)?;
					let decls = decode_file_decls(&mut r, &remap)?;
					insert_if_absent(
						&mut self.file_decls,
						(file, root),
						Memo {
							value: (decls, None),
							fingerprint,
							verified_at: Revision::DISK_UNVERIFIED,
							changed_at: Revision::INITIAL,
							deps,
							last_used_gen,
						},
					);
				}
				ENTRY_PACKAGE_MODULE_TREE => {
					let pkg = r.read_pkg(&remap)?;
					let tree = decode_module_tree(&mut r, &remap)?;
					insert_if_absent(
						&mut self.package_module_trees,
						pkg,
						Memo {
							value: tree,
							fingerprint,
							verified_at: Revision::DISK_UNVERIFIED,
							changed_at: Revision::INITIAL,
							deps,
							last_used_gen,
						},
					);
				}
				ENTRY_SCOPE_LOCAL_DECLS => {
					let scope = r.read_def(&remap)?;
					let local = decode_scope_local_decls(&mut r, &remap)?;
					insert_if_absent(
						&mut self.scope_local_decls,
						scope,
						Memo {
							value: local,
							fingerprint,
							verified_at: Revision::DISK_UNVERIFIED,
							changed_at: Revision::INITIAL,
							deps,
							last_used_gen,
						},
					);
				}
				ENTRY_RESOLVE_IN_SCOPE => {
					let scope = r.read_def(&remap)?;
					let name = r.read_sym(&remap)?;
					let res = match r.read_u8()? {
						0 => NameResolution::Found {
							def: r.read_def(&remap)?,
							is_pub: r.read_bool()?,
						},
						1 => NameResolution::NotFound,
						2 => NameResolution::Ambiguous,
						3 => NameResolution::Cycle,
						_ => return Err(CacheLoadError::CorruptData),
					};
					insert_if_absent(
						&mut self.resolved_names,
						(scope, name),
						Memo {
							value: res,
							fingerprint,
							verified_at: Revision::DISK_UNVERIFIED,
							changed_at: Revision::INITIAL,
							deps,
							last_used_gen,
						},
					);
				}
				ENTRY_PACKAGE_IMPLS => {
					let pkg = r.read_pkg(&remap)?;
					let len = r.read_u32()? as usize;
					let mut entries = Vec::with_capacity(len.min(1024));
					for _ in 0..len {
						let bucket = r.read_bucket(&remap)?;
						let impl_def = r.read_def(&remap)?;
						entries.push(IndexedImpl { bucket, impl_def });
					}
					insert_if_absent(
						&mut self.package_impls,
						pkg,
						Memo {
							value: PackageImplIndex {
								entries: entries.into_boxed_slice(),
							},
							fingerprint,
							verified_at: Revision::DISK_UNVERIFIED,
							changed_at: Revision::INITIAL,
							deps,
							last_used_gen,
						},
					);
				}
				ENTRY_PACKAGE_IMPL_BUCKET => {
					let pkg = r.read_pkg(&remap)?;
					let bucket = r.read_bucket(&remap)?;
					let len = r.read_u32()? as usize;
					let mut defs = Vec::with_capacity(len.min(256));
					for _ in 0..len {
						defs.push(r.read_def(&remap)?);
					}
					insert_if_absent(
						&mut self.package_impl_buckets,
						(pkg, bucket),
						Memo {
							value: defs.into_boxed_slice(),
							fingerprint,
							verified_at: Revision::DISK_UNVERIFIED,
							changed_at: Revision::INITIAL,
							deps,
							last_used_gen,
						},
					);
				}
				ENTRY_REACHABLE_IMPL_BUCKET => {
					let pkg = r.read_pkg(&remap)?;
					let bucket = r.read_bucket(&remap)?;
					let len = r.read_u32()? as usize;
					let mut defs = Vec::with_capacity(len.min(256));
					for _ in 0..len {
						defs.push(r.read_def(&remap)?);
					}
					insert_if_absent(
						&mut self.reachable_impl_buckets,
						(pkg, bucket),
						Memo {
							value: defs.into_boxed_slice(),
							fingerprint,
							verified_at: Revision::DISK_UNVERIFIED,
							changed_at: Revision::INITIAL,
							deps,
							last_used_gen,
						},
					);
				}
				ENTRY_ITEM_SIGNATURE_FP => {
					let def = r.read_def(&remap)?;
					let fp = r.read_opt_fp()?;
					insert_if_absent(
						&mut self.item_signature_fps,
						def,
						Memo {
							value: fp,
							fingerprint,
							verified_at: Revision::DISK_UNVERIFIED,
							changed_at: Revision::INITIAL,
							deps,
							last_used_gen,
						},
					);
				}
				ENTRY_ITEM_BODY_FP => {
					let def = r.read_def(&remap)?;
					let fp = r.read_opt_fp()?;
					insert_if_absent(
						&mut self.item_body_fps,
						def,
						Memo {
							value: fp,
							fingerprint,
							verified_at: Revision::DISK_UNVERIFIED,
							changed_at: Revision::INITIAL,
							deps,
							last_used_gen,
						},
					);
				}
				ENTRY_SIGNATURE => {
					let def = r.read_def(&remap)?;
					let sig = decode_signature_result(&mut r, &remap)?;
					insert_if_absent(
						&mut self.signatures,
						def,
						Memo {
							value: sig,
							fingerprint,
							verified_at: Revision::DISK_UNVERIFIED,
							changed_at: Revision::INITIAL,
							deps,
							last_used_gen,
						},
					);
				}
				ENTRY_CHECK_BODY => {
					let def = r.read_def(&remap)?;
					let checked = decode_checked_body(&mut r, &remap)?;
					insert_if_absent(
						&mut self.checked_bodies,
						def,
						Memo {
							value: checked,
							fingerprint,
							verified_at: Revision::DISK_UNVERIFIED,
							changed_at: Revision::INITIAL,
							deps,
							last_used_gen,
						},
					);
				}
				ENTRY_LOWER_FUNCTION => {
					let inst = r.read_inst(&remap)?;
					let lowered = decode_lowered_function(&mut r, &remap)?;
					insert_if_absent(
						&mut self.lowered_functions,
						inst,
						Memo {
							value: lowered,
							fingerprint,
							verified_at: Revision::DISK_UNVERIFIED,
							changed_at: Revision::INITIAL,
							deps,
							last_used_gen,
						},
					);
				}
				_ => return Err(CacheLoadError::CorruptData),
			}
			loaded += 1;
		}

		self.cache_generation = self.cache_generation.max(saved_gen + 1);
		Ok(loaded)
	}

	/// Loads a cache file from `path` if it exists. Missing, unreadable,
	/// version-mismatched, or corrupt cache files are treated as a clean cache
	/// miss (`Ok(0)`).
	pub fn load_cache_file(&mut self, path: &std::path::Path) -> usize {
		let Ok(bytes) = std::fs::read(path) else {
			return 0;
		};
		self.load_cache(&bytes).unwrap_or(0)
	}

	/// Serializes and atomically writes this database's bounded cache to
	/// `path` (creating parent directories as needed).
	pub fn save_cache_file(
		&mut self,
		path: &std::path::Path,
		config: CacheConfig,
	) -> std::io::Result<CacheStats> {
		if let Some(parent) = path.parent()
			&& !parent.as_os_str().is_empty()
		{
			std::fs::create_dir_all(parent)?;
		}
		let (bytes, stats) = self.save_cache(config);
		let file_name = path
			.file_name()
			.and_then(|n| n.to_str())
			.unwrap_or("cache.wxic");
		let tmp_path = path
			.with_file_name(format!(".{file_name}.tmp.{}", std::process::id()));
		std::fs::write(&tmp_path, &bytes)?;
		std::fs::rename(&tmp_path, path)?;
		Ok(stats)
	}
}

fn insert_if_absent<K: Eq + std::hash::Hash, V>(
	map: &mut FxHashMap<K, Memo<V>>,
	key: K,
	memo: Memo<V>,
) {
	map.entry(key).or_insert(memo);
}

fn encode_file_decls(w: &mut Writer, decls: &FileDecls) {
	w.write_u32(decls.decls.len() as u32);
	for d in &decls.decls {
		w.write_def(d.id);
		w.write_bool(d.is_pub);
	}

	w.write_u32(decls.external_mods.len() as u32);
	for m in &decls.external_mods {
		w.write_def(m.id);
		w.write_def(m.parent);
		w.write_sym(m.name);
	}

	w.write_u32(decls.package_instances.len() as u32);
	for p in &decls.package_instances {
		w.write_def(p.id);
		w.write_opt_sym(p.package_key);
	}

	w.write_u32(decls.uses.len() as u32);
	for u in &decls.uses {
		w.write_use_decl(u);
	}

	w.write_u32(decls.impls.len() as u32);
	for i in &decls.impls {
		w.write_def(i.id);
		w.write_def(i.scope);
		match &i.trait_path {
			None => w.write_u8(0),
			Some(path) => {
				w.write_u8(1);
				w.write_sym_slice(path);
			}
		}
		w.write_sym_slice(&i.target_path);
	}

	w.write_u32(decls.exports.len() as u32);
	for e in &decls.exports {
		w.write_def(e.scope);
		w.write_sym(e.name);
		w.write_opt_sym(e.external_name);
	}

	w.write_u32(decls.import_names.len() as u32);
	for i in &decls.import_names {
		w.write_def(i.id);
		w.write_opt_sym(i.external_name);
	}
}

fn decode_file_decls(
	r: &mut Reader<'_>,
	remap: &Remap,
) -> Result<FileDecls, CacheLoadError> {
	let decls_len = r.read_u32()? as usize;
	let mut decls = Vec::with_capacity(decls_len.min(1024));
	for _ in 0..decls_len {
		decls.push(DeclEntry {
			id: r.read_def(remap)?,
			is_pub: r.read_bool()?,
		});
	}

	let mods_len = r.read_u32()? as usize;
	let mut external_mods = Vec::with_capacity(mods_len.min(256));
	for _ in 0..mods_len {
		external_mods.push(ExternalModDecl {
			id: r.read_def(remap)?,
			parent: r.read_def(remap)?,
			name: r.read_sym(remap)?,
		});
	}

	let pkgs_len = r.read_u32()? as usize;
	let mut package_instances = Vec::with_capacity(pkgs_len.min(256));
	for _ in 0..pkgs_len {
		package_instances.push(PackageInstanceDecl {
			id: r.read_def(remap)?,
			package_key: r.read_opt_sym(remap)?,
		});
	}

	let uses_len = r.read_u32()? as usize;
	let mut uses = Vec::with_capacity(uses_len.min(1024));
	for _ in 0..uses_len {
		uses.push(r.read_use_decl(remap)?);
	}

	let impls_len = r.read_u32()? as usize;
	let mut impls = Vec::with_capacity(impls_len.min(1024));
	for _ in 0..impls_len {
		let id = r.read_def(remap)?;
		let scope = r.read_def(remap)?;
		let trait_path = match r.read_u8()? {
			0 => None,
			1 => Some(r.read_sym_slice(remap)?),
			_ => return Err(CacheLoadError::CorruptData),
		};
		let target_path = r.read_sym_slice(remap)?;
		impls.push(ImplHeader {
			id,
			scope,
			trait_path,
			target_path,
		});
	}

	let exports_len = r.read_u32()? as usize;
	let mut exports = Vec::with_capacity(exports_len.min(256));
	for _ in 0..exports_len {
		exports.push(ExportDecl {
			scope: r.read_def(remap)?,
			name: r.read_sym(remap)?,
			external_name: r.read_opt_sym(remap)?,
		});
	}

	let imports_len = r.read_u32()? as usize;
	let mut import_names = Vec::with_capacity(imports_len.min(256));
	for _ in 0..imports_len {
		import_names.push(ImportExternalName {
			id: r.read_def(remap)?,
			external_name: r.read_opt_sym(remap)?,
		});
	}

	Ok(FileDecls {
		decls: decls.into_boxed_slice(),
		external_mods: external_mods.into_boxed_slice(),
		package_instances: package_instances.into_boxed_slice(),
		uses: uses.into_boxed_slice(),
		impls: impls.into_boxed_slice(),
		exports: exports.into_boxed_slice(),
		import_names: import_names.into_boxed_slice(),
	})
}

fn encode_module_tree(w: &mut Writer, tree: &PackageModuleTree) {
	w.write_pkg(tree.package);
	w.write_def(tree.root_module);
	w.write_file(tree.root_file);

	w.write_u32(tree.modules.len() as u32);
	for m in &tree.modules {
		w.write_def(m.module_def);
		w.write_file(m.file);
		w.write_opt_def(m.parent);
	}

	w.write_u32(tree.errors.len() as u32);
	for e in &tree.errors {
		match *e {
			ModuleTreeError::NestedModuleDeclaration { decl, in_file } => {
				w.write_u8(0);
				w.write_def(decl);
				w.write_file(in_file);
			}
			ModuleTreeError::FileNotFound {
				decl,
				in_file,
				expected,
			} => {
				w.write_u8(1);
				w.write_def(decl);
				w.write_file(in_file);
				w.write_file(expected);
			}
			ModuleTreeError::AmbiguousModuleFile {
				decl,
				in_file,
				file_candidate,
				dir_candidate,
			} => {
				w.write_u8(2);
				w.write_def(decl);
				w.write_file(in_file);
				w.write_file(file_candidate);
				w.write_file(dir_candidate);
			}
		}
	}
}

fn decode_module_tree(
	r: &mut Reader<'_>,
	remap: &Remap,
) -> Result<PackageModuleTree, CacheLoadError> {
	let package = r.read_pkg(remap)?;
	let root_module = r.read_def(remap)?;
	let root_file = r.read_file(remap)?;

	let mod_len = r.read_u32()? as usize;
	let mut modules = Vec::with_capacity(mod_len.min(256));
	for _ in 0..mod_len {
		modules.push(FileModule {
			module_def: r.read_def(remap)?,
			file: r.read_file(remap)?,
			parent: r.read_opt_def(remap)?,
		});
	}

	let err_len = r.read_u32()? as usize;
	let mut errors = Vec::with_capacity(err_len.min(256));
	for _ in 0..err_len {
		let err = match r.read_u8()? {
			0 => ModuleTreeError::NestedModuleDeclaration {
				decl: r.read_def(remap)?,
				in_file: r.read_file(remap)?,
			},
			1 => ModuleTreeError::FileNotFound {
				decl: r.read_def(remap)?,
				in_file: r.read_file(remap)?,
				expected: r.read_file(remap)?,
			},
			2 => ModuleTreeError::AmbiguousModuleFile {
				decl: r.read_def(remap)?,
				in_file: r.read_file(remap)?,
				file_candidate: r.read_file(remap)?,
				dir_candidate: r.read_file(remap)?,
			},
			_ => return Err(CacheLoadError::CorruptData),
		};
		errors.push(err);
	}

	Ok(PackageModuleTree {
		package,
		root_module,
		root_file,
		modules: modules.into_boxed_slice(),
		errors: errors.into_boxed_slice(),
	})
}

fn encode_scope_local_decls(w: &mut Writer, local: &ScopeLocalDecls) {
	w.write_u32(local.named.len() as u32);
	for b in &local.named {
		w.write_sym(b.name);
		w.write_def(b.id);
		w.write_bool(b.is_pub);
	}

	w.write_u32(local.uses.len() as u32);
	for u in &local.uses {
		w.write_use_decl(u);
	}

	w.write_u32(local.package_instances.len() as u32);
	for p in &local.package_instances {
		w.write_def(p.id);
		w.write_opt_sym(p.package_key);
	}
}

fn decode_scope_local_decls(
	r: &mut Reader<'_>,
	remap: &Remap,
) -> Result<ScopeLocalDecls, CacheLoadError> {
	let named_len = r.read_u32()? as usize;
	let mut named = Vec::with_capacity(named_len.min(1024));
	for _ in 0..named_len {
		named.push(LocalBinding {
			name: r.read_sym(remap)?,
			id: r.read_def(remap)?,
			is_pub: r.read_bool()?,
		});
	}

	let uses_len = r.read_u32()? as usize;
	let mut uses = Vec::with_capacity(uses_len.min(1024));
	for _ in 0..uses_len {
		uses.push(r.read_use_decl(remap)?);
	}

	let pkgs_len = r.read_u32()? as usize;
	let mut package_instances = Vec::with_capacity(pkgs_len.min(256));
	for _ in 0..pkgs_len {
		package_instances.push(PackageInstanceDecl {
			id: r.read_def(remap)?,
			package_key: r.read_opt_sym(remap)?,
		});
	}

	Ok(ScopeLocalDecls {
		named: named.into_boxed_slice(),
		uses: uses.into_boxed_slice(),
		package_instances: package_instances.into_boxed_slice(),
	})
}

fn encode_type_data(w: &mut Writer, ty: &TypeData) {
	match ty {
		TypeData::Error => w.write_u8(0),
		TypeData::Infer => w.write_u8(1),
		TypeData::Never => w.write_u8(2),
		TypeData::Unit => w.write_u8(3),
		TypeData::U8 => w.write_u8(4),
		TypeData::I8 => w.write_u8(5),
		TypeData::U16 => w.write_u8(6),
		TypeData::I16 => w.write_u8(7),
		TypeData::U32 => w.write_u8(8),
		TypeData::I32 => w.write_u8(9),
		TypeData::U64 => w.write_u8(10),
		TypeData::I64 => w.write_u8(11),
		TypeData::F32 => w.write_u8(12),
		TypeData::F64 => w.write_u8(13),
		TypeData::Funcref => w.write_u8(14),
		TypeData::ConstInt => w.write_u8(15),
		TypeData::ConstFloat => w.write_u8(16),
		TypeData::ConstChar => w.write_u8(17),
		TypeData::Nominal { def, args } => {
			w.write_u8(18);
			w.write_def(*def);
			w.write_u32(args.len() as u32);
			for &a in args {
				w.write_ty(a);
			}
		}
		TypeData::Tuple(elems) => {
			w.write_u8(19);
			w.write_u32(elems.len() as u32);
			for &e in elems {
				w.write_ty(e);
			}
		}
		TypeData::Pointer {
			ownership,
			memory,
			inner,
		} => {
			w.write_u8(20);
			w.write_u8(match ownership {
				Ownership::Exclusive => 0,
				Ownership::Shared => 1,
			});
			w.write_opt_def(*memory);
			w.write_ty(*inner);
		}
		TypeData::Slice { inner } => {
			w.write_u8(21);
			w.write_ty(*inner);
		}
		TypeData::Array { inner, length } => {
			w.write_u8(22);
			w.write_ty(*inner);
			w.write_u64(*length);
		}
		TypeData::Function { params, result } => {
			w.write_u8(23);
			w.write_u32(params.len() as u32);
			for &p in params {
				w.write_ty(p);
			}
			w.write_ty(*result);
		}
		TypeData::Param { owner, index } => {
			w.write_u8(24);
			w.write_def(*owner);
			w.write_u32(*index);
		}
	}
}

fn decode_type_data(
	r: &mut Reader<'_>,
	defs: &[DefId],
	types: &[TypeId],
) -> Result<TypeData, CacheLoadError> {
	let get_def = |r: &mut Reader<'_>| -> Result<DefId, CacheLoadError> {
		let idx = r.read_u32()? as usize;
		defs.get(idx).copied().ok_or(CacheLoadError::CorruptData)
	};
	let get_ty = |r: &mut Reader<'_>| -> Result<TypeId, CacheLoadError> {
		let idx = r.read_u32()? as usize;
		types.get(idx).copied().ok_or(CacheLoadError::CorruptData)
	};
	Ok(match r.read_u8()? {
		0 => TypeData::Error,
		1 => TypeData::Infer,
		2 => TypeData::Never,
		3 => TypeData::Unit,
		4 => TypeData::U8,
		5 => TypeData::I8,
		6 => TypeData::U16,
		7 => TypeData::I16,
		8 => TypeData::U32,
		9 => TypeData::I32,
		10 => TypeData::U64,
		11 => TypeData::I64,
		12 => TypeData::F32,
		13 => TypeData::F64,
		14 => TypeData::Funcref,
		15 => TypeData::ConstInt,
		16 => TypeData::ConstFloat,
		17 => TypeData::ConstChar,
		18 => {
			let def = get_def(r)?;
			let len = r.read_u32()? as usize;
			let mut args = Vec::with_capacity(len.min(64));
			for _ in 0..len {
				args.push(get_ty(r)?);
			}
			TypeData::Nominal {
				def,
				args: args.into_boxed_slice(),
			}
		}
		19 => {
			let len = r.read_u32()? as usize;
			let mut elems = Vec::with_capacity(len.min(64));
			for _ in 0..len {
				elems.push(get_ty(r)?);
			}
			TypeData::Tuple(elems.into_boxed_slice())
		}
		20 => {
			let ownership = match r.read_u8()? {
				0 => Ownership::Exclusive,
				1 => Ownership::Shared,
				_ => return Err(CacheLoadError::CorruptData),
			};
			let memory = match r.read_u8()? {
				0 => None,
				1 => Some(get_def(r)?),
				_ => return Err(CacheLoadError::CorruptData),
			};
			let inner = get_ty(r)?;
			TypeData::Pointer {
				ownership,
				memory,
				inner,
			}
		}
		21 => TypeData::Slice { inner: get_ty(r)? },
		22 => TypeData::Array {
			inner: get_ty(r)?,
			length: r.read_u64()?,
		},
		23 => {
			let len = r.read_u32()? as usize;
			let mut params = Vec::with_capacity(len.min(64));
			for _ in 0..len {
				params.push(get_ty(r)?);
			}
			let result = get_ty(r)?;
			TypeData::Function {
				params: params.into_boxed_slice(),
				result,
			}
		}
		24 => TypeData::Param {
			owner: get_def(r)?,
			index: r.read_u32()?,
		},
		_ => return Err(CacheLoadError::CorruptData),
	})
}

fn encode_signature_result(w: &mut Writer, res: &SignatureResult) {
	match &res.signature {
		ItemSignature::Function {
			generic_params,
			params,
			return_type,
		} => {
			w.write_u8(0);
			w.write_sym_slice(generic_params);
			w.write_u32(params.len() as u32);
			for p in params {
				w.write_sym(p.name);
				w.write_bool(p.is_mut);
				w.write_ty(p.ty);
			}
			w.write_ty(*return_type);
		}
		ItemSignature::Struct {
			generic_params,
			fields,
		} => {
			w.write_u8(1);
			w.write_sym_slice(generic_params);
			w.write_u32(fields.len() as u32);
			for f in fields {
				w.write_opt_sym(f.name);
				w.write_bool(f.is_pub);
				w.write_bool(f.is_mut);
				w.write_ty(f.ty);
			}
		}
		ItemSignature::Enum { repr } => {
			w.write_u8(2);
			w.write_ty(*repr);
		}
		ItemSignature::TypeAlias {
			generic_params,
			target,
		} => {
			w.write_u8(3);
			w.write_sym_slice(generic_params);
			w.write_opt_ty(*target);
		}
		ItemSignature::Const { ty } => {
			w.write_u8(4);
			w.write_ty(*ty);
		}
		ItemSignature::Global { is_mut, ty } => {
			w.write_u8(5);
			w.write_bool(*is_mut);
			w.write_ty(*ty);
		}
		ItemSignature::Memory { size } => {
			w.write_u8(6);
			w.write_ty(*size);
		}
		ItemSignature::Trait => w.write_u8(7),
		ItemSignature::Impl {
			generic_params,
			trait_def,
			target,
		} => {
			w.write_u8(8);
			w.write_sym_slice(generic_params);
			w.write_opt_def(*trait_def);
			w.write_ty(*target);
		}
		ItemSignature::None => w.write_u8(9),
	}

	w.write_u32(res.errors.len() as u32);
	for err in &res.errors {
		match *err {
			SigError::UnresolvedTypeName(s) => {
				w.write_u8(0);
				w.write_sym(s);
			}
			SigError::AmbiguousTypeName(s) => {
				w.write_u8(1);
				w.write_sym(s);
			}
			SigError::CyclicTypeAlias(d) => {
				w.write_u8(2);
				w.write_def(d);
			}
			SigError::NotAType(d) => {
				w.write_u8(3);
				w.write_def(d);
			}
			SigError::MissingTypeAnnotation => w.write_u8(4),
		}
	}
}

fn decode_signature_result(
	r: &mut Reader<'_>,
	remap: &Remap,
) -> Result<SignatureResult, CacheLoadError> {
	let signature = match r.read_u8()? {
		0 => {
			let generic_params = r.read_sym_slice(remap)?;
			let len = r.read_u32()? as usize;
			let mut params = Vec::with_capacity(len.min(64));
			for _ in 0..len {
				params.push(ParamSig {
					name: r.read_sym(remap)?,
					is_mut: r.read_bool()?,
					ty: r.read_ty(remap)?,
				});
			}
			let return_type = r.read_ty(remap)?;
			ItemSignature::Function {
				generic_params,
				params: params.into_boxed_slice(),
				return_type,
			}
		}
		1 => {
			let generic_params = r.read_sym_slice(remap)?;
			let len = r.read_u32()? as usize;
			let mut fields = Vec::with_capacity(len.min(256));
			for _ in 0..len {
				fields.push(FieldSig {
					name: r.read_opt_sym(remap)?,
					is_pub: r.read_bool()?,
					is_mut: r.read_bool()?,
					ty: r.read_ty(remap)?,
				});
			}
			ItemSignature::Struct {
				generic_params,
				fields: fields.into_boxed_slice(),
			}
		}
		2 => ItemSignature::Enum {
			repr: r.read_ty(remap)?,
		},
		3 => ItemSignature::TypeAlias {
			generic_params: r.read_sym_slice(remap)?,
			target: r.read_opt_ty(remap)?,
		},
		4 => ItemSignature::Const {
			ty: r.read_ty(remap)?,
		},
		5 => ItemSignature::Global {
			is_mut: r.read_bool()?,
			ty: r.read_ty(remap)?,
		},
		6 => ItemSignature::Memory {
			size: r.read_ty(remap)?,
		},
		7 => ItemSignature::Trait,
		8 => ItemSignature::Impl {
			generic_params: r.read_sym_slice(remap)?,
			trait_def: r.read_opt_def(remap)?,
			target: r.read_ty(remap)?,
		},
		9 => ItemSignature::None,
		_ => return Err(CacheLoadError::CorruptData),
	};

	let err_len = r.read_u32()? as usize;
	let mut errors = Vec::with_capacity(err_len.min(256));
	for _ in 0..err_len {
		let err = match r.read_u8()? {
			0 => SigError::UnresolvedTypeName(r.read_sym(remap)?),
			1 => SigError::AmbiguousTypeName(r.read_sym(remap)?),
			2 => SigError::CyclicTypeAlias(r.read_def(remap)?),
			3 => SigError::NotAType(r.read_def(remap)?),
			4 => SigError::MissingTypeAnnotation,
			_ => return Err(CacheLoadError::CorruptData),
		};
		errors.push(err);
	}

	Ok(SignatureResult {
		signature,
		errors: errors.into_boxed_slice(),
	})
}

fn encode_checked_body(w: &mut Writer, checked: &CheckedBody) {
	w.write_ty(checked.result_type);
	w.write_u32(checked.callees.len() as u32);
	for &def in &checked.callees {
		w.write_def(def);
	}
	w.write_u32(checked.diagnostics.len() as u32);
	for diag in &checked.diagnostics {
		w.write_u32(u32::from(diag.expr));
		match diag.kind {
			BodyErrorKind::UnresolvedName(s) => {
				w.write_u8(0);
				w.write_sym(s);
			}
			BodyErrorKind::AmbiguousName(s) => {
				w.write_u8(1);
				w.write_sym(s);
			}
			BodyErrorKind::TypeMismatch { expected, found } => {
				w.write_u8(2);
				w.write_ty(expected);
				w.write_ty(found);
			}
			BodyErrorKind::NotCallable(t) => {
				w.write_u8(3);
				w.write_ty(t);
			}
			BodyErrorKind::WrongArgCount { expected, found } => {
				w.write_u8(4);
				w.write_u32(expected);
				w.write_u32(found);
			}
			BodyErrorKind::UnknownField { ty, field } => {
				w.write_u8(5);
				w.write_ty(ty);
				w.write_sym(field);
			}
			BodyErrorKind::UnknownMethod { ty, method } => {
				w.write_u8(6);
				w.write_ty(ty);
				w.write_sym(method);
			}
			BodyErrorKind::AmbiguousMethod { ty, method } => {
				w.write_u8(7);
				w.write_ty(ty);
				w.write_sym(method);
			}
			BodyErrorKind::UnknownStructField { struct_def, field } => {
				w.write_u8(8);
				w.write_def(struct_def);
				w.write_sym(field);
			}
		}
	}
}

fn decode_checked_body(
	r: &mut Reader<'_>,
	remap: &Remap,
) -> Result<CheckedBody, CacheLoadError> {
	let result_type = r.read_ty(remap)?;
	let callees_len = r.read_u32()? as usize;
	let mut callees = Vec::with_capacity(callees_len.min(256));
	for _ in 0..callees_len {
		callees.push(r.read_def(remap)?);
	}
	let diags_len = r.read_u32()? as usize;
	let mut diagnostics = Vec::with_capacity(diags_len.min(256));
	for _ in 0..diags_len {
		let expr = ExprId::new(r.read_u32()?);
		let kind = match r.read_u8()? {
			0 => BodyErrorKind::UnresolvedName(r.read_sym(remap)?),
			1 => BodyErrorKind::AmbiguousName(r.read_sym(remap)?),
			2 => BodyErrorKind::TypeMismatch {
				expected: r.read_ty(remap)?,
				found: r.read_ty(remap)?,
			},
			3 => BodyErrorKind::NotCallable(r.read_ty(remap)?),
			4 => BodyErrorKind::WrongArgCount {
				expected: r.read_u32()?,
				found: r.read_u32()?,
			},
			5 => BodyErrorKind::UnknownField {
				ty: r.read_ty(remap)?,
				field: r.read_sym(remap)?,
			},
			6 => BodyErrorKind::UnknownMethod {
				ty: r.read_ty(remap)?,
				method: r.read_sym(remap)?,
			},
			7 => BodyErrorKind::AmbiguousMethod {
				ty: r.read_ty(remap)?,
				method: r.read_sym(remap)?,
			},
			8 => BodyErrorKind::UnknownStructField {
				struct_def: r.read_def(remap)?,
				field: r.read_sym(remap)?,
			},
			_ => return Err(CacheLoadError::CorruptData),
		};
		diagnostics.push(BodyDiag { expr, kind });
	}
	Ok(CheckedBody {
		result_type,
		callees: callees.into_boxed_slice(),
		diagnostics: diagnostics.into_boxed_slice(),
	})
}

fn encode_value_type(w: &mut Writer, ty: ValueType) {
	match ty {
		ValueType::I32 => w.write_u8(0),
		ValueType::I64 => w.write_u8(1),
		ValueType::F32 => w.write_u8(2),
		ValueType::F64 => w.write_u8(3),
		ValueType::Unit => w.write_u8(4),
		ValueType::Never => w.write_u8(5),
		ValueType::Aggregate { signature } => {
			w.write_u8(6);
			w.write_u32(u32::from(signature));
		}
	}
}

fn decode_value_type(r: &mut Reader<'_>) -> Result<ValueType, CacheLoadError> {
	Ok(match r.read_u8()? {
		0 => ValueType::I32,
		1 => ValueType::I64,
		2 => ValueType::F32,
		3 => ValueType::F64,
		4 => ValueType::Unit,
		5 => ValueType::Never,
		6 => ValueType::Aggregate {
			signature: SignatureIndex::new(r.read_u32()?),
		},
		_ => return Err(CacheLoadError::CorruptData),
	})
}

fn encode_expr_list(w: &mut Writer, list: mir::ExprList, body: &Body) {
	let items = body.list(list);
	w.write_u32(items.len() as u32);
	for &id in items {
		w.write_u32(u32::from(id));
	}
}

fn decode_expr_list(
	r: &mut Reader<'_>,
	body: &mut Body,
) -> Result<mir::ExprList, CacheLoadError> {
	let len = r.read_u32()? as usize;
	let mut items = Vec::with_capacity(len.min(256));
	for _ in 0..len {
		items.push(mir::ExprId::new(r.read_u32()?));
	}
	Ok(body.push_list(items))
}

fn encode_opt_mir_expr(w: &mut Writer, expr: Option<mir::ExprId>) {
	match expr {
		None => w.write_u8(0),
		Some(id) => {
			w.write_u8(1);
			w.write_u32(u32::from(id));
		}
	}
}

fn decode_opt_mir_expr(
	r: &mut Reader<'_>,
) -> Result<Option<mir::ExprId>, CacheLoadError> {
	match r.read_u8()? {
		0 => Ok(None),
		1 => Ok(Some(mir::ExprId::new(r.read_u32()?))),
		_ => Err(CacheLoadError::CorruptData),
	}
}

fn encode_lowered_function(w: &mut Writer, lowered: &LoweredFunction) {
	w.write_u32(lowered.params.len() as u32);
	for &p in &lowered.params {
		encode_value_type(w, p);
	}
	encode_value_type(w, lowered.result);
	w.write_bool(lowered.flags.contains(FunctionFlags::INLINE));

	w.write_u32(lowered.callees.len() as u32);
	for &c in &lowered.callees {
		w.write_inst(c);
	}

	w.write_u32(lowered.code.locals.len() as u32);
	for local in &lowered.code.locals {
		encode_value_type(w, local.ty);
		w.write_u8(match local.mutability {
			Mutability::Mutable => 0,
			Mutability::Immutable => 1,
		});
	}
	w.write_u32(lowered.code.label_count);
	w.write_u32(u32::from(lowered.code.root));

	let body = &lowered.code.body;
	let node_count = body.len();
	w.write_u32(node_count as u32);
	for i in 0..node_count {
		let id = mir::ExprId::new(i as u32);
		encode_value_type(w, body.ty(id));
		match body.kind(id) {
			ExprKind::Noop => w.write_u8(0),
			ExprKind::Unreachable => w.write_u8(1),
			ExprKind::Int { value } => {
				w.write_u8(2);
				w.write_u64(value as u64);
			}
			ExprKind::Float { value } => {
				w.write_u8(3);
				w.write_u64(value.to_bits());
			}
			ExprKind::LocalGet { local } => {
				w.write_u8(4);
				w.write_u32(u32::from(local));
			}
			ExprKind::LocalSet { local, value } => {
				w.write_u8(5);
				w.write_u32(u32::from(local));
				w.write_u32(u32::from(value));
			}
			ExprKind::Values { values } => {
				w.write_u8(6);
				encode_expr_list(w, values, body);
			}
			ExprKind::SetLocals { targets, value } => {
				w.write_u8(7);
				let ts = body.targets(targets);
				w.write_u32(ts.len() as u32);
				for &t in ts {
					match t {
						None => w.write_u8(0),
						Some(l) => {
							w.write_u8(1);
							w.write_u32(u32::from(l));
						}
					}
				}
				w.write_u32(u32::from(value));
			}
			ExprKind::Global { id } => {
				w.write_u8(8);
				w.write_u32(u32::from(id));
			}
			ExprKind::GlobalSet { id, value } => {
				w.write_u8(9);
				w.write_u32(u32::from(id));
				w.write_u32(u32::from(value));
			}
			ExprKind::Unary { op, value } => {
				w.write_u8(10);
				w.write_u8(match op {
					UnaryOp::Eqz => 0,
					UnaryOp::Neg => 1,
					UnaryOp::Abs => 2,
					UnaryOp::Sqrt => 3,
					UnaryOp::Floor => 4,
					UnaryOp::Ceil => 5,
					UnaryOp::Trunc => 6,
					UnaryOp::Nearest => 7,
				});
				w.write_u32(u32::from(value));
			}
			ExprKind::Binary { op, lhs, rhs } => {
				w.write_u8(11);
				w.write_u8(match op {
					BinaryOp::Add => 0,
					BinaryOp::Sub => 1,
					BinaryOp::Mul => 2,
					BinaryOp::And => 3,
					BinaryOp::Or => 4,
					BinaryOp::Xor => 5,
					BinaryOp::Shl => 6,
					BinaryOp::ShrS => 7,
					BinaryOp::ShrU => 8,
					BinaryOp::DivS => 9,
					BinaryOp::DivU => 10,
					BinaryOp::RemS => 11,
					BinaryOp::RemU => 12,
					BinaryOp::Div => 13,
					BinaryOp::Min => 14,
					BinaryOp::Max => 15,
					BinaryOp::Copysign => 16,
				});
				w.write_u32(u32::from(lhs));
				w.write_u32(u32::from(rhs));
			}
			ExprKind::Compare { op, lhs, rhs } => {
				w.write_u8(12);
				w.write_u8(match op {
					CompareOp::Eq => 0,
					CompareOp::Ne => 1,
					CompareOp::LtS => 2,
					CompareOp::LtU => 3,
					CompareOp::LeS => 4,
					CompareOp::LeU => 5,
					CompareOp::GtS => 6,
					CompareOp::GtU => 7,
					CompareOp::GeS => 8,
					CompareOp::GeU => 9,
					CompareOp::Lt => 10,
					CompareOp::Le => 11,
					CompareOp::Gt => 12,
					CompareOp::Ge => 13,
				});
				w.write_u32(u32::from(lhs));
				w.write_u32(u32::from(rhs));
			}
			ExprKind::Convert { op, value } => {
				w.write_u8(13);
				w.write_u8(match op {
					ConvertOp::ExtendS => 0,
					ConvertOp::ExtendU => 1,
					ConvertOp::Wrap => 2,
					ConvertOp::TruncS => 3,
					ConvertOp::TruncU => 4,
					ConvertOp::ConvertS => 5,
					ConvertOp::ConvertU => 6,
					ConvertOp::Promote => 7,
					ConvertOp::Demote => 8,
					ConvertOp::Reinterpret => 9,
				});
				w.write_u32(u32::from(value));
			}
			ExprKind::Sequence { statements } => {
				w.write_u8(14);
				encode_expr_list(w, statements, body);
			}
			ExprKind::Block { label, statements } => {
				w.write_u8(15);
				w.write_u32(u32::from(label));
				encode_expr_list(w, statements, body);
			}
			ExprKind::Loop {
				label,
				signature,
				params,
				entry,
				body: loop_body,
			} => {
				w.write_u8(16);
				w.write_u32(u32::from(label));
				w.write_u32(u32::from(signature));
				w.write_u32(u32::from(params));
				w.write_u32(u32::from(entry));
				w.write_u32(u32::from(loop_body));
			}
			ExprKind::Break { label, value } => {
				w.write_u8(17);
				w.write_u32(u32::from(label));
				encode_opt_mir_expr(w, value);
			}
			ExprKind::Continue { label, value } => {
				w.write_u8(18);
				w.write_u32(u32::from(label));
				encode_opt_mir_expr(w, value);
			}
			ExprKind::Return { value } => {
				w.write_u8(19);
				encode_opt_mir_expr(w, value);
			}
			ExprKind::IfElse {
				condition,
				then,
				otherwise,
			} => {
				w.write_u8(20);
				w.write_u32(u32::from(condition));
				w.write_u32(u32::from(then));
				encode_opt_mir_expr(w, otherwise);
			}
			ExprKind::Switch {
				selector,
				cases,
				default,
			} => {
				w.write_u8(21);
				w.write_u32(u32::from(selector));
				let cs = body.cases(cases);
				w.write_u32(cs.len() as u32);
				for c in cs {
					w.write_u64(c.value as u64);
					w.write_u32(u32::from(c.body));
				}
				encode_opt_mir_expr(w, default);
			}
			ExprKind::Call { function, args } => {
				w.write_u8(22);
				w.write_u32(u32::from(function));
				encode_expr_list(w, args, body);
			}
			ExprKind::Drop { value } => {
				w.write_u8(23);
				w.write_u32(u32::from(value));
			}
			ExprKind::DataEnd { memory } => {
				w.write_u8(24);
				w.write_u32(u32::from(memory));
			}
			ExprKind::MemoryIndex { memory } => {
				w.write_u8(25);
				w.write_u32(u32::from(memory));
			}
			ExprKind::MemorySize { memory } => {
				w.write_u8(26);
				w.write_u32(u32::from(memory));
			}
			ExprKind::MemoryGrow { memory, delta } => {
				w.write_u8(27);
				w.write_u32(u32::from(memory));
				w.write_u32(u32::from(delta));
			}
			ExprKind::MemoryFill {
				memory,
				dst,
				value,
				len,
			} => {
				w.write_u8(28);
				w.write_u32(u32::from(memory));
				w.write_u32(u32::from(dst));
				w.write_u32(u32::from(value));
				w.write_u32(u32::from(len));
			}
			ExprKind::MemoryCopy {
				dst_memory,
				src_memory,
				dst,
				src,
				len,
			} => {
				w.write_u8(29);
				w.write_u32(u32::from(dst_memory));
				w.write_u32(u32::from(src_memory));
				w.write_u32(u32::from(dst));
				w.write_u32(u32::from(src));
				w.write_u32(u32::from(len));
			}
			ExprKind::PointerLoad {
				pointer,
				offset,
				memory,
				access,
			} => {
				w.write_u8(30);
				w.write_u32(u32::from(pointer));
				w.write_u32(offset);
				w.write_u32(u32::from(memory));
				w.write_u8(match access {
					LoadAccess::I8S => 0,
					LoadAccess::I8U => 1,
					LoadAccess::I16S => 2,
					LoadAccess::I16U => 3,
					LoadAccess::I32 => 4,
					LoadAccess::I64 => 5,
					LoadAccess::F32 => 6,
					LoadAccess::F64 => 7,
				});
			}
			ExprKind::PointerStore {
				pointer,
				value,
				offset,
				memory,
				access,
			} => {
				w.write_u8(31);
				w.write_u32(u32::from(pointer));
				w.write_u32(u32::from(value));
				w.write_u32(offset);
				w.write_u32(u32::from(memory));
				w.write_u8(match access {
					StoreAccess::I8 => 0,
					StoreAccess::I16 => 1,
					StoreAccess::I32 => 2,
					StoreAccess::I64 => 3,
					StoreAccess::F32 => 4,
					StoreAccess::F64 => 5,
				});
			}
			ExprKind::StaticPointer { entry, offset } => {
				w.write_u8(32);
				w.write_u32(u32::from(entry));
				w.write_u32(offset);
			}
		}
	}
}

fn decode_lowered_function(
	r: &mut Reader<'_>,
	remap: &Remap,
) -> Result<LoweredFunction, CacheLoadError> {
	let params_len = r.read_u32()? as usize;
	let mut params = Vec::with_capacity(params_len.min(64));
	for _ in 0..params_len {
		params.push(decode_value_type(r)?);
	}
	let result = decode_value_type(r)?;
	let mut flags = FunctionFlags::empty();
	if r.read_bool()? {
		flags.insert(FunctionFlags::INLINE);
	}

	let callees_len = r.read_u32()? as usize;
	let mut callees = Vec::with_capacity(callees_len.min(256));
	for _ in 0..callees_len {
		callees.push(r.read_inst(remap)?);
	}

	let locals_len = r.read_u32()? as usize;
	let mut locals = Vec::with_capacity(locals_len.min(512));
	for _ in 0..locals_len {
		let ty = decode_value_type(r)?;
		let mutability = match r.read_u8()? {
			0 => Mutability::Mutable,
			1 => Mutability::Immutable,
			_ => return Err(CacheLoadError::CorruptData),
		};
		locals.push(Local { ty, mutability });
	}
	let label_count = r.read_u32()?;
	let root = mir::ExprId::new(r.read_u32()?);

	let node_count = r.read_u32()? as usize;
	let mut body = Body::default();
	for _ in 0..node_count {
		let ty = decode_value_type(r)?;
		let kind = match r.read_u8()? {
			0 => ExprKind::Noop,
			1 => ExprKind::Unreachable,
			2 => ExprKind::Int {
				value: r.read_u64()? as i64,
			},
			3 => ExprKind::Float {
				value: f64::from_bits(r.read_u64()?),
			},
			4 => ExprKind::LocalGet {
				local: LocalIndex::new(r.read_u32()?),
			},
			5 => ExprKind::LocalSet {
				local: LocalIndex::new(r.read_u32()?),
				value: mir::ExprId::new(r.read_u32()?),
			},
			6 => ExprKind::Values {
				values: decode_expr_list(r, &mut body)?,
			},
			7 => {
				let t_len = r.read_u32()? as usize;
				let mut ts = Vec::with_capacity(t_len.min(64));
				for _ in 0..t_len {
					match r.read_u8()? {
						0 => ts.push(None),
						1 => ts.push(Some(LocalIndex::new(r.read_u32()?))),
						_ => return Err(CacheLoadError::CorruptData),
					}
				}
				let targets = body.push_targets(ts);
				let value = mir::ExprId::new(r.read_u32()?);
				ExprKind::SetLocals { targets, value }
			}
			8 => ExprKind::Global {
				id: GlobalId::new(r.read_u32()?),
			},
			9 => ExprKind::GlobalSet {
				id: GlobalId::new(r.read_u32()?),
				value: mir::ExprId::new(r.read_u32()?),
			},
			10 => {
				let op = match r.read_u8()? {
					0 => UnaryOp::Eqz,
					1 => UnaryOp::Neg,
					2 => UnaryOp::Abs,
					3 => UnaryOp::Sqrt,
					4 => UnaryOp::Floor,
					5 => UnaryOp::Ceil,
					6 => UnaryOp::Trunc,
					7 => UnaryOp::Nearest,
					_ => return Err(CacheLoadError::CorruptData),
				};
				ExprKind::Unary {
					op,
					value: mir::ExprId::new(r.read_u32()?),
				}
			}
			11 => {
				let op = match r.read_u8()? {
					0 => BinaryOp::Add,
					1 => BinaryOp::Sub,
					2 => BinaryOp::Mul,
					3 => BinaryOp::And,
					4 => BinaryOp::Or,
					5 => BinaryOp::Xor,
					6 => BinaryOp::Shl,
					7 => BinaryOp::ShrS,
					8 => BinaryOp::ShrU,
					9 => BinaryOp::DivS,
					10 => BinaryOp::DivU,
					11 => BinaryOp::RemS,
					12 => BinaryOp::RemU,
					13 => BinaryOp::Div,
					14 => BinaryOp::Min,
					15 => BinaryOp::Max,
					16 => BinaryOp::Copysign,
					_ => return Err(CacheLoadError::CorruptData),
				};
				ExprKind::Binary {
					op,
					lhs: mir::ExprId::new(r.read_u32()?),
					rhs: mir::ExprId::new(r.read_u32()?),
				}
			}
			12 => {
				let op = match r.read_u8()? {
					0 => CompareOp::Eq,
					1 => CompareOp::Ne,
					2 => CompareOp::LtS,
					3 => CompareOp::LtU,
					4 => CompareOp::LeS,
					5 => CompareOp::LeU,
					6 => CompareOp::GtS,
					7 => CompareOp::GtU,
					8 => CompareOp::GeS,
					9 => CompareOp::GeU,
					10 => CompareOp::Lt,
					11 => CompareOp::Le,
					12 => CompareOp::Gt,
					13 => CompareOp::Ge,
					_ => return Err(CacheLoadError::CorruptData),
				};
				ExprKind::Compare {
					op,
					lhs: mir::ExprId::new(r.read_u32()?),
					rhs: mir::ExprId::new(r.read_u32()?),
				}
			}
			13 => {
				let op = match r.read_u8()? {
					0 => ConvertOp::ExtendS,
					1 => ConvertOp::ExtendU,
					2 => ConvertOp::Wrap,
					3 => ConvertOp::TruncS,
					4 => ConvertOp::TruncU,
					5 => ConvertOp::ConvertS,
					6 => ConvertOp::ConvertU,
					7 => ConvertOp::Promote,
					8 => ConvertOp::Demote,
					9 => ConvertOp::Reinterpret,
					_ => return Err(CacheLoadError::CorruptData),
				};
				ExprKind::Convert {
					op,
					value: mir::ExprId::new(r.read_u32()?),
				}
			}
			14 => ExprKind::Sequence {
				statements: decode_expr_list(r, &mut body)?,
			},
			15 => ExprKind::Block {
				label: LabelId::new(r.read_u32()?),
				statements: decode_expr_list(r, &mut body)?,
			},
			16 => ExprKind::Loop {
				label: LabelId::new(r.read_u32()?),
				signature: SignatureIndex::new(r.read_u32()?),
				params: LocalIndex::new(r.read_u32()?),
				entry: mir::ExprId::new(r.read_u32()?),
				body: mir::ExprId::new(r.read_u32()?),
			},
			17 => ExprKind::Break {
				label: LabelId::new(r.read_u32()?),
				value: decode_opt_mir_expr(r)?,
			},
			18 => ExprKind::Continue {
				label: LabelId::new(r.read_u32()?),
				value: decode_opt_mir_expr(r)?,
			},
			19 => ExprKind::Return {
				value: decode_opt_mir_expr(r)?,
			},
			20 => ExprKind::IfElse {
				condition: mir::ExprId::new(r.read_u32()?),
				then: mir::ExprId::new(r.read_u32()?),
				otherwise: decode_opt_mir_expr(r)?,
			},
			21 => {
				let selector = mir::ExprId::new(r.read_u32()?);
				let c_len = r.read_u32()? as usize;
				let mut cs = Vec::with_capacity(c_len.min(256));
				for _ in 0..c_len {
					cs.push(Case {
						value: r.read_u64()? as i64,
						body: mir::ExprId::new(r.read_u32()?),
					});
				}
				let cases = body.push_cases(cs);
				let default = decode_opt_mir_expr(r)?;
				ExprKind::Switch {
					selector,
					cases,
					default,
				}
			}
			22 => ExprKind::Call {
				function: FunctionId::new(r.read_u32()?),
				args: decode_expr_list(r, &mut body)?,
			},
			23 => ExprKind::Drop {
				value: mir::ExprId::new(r.read_u32()?),
			},
			24 => ExprKind::DataEnd {
				memory: MemoryId::new(r.read_u32()?),
			},
			25 => ExprKind::MemoryIndex {
				memory: MemoryId::new(r.read_u32()?),
			},
			26 => ExprKind::MemorySize {
				memory: MemoryId::new(r.read_u32()?),
			},
			27 => ExprKind::MemoryGrow {
				memory: MemoryId::new(r.read_u32()?),
				delta: mir::ExprId::new(r.read_u32()?),
			},
			28 => ExprKind::MemoryFill {
				memory: MemoryId::new(r.read_u32()?),
				dst: mir::ExprId::new(r.read_u32()?),
				value: mir::ExprId::new(r.read_u32()?),
				len: mir::ExprId::new(r.read_u32()?),
			},
			29 => ExprKind::MemoryCopy {
				dst_memory: MemoryId::new(r.read_u32()?),
				src_memory: MemoryId::new(r.read_u32()?),
				dst: mir::ExprId::new(r.read_u32()?),
				src: mir::ExprId::new(r.read_u32()?),
				len: mir::ExprId::new(r.read_u32()?),
			},
			30 => {
				let pointer = mir::ExprId::new(r.read_u32()?);
				let offset = r.read_u32()?;
				let memory = MemoryId::new(r.read_u32()?);
				let access = match r.read_u8()? {
					0 => LoadAccess::I8S,
					1 => LoadAccess::I8U,
					2 => LoadAccess::I16S,
					3 => LoadAccess::I16U,
					4 => LoadAccess::I32,
					5 => LoadAccess::I64,
					6 => LoadAccess::F32,
					7 => LoadAccess::F64,
					_ => return Err(CacheLoadError::CorruptData),
				};
				ExprKind::PointerLoad {
					pointer,
					offset,
					memory,
					access,
				}
			}
			31 => {
				let pointer = mir::ExprId::new(r.read_u32()?);
				let value = mir::ExprId::new(r.read_u32()?);
				let offset = r.read_u32()?;
				let memory = MemoryId::new(r.read_u32()?);
				let access = match r.read_u8()? {
					0 => StoreAccess::I8,
					1 => StoreAccess::I16,
					2 => StoreAccess::I32,
					3 => StoreAccess::I64,
					4 => StoreAccess::F32,
					5 => StoreAccess::F64,
					_ => return Err(CacheLoadError::CorruptData),
				};
				ExprKind::PointerStore {
					pointer,
					value,
					offset,
					memory,
					access,
				}
			}
			32 => ExprKind::StaticPointer {
				entry: StaticEntryId::new(r.read_u32()?),
				offset: r.read_u32()?,
			},
			_ => return Err(CacheLoadError::CorruptData),
		};
		body.push(kind, ty);
	}

	Ok(LoweredFunction {
		params: params.into_boxed_slice(),
		result,
		flags,
		callees: callees.into_boxed_slice(),
		code: mir::Code {
			locals,
			label_count,
			body,
			root,
		},
	})
}

#[cfg(test)]
mod tests {
	use std::path::PathBuf;

	use super::*;
	use crate::incremental::{load_core, load_package};
	use crate::vfs::NativeFileSource;

	fn factorial_dir() -> AbsolutePath {
		let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
		let dir = manifest_dir
			.join("../../examples/factorial")
			.canonicalize()
			.expect("examples/factorial should exist");
		AbsolutePath::new(dir.to_string_lossy().into_owned())
	}

	#[test]
	fn cold_process_reuses_persisted_core_and_package_with_zero_parses() {
		let dir = factorial_dir();

		// Process 1: cold compile of `core` + `examples/factorial`.
		let mut db1 = Database::new();
		let pkg1 = load_package(&mut db1, &NativeFileSource, &dir).unwrap();
		let root1 = db1.intern_package_root(pkg1);
		let i32_sym = db1.intern_symbol("i32");
		let add_sym = db1.intern_symbol("Add");

		let i32_def_1 = match db1.resolve_in_scope(root1, i32_sym) {
			NameResolution::Found { def, .. } => def,
			other => panic!("expected i32, got {other:?}"),
		};
		let add_def_1 = match db1.resolve_in_scope(root1, add_sym) {
			NameResolution::Found { def, .. } => def,
			other => panic!("expected Add, got {other:?}"),
		};
		let bucket1 = ImplBucketKey::Trait {
			trait_def: add_def_1,
			target: i32_def_1,
		};
		let impl_count_1 = db1.reachable_impl_bucket(pkg1, bucket1).len();
		assert!(impl_count_1 > 0);
		assert!(db1.stats().parse_runs > 0);

		let (cache_bytes, save_stats) = db1.save_cache(CacheConfig::default());
		assert!(save_stats.entries_saved > 0);
		assert_eq!(save_stats.entries_evicted, 0);

		// Process 2: brand new Database, load cache, then load `core` +
		// `examples/factorial` -> ZERO parses, ZERO file_decls, ZERO impl
		// indexing!
		let mut db2 = Database::new();
		let loaded = db2.load_cache(&cache_bytes).unwrap();
		assert_eq!(loaded, save_stats.entries_saved);

		let pkg2 = load_package(&mut db2, &NativeFileSource, &dir).unwrap();
		let root2 = db2.intern_package_root(pkg2);
		let i32_sym_2 = db2.intern_symbol("i32");
		let add_sym_2 = db2.intern_symbol("Add");

		let i32_def_2 = match db2.resolve_in_scope(root2, i32_sym_2) {
			NameResolution::Found { def, .. } => def,
			other => panic!("expected i32, got {other:?}"),
		};
		let add_def_2 = match db2.resolve_in_scope(root2, add_sym_2) {
			NameResolution::Found { def, .. } => def,
			other => panic!("expected Add, got {other:?}"),
		};
		let bucket2 = ImplBucketKey::Trait {
			trait_def: add_def_2,
			target: i32_def_2,
		};
		assert_eq!(
			db2.reachable_impl_bucket(pkg2, bucket2).len(),
			impl_count_1
		);

		// Not a single file (neither `core` nor `factorial`) was parsed!
		assert_eq!(db2.stats().parse_runs, 0);
		assert_eq!(db2.stats().file_decls_runs, 0);
		assert_eq!(db2.stats().package_module_tree_runs, 0);
		assert_eq!(db2.stats().package_impls_runs, 0);
		assert_eq!(db2.stats().resolve_in_scope_runs, 0);

		// Process 3: brand new Database, load cache, edit `factorial.wx` ->
		// ONLY `factorial.wx` parses (1 parse total), `core` stays 0 parses!
		let mut db3 = Database::new();
		db3.load_cache(&cache_bytes).unwrap();
		let pkg3 = load_package(&mut db3, &NativeFileSource, &dir).unwrap();
		let entry3 = db3.package_module_tree(pkg3).root_file;
		let original = db3.file_text(entry3).to_string();
		db3.set_file_text(
			entry3,
			format!("// changed between runs\n{original}"),
		);

		let root3 = db3.intern_package_root(pkg3);
		let i32_sym_3 = db3.intern_symbol("i32");
		assert!(matches!(
			db3.resolve_in_scope(root3, i32_sym_3),
			NameResolution::Found { .. }
		));
		assert_eq!(db3.stats().parse_runs, 1);
		assert_eq!(db3.stats().package_impls_runs, 0);
	}

	#[test]
	fn bounded_cache_evicts_lru_entries_and_rejects_corrupt_header() {
		let mut db = Database::new();
		let core = load_core(&mut db);
		let core_root = db.intern_package_root(core);
		let _ = db.package_module_tree(core);
		let i32_sym = db.intern_symbol("i32");
		let _ = db.resolve_in_scope(core_root, i32_sym);

		let (full_bytes, full_stats) = db.save_cache(CacheConfig::default());
		assert_eq!(full_stats.entries_evicted, 0);

		// Save again with a tight budget smaller than the full cache:
		let tight_cap = full_bytes.len().saturating_sub(512);
		let (bounded_bytes, bounded_stats) = db.save_cache(CacheConfig {
			max_bytes: tight_cap,
		});
		assert!(bounded_bytes.len() <= tight_cap);
		assert!(bounded_stats.entries_evicted > 0);

		// Bounded cache still loads cleanly into a fresh DB:
		let mut db2 = Database::new();
		let loaded = db2.load_cache(&bounded_bytes).unwrap();
		assert_eq!(loaded, bounded_stats.entries_saved);

		// Bad magic and truncated/corrupt blobs are rejected cleanly:
		assert_eq!(db2.load_cache(b"NOPE"), Err(CacheLoadError::InvalidMagic));
		let mut bad_version = full_bytes.clone();
		bad_version[4..8].copy_from_slice(&999u32.to_le_bytes());
		assert_eq!(
			db2.load_cache(&bad_version),
			Err(CacheLoadError::UnsupportedVersion(999))
		);
		assert_eq!(
			db2.load_cache(&full_bytes[..24]),
			Err(CacheLoadError::CorruptData)
		);
	}

	#[test]
	fn cold_process_reuses_persisted_signatures_and_checked_bodies_even_after_callee_body_edit()
	 {
		let src_v1 = r#"
			func callee(x: i32) -> i32 { x + 1 }
			pub func caller(a: i32) -> i32 { callee(a) + 2 }
			pub func sibling() -> i32 { 42 }
		"#;

		// Process 1: cold type-check + save cache.
		let mut db1 = Database::new();
		load_core(&mut db1);
		let pkg1 = db1
			.intern_package(PackageKey::Local(AbsolutePath::new("/work/app")));
		let main1 = db1.intern_file(AbsolutePath::new("/work/app/main.wx"));
		let root1 = db1.intern_package_root(pkg1);
		db1.set_package_entry(pkg1, main1);
		db1.set_file_text(main1, src_v1.into());

		let caller_sym = db1.intern_symbol("caller");
		let sibling_sym = db1.intern_symbol("sibling");
		let caller1 = match db1.resolve_in_scope(root1, caller_sym) {
			NameResolution::Found { def, .. } => def,
			other => panic!("expected caller, got {other:?}"),
		};
		let sibling1 = match db1.resolve_in_scope(root1, sibling_sym) {
			NameResolution::Found { def, .. } => def,
			other => panic!("expected sibling, got {other:?}"),
		};
		assert!(db1.check_body(caller1).diagnostics.is_empty());
		assert!(db1.check_body(sibling1).diagnostics.is_empty());

		let (cache_bytes, _) = db1.save_cache(CacheConfig::default());

		// Process 2 (unchanged files): ZERO parses, ZERO signatures, ZERO body checks!
		let mut db2 = Database::new();
		db2.load_cache(&cache_bytes).unwrap();
		load_core(&mut db2);
		let pkg2 = db2
			.intern_package(PackageKey::Local(AbsolutePath::new("/work/app")));
		let main2 = db2.intern_file(AbsolutePath::new("/work/app/main.wx"));
		let root2 = db2.intern_package_root(pkg2);
		db2.set_package_entry(pkg2, main2);
		db2.set_file_text(main2, src_v1.into());

		let caller_sym2 = db2.intern_symbol("caller");
		let sibling_sym2 = db2.intern_symbol("sibling");
		let caller2 = match db2.resolve_in_scope(root2, caller_sym2) {
			NameResolution::Found { def, .. } => def,
			other => panic!("expected caller, got {other:?}"),
		};
		let sibling2 = match db2.resolve_in_scope(root2, sibling_sym2) {
			NameResolution::Found { def, .. } => def,
			other => panic!("expected sibling, got {other:?}"),
		};
		assert!(db2.check_body(caller2).diagnostics.is_empty());
		assert!(db2.check_body(sibling2).diagnostics.is_empty());
		assert_eq!(db2.stats().parse_runs, 0);
		assert_eq!(db2.stats().signature_runs, 0);
		assert_eq!(db2.stats().check_body_runs, 0);

		// Process 3 (callee's body edited between CLI runs):
		// `main.wx` parses once, `ItemBodyFp` hits early cutoff for `caller`
		// and `sibling`, so ZERO signatures and ZERO body checks run for them!
		let src_v2 = r#"
			func callee(x: i32) -> i32 { x * 99 + 7 }
			pub func caller(a: i32) -> i32 { callee(a) + 2 }
			pub func sibling() -> i32 { 42 }
		"#;
		let mut db3 = Database::new();
		db3.load_cache(&cache_bytes).unwrap();
		load_core(&mut db3);
		let pkg3 = db3
			.intern_package(PackageKey::Local(AbsolutePath::new("/work/app")));
		let main3 = db3.intern_file(AbsolutePath::new("/work/app/main.wx"));
		let root3 = db3.intern_package_root(pkg3);
		db3.set_package_entry(pkg3, main3);
		db3.set_file_text(main3, src_v2.into());

		let caller_sym3 = db3.intern_symbol("caller");
		let sibling_sym3 = db3.intern_symbol("sibling");
		let caller3 = match db3.resolve_in_scope(root3, caller_sym3) {
			NameResolution::Found { def, .. } => def,
			other => panic!("expected caller, got {other:?}"),
		};
		let sibling3 = match db3.resolve_in_scope(root3, sibling_sym3) {
			NameResolution::Found { def, .. } => def,
			other => panic!("expected sibling, got {other:?}"),
		};
		assert!(db3.check_body(caller3).diagnostics.is_empty());
		assert!(db3.check_body(sibling3).diagnostics.is_empty());
		assert_eq!(db3.stats().parse_runs, 1);
		assert_eq!(db3.stats().signature_runs, 0);
		assert_eq!(db3.stats().check_body_runs, 0);
	}

	#[test]
	fn persisted_cache_reuses_impl_signatures_and_method_call_bodies_across_processes()
	 {
		let src_v1 = r#"
			pub trait Marker {
				func mark(self: Self) -> i32;
			}
			pub struct Point(pub x: i32, pub y: i32);
			pub struct Other(pub z: i64);

			impl Point {
				pub func new(x: i32, y: i32) -> Self {
					Point{ x, y }
				}
				pub func sum(self: Self) -> i32 {
					self.x + self.y
				}
			}

			impl Marker for Point {
				func mark(self: Self) -> i32 {
					self.x
				}
			}

			pub func caller() -> i32 {
				local p = Point::new(3, 4);
				p.sum() + p.x
			}
		"#;

		// Process 1: cold check + save cache.
		let mut db1 = Database::new();
		load_core(&mut db1);
		let pkg1 = db1
			.intern_package(PackageKey::Local(AbsolutePath::new("/work/app")));
		let main1 = db1.intern_file(AbsolutePath::new("/work/app/main.wx"));
		let root1 = db1.intern_package_root(pkg1);
		db1.set_package_entry(pkg1, main1);
		db1.set_file_text(main1, src_v1.into());

		let caller_sym = db1.intern_symbol("caller");
		let caller1 = match db1.resolve_in_scope(root1, caller_sym) {
			NameResolution::Found { def, .. } => def,
			other => panic!("expected caller, got {other:?}"),
		};
		let checked1 = db1.check_body(caller1).clone();
		assert!(
			checked1.diagnostics.is_empty(),
			"unexpected diagnostics: {:?}",
			checked1.diagnostics
		);
		assert_eq!(checked1.result_type, TypeId::I32);

		let (cache_bytes, _) = db1.save_cache(CacheConfig::default());

		// Process 2 (unchanged): ZERO parses, ZERO signatures, ZERO body checks!
		let mut db2 = Database::new();
		db2.load_cache(&cache_bytes).unwrap();
		load_core(&mut db2);
		let pkg2 = db2
			.intern_package(PackageKey::Local(AbsolutePath::new("/work/app")));
		let main2 = db2.intern_file(AbsolutePath::new("/work/app/main.wx"));
		let root2 = db2.intern_package_root(pkg2);
		db2.set_package_entry(pkg2, main2);
		db2.set_file_text(main2, src_v1.into());

		let caller_sym2 = db2.intern_symbol("caller");
		let caller2 = match db2.resolve_in_scope(root2, caller_sym2) {
			NameResolution::Found { def, .. } => def,
			other => panic!("expected caller, got {other:?}"),
		};
		let checked2 = db2.check_body(caller2).clone();
		assert!(checked2.diagnostics.is_empty());
		assert_eq!(checked2.result_type, TypeId::I32);
		assert_eq!(db2.stats().parse_runs, 0);
		assert_eq!(db2.stats().signature_runs, 0);
		assert_eq!(db2.stats().check_body_runs, 0);

		// Process 3 (add unrelated `impl Other` to the same file):
		// `main.wx` parses once, `package_impl_bucket(app, Inherent(Point))`
		// hits early cutoff, so `caller`'s body check DOES NOT RE-RUN!
		let src_v2 = format!(
			"{src_v1}\nimpl Other {{ pub func get(self: Self) -> i64 {{ self.z }} }}"
		);
		let mut db3 = Database::new();
		db3.load_cache(&cache_bytes).unwrap();
		load_core(&mut db3);
		let pkg3 = db3
			.intern_package(PackageKey::Local(AbsolutePath::new("/work/app")));
		let main3 = db3.intern_file(AbsolutePath::new("/work/app/main.wx"));
		let root3 = db3.intern_package_root(pkg3);
		db3.set_package_entry(pkg3, main3);
		db3.set_file_text(main3, src_v2);

		let caller_sym3 = db3.intern_symbol("caller");
		let caller3 = match db3.resolve_in_scope(root3, caller_sym3) {
			NameResolution::Found { def, .. } => def,
			other => panic!("expected caller, got {other:?}"),
		};
		let checked3 = db3.check_body(caller3).clone();
		assert!(checked3.diagnostics.is_empty());
		assert_eq!(checked3.result_type, TypeId::I32);
		assert_eq!(db3.stats().parse_runs, 1);
		assert_eq!(db3.stats().check_body_runs, 0);
	}

	#[test]
	fn cold_process_emits_wasm_with_zero_parses_and_relowers_only_edited_callee()
	 {
		let run_i32 = |wasm: &[u8], arg: i32| -> i32 {
			let engine = wasmtime::Engine::default();
			let module = wasmtime::Module::new(&engine, wasm).unwrap();
			let mut store = wasmtime::Store::new(&engine, ());
			let instance =
				wasmtime::Instance::new(&mut store, &module, &[]).unwrap();
			instance
				.get_typed_func::<i32, i32>(&mut store, "compute")
				.unwrap()
				.call(&mut store, arg)
				.unwrap()
		};

		let math_v1 = r#"
			pub func scale(x: i32) -> i32 { x * 3 }
			pub func id<T>(x: T) -> T { x }
		"#;
		let app_src = r#"
			package "math" as math;
			pub func compute(x: i32) -> i32 {
				math::scale(math::id::<i32>(x)) + 2
			}
			export { compute }
		"#;

		// Process 1: cold compile -> emit Wasm -> save cache.
		let mut db1 = Database::new();
		load_core(&mut db1);
		let math1 = db1
			.intern_package(PackageKey::Local(AbsolutePath::new("/work/math")));
		let math_main1 =
			db1.intern_file(AbsolutePath::new("/work/math/main.wx"));
		db1.set_package_entry(math1, math_main1);
		db1.set_file_text(math_main1, math_v1.into());

		let app1 = db1
			.intern_package(PackageKey::Local(AbsolutePath::new("/work/app")));
		let app_main1 = db1.intern_file(AbsolutePath::new("/work/app/main.wx"));
		db1.set_package_entry(app1, app_main1);
		let math_key1 = db1.intern_symbol("math");
		db1.set_package_deps(app1, vec![(math_key1, math1)]);
		db1.set_file_text(app_main1, app_src.into());

		let wasm1 = db1
			.emit_wasm(app1, Some(mir::inline::Policy::DEFAULT))
			.unwrap();
		assert_eq!(run_i32(&wasm1, 10), 32);
		assert_eq!(db1.stats().lower_function_runs, 3);

		let (cache_bytes, _) = db1.save_cache(CacheConfig::default());

		// Process 2 (unchanged): ZERO parses, ZERO signatures, ZERO lowerings!
		let mut db2 = Database::new();
		db2.load_cache(&cache_bytes).unwrap();
		load_core(&mut db2);
		let math2 = db2
			.intern_package(PackageKey::Local(AbsolutePath::new("/work/math")));
		let math_main2 =
			db2.intern_file(AbsolutePath::new("/work/math/main.wx"));
		db2.set_package_entry(math2, math_main2);
		db2.set_file_text(math_main2, math_v1.into());

		let app2 = db2
			.intern_package(PackageKey::Local(AbsolutePath::new("/work/app")));
		let app_main2 = db2.intern_file(AbsolutePath::new("/work/app/main.wx"));
		db2.set_package_entry(app2, app_main2);
		let math_key2 = db2.intern_symbol("math");
		db2.set_package_deps(app2, vec![(math_key2, math2)]);
		db2.set_file_text(app_main2, app_src.into());

		let wasm2 = db2
			.emit_wasm(app2, Some(mir::inline::Policy::DEFAULT))
			.unwrap();
		assert_eq!(run_i32(&wasm2, 10), 32);
		assert_eq!(db2.stats().parse_runs, 0);
		assert_eq!(db2.stats().signature_runs, 0);
		assert_eq!(db2.stats().lower_function_runs, 0);

		// Process 3 (edit ONLY `math::scale` body between CLI runs):
		// ONLY `math/main.wx` parses (1), ONLY `math::scale` re-lowers (1),
		// ZERO signatures re-run, and Wasmtime gets the updated answer!
		let math_v2 = r#"
			pub func scale(x: i32) -> i32 { x * 7 }
			pub func id<T>(x: T) -> T { x }
		"#;
		let mut db3 = Database::new();
		db3.load_cache(&cache_bytes).unwrap();
		load_core(&mut db3);
		let math3 = db3
			.intern_package(PackageKey::Local(AbsolutePath::new("/work/math")));
		let math_main3 =
			db3.intern_file(AbsolutePath::new("/work/math/main.wx"));
		db3.set_package_entry(math3, math_main3);
		db3.set_file_text(math_main3, math_v2.into());

		let app3 = db3
			.intern_package(PackageKey::Local(AbsolutePath::new("/work/app")));
		let app_main3 = db3.intern_file(AbsolutePath::new("/work/app/main.wx"));
		db3.set_package_entry(app3, app_main3);
		let math_key3 = db3.intern_symbol("math");
		db3.set_package_deps(app3, vec![(math_key3, math3)]);
		db3.set_file_text(app_main3, app_src.into());

		let wasm3 = db3
			.emit_wasm(app3, Some(mir::inline::Policy::DEFAULT))
			.unwrap();
		assert_eq!(run_i32(&wasm3, 10), 72);
		assert_eq!(db3.stats().parse_runs, 1);
		assert_eq!(db3.stats().signature_runs, 0);
		assert_eq!(db3.stats().lower_function_runs, 1);
	}
}
