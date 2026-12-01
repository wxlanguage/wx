//! Minimal explicit-ownership incremental query database.
//!
//! Owns the stable interners (`StringInterner`, `PackageInterner`,
//! `FileInterner`, `DefInterner`), input slots, per-query memo tables, and
//! the active dependency-recording stack—with no `Rc`, `Arc`, or `RefCell`.
//!
//! Uses a red-green verification algorithm with early cutoff:
//! - Every input mutation that changes content advances `revision`.
//! - Each memo stores `verified_at` (last revision confirmed up to date),
//!   `changed_at` (last revision where its semantic [`Fingerprint`] actually
//!   changed), and the exact `deps` read when it ran.
//! - When an upstream input changes, a query re-runs only if at least one of
//!   its dependencies has `changed_at > memo.verified_at`.
//! - If a recomputed query produces the same semantic [`Fingerprint`], its
//!   `changed_at` is **not** advanced (early cutoff), so downstream queries
//!   stay green and skip recomputation.

use rustc_hash::FxHashMap;
use string_interner::symbol::SymbolU32;

use crate::ast::{
	self, BinaryOp, BlockId, Branch, ConstArgument, ExprId, Expression,
	GenericArgument, GenericParam, ImplItem, ImportDeclaration, ImportEntry,
	Item, Literal, Parsed, Parser, PathSegment, Pattern, Statement, TraitItem,
	TypeExpression,
};
use crate::symbols::{Keyword, StringInterner};
use crate::vfs::{AbsolutePath, RelativePath};

use super::ast_hash::{hash_item_body, hash_item_signature};
use super::body::{BodyDiag, BodyErrorKind, CheckedBody};
use super::file_decls::{
	AstDefLoc, AstIdMap, ExternalModDecl, FileDecls, ImplHeader, UseDecl,
	UseTarget, extract_file_decls,
};
use super::fingerprint::{Fingerprint, StableHashingContext, fingerprint_of};
use super::ids::{
	DefId, DefInterner, DefKind, DefNameKey, DefParent, FileId, FileInterner,
	FileKey, PackageId, PackageInterner, PackageKey,
};
use super::impls::{ImplBucketKey, IndexedImpl, PackageImplIndex};
use super::lower::{
	InstanceId, InstanceInterner, InstanceKey, LoweredFunction,
};
use super::module_tree::{FileModule, ModuleTreeError, PackageModuleTree};
use super::resolve::{LocalBinding, NameResolution, ScopeLocalDecls};
use super::signatures::{
	FieldSig, ItemSignature, ParamSig, SigError, SignatureResult,
};
use super::types::{TypeData, TypeId, TypeInterner};

/// Monotonically increasing revision counter; bumped whenever an input
/// changes its content fingerprint.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[cfg_attr(any(debug_assertions, test), derive(Debug))]
pub struct Revision(u64);

impl Revision {
	/// Sentinel for memos loaded from an on-disk cache that have not yet been
	/// verified against the current process's inputs.
	pub(super) const DISK_UNVERIFIED: Self = Self(0);
	pub const INITIAL: Self = Self(1);

	#[inline]
	fn next(self) -> Self {
		Self(self.0 + 1)
	}

	#[inline]
	pub fn as_u64(self) -> u64 {
		self.0
	}
}

/// Identifies an input or derived query in the dependency graph.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum DepNode {
	FileText(FileId),
	FilePresence(FileId),
	PackageEntry(PackageId),
	PackageDeps(PackageId),
	Parse(FileId),
	FileDecls(FileId, DefId),
	FilePublicDecls(FileId, DefId),
	PackageModuleTree(PackageId),
	ScopeLocalDecls(DefId),
	ResolveInScope(DefId, SymbolU32),
	ItemSignatureFp(DefId),
	ItemBodyFp(DefId),
	PackageImpls(PackageId),
	PackageImplBucket(PackageId, ImplBucketKey),
	ReachableImplBucket(PackageId, ImplBucketKey),
	Signature(DefId),
	CheckBody(DefId),
	LowerFunction(InstanceId),
}

struct InputSlot<T> {
	value: T,
	fingerprint: Fingerprint,
	changed_at: Revision,
}

pub(super) struct Memo<T> {
	pub(super) value: T,
	pub(super) fingerprint: Fingerprint,
	pub(super) verified_at: Revision,
	pub(super) changed_at: Revision,
	pub(super) deps: Box<[(DepNode, Fingerprint)]>,
	pub(super) last_used_gen: u64,
}

struct ActiveFrame {
	node: DepNode,
	deps: Vec<(DepNode, Fingerprint)>,
}

struct BodyCheckCtx {
	file: FileId,
	scope: DefId,
	package: PackageId,
	fn_return: TypeId,
	type_env: Vec<(SymbolU32, TypeId)>,
	locals: Vec<(SymbolU32, TypeId)>,
	callees: Vec<DefId>,
	diagnostics: Vec<BodyDiag>,
}

/// Execution counters for inspecting incremental behavior and early cutoff.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
#[cfg_attr(any(debug_assertions, test), derive(Debug))]
pub struct QueryStats {
	pub parse_runs: u64,
	pub file_decls_runs: u64,
	pub file_public_decls_runs: u64,
	pub package_module_tree_runs: u64,
	pub scope_local_decls_runs: u64,
	pub resolve_in_scope_runs: u64,
	pub item_signature_fp_runs: u64,
	pub item_body_fp_runs: u64,
	pub package_impls_runs: u64,
	pub package_impl_bucket_runs: u64,
	pub reachable_impl_bucket_runs: u64,
	pub signature_runs: u64,
	pub check_body_runs: u64,
	pub lower_function_runs: u64,
	pub early_cutoffs: u64,
}

/// Single-owner incremental compilation database.
pub struct Database {
	revision: Revision,
	pub(super) cache_generation: u64,
	pub(super) strings: StringInterner,
	pub(super) packages: PackageInterner,
	pub(super) files: FileInterner,
	pub(super) defs: DefInterner,
	pub(super) types: TypeInterner,
	pub(super) instances: InstanceInterner,

	// Inputs:
	file_texts: FxHashMap<FileId, InputSlot<String>>,
	file_presence_changed_at: FxHashMap<FileId, Revision>,
	package_entries: FxHashMap<PackageId, InputSlot<FileId>>,
	package_deps:
		FxHashMap<PackageId, InputSlot<Box<[(SymbolU32, PackageId)]>>>,

	// Derived memo tables:
	pub(super) parsed: FxHashMap<FileId, Memo<Parsed<()>>>,
	pub(super) file_decls:
		FxHashMap<(FileId, DefId), Memo<(FileDecls, Option<AstIdMap>)>>,
	file_public_decls: FxHashMap<(FileId, DefId), Memo<Box<[DefId]>>>,
	pub(super) package_module_trees:
		FxHashMap<PackageId, Memo<PackageModuleTree>>,
	pub(super) scope_local_decls: FxHashMap<DefId, Memo<ScopeLocalDecls>>,
	pub(super) resolved_names:
		FxHashMap<(DefId, SymbolU32), Memo<NameResolution>>,
	pub(super) item_signature_fps: FxHashMap<DefId, Memo<Option<Fingerprint>>>,
	pub(super) item_body_fps: FxHashMap<DefId, Memo<Option<Fingerprint>>>,
	pub(super) package_impls: FxHashMap<PackageId, Memo<PackageImplIndex>>,
	pub(super) package_impl_buckets:
		FxHashMap<(PackageId, ImplBucketKey), Memo<Box<[DefId]>>>,
	pub(super) reachable_impl_buckets:
		FxHashMap<(PackageId, ImplBucketKey), Memo<Box<[DefId]>>>,
	pub(super) signatures: FxHashMap<DefId, Memo<SignatureResult>>,
	pub(super) checked_bodies: FxHashMap<DefId, Memo<CheckedBody>>,
	pub(super) lowered_functions: FxHashMap<InstanceId, Memo<LoweredFunction>>,

	// Active query call stack for dependency recording and cycle detection:
	active: Vec<ActiveFrame>,

	stats: QueryStats,
}

impl Database {
	pub fn new() -> Self {
		Self {
			revision: Revision::INITIAL,
			cache_generation: 1,
			strings: Keyword::create_interner(),
			packages: PackageInterner::new(),
			files: FileInterner::new(),
			defs: DefInterner::new(),
			types: TypeInterner::new(),
			instances: InstanceInterner::new(),
			file_texts: FxHashMap::default(),
			file_presence_changed_at: FxHashMap::default(),
			package_entries: FxHashMap::default(),
			package_deps: FxHashMap::default(),
			parsed: FxHashMap::default(),
			file_decls: FxHashMap::default(),
			file_public_decls: FxHashMap::default(),
			package_module_trees: FxHashMap::default(),
			scope_local_decls: FxHashMap::default(),
			resolved_names: FxHashMap::default(),
			item_signature_fps: FxHashMap::default(),
			item_body_fps: FxHashMap::default(),
			package_impls: FxHashMap::default(),
			package_impl_buckets: FxHashMap::default(),
			reachable_impl_buckets: FxHashMap::default(),
			signatures: FxHashMap::default(),
			checked_bodies: FxHashMap::default(),
			lowered_functions: FxHashMap::default(),
			active: Vec::new(),
			stats: QueryStats::default(),
		}
	}

	#[inline]
	pub fn revision(&self) -> Revision {
		self.revision
	}

	#[inline]
	pub fn stats(&self) -> QueryStats {
		self.stats
	}

	#[inline]
	pub fn strings(&self) -> &StringInterner {
		&self.strings
	}

	#[inline]
	pub fn packages(&self) -> &PackageInterner {
		&self.packages
	}

	#[inline]
	pub fn files(&self) -> &FileInterner {
		&self.files
	}

	#[inline]
	pub fn defs(&self) -> &DefInterner {
		&self.defs
	}

	#[inline]
	pub fn types(&self) -> &TypeInterner {
		&self.types
	}

	pub fn intern_type(&mut self, data: TypeData) -> TypeId {
		self.types.intern(data, &self.defs)
	}

	#[inline]
	pub fn hashing_context(&self) -> StableHashingContext<'_> {
		StableHashingContext::new(
			&self.strings,
			&self.packages,
			&self.files,
			&self.defs,
			&self.types,
		)
	}

	pub fn intern_package(&mut self, key: PackageKey) -> PackageId {
		self.packages.intern(key)
	}

	pub fn intern_package_root(&mut self, package: PackageId) -> DefId {
		self.defs
			.intern_package_root(package, &self.packages, &self.strings)
	}

	pub fn intern_file(&mut self, path: AbsolutePath) -> FileId {
		self.files.intern(FileKey::Local(path))
	}

	pub fn intern_core_file(&mut self, path: AbsolutePath) -> FileId {
		self.files.intern(FileKey::Core(path))
	}

	pub fn intern_symbol(&mut self, text: &str) -> SymbolU32 {
		self.strings.get_or_intern(text)
	}

	/// Sets or updates a package's manifest dependency table (`key -> PackageId`).
	pub fn set_package_deps(
		&mut self,
		package: PackageId,
		mut deps: Vec<(SymbolU32, PackageId)>,
	) -> bool {
		debug_assert!(
			self.active.is_empty(),
			"cannot mutate inputs while a query is executing"
		);
		let strings = &self.strings;
		let packages = &self.packages;
		deps.sort_unstable_by(|a, b| {
			strings
				.resolve(a.0)
				.cmp(&strings.resolve(b.0))
				.then_with(|| {
					packages.fingerprint(a.1).cmp(&packages.fingerprint(b.1))
				})
		});
		let boxed = deps.into_boxed_slice();
		let fp = {
			let ctx = self.hashing_context();
			fingerprint_of(&boxed, &ctx)
		};
		if let Some(slot) = self.package_deps.get(&package)
			&& slot.fingerprint == fp
		{
			return false;
		}
		self.revision = self.revision.next();
		self.package_deps.insert(
			package,
			InputSlot {
				value: boxed,
				fingerprint: fp,
				changed_at: self.revision,
			},
		);
		true
	}

	/// Sets or updates a file's source text.
	///
	/// Returns `true` if the content actually changed (advancing the database
	/// revision), or `false` if the text had the exact same fingerprint.
	pub fn set_file_text(&mut self, file: FileId, text: String) -> bool {
		debug_assert!(
			self.active.is_empty(),
			"cannot mutate inputs while a query is executing"
		);
		let fp = Fingerprint::hash_bytes(text.as_bytes());
		let existed = self.file_texts.contains_key(&file);
		if let Some(slot) = self.file_texts.get(&file)
			&& slot.fingerprint == fp
		{
			return false;
		}
		self.revision = self.revision.next();
		if !existed {
			self.file_presence_changed_at.insert(file, self.revision);
		}
		self.file_texts.insert(
			file,
			InputSlot {
				value: text,
				fingerprint: fp,
				changed_at: self.revision,
			},
		);
		true
	}

	/// Removes a file from the database (e.g. deleted on disk).
	///
	/// Returns `true` if the file existed and was removed.
	pub fn remove_file_text(&mut self, file: FileId) -> bool {
		debug_assert!(
			self.active.is_empty(),
			"cannot mutate inputs while a query is executing"
		);
		if self.file_texts.remove(&file).is_none() {
			return false;
		}
		self.revision = self.revision.next();
		self.file_presence_changed_at.insert(file, self.revision);
		true
	}

	/// Sets or updates a package's entry file.
	pub fn set_package_entry(
		&mut self,
		package: PackageId,
		entry_file: FileId,
	) -> bool {
		debug_assert!(
			self.active.is_empty(),
			"cannot mutate inputs while a query is executing"
		);
		let fp = self.files.fingerprint(entry_file);
		if let Some(slot) = self.package_entries.get(&package)
			&& slot.fingerprint == fp
		{
			return false;
		}
		self.revision = self.revision.next();
		self.package_entries.insert(
			package,
			InputSlot {
				value: entry_file,
				fingerprint: fp,
				changed_at: self.revision,
			},
		);
		true
	}

	/// Returns whether `file` currently has source text loaded and records
	/// the presence dependency.
	pub fn file_exists(&mut self, file: FileId) -> bool {
		self.record_dep(DepNode::FilePresence(file));
		self.file_texts.contains_key(&file)
	}

	/// Reads a file's current source text and records the input dependency.
	pub fn file_text(&mut self, file: FileId) -> &str {
		self.record_dep(DepNode::FileText(file));
		self.file_texts
			.get(&file)
			.map(|slot| slot.value.as_str())
			.expect("file_text queried before set_file_text")
	}

	/// Parses `file`, reusing the cached [`Parsed`] if `file_text(file)` has
	/// not changed.
	pub fn parse(&mut self, file: FileId) -> &Parsed<()> {
		let node = DepNode::Parse(file);
		self.ensure_parse(file);
		self.record_dep(node);
		&self.parsed[&file].value
	}

	/// Extracts [`FileDecls`] for `file`, reusing cached results when
	/// `file_text(file)` is unchanged and applying early cutoff when only
	/// bodies, comments, whitespace, types, or item order changed.
	pub fn file_decls(&mut self, file: FileId, file_root: DefId) -> &FileDecls {
		let node = DepNode::FileDecls(file, file_root);
		self.ensure_file_decls(file, file_root);
		self.record_dep(node);
		&self.file_decls[&(file, file_root)].value.0
	}

	/// Returns the canonically sorted public [`DefId`]s declared in `file`.
	///
	/// Depends only on `file_decls(file, file_root)`—so edits that hit early
	/// cutoff in `file_decls` never recompute this query.
	pub fn file_public_decls(
		&mut self,
		file: FileId,
		file_root: DefId,
	) -> &[DefId] {
		let node = DepNode::FilePublicDecls(file, file_root);
		self.ensure_file_public_decls(file, file_root);
		self.record_dep(node);
		&self.file_public_decls[&(file, file_root)].value
	}

	/// Resolves the file-backed module tree of `package` starting from its
	/// entry file and following `mod foo;` declarations via `file_decls`.
	pub fn package_module_tree(
		&mut self,
		package: PackageId,
	) -> &PackageModuleTree {
		let node = DepNode::PackageModuleTree(package);
		self.ensure_package_module_tree(package);
		self.record_dep(node);
		&self.package_module_trees[&package].value
	}

	/// Returns the direct declarations, `use` items, and `package` instances
	/// belonging to `scope` (a module, enum, or import block).
	pub fn scope_local_decls(&mut self, scope: DefId) -> &ScopeLocalDecls {
		let node = DepNode::ScopeLocalDecls(scope);
		self.ensure_scope_local_decls(scope);
		self.record_dep(node);
		&self.scope_local_decls[&scope].value
	}

	/// Resolves a single `name` inside `scope` (checking local declarations,
	/// explicit `use` items, and glob `use` items), returning
	/// [`NameResolution::Cycle`] if a `use` cycle is encountered.
	pub fn resolve_in_scope(
		&mut self,
		scope: DefId,
		name: SymbolU32,
	) -> NameResolution {
		let node = DepNode::ResolveInScope(scope, name);
		if self.is_active(node) {
			return NameResolution::Cycle;
		}
		self.ensure_resolve_in_scope(scope, name);
		self.record_dep(node);
		self.resolved_names[&(scope, name)].value
	}

	/// Computes the span-free fingerprint of `def`'s signature/header AST.
	///
	/// Acts as an intra-file firewall: editing a function body, comments,
	/// whitespace, or an unrelated sibling in the same file hits early cutoff
	/// here so downstream signature checking stays Green.
	pub fn item_signature_fp(&mut self, def: DefId) -> Option<Fingerprint> {
		let node = DepNode::ItemSignatureFp(def);
		self.ensure_item_signature_fp(def);
		self.record_dep(node);
		self.item_signature_fps[&def].value
	}

	/// Computes the span-free fingerprint of `def`'s body expression/block
	/// AST, or `None` if `def` has no body.
	///
	/// Acts as an intra-file firewall: editing `func foo`'s body does not
	/// invalidate `item_body_fp(bar)` in the same file.
	pub fn item_body_fp(&mut self, def: DefId) -> Option<Fingerprint> {
		let node = DepNode::ItemBodyFp(def);
		self.ensure_item_body_fp(def);
		self.record_dep(node);
		self.item_body_fps[&def].value
	}

	/// Indexes all resolved inherent and trait impls declared in `package`.
	pub fn package_impls(&mut self, package: PackageId) -> &PackageImplIndex {
		let node = DepNode::PackageImpls(package);
		self.ensure_package_impls(package);
		self.record_dep(node);
		&self.package_impls[&package].value
	}

	/// Returns all impls declared in `package` for a single [`ImplBucketKey`].
	///
	/// Acts as a per-bucket firewall: adding an impl for an unrelated
	/// `(Trait, Target)` in `package` hits early cutoff here.
	pub fn package_impl_bucket(
		&mut self,
		package: PackageId,
		bucket: ImplBucketKey,
	) -> &[DefId] {
		let node = DepNode::PackageImplBucket(package, bucket);
		self.ensure_package_impl_bucket(package, bucket);
		self.record_dep(node);
		&self.package_impl_buckets[&(package, bucket)].value
	}

	/// Returns all impls matching `bucket` across `package` and its transitive
	/// manifest dependencies, sorted canonically.
	pub fn reachable_impl_bucket(
		&mut self,
		package: PackageId,
		bucket: ImplBucketKey,
	) -> &[DefId] {
		let node = DepNode::ReachableImplBucket(package, bucket);
		self.ensure_reachable_impl_bucket(package, bucket);
		self.record_dep(node);
		&self.reachable_impl_buckets[&(package, bucket)].value
	}

	/// Resolves the semantic signature of `def` into interned [`TypeId`]s.
	///
	/// Depends on `item_signature_fp(def)` (not raw `parse(file)`) plus only
	/// the names and type aliases referenced by this signature.
	pub fn signature(&mut self, def: DefId) -> &SignatureResult {
		let node = DepNode::Signature(def);
		self.ensure_signature(def);
		self.record_dep(node);
		&self.signatures[&def].value
	}

	/// Interns a monomorphized function instance `(def, args)`.
	pub fn intern_instance(
		&mut self,
		def: DefId,
		args: Box<[TypeId]>,
	) -> InstanceId {
		self.instances.intern(
			InstanceKey { def, args },
			&self.defs,
			&self.types,
		)
	}

	/// Type-checks the body of `def` (function, const, or global).
	///
	/// Depends ONLY on `item_body_fp(def)`, `signature(def)`, and the
	/// signatures/resolutions of items directly referenced by this body.
	pub fn check_body(&mut self, def: DefId) -> &CheckedBody {
		let node = DepNode::CheckBody(def);
		self.ensure_check_body(def);
		self.record_dep(node);
		&self.checked_bodies[&def].value
	}

	/// Lowers one monomorphized function instance to self-contained MIR.
	///
	/// Depends ONLY on `item_body_fp(def)`, `signature(def)`, and the
	/// signatures/resolutions of directly referenced items — NEVER on callee
	/// bodies or global `FunctionId` assignment.
	pub fn lower_function(&mut self, instance: InstanceId) -> &LoweredFunction {
		let node = DepNode::LowerFunction(instance);
		self.ensure_lower_function(instance);
		self.record_dep(node);
		&self.lowered_functions[&instance].value
	}

	fn ensure_lower_function(&mut self, instance: InstanceId) -> Revision {
		if let Some(memo) = self.lowered_functions.get(&instance) {
			if memo.verified_at == self.revision {
				return memo.changed_at;
			}
			let verified_at = memo.verified_at;
			let deps: Vec<(DepNode, Fingerprint)> = memo.deps.to_vec();
			if self.deps_are_green(&deps, verified_at) {
				let memo = self.lowered_functions.get_mut(&instance).unwrap();
				memo.verified_at = self.revision;
				memo.last_used_gen = self.cache_generation;
				return memo.changed_at;
			}
		}

		let node = DepNode::LowerFunction(instance);
		self.push_active(node);
		self.stats.lower_function_runs += 1;

		let def = self.instances.key(instance).def;
		self.ensure_item_body_fp(def);
		self.record_dep(DepNode::ItemBodyFp(def));
		self.ensure_signature(def);
		self.record_dep(DepNode::Signature(def));

		let lowered = self.compute_lower_function(instance);

		let new_fp = {
			let ctx = self.hashing_context();
			lowered.fingerprint(&self.instances, &ctx)
		};
		let deps = self.pop_active(node);

		let changed_at = match self.lowered_functions.get(&instance) {
			Some(old) if old.fingerprint == new_fp => {
				self.stats.early_cutoffs += 1;
				old.changed_at
			}
			_ => self.revision,
		};

		self.lowered_functions.insert(
			instance,
			Memo {
				value: lowered,
				fingerprint: new_fp,
				verified_at: self.revision,
				changed_at,
				deps,
				last_used_gen: self.cache_generation,
			},
		);
		changed_at
	}

	// --- Red-green verification & dependency tracking ---

	fn dep_fingerprint(&self, dep: DepNode) -> Fingerprint {
		match dep {
			DepNode::FileText(file) => self
				.file_texts
				.get(&file)
				.map_or(Fingerprint::ZERO, |slot| slot.fingerprint),
			DepNode::FilePresence(file) => {
				if self.file_texts.contains_key(&file) {
					Fingerprint(1, 0)
				} else {
					Fingerprint(0, 0)
				}
			}
			DepNode::PackageEntry(pkg) => self
				.package_entries
				.get(&pkg)
				.map_or(Fingerprint::ZERO, |slot| slot.fingerprint),
			DepNode::PackageDeps(pkg) => self
				.package_deps
				.get(&pkg)
				.map_or(Fingerprint::ZERO, |slot| slot.fingerprint),
			DepNode::Parse(file) => self.parsed[&file].fingerprint,
			DepNode::FileDecls(file, root) => {
				self.file_decls[&(file, root)].fingerprint
			}
			DepNode::FilePublicDecls(file, root) => {
				self.file_public_decls[&(file, root)].fingerprint
			}
			DepNode::PackageModuleTree(pkg) => {
				self.package_module_trees[&pkg].fingerprint
			}
			DepNode::ScopeLocalDecls(scope) => {
				self.scope_local_decls[&scope].fingerprint
			}
			DepNode::ResolveInScope(scope, name) => {
				self.resolved_names[&(scope, name)].fingerprint
			}
			DepNode::ItemSignatureFp(def) => {
				self.item_signature_fps[&def].fingerprint
			}
			DepNode::ItemBodyFp(def) => self.item_body_fps[&def].fingerprint,
			DepNode::PackageImpls(pkg) => self.package_impls[&pkg].fingerprint,
			DepNode::PackageImplBucket(pkg, bucket) => {
				self.package_impl_buckets[&(pkg, bucket)].fingerprint
			}
			DepNode::ReachableImplBucket(pkg, bucket) => {
				self.reachable_impl_buckets[&(pkg, bucket)].fingerprint
			}
			DepNode::Signature(def) => self.signatures[&def].fingerprint,
			DepNode::CheckBody(def) => self.checked_bodies[&def].fingerprint,
			DepNode::LowerFunction(inst) => {
				self.lowered_functions[&inst].fingerprint
			}
		}
	}

	fn record_dep(&mut self, dep: DepNode) {
		if self.active.is_empty() {
			return;
		}
		let fp = self.dep_fingerprint(dep);
		if let Some(frame) = self.active.last_mut()
			&& !frame.deps.iter().any(|&(d, _)| d == dep)
		{
			frame.deps.push((dep, fp));
		}
	}

	fn is_active(&self, node: DepNode) -> bool {
		self.active.iter().any(|frame| frame.node == node)
	}

	fn push_active(&mut self, node: DepNode) {
		assert!(
			!self.is_active(node),
			"query cycle detected involving {node:?}"
		);
		self.active.push(ActiveFrame {
			node,
			deps: Vec::new(),
		});
	}

	fn pop_active(
		&mut self,
		expected: DepNode,
	) -> Box<[(DepNode, Fingerprint)]> {
		let frame = self
			.active
			.pop()
			.expect("active query frame stack underflow");
		debug_assert_eq!(frame.node, expected);
		frame.deps.into_boxed_slice()
	}

	/// Ensures `dep` is verified at `self.revision` and returns
	/// `(changed_at, current_fingerprint)`.
	fn verify_dep(&mut self, dep: DepNode) -> (Revision, Fingerprint) {
		let changed_at = match dep {
			DepNode::FileText(file) => self
				.file_texts
				.get(&file)
				.map_or(self.revision, |slot| slot.changed_at),
			DepNode::FilePresence(file) => self
				.file_presence_changed_at
				.get(&file)
				.copied()
				.unwrap_or(Revision::INITIAL),
			DepNode::PackageEntry(pkg) => self
				.package_entries
				.get(&pkg)
				.map_or(self.revision, |slot| slot.changed_at),
			DepNode::PackageDeps(pkg) => self
				.package_deps
				.get(&pkg)
				.map_or(Revision::INITIAL, |slot| slot.changed_at),
			DepNode::Parse(file) => self.ensure_parse(file),
			DepNode::FileDecls(file, root) => {
				self.ensure_file_decls(file, root)
			}
			DepNode::FilePublicDecls(file, root) => {
				self.ensure_file_public_decls(file, root)
			}
			DepNode::PackageModuleTree(pkg) => {
				self.ensure_package_module_tree(pkg)
			}
			DepNode::ScopeLocalDecls(scope) => {
				self.ensure_scope_local_decls(scope)
			}
			DepNode::ResolveInScope(scope, name) => {
				self.ensure_resolve_in_scope(scope, name)
			}
			DepNode::ItemSignatureFp(def) => self.ensure_item_signature_fp(def),
			DepNode::ItemBodyFp(def) => self.ensure_item_body_fp(def),
			DepNode::PackageImpls(pkg) => self.ensure_package_impls(pkg),
			DepNode::PackageImplBucket(pkg, bucket) => {
				self.ensure_package_impl_bucket(pkg, bucket)
			}
			DepNode::ReachableImplBucket(pkg, bucket) => {
				self.ensure_reachable_impl_bucket(pkg, bucket)
			}
			DepNode::Signature(def) => self.ensure_signature(def),
			DepNode::CheckBody(def) => self.ensure_check_body(def),
			DepNode::LowerFunction(inst) => self.ensure_lower_function(inst),
		};
		(changed_at, self.dep_fingerprint(dep))
	}

	/// Returns `true` if every dependency is still valid (Green).
	///
	/// For in-memory memos (`verified_at >= INITIAL`), checks `dep_changed_at
	/// <= verified_at`. For disk-loaded memos (`verified_at ==
	/// DISK_UNVERIFIED`), verifies each dependency's current [`Fingerprint`]
	/// against the fingerprint recorded when the cache was written.
	fn deps_are_green(
		&mut self,
		deps: &[(DepNode, Fingerprint)],
		verified_at: Revision,
	) -> bool {
		let from_disk = verified_at == Revision::DISK_UNVERIFIED;
		for &(dep, saved_fp) in deps {
			let (dep_changed_at, current_fp) = self.verify_dep(dep);
			if from_disk {
				if current_fp != saved_fp {
					return false;
				}
			} else if dep_changed_at > verified_at {
				return false;
			}
		}
		true
	}

	fn ensure_parse(&mut self, file: FileId) -> Revision {
		if let Some(memo) = self.parsed.get(&file) {
			if memo.verified_at == self.revision {
				return memo.changed_at;
			}
			let verified_at = memo.verified_at;
			let deps: Vec<(DepNode, Fingerprint)> = memo.deps.to_vec();
			if self.deps_are_green(&deps, verified_at) {
				let memo = self.parsed.get_mut(&file).unwrap();
				memo.verified_at = self.revision;
				memo.last_used_gen = self.cache_generation;
				return memo.changed_at;
			}
		}

		let node = DepNode::Parse(file);
		self.push_active(node);
		self.stats.parse_runs += 1;

		self.record_dep(DepNode::FileText(file));
		let (source_fp, parsed) = {
			let slot = self
				.file_texts
				.get(&file)
				.expect("parse queried before set_file_text");
			let fp = slot.fingerprint;
			let parsed =
				Parser::parse_source(slot.value.as_str(), &mut self.strings);
			(fp, parsed)
		};

		let deps = self.pop_active(node);
		let old_memo = self.parsed.get(&file);
		let changed_at = match old_memo {
			Some(old) if old.fingerprint == source_fp => {
				self.stats.early_cutoffs += 1;
				old.changed_at
			}
			_ => self.revision,
		};

		self.parsed.insert(
			file,
			Memo {
				value: parsed,
				fingerprint: source_fp,
				verified_at: self.revision,
				changed_at,
				deps,
				last_used_gen: self.cache_generation,
			},
		);
		changed_at
	}

	fn ensure_file_decls(
		&mut self,
		file: FileId,
		file_root: DefId,
	) -> Revision {
		let key = (file, file_root);
		if let Some(memo) = self.file_decls.get(&key) {
			if memo.verified_at == self.revision {
				return memo.changed_at;
			}
			let verified_at = memo.verified_at;
			let deps: Vec<(DepNode, Fingerprint)> = memo.deps.to_vec();
			if self.deps_are_green(&deps, verified_at) {
				let memo = self.file_decls.get_mut(&key).unwrap();
				memo.verified_at = self.revision;
				memo.last_used_gen = self.cache_generation;
				return memo.changed_at;
			}
		}

		let node = DepNode::FileDecls(file, file_root);
		self.push_active(node);
		self.stats.file_decls_runs += 1;

		// Record `FileText(file)` directly (not `Parse(file)`): `Parse` is a
		// pure function of `FileText`, so disk-loaded `FileDecls` can verify
		// against `FileText`'s fingerprint without re-parsing the file!
		self.ensure_parse(file);
		self.record_dep(DepNode::FileText(file));

		let (decls, ast_map) = {
			let parsed = &self.parsed[&file].value;
			let source = self.file_texts[&file].value.as_str();
			extract_file_decls(
				file_root,
				&parsed.ast,
				source,
				&self.packages,
				&mut self.strings,
				&mut self.defs,
			)
		};

		let new_fp = {
			let ctx = self.hashing_context();
			fingerprint_of(&decls, &ctx)
		};
		let deps = self.pop_active(node);

		let changed_at = match self.file_decls.get(&key) {
			Some(old) if old.fingerprint == new_fp => {
				self.stats.early_cutoffs += 1;
				old.changed_at
			}
			_ => self.revision,
		};

		// Always store the fresh `(decls, Some(ast_map))` so `AstIdMap` stays
		// in sync with the latest `Parsed`, even when `changed_at` was
		// preserved via early cutoff.
		self.file_decls.insert(
			key,
			Memo {
				value: (decls, Some(ast_map)),
				fingerprint: new_fp,
				verified_at: self.revision,
				changed_at,
				deps,
				last_used_gen: self.cache_generation,
			},
		);
		changed_at
	}

	fn ensure_file_public_decls(
		&mut self,
		file: FileId,
		file_root: DefId,
	) -> Revision {
		let key = (file, file_root);
		if let Some(memo) = self.file_public_decls.get(&key) {
			if memo.verified_at == self.revision {
				return memo.changed_at;
			}
			let verified_at = memo.verified_at;
			let deps: Vec<(DepNode, Fingerprint)> = memo.deps.to_vec();
			if self.deps_are_green(&deps, verified_at) {
				let memo = self.file_public_decls.get_mut(&key).unwrap();
				memo.verified_at = self.revision;
				memo.last_used_gen = self.cache_generation;
				return memo.changed_at;
			}
		}

		let node = DepNode::FilePublicDecls(file, file_root);
		self.push_active(node);
		self.stats.file_public_decls_runs += 1;

		self.ensure_file_decls(file, file_root);
		self.record_dep(DepNode::FileDecls(file, file_root));

		let public_decls: Box<[DefId]> = self.file_decls[&key]
			.value
			.0
			.decls
			.iter()
			.filter(|d| d.is_pub)
			.map(|d| d.id)
			.collect();

		let new_fp = {
			let ctx = self.hashing_context();
			fingerprint_of(&public_decls, &ctx)
		};
		let deps = self.pop_active(node);

		let changed_at = match self.file_public_decls.get(&key) {
			Some(old) if old.fingerprint == new_fp => {
				self.stats.early_cutoffs += 1;
				old.changed_at
			}
			_ => self.revision,
		};

		self.file_public_decls.insert(
			key,
			Memo {
				value: public_decls,
				fingerprint: new_fp,
				verified_at: self.revision,
				changed_at,
				deps,
				last_used_gen: self.cache_generation,
			},
		);
		changed_at
	}

	fn ensure_package_module_tree(&mut self, package: PackageId) -> Revision {
		if let Some(memo) = self.package_module_trees.get(&package) {
			if memo.verified_at == self.revision {
				return memo.changed_at;
			}
			let verified_at = memo.verified_at;
			let deps: Vec<(DepNode, Fingerprint)> = memo.deps.to_vec();
			if self.deps_are_green(&deps, verified_at) {
				let memo = self.package_module_trees.get_mut(&package).unwrap();
				memo.verified_at = self.revision;
				memo.last_used_gen = self.cache_generation;
				return memo.changed_at;
			}
		}

		let node = DepNode::PackageModuleTree(package);
		self.push_active(node);
		self.stats.package_module_tree_runs += 1;

		self.record_dep(DepNode::PackageEntry(package));
		let root_file = self
			.package_entries
			.get(&package)
			.map(|slot| slot.value)
			.expect("package_module_tree queried before set_package_entry");
		let root_module = self.intern_package_root(package);
		let root_dir = self.files.path(root_file).parent();

		let mut modules = Vec::new();
		let mut errors = Vec::new();
		let mut queue = vec![(root_module, root_file, None, root_dir)];
		let mut visited_files = FxHashMap::default();

		while let Some((module_def, file, parent, owned_dir)) = queue.pop() {
			if visited_files.insert(file, module_def).is_some() {
				continue;
			}
			modules.push(FileModule {
				module_def,
				file,
				parent,
			});

			// Query this file's `FileDecls` (automatically records dep on
			// `FileDecls(file, module_def)`).
			self.ensure_file_decls(file, module_def);
			self.record_dep(DepNode::FileDecls(file, module_def));
			let external_mods: Vec<ExternalModDecl> = self.file_decls
				[&(file, module_def)]
				.value
				.0
				.external_mods
				.to_vec();

			for ext in external_mods {
				if ext.parent != module_def {
					errors.push(ModuleTreeError::NestedModuleDeclaration {
						decl: ext.id,
						in_file: file,
					});
					continue;
				}

				let name_str = self
					.strings
					.resolve(ext.name)
					.expect("external mod name must resolve")
					.to_string();
				let file_path = owned_dir
					.join(&RelativePath::new(format!("{name_str}.wx")));
				let dir_path = owned_dir
					.join(&RelativePath::new(format!("{name_str}/mod.wx")));

				let is_core =
					matches!(self.packages.key(package), PackageKey::Core);
				let file_candidate = self.files.intern(if is_core {
					FileKey::Core(file_path)
				} else {
					FileKey::Local(file_path)
				});
				let dir_candidate = self.files.intern(if is_core {
					FileKey::Core(dir_path)
				} else {
					FileKey::Local(dir_path)
				});

				let has_file = self.file_exists(file_candidate);
				let has_dir = self.file_exists(dir_candidate);

				match (has_file, has_dir) {
					(true, true) => {
						errors.push(ModuleTreeError::AmbiguousModuleFile {
							decl: ext.id,
							in_file: file,
							file_candidate,
							dir_candidate,
						});
					}
					(false, false) => {
						errors.push(ModuleTreeError::FileNotFound {
							decl: ext.id,
							in_file: file,
							expected: file_candidate,
						});
					}
					(true, false) => {
						let child_dir =
							owned_dir.join(&RelativePath::new(name_str));
						queue.push((
							ext.id,
							file_candidate,
							Some(module_def),
							child_dir,
						));
					}
					(false, true) => {
						let child_dir =
							owned_dir.join(&RelativePath::new(name_str));
						queue.push((
							ext.id,
							dir_candidate,
							Some(module_def),
							child_dir,
						));
					}
				}
			}
		}

		let defs = &self.defs;
		modules.sort_unstable_by_key(|m| defs.fingerprint(m.module_def));
		errors.sort_unstable_by_key(|e| match *e {
			ModuleTreeError::NestedModuleDeclaration { decl, .. } => {
				(0u8, defs.fingerprint(decl))
			}
			ModuleTreeError::FileNotFound { decl, .. } => {
				(1u8, defs.fingerprint(decl))
			}
			ModuleTreeError::AmbiguousModuleFile { decl, .. } => {
				(2u8, defs.fingerprint(decl))
			}
		});

		let tree = PackageModuleTree {
			package,
			root_module,
			root_file,
			modules: modules.into_boxed_slice(),
			errors: errors.into_boxed_slice(),
		};

		let new_fp = {
			let ctx = self.hashing_context();
			fingerprint_of(&tree, &ctx)
		};
		let deps = self.pop_active(node);

		let changed_at = match self.package_module_trees.get(&package) {
			Some(old) if old.fingerprint == new_fp => {
				self.stats.early_cutoffs += 1;
				old.changed_at
			}
			_ => self.revision,
		};

		self.package_module_trees.insert(
			package,
			Memo {
				value: tree,
				fingerprint: new_fp,
				verified_at: self.revision,
				changed_at,
				deps,
				last_used_gen: self.cache_generation,
			},
		);
		changed_at
	}

	/// Walks `DefParent` up to find the owning [`PackageId`] of `def`.
	pub(super) fn package_of(&self, mut def: DefId) -> PackageId {
		loop {
			match self.defs.key(def).parent {
				DefParent::Package(pkg) => return pkg,
				DefParent::Def(parent) => def = parent,
			}
		}
	}

	/// Finds the backing `(FileId, file_root_module_def)` of `scope` (either
	/// `scope` itself if it is a file-backed module, or its nearest file-backed
	/// ancestor module for inline modules, enums, and import blocks).
	pub(super) fn backing_file_of(
		&mut self,
		scope: DefId,
	) -> Option<(FileId, DefId)> {
		let pkg = self.package_of(scope);
		self.ensure_package_module_tree(pkg);
		self.record_dep(DepNode::PackageModuleTree(pkg));

		let mut current = scope;
		loop {
			if let Some(file) =
				self.package_module_trees[&pkg].value.file_of(current)
			{
				return Some((file, current));
			}
			match self.defs.key(current).parent {
				DefParent::Def(parent) => current = parent,
				DefParent::Package(_) => return None,
			}
		}
	}

	fn ensure_scope_local_decls(&mut self, scope: DefId) -> Revision {
		if let Some(memo) = self.scope_local_decls.get(&scope) {
			if memo.verified_at == self.revision {
				return memo.changed_at;
			}
			let verified_at = memo.verified_at;
			let deps: Vec<(DepNode, Fingerprint)> = memo.deps.to_vec();
			if self.deps_are_green(&deps, verified_at) {
				let memo = self.scope_local_decls.get_mut(&scope).unwrap();
				memo.verified_at = self.revision;
				memo.last_used_gen = self.cache_generation;
				return memo.changed_at;
			}
		}

		let node = DepNode::ScopeLocalDecls(scope);
		self.push_active(node);
		self.stats.scope_local_decls_runs += 1;

		let local = if let Some((file, file_root)) = self.backing_file_of(scope)
		{
			self.ensure_file_decls(file, file_root);
			self.record_dep(DepNode::FileDecls(file, file_root));

			let file_decls = &self.file_decls[&(file, file_root)].value.0;
			let mut named: Vec<LocalBinding> = file_decls
				.decls
				.iter()
				.filter_map(|entry| {
					let key = self.defs.key(entry.id);
					if key.parent != DefParent::Def(scope) {
						return None;
					}
					let DefNameKey::Named(name) = key.name else {
						return None;
					};
					Some(LocalBinding {
						name,
						id: entry.id,
						is_pub: entry.is_pub,
					})
				})
				.collect();
			named.sort_unstable_by(|a, b| {
				self.strings
					.resolve(a.name)
					.cmp(&self.strings.resolve(b.name))
					.then_with(|| {
						self.defs
							.fingerprint(a.id)
							.cmp(&self.defs.fingerprint(b.id))
					})
			});

			let uses: Box<[UseDecl]> = file_decls
				.uses
				.iter()
				.filter(|u| u.scope == scope)
				.cloned()
				.collect();

			let package_instances = file_decls
				.package_instances
				.iter()
				.filter(|p| self.defs.key(p.id).parent == DefParent::Def(scope))
				.copied()
				.collect();

			ScopeLocalDecls {
				named: named.into_boxed_slice(),
				uses,
				package_instances,
			}
		} else {
			ScopeLocalDecls {
				named: Box::new([]),
				uses: Box::new([]),
				package_instances: Box::new([]),
			}
		};

		let new_fp = {
			let ctx = self.hashing_context();
			fingerprint_of(&local, &ctx)
		};
		let deps = self.pop_active(node);

		let changed_at = match self.scope_local_decls.get(&scope) {
			Some(old) if old.fingerprint == new_fp => {
				self.stats.early_cutoffs += 1;
				old.changed_at
			}
			_ => self.revision,
		};

		self.scope_local_decls.insert(
			scope,
			Memo {
				value: local,
				fingerprint: new_fp,
				verified_at: self.revision,
				changed_at,
				deps,
				last_used_gen: self.cache_generation,
			},
		);
		changed_at
	}

	fn ensure_resolve_in_scope(
		&mut self,
		scope: DefId,
		name: SymbolU32,
	) -> Revision {
		let key = (scope, name);
		if let Some(memo) = self.resolved_names.get(&key) {
			if memo.verified_at == self.revision {
				return memo.changed_at;
			}
			let verified_at = memo.verified_at;
			let deps: Vec<(DepNode, Fingerprint)> = memo.deps.to_vec();
			if self.deps_are_green(&deps, verified_at) {
				let memo = self.resolved_names.get_mut(&key).unwrap();
				memo.verified_at = self.revision;
				memo.last_used_gen = self.cache_generation;
				return memo.changed_at;
			}
		}

		let node = DepNode::ResolveInScope(scope, name);
		self.push_active(node);
		self.stats.resolve_in_scope_runs += 1;

		let result = self.compute_resolve_in_scope(scope, name);

		let new_fp = {
			let ctx = self.hashing_context();
			fingerprint_of(&result, &ctx)
		};
		let deps = self.pop_active(node);

		let changed_at = match self.resolved_names.get(&key) {
			Some(old) if old.fingerprint == new_fp => {
				self.stats.early_cutoffs += 1;
				old.changed_at
			}
			_ => self.revision,
		};

		self.resolved_names.insert(
			key,
			Memo {
				value: result,
				fingerprint: new_fp,
				verified_at: self.revision,
				changed_at,
				deps,
				last_used_gen: self.cache_generation,
			},
		);
		changed_at
	}

	fn compute_resolve_in_scope(
		&mut self,
		scope: DefId,
		name: SymbolU32,
	) -> NameResolution {
		self.ensure_scope_local_decls(scope);
		self.record_dep(DepNode::ScopeLocalDecls(scope));

		// 1. Direct local declarations in `scope`.
		let mut local_match: Option<LocalBinding> = None;
		for &binding in &self.scope_local_decls[&scope].value.named {
			if binding.name == name {
				if local_match.is_some() {
					return NameResolution::Ambiguous;
				}
				local_match = Some(binding);
			}
		}
		if let Some(binding) = local_match {
			return NameResolution::Found {
				def: binding.id,
				is_pub: binding.is_pub,
			};
		}

		// Snapshot this scope's `use` items so we can call downstream queries.
		let uses: Vec<UseDecl> =
			self.scope_local_decls[&scope].value.uses.to_vec();

		// 2. Explicit named `use` items (`use path::foo;` / `use path::foo as bar;`).
		let mut explicit_match: Option<(DefId, bool)> = None;
		for use_decl in &uses {
			let UseTarget::Name { alias } = use_decl.target else {
				continue;
			};
			let Some(&last_seg) = use_decl.path.last() else {
				continue;
			};
			let bound_name = alias.unwrap_or(last_seg);
			if bound_name != name {
				continue;
			}
			match self.resolve_use_path(scope, &use_decl.path) {
				NameResolution::Found { def, is_pub } => {
					let effective_pub = use_decl.is_pub && is_pub;
					match explicit_match {
						None => explicit_match = Some((def, effective_pub)),
						Some((prev, prev_pub)) if prev == def => {
							explicit_match =
								Some((prev, prev_pub || effective_pub));
						}
						Some(_) => return NameResolution::Ambiguous,
					}
				}
				NameResolution::Cycle => return NameResolution::Cycle,
				NameResolution::Ambiguous => return NameResolution::Ambiguous,
				NameResolution::NotFound => {}
			}
		}
		if let Some((def, is_pub)) = explicit_match {
			return NameResolution::Found { def, is_pub };
		}

		// 3. Glob `use` items (`use path::*;`).
		let mut glob_match: Option<(DefId, bool)> = None;
		for use_decl in &uses {
			if !matches!(use_decl.target, UseTarget::Glob) {
				continue;
			}
			let target_res = self.resolve_use_path(scope, &use_decl.path);
			let target_scope = match target_res {
				NameResolution::Found { def, .. } => {
					match self.follow_namespace_def(def) {
						Some(ns) => ns,
						None => continue,
					}
				}
				NameResolution::Cycle => return NameResolution::Cycle,
				NameResolution::Ambiguous | NameResolution::NotFound => {
					continue;
				}
			};

			match self.resolve_in_scope(target_scope, name) {
				NameResolution::Found { def, is_pub } => {
					if !is_pub && target_scope != scope {
						continue;
					}
					let effective_pub = use_decl.is_pub && is_pub;
					match glob_match {
						None => glob_match = Some((def, effective_pub)),
						Some((prev, prev_pub)) if prev == def => {
							glob_match =
								Some((prev, prev_pub || effective_pub));
						}
						Some(_) => return NameResolution::Ambiguous,
					}
				}
				NameResolution::Cycle => return NameResolution::Cycle,
				NameResolution::Ambiguous => return NameResolution::Ambiguous,
				NameResolution::NotFound => {}
			}
		}

		if let Some((def, is_pub)) = glob_match {
			return NameResolution::Found { def, is_pub };
		}

		// 4. Implicit `core` prelude fallback for lexical namespaces in
		// non-core packages (never for member containers like `impl`, `trait`,
		// or `enum`).
		if matches!(
			self.defs.key(scope).kind,
			DefKind::Module | DefKind::ImportBlock
		) {
			let owner_pkg = self.package_of(scope);
			if !matches!(self.packages.key(owner_pkg), PackageKey::Core)
				&& let Some(core_pkg) = self.packages.get(&PackageKey::Core)
			{
				let core_root = self.intern_package_root(core_pkg);
				if let NameResolution::Found { def, is_pub: true } =
					self.resolve_in_scope(core_root, name)
				{
					// Prelude bindings are visible in this scope, not re-exported.
					return NameResolution::Found { def, is_pub: false };
				}
			}
		}

		NameResolution::NotFound
	}

	/// Resolves a multi-segment `use` path starting from `scope`.
	pub(super) fn resolve_use_path(
		&mut self,
		scope: DefId,
		segments: &[SymbolU32],
	) -> NameResolution {
		let Some((&first, rest)) = segments.split_first() else {
			return NameResolution::NotFound;
		};

		let mut current = if first == Keyword::Package.symbol() {
			let pkg = self.package_of(scope);
			let root = self.intern_package_root(pkg);
			NameResolution::Found {
				def: root,
				is_pub: true,
			}
		} else if first == Keyword::Super.symbol() {
			match self.defs.key(scope).parent {
				DefParent::Def(parent) => NameResolution::Found {
					def: parent,
					is_pub: true,
				},
				DefParent::Package(_) => return NameResolution::NotFound,
			}
		} else {
			self.resolve_in_scope(scope, first)
		};

		for &seg in rest {
			let def = match current {
				NameResolution::Found { def, .. } => def,
				other => return other,
			};
			let Some(ns) = self.follow_namespace_def(def) else {
				return NameResolution::NotFound;
			};
			current = self.resolve_in_scope(ns, seg);
		}
		current
	}

	/// Converts a resolved `DefId` into the namespace `DefId` that can be
	/// traversed through `::` (a module, enum, import block, or the target
	/// package's root module for a `package "key" as alias` instance).
	fn follow_namespace_def(&mut self, def: DefId) -> Option<DefId> {
		let key = self.defs.key(def);
		match key.kind {
			DefKind::Module | DefKind::Enum | DefKind::ImportBlock => Some(def),
			DefKind::PackageInstance => {
				let DefParent::Def(owner_scope) = key.parent else {
					return None;
				};
				self.ensure_scope_local_decls(owner_scope);
				self.record_dep(DepNode::ScopeLocalDecls(owner_scope));
				let dep_key = self.scope_local_decls[&owner_scope]
					.value
					.package_instance_key(def)?;

				let owner_pkg = self.package_of(owner_scope);
				self.record_dep(DepNode::PackageDeps(owner_pkg));
				let target_pkg = self
					.package_deps
					.get(&owner_pkg)?
					.value
					.iter()
					.find(|&&(k, _)| k == dep_key)
					.map(|&(_, pkg)| pkg)?;
				Some(self.intern_package_root(target_pkg))
			}
			_ => None,
		}
	}

	/// Ensures `AstIdMap` is populated for `(file, file_root)`, lazily
	/// hydrating it from `parse(file)` if `file_decls` was loaded from disk.
	pub(super) fn ensure_ast_id_map(&mut self, file: FileId, file_root: DefId) {
		self.ensure_parse(file);
		self.ensure_file_decls(file, file_root);
		if self.file_decls[&(file, file_root)].value.1.is_none() {
			let (_, ast_map) = {
				let parsed = &self.parsed[&file].value;
				let source = self.file_texts[&file].value.as_str();
				extract_file_decls(
					file_root,
					&parsed.ast,
					source,
					&self.packages,
					&mut self.strings,
					&mut self.defs,
				)
			};
			self.file_decls.get_mut(&(file, file_root)).unwrap().value.1 =
				Some(ast_map);
		}
	}

	fn ensure_item_signature_fp(&mut self, def: DefId) -> Revision {
		if let Some(memo) = self.item_signature_fps.get(&def) {
			if memo.verified_at == self.revision {
				return memo.changed_at;
			}
			let verified_at = memo.verified_at;
			let deps: Vec<(DepNode, Fingerprint)> = memo.deps.to_vec();
			if self.deps_are_green(&deps, verified_at) {
				let memo = self.item_signature_fps.get_mut(&def).unwrap();
				memo.verified_at = self.revision;
				memo.last_used_gen = self.cache_generation;
				return memo.changed_at;
			}
		}

		let node = DepNode::ItemSignatureFp(def);
		self.push_active(node);
		self.stats.item_signature_fp_runs += 1;

		let sig_fp = if let Some((file, file_root)) = self.backing_file_of(def)
		{
			self.ensure_ast_id_map(file, file_root);
			self.record_dep(DepNode::FileText(file));
			self.record_dep(DepNode::FileDecls(file, file_root));

			let loc = self.file_decls[&(file, file_root)]
				.value
				.1
				.as_ref()
				.and_then(|map| map.get(def));
			loc.map(|loc| {
				let ast = &self.parsed[&file].value.ast;
				let source = self.file_texts[&file].value.as_str();
				hash_item_signature(loc, ast, source, &self.strings)
			})
		} else {
			None
		};

		let new_fp = {
			let ctx = self.hashing_context();
			fingerprint_of(&sig_fp, &ctx)
		};
		let deps = self.pop_active(node);

		let changed_at = match self.item_signature_fps.get(&def) {
			Some(old) if old.fingerprint == new_fp => {
				self.stats.early_cutoffs += 1;
				old.changed_at
			}
			_ => self.revision,
		};

		self.item_signature_fps.insert(
			def,
			Memo {
				value: sig_fp,
				fingerprint: new_fp,
				verified_at: self.revision,
				changed_at,
				deps,
				last_used_gen: self.cache_generation,
			},
		);
		changed_at
	}

	fn ensure_item_body_fp(&mut self, def: DefId) -> Revision {
		if let Some(memo) = self.item_body_fps.get(&def) {
			if memo.verified_at == self.revision {
				return memo.changed_at;
			}
			let verified_at = memo.verified_at;
			let deps: Vec<(DepNode, Fingerprint)> = memo.deps.to_vec();
			if self.deps_are_green(&deps, verified_at) {
				let memo = self.item_body_fps.get_mut(&def).unwrap();
				memo.verified_at = self.revision;
				memo.last_used_gen = self.cache_generation;
				return memo.changed_at;
			}
		}

		let node = DepNode::ItemBodyFp(def);
		self.push_active(node);
		self.stats.item_body_fp_runs += 1;

		let body_fp = if let Some((file, file_root)) = self.backing_file_of(def)
		{
			self.ensure_ast_id_map(file, file_root);
			self.record_dep(DepNode::FileText(file));
			self.record_dep(DepNode::FileDecls(file, file_root));

			let loc = self.file_decls[&(file, file_root)]
				.value
				.1
				.as_ref()
				.and_then(|map| map.get(def));
			loc.and_then(|loc| {
				let ast = &self.parsed[&file].value.ast;
				let source = self.file_texts[&file].value.as_str();
				hash_item_body(loc, ast, source, &self.strings)
			})
		} else {
			None
		};

		let new_fp = {
			let ctx = self.hashing_context();
			fingerprint_of(&body_fp, &ctx)
		};
		let deps = self.pop_active(node);

		let changed_at = match self.item_body_fps.get(&def) {
			Some(old) if old.fingerprint == new_fp => {
				self.stats.early_cutoffs += 1;
				old.changed_at
			}
			_ => self.revision,
		};

		self.item_body_fps.insert(
			def,
			Memo {
				value: body_fp,
				fingerprint: new_fp,
				verified_at: self.revision,
				changed_at,
				deps,
				last_used_gen: self.cache_generation,
			},
		);
		changed_at
	}

	fn ensure_package_impls(&mut self, package: PackageId) -> Revision {
		if let Some(memo) = self.package_impls.get(&package) {
			if memo.verified_at == self.revision {
				return memo.changed_at;
			}
			let verified_at = memo.verified_at;
			let deps: Vec<(DepNode, Fingerprint)> = memo.deps.to_vec();
			if self.deps_are_green(&deps, verified_at) {
				let memo = self.package_impls.get_mut(&package).unwrap();
				memo.verified_at = self.revision;
				memo.last_used_gen = self.cache_generation;
				return memo.changed_at;
			}
		}

		let node = DepNode::PackageImpls(package);
		self.push_active(node);
		self.stats.package_impls_runs += 1;

		self.ensure_package_module_tree(package);
		self.record_dep(DepNode::PackageModuleTree(package));
		let modules: Vec<FileModule> =
			self.package_module_trees[&package].value.modules.to_vec();

		let mut entries = Vec::new();
		for module in modules {
			self.ensure_file_decls(module.file, module.module_def);
			self.record_dep(DepNode::FileDecls(module.file, module.module_def));

			let impls: Vec<ImplHeader> = self.file_decls
				[&(module.file, module.module_def)]
				.value
				.0
				.impls
				.to_vec();

			for header in impls {
				let NameResolution::Found { def: target, .. } =
					self.resolve_use_path(header.scope, &header.target_path)
				else {
					continue;
				};
				let bucket = match header.trait_path {
					None => ImplBucketKey::Inherent { target },
					Some(trait_path) => {
						let NameResolution::Found { def: trait_def, .. } =
							self.resolve_use_path(header.scope, &trait_path)
						else {
							continue;
						};
						ImplBucketKey::Trait { trait_def, target }
					}
				};
				entries.push(IndexedImpl {
					bucket,
					impl_def: header.id,
				});
			}
		}

		let ctx = self.hashing_context();
		entries.sort_unstable_by_key(|e| {
			(
				fingerprint_of(&e.bucket, &ctx),
				self.defs.fingerprint(e.impl_def),
			)
		});

		let index = PackageImplIndex {
			entries: entries.into_boxed_slice(),
		};
		let new_fp = {
			let ctx = self.hashing_context();
			fingerprint_of(&index, &ctx)
		};
		let deps = self.pop_active(node);

		let changed_at = match self.package_impls.get(&package) {
			Some(old) if old.fingerprint == new_fp => {
				self.stats.early_cutoffs += 1;
				old.changed_at
			}
			_ => self.revision,
		};

		self.package_impls.insert(
			package,
			Memo {
				value: index,
				fingerprint: new_fp,
				verified_at: self.revision,
				changed_at,
				deps,
				last_used_gen: self.cache_generation,
			},
		);
		changed_at
	}

	fn ensure_package_impl_bucket(
		&mut self,
		package: PackageId,
		bucket: ImplBucketKey,
	) -> Revision {
		let key = (package, bucket);
		if let Some(memo) = self.package_impl_buckets.get(&key) {
			if memo.verified_at == self.revision {
				return memo.changed_at;
			}
			let verified_at = memo.verified_at;
			let deps: Vec<(DepNode, Fingerprint)> = memo.deps.to_vec();
			if self.deps_are_green(&deps, verified_at) {
				let memo = self.package_impl_buckets.get_mut(&key).unwrap();
				memo.verified_at = self.revision;
				memo.last_used_gen = self.cache_generation;
				return memo.changed_at;
			}
		}

		let node = DepNode::PackageImplBucket(package, bucket);
		self.push_active(node);
		self.stats.package_impl_bucket_runs += 1;

		self.ensure_package_impls(package);
		self.record_dep(DepNode::PackageImpls(package));
		let impls = self.package_impls[&package].value.bucket(bucket);

		let new_fp = {
			let ctx = self.hashing_context();
			fingerprint_of(&impls, &ctx)
		};
		let deps = self.pop_active(node);

		let changed_at = match self.package_impl_buckets.get(&key) {
			Some(old) if old.fingerprint == new_fp => {
				self.stats.early_cutoffs += 1;
				old.changed_at
			}
			_ => self.revision,
		};

		self.package_impl_buckets.insert(
			key,
			Memo {
				value: impls,
				fingerprint: new_fp,
				verified_at: self.revision,
				changed_at,
				deps,
				last_used_gen: self.cache_generation,
			},
		);
		changed_at
	}

	fn ensure_reachable_impl_bucket(
		&mut self,
		package: PackageId,
		bucket: ImplBucketKey,
	) -> Revision {
		let key = (package, bucket);
		if let Some(memo) = self.reachable_impl_buckets.get(&key) {
			if memo.verified_at == self.revision {
				return memo.changed_at;
			}
			let verified_at = memo.verified_at;
			let deps: Vec<(DepNode, Fingerprint)> = memo.deps.to_vec();
			if self.deps_are_green(&deps, verified_at) {
				let memo = self.reachable_impl_buckets.get_mut(&key).unwrap();
				memo.verified_at = self.revision;
				memo.last_used_gen = self.cache_generation;
				return memo.changed_at;
			}
		}

		let node = DepNode::ReachableImplBucket(package, bucket);
		self.push_active(node);
		self.stats.reachable_impl_bucket_runs += 1;

		// Walk the transitive manifest dependency graph starting at `package`.
		let mut visited = FxHashMap::default();
		let mut queue = vec![package];
		let mut impls = Vec::new();

		while let Some(pkg) = queue.pop() {
			if visited.insert(pkg, ()).is_some() {
				continue;
			}

			self.ensure_package_impl_bucket(pkg, bucket);
			self.record_dep(DepNode::PackageImplBucket(pkg, bucket));
			impls.extend_from_slice(
				&self.package_impl_buckets[&(pkg, bucket)].value,
			);

			self.record_dep(DepNode::PackageDeps(pkg));
			if let Some(slot) = self.package_deps.get(&pkg) {
				for &(_, dep_pkg) in slot.value.iter() {
					if !visited.contains_key(&dep_pkg) {
						queue.push(dep_pkg);
					}
				}
			}
		}

		let defs = &self.defs;
		impls.sort_unstable_by_key(|&id| defs.fingerprint(id));
		let impls = impls.into_boxed_slice();

		let new_fp = {
			let ctx = self.hashing_context();
			fingerprint_of(&impls, &ctx)
		};
		let deps = self.pop_active(node);

		let changed_at = match self.reachable_impl_buckets.get(&key) {
			Some(old) if old.fingerprint == new_fp => {
				self.stats.early_cutoffs += 1;
				old.changed_at
			}
			_ => self.revision,
		};

		self.reachable_impl_buckets.insert(
			key,
			Memo {
				value: impls,
				fingerprint: new_fp,
				verified_at: self.revision,
				changed_at,
				deps,
				last_used_gen: self.cache_generation,
			},
		);
		changed_at
	}

	fn ensure_signature(&mut self, def: DefId) -> Revision {
		if let Some(memo) = self.signatures.get(&def) {
			if memo.verified_at == self.revision {
				return memo.changed_at;
			}
			let verified_at = memo.verified_at;
			let deps: Vec<(DepNode, Fingerprint)> = memo.deps.to_vec();
			if self.deps_are_green(&deps, verified_at) {
				let memo = self.signatures.get_mut(&def).unwrap();
				memo.verified_at = self.revision;
				memo.last_used_gen = self.cache_generation;
				return memo.changed_at;
			}
		}

		let node = DepNode::Signature(def);
		self.push_active(node);
		self.stats.signature_runs += 1;

		// Depend on `ItemSignatureFp(def)` (NOT raw `Parse(file)`) so body,
		// comment, whitespace, and sibling edits hit early cutoff before
		// `signature(def)` ever re-runs!
		self.ensure_item_signature_fp(def);
		self.record_dep(DepNode::ItemSignatureFp(def));

		let result = self.compute_signature(def);

		let new_fp = {
			let ctx = self.hashing_context();
			fingerprint_of(&result, &ctx)
		};
		let deps = self.pop_active(node);

		let changed_at = match self.signatures.get(&def) {
			Some(old) if old.fingerprint == new_fp => {
				self.stats.early_cutoffs += 1;
				old.changed_at
			}
			_ => self.revision,
		};

		self.signatures.insert(
			def,
			Memo {
				value: result,
				fingerprint: new_fp,
				verified_at: self.revision,
				changed_at,
				deps,
				last_used_gen: self.cache_generation,
			},
		);
		changed_at
	}

	/// Walks `DefParent` up to the nearest lexical namespace (`Module` or
	/// `ImportBlock`) where types written in `def`'s signature are resolved.
	pub(super) fn lexical_scope_of(&self, def: DefId) -> DefId {
		let mut current = match self.defs.key(def).parent {
			DefParent::Def(p) => p,
			DefParent::Package(_) => return def,
		};
		loop {
			match self.defs.key(current).kind {
				DefKind::Module | DefKind::ImportBlock => return current,
				_ => match self.defs.key(current).parent {
					DefParent::Def(p) => current = p,
					DefParent::Package(_) => return current,
				},
			}
		}
	}

	fn compute_signature(&mut self, def: DefId) -> SignatureResult {
		let Some((file, file_root)) = self.backing_file_of(def) else {
			return SignatureResult {
				signature: ItemSignature::None,
				errors: Box::new([]),
			};
		};
		self.ensure_ast_id_map(file, file_root);
		let Some(loc) = self.file_decls[&(file, file_root)]
			.value
			.1
			.as_ref()
			.and_then(|map| map.get(def))
		else {
			return SignatureResult {
				signature: ItemSignature::None,
				errors: Box::new([]),
			};
		};

		let scope = self.lexical_scope_of(def);
		let mut errors = Vec::new();

		let signature = match loc {
			AstDefLoc::Item(item_id) => {
				let item = self.parsed[&file].value.ast.item(item_id);
				match item {
					Item::Function { signature, .. }
					| Item::FunctionDeclaration { signature, .. } => self
						.resolve_fn_signature(
							def,
							file,
							scope,
							signature,
							&[],
							&mut errors,
						),
					Item::Struct {
						generic_params,
						fields,
						..
					} => {
						let (gp_names, gp_env) = self.collect_generic_params(
							def,
							file,
							generic_params,
						);
						let ast_fields: Vec<_> =
							self.parsed[&file].value.ast.list(fields).to_vec();
						let mut resolved_fields =
							Vec::with_capacity(ast_fields.len());
						for field in ast_fields {
							let ty = match field.ty {
								Some(ty_id) => self.resolve_ast_type(
									file,
									scope,
									ty_id,
									&gp_env,
									&mut errors,
								),
								None => {
									errors
										.push(SigError::MissingTypeAnnotation);
									TypeId::ERROR
								}
							};
							resolved_fields.push(FieldSig {
								name: (!field.binding.is_missing())
									.then_some(field.binding.name.inner),
								is_pub: field.pub_at.is_some(),
								is_mut: field.binding.mut_at.is_some(),
								ty,
							});
						}
						ItemSignature::Struct {
							generic_params: gp_names,
							fields: resolved_fields.into_boxed_slice(),
						}
					}
					Item::Enum { repr, .. } => {
						let repr_fields: Vec<_> =
							self.parsed[&file].value.ast.list(repr).to_vec();
						let repr_ty = match repr_fields.first() {
							Some(field) => match field.ty {
								Some(ty_id) => self.resolve_ast_type(
									file,
									scope,
									ty_id,
									&[],
									&mut errors,
								),
								None => TypeId::I32,
							},
							None => TypeId::I32,
						};
						ItemSignature::Enum { repr: repr_ty }
					}
					Item::TypeAlias {
						generic_params,
						body,
						..
					} => {
						let (gp_names, gp_env) = self.collect_generic_params(
							def,
							file,
							generic_params,
						);
						let target = body.map(|ty_id| {
							self.resolve_ast_type(
								file,
								scope,
								ty_id,
								&gp_env,
								&mut errors,
							)
						});
						ItemSignature::TypeAlias {
							generic_params: gp_names,
							target,
						}
					}
					Item::Const { ty, .. } => {
						let resolved = match ty {
							Some(ty_id) => self.resolve_ast_type(
								file,
								scope,
								ty_id,
								&[],
								&mut errors,
							),
							None => TypeId::INFER,
						};
						ItemSignature::Const { ty: resolved }
					}
					Item::Global { mut_at, ty, .. } => {
						let resolved = match ty {
							Some(ty_id) => self.resolve_ast_type(
								file,
								scope,
								ty_id,
								&[],
								&mut errors,
							),
							None => TypeId::INFER,
						};
						ItemSignature::Global {
							is_mut: mut_at.is_some(),
							ty: resolved,
						}
					}
					Item::Memory { size, .. } => {
						let resolved = self.resolve_ast_type(
							file,
							scope,
							size,
							&[],
							&mut errors,
						);
						ItemSignature::Memory { size: resolved }
					}
					Item::Trait { .. } => ItemSignature::Trait,
					Item::InherentImpl {
						generic_params,
						target,
						..
					} => {
						let (gp_names, gp_env) = self.collect_generic_params(
							def,
							file,
							generic_params,
						);
						let target_ty = self.resolve_ast_path_type(
							file,
							scope,
							target.segments,
							&gp_env,
							&mut errors,
						);
						ItemSignature::Impl {
							generic_params: gp_names,
							trait_def: None,
							target: target_ty,
						}
					}
					Item::TraitImpl {
						generic_params,
						trait_name,
						target,
						..
					} => {
						let (gp_names, gp_env) = self.collect_generic_params(
							def,
							file,
							generic_params,
						);
						let trait_segs: Vec<SymbolU32> = self.parsed[&file]
							.value
							.ast
							.list(trait_name.segments)
							.iter()
							.map(|s| s.ident.inner)
							.collect();
						let trait_def =
							match self.resolve_use_path(scope, &trait_segs) {
								NameResolution::Found { def: d, .. } => Some(d),
								NameResolution::NotFound
								| NameResolution::Cycle => {
									if let Some(&last) = trait_segs.last() {
										errors.push(
											SigError::UnresolvedTypeName(last),
										);
									}
									None
								}
								NameResolution::Ambiguous => {
									if let Some(&last) = trait_segs.last() {
										errors.push(
											SigError::AmbiguousTypeName(last),
										);
									}
									None
								}
							};
						let target_ty = self.resolve_ast_path_type(
							file,
							scope,
							target.segments,
							&gp_env,
							&mut errors,
						);
						ItemSignature::Impl {
							generic_params: gp_names,
							trait_def,
							target: target_ty,
						}
					}
					_ => ItemSignature::None,
				}
			}
			AstDefLoc::ImplItem(id) => {
				let parent_env = self.parent_type_env(def);
				match self.parsed[&file].value.ast.impl_item(id) {
					ImplItem::Function { signature, .. } => self
						.resolve_fn_signature(
							def,
							file,
							scope,
							signature,
							&parent_env,
							&mut errors,
						),
					ImplItem::Constant { ty, .. } => {
						let resolved = match ty {
							Some(ty_id) => self.resolve_ast_type(
								file,
								scope,
								ty_id,
								&parent_env,
								&mut errors,
							),
							None => TypeId::INFER,
						};
						ItemSignature::Const { ty: resolved }
					}
					ImplItem::AssocType { ty, .. } => {
						let target = self.resolve_ast_type(
							file,
							scope,
							ty,
							&parent_env,
							&mut errors,
						);
						ItemSignature::TypeAlias {
							generic_params: Box::new([]),
							target: Some(target),
						}
					}
				}
			}
			AstDefLoc::TraitItem(id) => {
				let parent_env = self.parent_type_env(def);
				match self.parsed[&file].value.ast.trait_item(id) {
					TraitItem::Function { signature, .. } => self
						.resolve_fn_signature(
							def,
							file,
							scope,
							signature,
							&parent_env,
							&mut errors,
						),
					TraitItem::Const { ty, .. } => {
						let resolved = self.resolve_ast_type(
							file,
							scope,
							ty,
							&parent_env,
							&mut errors,
						);
						ItemSignature::Const { ty: resolved }
					}
					TraitItem::AssociatedType { value, .. } => {
						let target = value.map(|ty_id| {
							self.resolve_ast_type(
								file,
								scope,
								ty_id,
								&parent_env,
								&mut errors,
							)
						});
						ItemSignature::TypeAlias {
							generic_params: Box::new([]),
							target,
						}
					}
				}
			}
			AstDefLoc::ImportEntry(id) => {
				match self.parsed[&file].value.ast.import_entry(id) {
					ImportEntry::Declaration { declaration, .. } => {
						match declaration {
							ImportDeclaration::Function { signature } => self
								.resolve_fn_signature(
									def,
									file,
									scope,
									signature,
									&[],
									&mut errors,
								),
							ImportDeclaration::Global {
								mut_at, ty, ..
							} => {
								let resolved = self.resolve_ast_type(
									file,
									scope,
									ty,
									&[],
									&mut errors,
								);
								ItemSignature::Global {
									is_mut: mut_at.is_some(),
									ty: resolved,
								}
							}
							ImportDeclaration::Memory { size, .. } => {
								let resolved = self.resolve_ast_type(
									file,
									scope,
									size,
									&[],
									&mut errors,
								);
								ItemSignature::Memory { size: resolved }
							}
						}
					}
					ImportEntry::Use { .. } => ItemSignature::None,
				}
			}
			AstDefLoc::StructField { .. } | AstDefLoc::EnumVariant(_) => {
				ItemSignature::None
			}
		};

		SignatureResult {
			signature,
			errors: errors.into_boxed_slice(),
		}
	}

	fn collect_generic_params(
		&mut self,
		owner: DefId,
		file: FileId,
		list: ast::List<GenericParam>,
	) -> (Box<[SymbolU32]>, Vec<(SymbolU32, TypeId)>) {
		let params: Vec<GenericParam> =
			self.parsed[&file].value.ast.list(list).to_vec();
		let mut names = Vec::with_capacity(params.len());
		let mut env = Vec::with_capacity(params.len());
		for (index, param) in params.into_iter().enumerate() {
			let name = param.name().inner;
			names.push(name);
			let ty = self.intern_type(TypeData::Param {
				owner,
				index: index as u32,
			});
			env.push((name, ty));
		}
		(names.into_boxed_slice(), env)
	}

	/// Collects the enclosing `impl` or `trait`'s type bindings (`Self` and
	/// any `impl<T>` generic parameters) for a child member `def`.
	fn parent_type_env(&mut self, def: DefId) -> Vec<(SymbolU32, TypeId)> {
		let DefParent::Def(parent) = self.defs.key(def).parent else {
			return Vec::new();
		};
		match self.defs.key(parent).kind {
			DefKind::InherentImpl | DefKind::TraitImpl => {
				if self.is_active(DepNode::Signature(parent)) {
					return Vec::new();
				}
				let parent_sig = self.signature(parent).clone();
				let ItemSignature::Impl {
					generic_params,
					target,
					..
				} = parent_sig.signature
				else {
					return Vec::new();
				};
				let mut env = Vec::with_capacity(generic_params.len() + 1);
				for (index, &name) in generic_params.iter().enumerate() {
					let ty = self.intern_type(TypeData::Param {
						owner: parent,
						index: index as u32,
					});
					env.push((name, ty));
				}
				env.push((Keyword::SelfPascal.symbol(), target));
				env
			}
			DefKind::Trait => {
				let self_ty = self.intern_type(TypeData::Param {
					owner: parent,
					index: 0,
				});
				vec![(Keyword::SelfPascal.symbol(), self_ty)]
			}
			_ => Vec::new(),
		}
	}

	fn resolve_fn_signature(
		&mut self,
		def: DefId,
		file: FileId,
		scope: DefId,
		sig_id: ast::SignatureId,
		parent_env: &[(SymbolU32, TypeId)],
		errors: &mut Vec<SigError>,
	) -> ItemSignature {
		let sig = *self.parsed[&file].value.ast.signature(sig_id);
		let (gp_names, own_env) =
			self.collect_generic_params(def, file, sig.generic_params);
		let mut gp_env = Vec::with_capacity(parent_env.len() + own_env.len());
		gp_env.extend_from_slice(parent_env);
		gp_env.extend(own_env);

		let ast_params: Vec<_> =
			self.parsed[&file].value.ast.list(sig.params).to_vec();
		let mut params = Vec::with_capacity(ast_params.len());
		for param in ast_params {
			let ty = match param.ty {
				Some(ty_id) => {
					self.resolve_ast_type(file, scope, ty_id, &gp_env, errors)
				}
				None => {
					errors.push(SigError::MissingTypeAnnotation);
					TypeId::ERROR
				}
			};
			params.push(ParamSig {
				name: param.binding.name.inner,
				is_mut: param.binding.mut_at.is_some(),
				ty,
			});
		}

		let return_type = match sig.result {
			Some(ty_id) => {
				self.resolve_ast_type(file, scope, ty_id, &gp_env, errors)
			}
			None => TypeId::UNIT,
		};

		ItemSignature::Function {
			generic_params: gp_names,
			params: params.into_boxed_slice(),
			return_type,
		}
	}

	pub(super) fn resolve_ast_type(
		&mut self,
		file: FileId,
		scope: DefId,
		ty_id: ast::TypeId,
		generic_env: &[(SymbolU32, TypeId)],
		errors: &mut Vec<SigError>,
	) -> TypeId {
		let ty_expr = self.parsed[&file].value.ast.ty(ty_id);
		match ty_expr {
			TypeExpression::Error => TypeId::ERROR,
			TypeExpression::Infer => TypeId::INFER,
			TypeExpression::Never => TypeId::NEVER,
			TypeExpression::Tuple { elements } => {
				let elems: Vec<_> =
					self.parsed[&file].value.ast.list(elements).to_vec();
				if elems.is_empty() {
					return TypeId::UNIT;
				}
				if elems.len() == 1 {
					return self.resolve_ast_type(
						file,
						scope,
						elems[0],
						generic_env,
						errors,
					);
				}
				let resolved: Box<[TypeId]> = elems
					.into_iter()
					.map(|e| {
						self.resolve_ast_type(
							file,
							scope,
							e,
							generic_env,
							errors,
						)
					})
					.collect();
				self.intern_type(TypeData::Tuple(resolved))
			}
			TypeExpression::Slice { inner } => {
				let inner = self.resolve_ast_type(
					file,
					scope,
					inner,
					generic_env,
					errors,
				);
				self.intern_type(TypeData::Slice { inner })
			}
			TypeExpression::Array { inner, length } => {
				let inner = self.resolve_ast_type(
					file,
					scope,
					inner,
					generic_env,
					errors,
				);
				let len = match self.parsed[&file].value.ast.constant(length) {
					ConstArgument::Literal(Literal::Int(v)) => v,
					_ => 0,
				};
				self.intern_type(TypeData::Array { inner, length: len })
			}
			TypeExpression::Pointer {
				ownership,
				memory,
				inner,
			} => {
				let inner = self.resolve_ast_type(
					file,
					scope,
					inner,
					generic_env,
					errors,
				);
				let memory_def = memory.and_then(|segs| {
					let seg_syms: Vec<SymbolU32> = self.parsed[&file]
						.value
						.ast
						.list(segs)
						.iter()
						.map(|s| s.ident.inner)
						.collect();
					match self.resolve_use_path(scope, &seg_syms) {
						NameResolution::Found { def, .. } => Some(def),
						_ => None,
					}
				});
				self.intern_type(TypeData::Pointer {
					ownership,
					memory: memory_def,
					inner,
				})
			}
			TypeExpression::Function { params, result, .. } => {
				let ast_params: Vec<_> =
					self.parsed[&file].value.ast.list(params).to_vec();
				let resolved_params: Box<[TypeId]> = ast_params
					.into_iter()
					.map(|p| {
						self.resolve_ast_type(
							file,
							scope,
							p.ty,
							generic_env,
							errors,
						)
					})
					.collect();
				let result = match result {
					Some(r) => self.resolve_ast_type(
						file,
						scope,
						r,
						generic_env,
						errors,
					),
					None => TypeId::UNIT,
				};
				self.intern_type(TypeData::Function {
					params: resolved_params,
					result,
				})
			}
			TypeExpression::Path(segs) => self.resolve_ast_path_type(
				file,
				scope,
				segs,
				generic_env,
				errors,
			),
			TypeExpression::QualifiedPath { .. }
			| TypeExpression::Grouped { .. } => TypeId::ERROR,
		}
	}

	fn resolve_ast_path_type(
		&mut self,
		file: FileId,
		scope: DefId,
		segs: ast::List<PathSegment>,
		generic_env: &[(SymbolU32, TypeId)],
		errors: &mut Vec<SigError>,
	) -> TypeId {
		let seg_list: Vec<PathSegment> =
			self.parsed[&file].value.ast.list(segs).to_vec();
		let Some(last) = seg_list.last().copied() else {
			return TypeId::ERROR;
		};

		// Single-segment generic parameter / `Self` lookup first (innermost wins):
		if seg_list.len() == 1
			&& let Some(&(_, param_ty)) = generic_env
				.iter()
				.rev()
				.find(|&&(n, _)| n == last.ident.inner)
		{
			return param_ty;
		}

		let seg_syms: Vec<SymbolU32> =
			seg_list.iter().map(|s| s.ident.inner).collect();
		let resolved_def = match self.resolve_use_path(scope, &seg_syms) {
			NameResolution::Found { def, .. } => def,
			NameResolution::NotFound => {
				errors.push(SigError::UnresolvedTypeName(last.ident.inner));
				return TypeId::ERROR;
			}
			NameResolution::Ambiguous => {
				errors.push(SigError::AmbiguousTypeName(last.ident.inner));
				return TypeId::ERROR;
			}
			NameResolution::Cycle => {
				errors.push(SigError::UnresolvedTypeName(last.ident.inner));
				return TypeId::ERROR;
			}
		};

		let raw_args: Vec<GenericArgument> =
			self.parsed[&file].value.ast.list(last.type_args).to_vec();
		let resolved_args: Box<[TypeId]> = raw_args
			.into_iter()
			.filter_map(|arg| match arg {
				GenericArgument::Type(t) => Some(self.resolve_ast_type(
					file,
					scope,
					t,
					generic_env,
					errors,
				)),
				GenericArgument::Const(_) => None,
			})
			.collect();

		self.resolve_def_as_type(resolved_def, resolved_args, errors)
	}

	fn resolve_def_as_type(
		&mut self,
		def: DefId,
		args: Box<[TypeId]>,
		errors: &mut Vec<SigError>,
	) -> TypeId {
		let key = self.defs.key(def);
		match key.kind {
			DefKind::Struct | DefKind::Enum | DefKind::Memory => {
				self.intern_type(TypeData::Nominal { def, args })
			}
			DefKind::TypeAlias => {
				// Built-in core primitive aliases (`pub type i32;`, etc.):
				if let Some(prim) = self.core_primitive_type(def) {
					return prim;
				}
				if self.is_active(DepNode::Signature(def)) {
					errors.push(SigError::CyclicTypeAlias(def));
					return TypeId::ERROR;
				}
				let sig = self.signature(def).clone();
				match sig.signature {
					ItemSignature::TypeAlias {
						generic_params,
						target: Some(target),
					} => {
						if generic_params.is_empty() {
							target
						} else {
							self.types
								.substitute(target, def, &args, &self.defs)
						}
					}
					_ => TypeId::ERROR,
				}
			}
			_ => {
				errors.push(SigError::NotAType(def));
				TypeId::ERROR
			}
		}
	}

	/// Maps core's bodiless primitive `type` declarations (`i32`, `u8`, `f64`,
	/// `funcref`, ...) to their pre-interned [`TypeId`] constants.
	fn core_primitive_type(&self, def: DefId) -> Option<TypeId> {
		let key = self.defs.key(def);
		if key.kind != DefKind::TypeAlias {
			return None;
		}
		let owner_pkg = self.package_of(def);
		if !matches!(self.packages.key(owner_pkg), PackageKey::Core) {
			return None;
		}
		let DefNameKey::Named(sym) = key.name else {
			return None;
		};
		let name = self.strings.resolve(sym)?;
		Some(match name {
			"u8" => TypeId::U8,
			"i8" => TypeId::I8,
			"u16" => TypeId::U16,
			"i16" => TypeId::I16,
			"u32" => TypeId::U32,
			"i32" => TypeId::I32,
			"u64" => TypeId::U64,
			"i64" => TypeId::I64,
			"f32" => TypeId::F32,
			"f64" => TypeId::F64,
			"funcref" => TypeId::FUNCREF,
			"const_int" => TypeId::CONST_INT,
			"const_float" => TypeId::CONST_FLOAT,
			"const_char" => TypeId::CONST_CHAR,
			_ => return None,
		})
	}

	fn ensure_check_body(&mut self, def: DefId) -> Revision {
		if let Some(memo) = self.checked_bodies.get(&def) {
			if memo.verified_at == self.revision {
				return memo.changed_at;
			}
			let verified_at = memo.verified_at;
			let deps: Vec<(DepNode, Fingerprint)> = memo.deps.to_vec();
			if self.deps_are_green(&deps, verified_at) {
				let memo = self.checked_bodies.get_mut(&def).unwrap();
				memo.verified_at = self.revision;
				memo.last_used_gen = self.cache_generation;
				return memo.changed_at;
			}
		}

		let node = DepNode::CheckBody(def);
		self.push_active(node);
		self.stats.check_body_runs += 1;

		// Depend on `ItemBodyFp(def)` (intra-file firewall) and `Signature(def)`
		// (own parameters/return type) — NEVER raw `Parse(file)`!
		self.ensure_item_body_fp(def);
		self.record_dep(DepNode::ItemBodyFp(def));
		self.ensure_signature(def);
		self.record_dep(DepNode::Signature(def));

		let checked = self.compute_check_body(def);

		let new_fp = {
			let ctx = self.hashing_context();
			fingerprint_of(&checked, &ctx)
		};
		let deps = self.pop_active(node);

		let changed_at = match self.checked_bodies.get(&def) {
			Some(old) if old.fingerprint == new_fp => {
				self.stats.early_cutoffs += 1;
				old.changed_at
			}
			_ => self.revision,
		};

		self.checked_bodies.insert(
			def,
			Memo {
				value: checked,
				fingerprint: new_fp,
				verified_at: self.revision,
				changed_at,
				deps,
				last_used_gen: self.cache_generation,
			},
		);
		changed_at
	}

	fn compute_check_body(&mut self, def: DefId) -> CheckedBody {
		let Some((file, file_root)) = self.backing_file_of(def) else {
			return CheckedBody {
				result_type: TypeId::UNIT,
				callees: Box::new([]),
				diagnostics: Box::new([]),
			};
		};
		self.ensure_ast_id_map(file, file_root);
		let Some(loc) = self.file_decls[&(file, file_root)]
			.value
			.1
			.as_ref()
			.and_then(|map| map.get(def))
		else {
			return CheckedBody {
				result_type: TypeId::UNIT,
				callees: Box::new([]),
				diagnostics: Box::new([]),
			};
		};

		let scope = self.lexical_scope_of(def);
		let package = self.package_of(def);
		let own_sig = self.signatures[&def].value.signature.clone();

		let mut type_env = self.parent_type_env(def);
		let mut locals: Vec<(SymbolU32, TypeId)> = Vec::new();
		let expected_return = match &own_sig {
			ItemSignature::Function {
				generic_params,
				params,
				return_type,
			} => {
				for (index, &name) in generic_params.iter().enumerate() {
					let ty = self.intern_type(TypeData::Param {
						owner: def,
						index: index as u32,
					});
					type_env.push((name, ty));
				}
				for p in params {
					locals.push((p.name, p.ty));
				}
				*return_type
			}
			ItemSignature::Const { ty } | ItemSignature::Global { ty, .. } => {
				*ty
			}
			_ => TypeId::UNIT,
		};

		let mut ctx = BodyCheckCtx {
			file,
			scope,
			package,
			fn_return: expected_return,
			type_env,
			locals,
			callees: Vec::new(),
			diagnostics: Vec::new(),
		};

		let result_type = match loc {
			AstDefLoc::Item(item_id) => {
				match self.parsed[&file].value.ast.item(item_id) {
					Item::Function { block, .. } => {
						self.check_block(&mut ctx, block, expected_return)
					}
					Item::Const { value, .. } | Item::Global { value, .. } => {
						let ty =
							self.check_expr(&mut ctx, value, expected_return);
						self.check_type_compat(
							value,
							expected_return,
							ty,
							&mut ctx.diagnostics,
						);
						ty
					}
					_ => TypeId::UNIT,
				}
			}
			AstDefLoc::ImplItem(id) => {
				match self.parsed[&file].value.ast.impl_item(id) {
					ImplItem::Function { block, .. } => {
						self.check_block(&mut ctx, block, expected_return)
					}
					ImplItem::Constant { value, .. } => {
						let ty =
							self.check_expr(&mut ctx, value, expected_return);
						self.check_type_compat(
							value,
							expected_return,
							ty,
							&mut ctx.diagnostics,
						);
						ty
					}
					ImplItem::AssocType { .. } => TypeId::UNIT,
				}
			}
			AstDefLoc::TraitItem(id) => {
				match self.parsed[&file].value.ast.trait_item(id) {
					TraitItem::Function {
						body: Some(block), ..
					} => self.check_block(&mut ctx, block, expected_return),
					TraitItem::Const {
						value: Some(expr), ..
					} => {
						let ty =
							self.check_expr(&mut ctx, expr, expected_return);
						self.check_type_compat(
							expr,
							expected_return,
							ty,
							&mut ctx.diagnostics,
						);
						ty
					}
					_ => TypeId::UNIT,
				}
			}
			_ => TypeId::UNIT,
		};

		let defs = &self.defs;
		ctx.callees.sort_unstable_by_key(|&id| defs.fingerprint(id));
		ctx.callees.dedup();

		CheckedBody {
			result_type,
			callees: ctx.callees.into_boxed_slice(),
			diagnostics: ctx.diagnostics.into_boxed_slice(),
		}
	}

	fn check_block(
		&mut self,
		ctx: &mut BodyCheckCtx,
		block_id: BlockId,
		expected: TypeId,
	) -> TypeId {
		let saved_locals = ctx.locals.len();
		let block = self.parsed[&ctx.file].value.ast.block(block_id);
		let stmts: Vec<_> = self.parsed[&ctx.file]
			.value
			.ast
			.list(block.statements)
			.to_vec();

		for stmt_id in stmts {
			match self.parsed[&ctx.file].value.ast.statement(stmt_id) {
				Statement::Expression(expr) => {
					self.check_expr(ctx, expr, TypeId::INFER);
				}
				Statement::LocalDefinition { pattern, ty, value } => {
					let mut sig_errors = Vec::new();
					let ann_ty = match ty {
						Some(ty_id) => self.resolve_ast_type(
							ctx.file,
							ctx.scope,
							ty_id,
							&ctx.type_env,
							&mut sig_errors,
						),
						None => TypeId::INFER,
					};
					let val_ty = self.check_expr(ctx, value, ann_ty);
					let bound_ty = if ann_ty != TypeId::INFER {
						self.check_type_compat(
							value,
							ann_ty,
							val_ty,
							&mut ctx.diagnostics,
						);
						ann_ty
					} else {
						val_ty
					};
					if let Pattern::Binding { name, .. } =
						self.parsed[&ctx.file].value.ast.pattern(pattern)
					{
						ctx.locals.push((name.inner, bound_ty));
					}
				}
			}
		}

		let result = match block.tail {
			Some(tail) => {
				let ty = self.check_expr(ctx, tail, expected);
				self.check_type_compat(
					tail,
					expected,
					ty,
					&mut ctx.diagnostics,
				);
				ty
			}
			None => TypeId::UNIT,
		};

		ctx.locals.truncate(saved_locals);
		result
	}

	fn resolve_segment_type_args(
		&mut self,
		ctx: &BodyCheckCtx,
		args: ast::List<GenericArgument>,
	) -> Box<[TypeId]> {
		let raw: Vec<GenericArgument> =
			self.parsed[&ctx.file].value.ast.list(args).to_vec();
		let mut sig_errors = Vec::new();
		raw.into_iter()
			.filter_map(|arg| match arg {
				GenericArgument::Type(t) => Some(self.resolve_ast_type(
					ctx.file,
					ctx.scope,
					t,
					&ctx.type_env,
					&mut sig_errors,
				)),
				GenericArgument::Const(_) => None,
			})
			.collect()
	}

	/// Extracts the underlying nominal `(DefId, args)` of `ty`, unwrapping a
	/// single pointer layer (`&T` / `*T`) for auto-deref field/method access.
	fn nominal_target(&self, ty: TypeId) -> Option<(DefId, Box<[TypeId]>)> {
		match self.types.get(ty) {
			TypeData::Nominal { def, args } => Some((*def, args.clone())),
			TypeData::Pointer { inner, .. } => match self.types.get(*inner) {
				TypeData::Nominal { def, args } => Some((*def, args.clone())),
				_ => None,
			},
			_ => None,
		}
	}

	/// Substitutes an impl's generic parameters (from `target_args`) and a
	/// method/function's own generic parameters (from `fn_args`) into `ty`.
	pub(super) fn substitute_call_type(
		&mut self,
		ty: TypeId,
		impl_owner: Option<(DefId, &[TypeId])>,
		fn_owner: DefId,
		fn_args: &[TypeId],
	) -> TypeId {
		let mut out = ty;
		if let Some((impl_def, impl_args)) = impl_owner
			&& !impl_args.is_empty()
		{
			out = self.types.substitute(out, impl_def, impl_args, &self.defs);
		}
		if !fn_args.is_empty() {
			out = self.types.substitute(out, fn_owner, fn_args, &self.defs);
		}
		out
	}

	fn check_positional_args(
		&mut self,
		ctx: &mut BodyCheckCtx,
		call_expr: ExprId,
		param_tys: &[TypeId],
		arg_exprs: &[ExprId],
	) {
		if param_tys.len() != arg_exprs.len() {
			ctx.diagnostics.push(BodyDiag {
				expr: call_expr,
				kind: BodyErrorKind::WrongArgCount {
					expected: param_tys.len() as u32,
					found: arg_exprs.len() as u32,
				},
			});
		}
		for (idx, &arg_expr) in arg_exprs.iter().enumerate() {
			let param_ty = param_tys.get(idx).copied().unwrap_or(TypeId::INFER);
			let arg_ty = self.check_expr(ctx, arg_expr, param_ty);
			self.check_type_compat(
				arg_expr,
				param_ty,
				arg_ty,
				&mut ctx.diagnostics,
			);
		}
	}

	fn check_struct_construction(
		&mut self,
		ctx: &mut BodyCheckCtx,
		call_expr: ExprId,
		struct_def: DefId,
		type_args: Box<[TypeId]>,
		arguments: ExprId,
	) -> TypeId {
		let sig = self.signature(struct_def).signature.clone();
		let ItemSignature::Struct {
			generic_params,
			fields,
		} = sig
		else {
			return TypeId::ERROR;
		};

		let sub_field_ty = |db: &mut Self, ty: TypeId| -> TypeId {
			if generic_params.is_empty() || type_args.is_empty() {
				ty
			} else {
				db.types.substitute(ty, struct_def, &type_args, &db.defs)
			}
		};

		match self.parsed[&ctx.file].value.ast.expr(arguments) {
			Expression::Tuple { elements } => {
				let arg_exprs: Vec<ExprId> =
					self.parsed[&ctx.file].value.ast.list(elements).to_vec();
				let field_tys: Vec<TypeId> =
					fields.iter().map(|f| sub_field_ty(self, f.ty)).collect();
				self.check_positional_args(
					ctx, call_expr, &field_tys, &arg_exprs,
				);
			}
			Expression::NamedList {
				arguments: named_list,
			} => {
				let named: Vec<ast::NamedArgument> =
					self.parsed[&ctx.file].value.ast.list(named_list).to_vec();
				if fields.len() != named.len() {
					ctx.diagnostics.push(BodyDiag {
						expr: call_expr,
						kind: BodyErrorKind::WrongArgCount {
							expected: fields.len() as u32,
							found: named.len() as u32,
						},
					});
				}
				for arg in named {
					let field_name = arg.name.inner;
					let expected_ty = fields
						.iter()
						.find(|f| f.name == Some(field_name))
						.map(|f| sub_field_ty(self, f.ty));
					let Some(expected_ty) = expected_ty else {
						ctx.diagnostics.push(BodyDiag {
							expr: arg.value.unwrap_or(call_expr),
							kind: BodyErrorKind::UnknownStructField {
								struct_def,
								field: field_name,
							},
						});
						continue;
					};
					match arg.value {
						Some(val_expr) => {
							let val_ty =
								self.check_expr(ctx, val_expr, expected_ty);
							self.check_type_compat(
								val_expr,
								expected_ty,
								val_ty,
								&mut ctx.diagnostics,
							);
						}
						None => {
							// Shorthand `{ x }`: look up local `x`.
							if let Some(&(_, local_ty)) = ctx
								.locals
								.iter()
								.rev()
								.find(|&&(n, _)| n == field_name)
							{
								self.check_type_compat(
									call_expr,
									expected_ty,
									local_ty,
									&mut ctx.diagnostics,
								);
							} else {
								ctx.diagnostics.push(BodyDiag {
									expr: call_expr,
									kind: BodyErrorKind::UnresolvedName(
										field_name,
									),
								});
							}
						}
					}
				}
			}
			_ => {}
		}

		self.intern_type(TypeData::Nominal {
			def: struct_def,
			args: type_args,
		})
	}

	fn check_method_call(
		&mut self,
		ctx: &mut BodyCheckCtx,
		call_expr: ExprId,
		object: ExprId,
		member: ast::SegmentId,
		arguments: ExprId,
	) -> TypeId {
		let recv_ty = self.check_expr(ctx, object, TypeId::INFER);
		let seg = self.parsed[&ctx.file].value.ast.segment(member);
		let method_name = seg.ident.inner;
		let method_type_args =
			self.resolve_segment_type_args(ctx, seg.type_args);

		let arg_exprs: Vec<ExprId> =
			match self.parsed[&ctx.file].value.ast.expr(arguments) {
				Expression::Tuple { elements } => {
					self.parsed[&ctx.file].value.ast.list(elements).to_vec()
				}
				_ => Vec::new(),
			};

		if recv_ty == TypeId::ERROR || recv_ty == TypeId::INFER {
			for arg in arg_exprs {
				self.check_expr(ctx, arg, TypeId::INFER);
			}
			return TypeId::ERROR;
		}

		let Some((target_def, target_args)) = self.nominal_target(recv_ty)
		else {
			ctx.diagnostics.push(BodyDiag {
				expr: call_expr,
				kind: BodyErrorKind::UnknownMethod {
					ty: recv_ty,
					method: method_name,
				},
			});
			for arg in arg_exprs {
				self.check_expr(ctx, arg, TypeId::INFER);
			}
			return TypeId::ERROR;
		};

		// Per-bucket inherent impl lookup: adding impls for unrelated types
		// hits early cutoff before `check_body` ever re-runs!
		let bucket = ImplBucketKey::Inherent { target: target_def };
		let impl_defs: Vec<DefId> =
			self.reachable_impl_bucket(ctx.package, bucket).to_vec();

		let mut matches: Vec<(DefId, DefId)> = Vec::new();
		for impl_def in impl_defs {
			// Per-method lookup via `resolve_in_scope(impl_def, method_name)`:
			// adding an unrelated sibling method to `impl_def` hits early
			// cutoff here!
			if let NameResolution::Found {
				def: member_def, ..
			} = self.resolve_in_scope(impl_def, method_name)
				&& self.defs.key(member_def).kind == DefKind::Function
			{
				let sig = &self.signature(member_def).signature;
				if let ItemSignature::Function { params, .. } = sig
					&& params
						.first()
						.is_some_and(|p| p.name == Keyword::SelfLower.symbol())
				{
					matches.push((impl_def, member_def));
				}
			}
		}

		if matches.is_empty() {
			ctx.diagnostics.push(BodyDiag {
				expr: call_expr,
				kind: BodyErrorKind::UnknownMethod {
					ty: recv_ty,
					method: method_name,
				},
			});
			for arg in arg_exprs {
				self.check_expr(ctx, arg, TypeId::INFER);
			}
			return TypeId::ERROR;
		}
		if matches.len() > 1 {
			ctx.diagnostics.push(BodyDiag {
				expr: call_expr,
				kind: BodyErrorKind::AmbiguousMethod {
					ty: recv_ty,
					method: method_name,
				},
			});
			for arg in arg_exprs {
				self.check_expr(ctx, arg, TypeId::INFER);
			}
			return TypeId::ERROR;
		}

		let (impl_def, method_def) = matches[0];
		ctx.callees.push(method_def);

		let sig = self.signature(method_def).signature.clone();
		let ItemSignature::Function {
			params,
			return_type,
			..
		} = sig
		else {
			return TypeId::ERROR;
		};

		let impl_subst = Some((impl_def, target_args.as_ref()));
		if let Some(self_param) = params.first() {
			let expected_self = self.substitute_call_type(
				self_param.ty,
				impl_subst,
				method_def,
				&method_type_args,
			);
			// Allow auto-ref (`T` passed to `&T` / `*T`) and auto-deref
			// (`&T` / `*T` passed to `T`).
			let recv_matches = expected_self == recv_ty
				|| matches!(
					self.types.get(expected_self),
					TypeData::Pointer { inner, .. } if *inner == recv_ty
				)
				|| matches!(
					self.types.get(recv_ty),
					TypeData::Pointer { inner, .. } if *inner == expected_self
				);
			if !recv_matches {
				self.check_type_compat(
					object,
					expected_self,
					recv_ty,
					&mut ctx.diagnostics,
				);
			}
		}

		let rest_params: Vec<TypeId> = params
			.iter()
			.skip(1)
			.map(|p| {
				self.substitute_call_type(
					p.ty,
					impl_subst,
					method_def,
					&method_type_args,
				)
			})
			.collect();
		self.check_positional_args(ctx, call_expr, &rest_params, &arg_exprs);

		self.substitute_call_type(
			return_type,
			impl_subst,
			method_def,
			&method_type_args,
		)
	}

	fn check_expr(
		&mut self,
		ctx: &mut BodyCheckCtx,
		expr_id: ExprId,
		expected: TypeId,
	) -> TypeId {
		let expr = self.parsed[&ctx.file].value.ast.expr(expr_id);
		match expr {
			Expression::Error => TypeId::ERROR,
			Expression::Int { .. } => {
				if is_int_type(expected) {
					expected
				} else {
					TypeId::CONST_INT
				}
			}
			Expression::Float => {
				if matches!(expected, TypeId::F32 | TypeId::F64) {
					expected
				} else {
					TypeId::CONST_FLOAT
				}
			}
			Expression::Char => TypeId::CONST_CHAR,
			Expression::Path(segs) => {
				let seg_list: Vec<PathSegment> =
					self.parsed[&ctx.file].value.ast.list(segs).to_vec();
				if seg_list.len() == 1 {
					let sym = seg_list[0].ident.inner;
					if let Some(&(_, ty)) =
						ctx.locals.iter().rev().find(|&&(n, _)| n == sym)
					{
						return ty;
					}
				}
				let seg_syms: Vec<SymbolU32> =
					seg_list.iter().map(|s| s.ident.inner).collect();
				let Some(&last_sym) = seg_syms.last() else {
					return TypeId::ERROR;
				};
				let last_type_args = seg_list
					.last()
					.map(|s| self.resolve_segment_type_args(ctx, s.type_args))
					.unwrap_or_default();

				match self.resolve_use_path(ctx.scope, &seg_syms) {
					NameResolution::Found { def, .. } => {
						let sig = self.signature(def).signature.clone();
						match sig {
							ItemSignature::Function {
								params,
								return_type,
								..
							} => {
								ctx.callees.push(def);
								let param_tys: Box<[TypeId]> = params
									.iter()
									.map(|p| {
										self.substitute_call_type(
											p.ty,
											None,
											def,
											&last_type_args,
										)
									})
									.collect();
								let result = self.substitute_call_type(
									return_type,
									None,
									def,
									&last_type_args,
								);
								self.intern_type(TypeData::Function {
									params: param_tys,
									result,
								})
							}
							ItemSignature::Const { ty }
							| ItemSignature::Global { ty, .. } => ty,
							_ => TypeId::ERROR,
						}
					}
					NameResolution::Ambiguous => {
						ctx.diagnostics.push(BodyDiag {
							expr: expr_id,
							kind: BodyErrorKind::AmbiguousName(last_sym),
						});
						TypeId::ERROR
					}
					NameResolution::NotFound | NameResolution::Cycle => {
						// Associated item lookup on a nominal type:
						// e.g. `Point::new` or `Box::<i32>::new`.
						if seg_list.len() >= 2 {
							let prefix_syms = &seg_syms[..seg_syms.len() - 1];
							let owner_seg = seg_list[seg_list.len() - 2];
							if let NameResolution::Found {
								def: owner_def, ..
							} = self.resolve_use_path(ctx.scope, prefix_syms)
								&& matches!(
									self.defs.key(owner_def).kind,
									DefKind::Struct
										| DefKind::Enum
										| DefKind::Memory
								) {
								let owner_args = self
									.resolve_segment_type_args(
										ctx,
										owner_seg.type_args,
									);
								let bucket = ImplBucketKey::Inherent {
									target: owner_def,
								};
								let impl_defs: Vec<DefId> = self
									.reachable_impl_bucket(ctx.package, bucket)
									.to_vec();
								for impl_def in impl_defs {
									if let NameResolution::Found {
										def: member_def,
										..
									} = self
										.resolve_in_scope(impl_def, last_sym)
									{
										let sig = self
											.signature(member_def)
											.signature
											.clone();
										let impl_subst = Some((
											impl_def,
											owner_args.as_ref(),
										));
										match sig {
											ItemSignature::Function {
												params,
												return_type,
												..
											} => {
												ctx.callees.push(member_def);
												let param_tys: Box<[TypeId]> =
													params
														.iter()
														.map(|p| {
															self.substitute_call_type(
																p.ty,
																impl_subst,
																member_def,
																&last_type_args,
															)
														})
														.collect();
												let result = self
													.substitute_call_type(
														return_type,
														impl_subst,
														member_def,
														&last_type_args,
													);
												return self.intern_type(
													TypeData::Function {
														params: param_tys,
														result,
													},
												);
											}
											ItemSignature::Const { ty } => {
												return self
													.substitute_call_type(
														ty,
														impl_subst,
														member_def,
														&last_type_args,
													);
											}
											_ => {}
										}
									}
								}
							}
						}
						ctx.diagnostics.push(BodyDiag {
							expr: expr_id,
							kind: BodyErrorKind::UnresolvedName(last_sym),
						});
						TypeId::ERROR
					}
				}
			}
			Expression::ObjectAccess { object, member } => {
				let obj_ty = self.check_expr(ctx, object, TypeId::INFER);
				let field_name = self.parsed[&ctx.file]
					.value
					.ast
					.segment(member)
					.ident
					.inner;
				if obj_ty == TypeId::ERROR || obj_ty == TypeId::INFER {
					return TypeId::ERROR;
				}
				if let Some((struct_def, struct_args)) =
					self.nominal_target(obj_ty)
					&& self.defs.key(struct_def).kind == DefKind::Struct
				{
					let sig = self.signature(struct_def).signature.clone();
					if let ItemSignature::Struct {
						generic_params,
						fields,
					} = sig
						&& let Some(field) =
							fields.iter().find(|f| f.name == Some(field_name))
					{
						return if generic_params.is_empty()
							|| struct_args.is_empty()
						{
							field.ty
						} else {
							self.types.substitute(
								field.ty,
								struct_def,
								&struct_args,
								&self.defs,
							)
						};
					}
				}
				ctx.diagnostics.push(BodyDiag {
					expr: expr_id,
					kind: BodyErrorKind::UnknownField {
						ty: obj_ty,
						field: field_name,
					},
				});
				TypeId::ERROR
			}
			Expression::Unary { operand, .. } => {
				self.check_expr(ctx, operand, expected)
			}
			Expression::Binary {
				operator,
				left,
				right,
				..
			} => {
				let lt = self.check_expr(
					ctx,
					left,
					if is_comparison_op(operator) {
						TypeId::INFER
					} else {
						expected
					},
				);
				let rt = self.check_expr(ctx, right, lt);
				self.check_type_compat(right, lt, rt, &mut ctx.diagnostics);
				if is_comparison_op(operator) {
					TypeId::U8
				} else if lt == TypeId::CONST_INT && is_int_type(rt) {
					rt
				} else {
					lt
				}
			}
			Expression::Call { callee, arguments } => {
				// Method call: `recv.method(args...)`
				if let Expression::ObjectAccess { object, member } =
					self.parsed[&ctx.file].value.ast.expr(callee)
				{
					return self.check_method_call(
						ctx, expr_id, object, member, arguments,
					);
				}

				// Struct construction: `Point(1, 2)` or `Point{ x: 1, y: 2 }`
				if let Expression::Path(segs) =
					self.parsed[&ctx.file].value.ast.expr(callee)
				{
					let seg_list: Vec<PathSegment> =
						self.parsed[&ctx.file].value.ast.list(segs).to_vec();
					let is_local = seg_list.len() == 1
						&& ctx
							.locals
							.iter()
							.any(|&(n, _)| n == seg_list[0].ident.inner);
					if !is_local {
						let seg_syms: Vec<SymbolU32> =
							seg_list.iter().map(|s| s.ident.inner).collect();
						if let NameResolution::Found { def, .. } =
							self.resolve_use_path(ctx.scope, &seg_syms)
							&& self.defs.key(def).kind == DefKind::Struct
						{
							let type_args = seg_list
								.last()
								.map(|s| {
									self.resolve_segment_type_args(
										ctx,
										s.type_args,
									)
								})
								.unwrap_or_default();
							return self.check_struct_construction(
								ctx, expr_id, def, type_args, arguments,
							);
						}
					}
				}

				let callee_ty = self.check_expr(ctx, callee, TypeId::INFER);
				let arg_exprs: Vec<ExprId> = match self.parsed[&ctx.file]
					.value
					.ast
					.expr(arguments)
				{
					Expression::Tuple { elements } => {
						self.parsed[&ctx.file].value.ast.list(elements).to_vec()
					}
					_ => Vec::new(),
				};

				match self.types.get(callee_ty).clone() {
					TypeData::Function { params, result } => {
						self.check_positional_args(
							ctx, expr_id, &params, &arg_exprs,
						);
						result
					}
					TypeData::Error => TypeId::ERROR,
					_ => {
						ctx.diagnostics.push(BodyDiag {
							expr: callee,
							kind: BodyErrorKind::NotCallable(callee_ty),
						});
						TypeId::ERROR
					}
				}
			}
			Expression::Tuple { elements } => {
				let elems: Vec<_> =
					self.parsed[&ctx.file].value.ast.list(elements).to_vec();
				if elems.is_empty() {
					return TypeId::UNIT;
				}
				if elems.len() == 1 {
					return self.check_expr(ctx, elems[0], expected);
				}
				let expected_elems: Option<Box<[TypeId]>> =
					match self.types.get(expected) {
						TypeData::Tuple(exp) if exp.len() == elems.len() => {
							Some(exp.clone())
						}
						_ => None,
					};
				let tys: Box<[TypeId]> = elems
					.into_iter()
					.enumerate()
					.map(|(i, e)| {
						let exp = expected_elems
							.as_ref()
							.map_or(TypeId::INFER, |v| v[i]);
						self.check_expr(ctx, e, exp)
					})
					.collect();
				self.intern_type(TypeData::Tuple(tys))
			}
			Expression::Return { value } => {
				if let Some(val) = value {
					let ty = self.check_expr(ctx, val, ctx.fn_return);
					self.check_type_compat(
						val,
						ctx.fn_return,
						ty,
						&mut ctx.diagnostics,
					);
				}
				TypeId::NEVER
			}
			Expression::Block { block, .. } => {
				self.check_block(ctx, block, expected)
			}
			Expression::IfElse {
				condition,
				then_block,
				else_block,
			} => {
				self.check_expr(ctx, condition, TypeId::INFER);
				let then_ty = self.check_block(ctx, then_block, expected);
				match else_block {
					Some(Branch::Block(b)) => self.check_block(ctx, b, then_ty),
					Some(Branch::Expression(e)) => {
						self.check_expr(ctx, e, then_ty)
					}
					None => TypeId::UNIT,
				}
			}
			_ => TypeId::INFER,
		}
	}

	fn check_type_compat(
		&self,
		expr: ExprId,
		expected: TypeId,
		found: TypeId,
		diagnostics: &mut Vec<BodyDiag>,
	) {
		if expected == TypeId::INFER
			|| expected == TypeId::ERROR
			|| found == TypeId::INFER
			|| found == TypeId::ERROR
			|| found == TypeId::NEVER
			|| expected == found
		{
			return;
		}
		if found == TypeId::CONST_INT && is_int_type(expected) {
			return;
		}
		if expected == TypeId::CONST_INT && is_int_type(found) {
			return;
		}
		if found == TypeId::CONST_FLOAT
			&& matches!(expected, TypeId::F32 | TypeId::F64)
		{
			return;
		}
		diagnostics.push(BodyDiag {
			expr,
			kind: BodyErrorKind::TypeMismatch { expected, found },
		});
	}
}

fn is_int_type(ty: TypeId) -> bool {
	matches!(
		ty,
		TypeId::U8
			| TypeId::I8
			| TypeId::U16
			| TypeId::I16
			| TypeId::U32
			| TypeId::I32
			| TypeId::U64
			| TypeId::I64
	)
}

fn is_comparison_op(op: BinaryOp) -> bool {
	matches!(
		op,
		BinaryOp::Eq
			| BinaryOp::NotEq
			| BinaryOp::Less
			| BinaryOp::LessEq
			| BinaryOp::Greater
			| BinaryOp::GreaterEq
	)
}

#[cfg(test)]
mod tests {
	use super::*;

	#[test]
	fn early_cutoff_skips_downstream_queries_on_body_and_type_edits() {
		let mut db = Database::new();
		let pkg = db
			.intern_package(PackageKey::Local(AbsolutePath::new("/work/app")));
		let root = db.intern_package_root(pkg);
		let main_file = db.intern_file(AbsolutePath::new("/work/app/main.wx"));

		assert!(
			db.set_file_text(
				main_file,
				r#"
				pub func add(a: i32, b: i32) -> i32 { a + b }
				func helper() -> i32 { 1 }
			"#
				.to_string(),
			)
		);

		// Cold run: every query runs once.
		assert_eq!(db.file_public_decls(main_file, root).len(), 1);
		assert_eq!(db.stats().parse_runs, 1);
		assert_eq!(db.stats().file_decls_runs, 1);
		assert_eq!(db.stats().file_public_decls_runs, 1);
		assert_eq!(db.stats().early_cutoffs, 0);

		// Redundant set_file_text with identical content is a complete no-op.
		let rev_before = db.revision();
		assert!(
			!db.set_file_text(
				main_file,
				r#"
				pub func add(a: i32, b: i32) -> i32 { a + b }
				func helper() -> i32 { 1 }
			"#
				.to_string(),
			)
		);
		assert_eq!(db.revision(), rev_before);
		assert_eq!(db.file_public_decls(main_file, root).len(), 1);
		assert_eq!(db.stats().parse_runs, 1);

		// Edit body, comments, whitespace, parameter types, and reorder items:
		// `parse` and `file_decls` re-run, `file_decls` hits early cutoff,
		// and `file_public_decls` stays GREEN without recomputing!
		assert!(
			db.set_file_text(
				main_file,
				r#"
				// Reordered and changed body + types:
				func helper() -> i64 { 999 }
				pub func add(a: f64, b: f64) -> f64 { a * b + 1.0 }
			"#
				.to_string(),
			)
		);
		assert_eq!(db.file_public_decls(main_file, root).len(), 1);
		assert_eq!(db.stats().parse_runs, 2);
		assert_eq!(db.stats().file_decls_runs, 2);
		assert_eq!(db.stats().file_public_decls_runs, 1);
		assert_eq!(db.stats().early_cutoffs, 1);

		// Make `helper` public -> `file_decls` fingerprint changes ->
		// `file_public_decls` becomes RED and recomputes!
		assert!(
			db.set_file_text(
				main_file,
				r#"
				pub func helper() -> i64 { 999 }
				pub func add(a: f64, b: f64) -> f64 { a * b + 1.0 }
			"#
				.to_string(),
			)
		);
		assert_eq!(db.file_public_decls(main_file, root).len(), 2);
		assert_eq!(db.stats().parse_runs, 3);
		assert_eq!(db.stats().file_decls_runs, 3);
		assert_eq!(db.stats().file_public_decls_runs, 2);
	}

	#[test]
	fn editing_one_file_does_not_recompute_other_files() {
		let mut db = Database::new();
		let pkg = db
			.intern_package(PackageKey::Local(AbsolutePath::new("/work/app")));
		let root = db.intern_package_root(pkg);
		let file_a = db.intern_file(AbsolutePath::new("/work/app/a.wx"));
		let file_b = db.intern_file(AbsolutePath::new("/work/app/b.wx"));

		db.set_file_text(file_a, "pub func a() {}".to_string());
		db.set_file_text(file_b, "pub func b() {}".to_string());

		assert_eq!(db.file_public_decls(file_a, root).len(), 1);
		assert_eq!(db.file_public_decls(file_b, root).len(), 1);
		assert_eq!(db.stats().parse_runs, 2);
		assert_eq!(db.stats().file_decls_runs, 2);
		assert_eq!(db.stats().file_public_decls_runs, 2);

		// Edit only `file_b`:
		db.set_file_text(
			file_b,
			"pub func b() {}\npub func b2() {}".to_string(),
		);

		// Query `file_a`: completely untouched (0 new runs)!
		assert_eq!(db.file_public_decls(file_a, root).len(), 1);
		assert_eq!(db.stats().parse_runs, 2);
		assert_eq!(db.stats().file_decls_runs, 2);
		assert_eq!(db.stats().file_public_decls_runs, 2);

		// Query `file_b`: only `file_b` recomputes.
		assert_eq!(db.file_public_decls(file_b, root).len(), 2);
		assert_eq!(db.stats().parse_runs, 3);
		assert_eq!(db.stats().file_decls_runs, 3);
		assert_eq!(db.stats().file_public_decls_runs, 3);
	}

	#[test]
	fn package_module_tree_discovers_files_and_cuts_off_on_body_edits() {
		let mut db = Database::new();
		let pkg = db
			.intern_package(PackageKey::Local(AbsolutePath::new("/work/app")));
		let main = db.intern_file(AbsolutePath::new("/work/app/src/main.wx"));
		let math = db.intern_file(AbsolutePath::new("/work/app/src/math.wx"));
		let ops =
			db.intern_file(AbsolutePath::new("/work/app/src/math/ops.wx"));
		let sub = db.intern_file(AbsolutePath::new("/work/app/src/sub/mod.wx"));

		db.set_package_entry(pkg, main);
		db.set_file_text(main, "mod math;\nmod sub;\nfunc main() {}".into());
		db.set_file_text(
			math,
			"pub mod ops;\npub func add() -> i32 { 1 }".into(),
		);
		db.set_file_text(ops, "pub func mul() -> i32 { 2 }".into());
		db.set_file_text(sub, "pub func ping() {}".into());

		let tree = db.package_module_tree(pkg);
		assert!(tree.errors.is_empty());
		assert_eq!(tree.modules.len(), 4);
		assert_eq!(db.stats().package_module_tree_runs, 1);

		// Edit a function body in `math.wx`: `file_decls` hits early cutoff,
		// so `package_module_tree` stays GREEN (0 recomputations)!
		db.set_file_text(
			math,
			"pub mod ops;\npub func add() -> i64 { 40 + 2 }".into(),
		);
		let tree = db.package_module_tree(pkg);
		assert!(tree.errors.is_empty());
		assert_eq!(tree.modules.len(), 4);
		assert_eq!(db.stats().package_module_tree_runs, 1);
	}

	#[test]
	fn package_module_tree_tracks_file_creation_ambiguity_and_nested_mods() {
		let mut db = Database::new();
		let pkg = db
			.intern_package(PackageKey::Local(AbsolutePath::new("/work/app")));
		let main = db.intern_file(AbsolutePath::new("/work/app/main.wx"));
		let utils_file =
			db.intern_file(AbsolutePath::new("/work/app/utils.wx"));
		let utils_dir =
			db.intern_file(AbsolutePath::new("/work/app/utils/mod.wx"));

		db.set_package_entry(pkg, main);
		db.set_file_text(
			main,
			"mod utils;\nmod inline_mod { mod nested; }".into(),
		);

		// Initially `utils.wx` doesn't exist + `nested` is inside an inline mod.
		let tree = db.package_module_tree(pkg);
		assert_eq!(tree.modules.len(), 1);
		assert_eq!(tree.errors.len(), 2);
		assert!(matches!(
			tree.errors[0],
			ModuleTreeError::NestedModuleDeclaration { .. }
		));
		assert!(matches!(
			tree.errors[1],
			ModuleTreeError::FileNotFound { expected, .. } if expected == utils_file
		));
		assert_eq!(db.stats().package_module_tree_runs, 1);

		// Create `utils.wx` -> `FilePresence(utils_file)` changes -> tree
		// recomputes and resolves `utils.wx`!
		db.set_file_text(utils_file, "pub func ok() {}".into());
		let tree = db.package_module_tree(pkg);
		assert_eq!(tree.modules.len(), 2);
		assert_eq!(tree.errors.len(), 1);
		assert!(matches!(
			tree.errors[0],
			ModuleTreeError::NestedModuleDeclaration { .. }
		));
		assert_eq!(db.stats().package_module_tree_runs, 2);

		// Also create `utils/mod.wx` -> ambiguous!
		db.set_file_text(utils_dir, "pub func dup() {}".into());
		let tree = db.package_module_tree(pkg);
		assert_eq!(tree.modules.len(), 1);
		assert_eq!(tree.errors.len(), 2);
		assert!(matches!(
			tree.errors[1],
			ModuleTreeError::AmbiguousModuleFile {
				file_candidate,
				dir_candidate,
				..
			} if file_candidate == utils_file && dir_candidate == utils_dir
		));
		assert_eq!(db.stats().package_module_tree_runs, 3);

		// Remove `utils/mod.wx` -> resolves cleanly to `utils.wx` again!
		assert!(db.remove_file_text(utils_dir));
		let tree = db.package_module_tree(pkg);
		assert_eq!(tree.modules.len(), 2);
		assert_eq!(tree.errors.len(), 1);
		assert_eq!(db.stats().package_module_tree_runs, 4);
	}

	#[test]
	fn cross_package_import_cuts_off_when_unrelated_dependency_item_changes() {
		let mut db = Database::new();

		let math_pkg = db
			.intern_package(PackageKey::Local(AbsolutePath::new("/work/math")));
		let math_file = db.intern_file(AbsolutePath::new("/work/math/main.wx"));
		let math_root = db.intern_package_root(math_pkg);
		db.set_package_entry(math_pkg, math_file);
		db.set_file_text(
			math_file,
			"pub func add() -> i32 { 1 }\npub func sub() -> i32 { 2 }".into(),
		);

		let app_pkg = db
			.intern_package(PackageKey::Local(AbsolutePath::new("/work/app")));
		let app_file = db.intern_file(AbsolutePath::new("/work/app/main.wx"));
		let app_root = db.intern_package_root(app_pkg);
		let math_key = db.intern_symbol("math");
		db.set_package_entry(app_pkg, app_file);
		db.set_package_deps(app_pkg, vec![(math_key, math_pkg)]);
		db.set_file_text(
			app_file,
			"package \"math\" as math;\nuse math::add;\nfunc main() {}".into(),
		);

		let add_sym = db.intern_symbol("add");
		let expected_add = match db.resolve_in_scope(math_root, add_sym) {
			NameResolution::Found { def, is_pub: true } => def,
			other => panic!("expected math::add, got {other:?}"),
		};

		assert_eq!(
			db.resolve_in_scope(app_root, add_sym),
			NameResolution::Found {
				def: expected_add,
				is_pub: false,
			}
		);

		let runs_before = db.stats().resolve_in_scope_runs;
		let cutoffs_before = db.stats().early_cutoffs;

		// Change unrelated items in dependency package `math` (add `mul`,
		// rename `sub` -> `sub2`). `math::add` itself did NOT change!
		db.set_file_text(
			math_file,
			"pub func add() -> i32 { 1 }\npub func sub2() -> i32 { 2 }\npub func mul() -> i32 { 3 }".into(),
		);

		// Re-query `app::add`:
		// - `resolve_in_scope(math_root, "add")` re-runs once (+1) and hits
		//   early cutoff!
		// - `resolve_in_scope(app_root, "add")` stays GREEN and does NOT
		//   recompute!
		assert_eq!(
			db.resolve_in_scope(app_root, add_sym),
			NameResolution::Found {
				def: expected_add,
				is_pub: false,
			}
		);
		assert_eq!(db.stats().resolve_in_scope_runs, runs_before + 1);
		assert!(db.stats().early_cutoffs > cutoffs_before);
	}

	#[test]
	fn glob_imports_resolve_and_detect_ambiguity() {
		let mut db = Database::new();
		let pkg = db
			.intern_package(PackageKey::Local(AbsolutePath::new("/work/app")));
		let main = db.intern_file(AbsolutePath::new("/work/app/main.wx"));
		let root = db.intern_package_root(pkg);
		db.set_package_entry(pkg, main);
		db.set_file_text(
			main,
			r#"
				mod a {
					pub func only_a() {}
					pub func both() {}
				}
				mod b {
					pub func only_b() {}
					pub func both() {}
				}
				use a::*;
				use b::*;
			"#
			.into(),
		);

		let only_a = db.intern_symbol("only_a");
		let only_b = db.intern_symbol("only_b");
		let both = db.intern_symbol("both");
		let missing = db.intern_symbol("missing");

		assert!(matches!(
			db.resolve_in_scope(root, only_a),
			NameResolution::Found { .. }
		));
		assert!(matches!(
			db.resolve_in_scope(root, only_b),
			NameResolution::Found { .. }
		));
		assert_eq!(db.resolve_in_scope(root, both), NameResolution::Ambiguous);
		assert_eq!(
			db.resolve_in_scope(root, missing),
			NameResolution::NotFound
		);
	}

	#[test]
	fn cyclic_use_imports_report_cycle_without_panicking() {
		let mut db = Database::new();
		let pkg = db
			.intern_package(PackageKey::Local(AbsolutePath::new("/work/app")));
		let main = db.intern_file(AbsolutePath::new("/work/app/main.wx"));
		let root = db.intern_package_root(pkg);
		db.set_package_entry(pkg, main);
		db.set_file_text(
			main,
			r#"
				mod a {
					pub use super::b::x;
				}
				mod b {
					pub use super::a::x;
				}
			"#
			.into(),
		);

		let a_sym = db.intern_symbol("a");
		let x_sym = db.intern_symbol("x");
		let a_mod = match db.resolve_in_scope(root, a_sym) {
			NameResolution::Found { def, .. } => def,
			other => panic!("expected mod a, got {other:?}"),
		};

		assert_eq!(db.resolve_in_scope(a_mod, x_sym), NameResolution::Cycle);
	}

	#[test]
	fn intra_file_item_fingerprints_isolate_signatures_and_bodies() {
		let mut db = Database::new();
		let pkg = db
			.intern_package(PackageKey::Local(AbsolutePath::new("/work/app")));
		let main = db.intern_file(AbsolutePath::new("/work/app/main.wx"));
		let root = db.intern_package_root(pkg);
		db.set_package_entry(pkg, main);
		db.set_file_text(
			main,
			r#"
				pub func foo(x: i32) -> i32 {
					x + 1
				}
				pub func bar(y: f64) -> f64 {
					y + 1.5
				}
			"#
			.into(),
		);

		let foo_sym = db.intern_symbol("foo");
		let bar_sym = db.intern_symbol("bar");
		let foo_def = match db.resolve_in_scope(root, foo_sym) {
			NameResolution::Found { def, .. } => def,
			other => panic!("expected foo, got {other:?}"),
		};
		let bar_def = match db.resolve_in_scope(root, bar_sym) {
			NameResolution::Found { def, .. } => def,
			other => panic!("expected bar, got {other:?}"),
		};

		let foo_sig_1 = db.item_signature_fp(foo_def).unwrap();
		let foo_body_1 = db.item_body_fp(foo_def).unwrap();
		let bar_sig_1 = db.item_signature_fp(bar_def).unwrap();
		let bar_body_1 = db.item_body_fp(bar_def).unwrap();

		// 1. Edit ONLY `foo`'s body, add comments, and swap order of `foo` and
		//    `bar` in the file:
		db.set_file_text(
			main,
			r#"
				// Moved bar above foo and added whitespace:
				pub func bar(y: f64) -> f64 {
					y + 1.5
				}

				pub func foo(x: i32) -> i32 {
					x + 999
				}
			"#
			.into(),
		);

		assert_eq!(db.item_signature_fp(foo_def).unwrap(), foo_sig_1);
		assert_ne!(db.item_body_fp(foo_def).unwrap(), foo_body_1);
		assert_eq!(db.item_signature_fp(bar_def).unwrap(), bar_sig_1);
		assert_eq!(db.item_body_fp(bar_def).unwrap(), bar_body_1);

		// 2. Edit ONLY `foo`'s parameter type (`i32` -> `i64`):
		let foo_body_2 = db.item_body_fp(foo_def).unwrap();
		db.set_file_text(
			main,
			r#"
				pub func bar(y: f64) -> f64 {
					y + 1.5
				}

				pub func foo(x: i64) -> i32 {
					x + 999
				}
			"#
			.into(),
		);

		assert_ne!(db.item_signature_fp(foo_def).unwrap(), foo_sig_1);
		assert_eq!(db.item_body_fp(foo_def).unwrap(), foo_body_2);
		assert_eq!(db.item_signature_fp(bar_def).unwrap(), bar_sig_1);
		assert_eq!(db.item_body_fp(bar_def).unwrap(), bar_body_1);

		// 3. Edit span-backed float literal in `bar` (`1.5` -> `2.5`):
		db.set_file_text(
			main,
			r#"
				pub func bar(y: f64) -> f64 {
					y + 2.5
				}

				pub func foo(x: i64) -> i32 {
					x + 999
				}
			"#
			.into(),
		);

		assert_eq!(db.item_signature_fp(bar_def).unwrap(), bar_sig_1);
		assert_ne!(db.item_body_fp(bar_def).unwrap(), bar_body_1);
	}

	#[test]
	fn per_bucket_impl_index_isolates_unrelated_impls_across_packages() {
		let mut db = Database::new();

		let math_pkg = db
			.intern_package(PackageKey::Local(AbsolutePath::new("/work/math")));
		let math_file = db.intern_file(AbsolutePath::new("/work/math/main.wx"));
		let math_root = db.intern_package_root(math_pkg);
		db.set_package_entry(math_pkg, math_file);
		db.set_file_text(
			math_file,
			r#"
				pub trait Show { func show(self) -> i32; }
				pub trait Eq { func eq(self) -> i32; }
				pub struct Vec2(x: i32, y: i32);
				pub struct Vec3(x: i32, y: i32, z: i32);
				impl Show for Vec2 { func show(self) -> i32 { 2 } }
			"#
			.into(),
		);

		let app_pkg = db
			.intern_package(PackageKey::Local(AbsolutePath::new("/work/app")));
		let app_file = db.intern_file(AbsolutePath::new("/work/app/main.wx"));
		let math_key = db.intern_symbol("math");
		db.set_package_entry(app_pkg, app_file);
		db.set_package_deps(app_pkg, vec![(math_key, math_pkg)]);
		db.set_file_text(
			app_file,
			"package \"math\" as math;\nuse math::Show;\nuse math::Vec2;"
				.into(),
		);

		let show_sym = db.intern_symbol("Show");
		let vec2_sym = db.intern_symbol("Vec2");
		let show_def = match db.resolve_in_scope(math_root, show_sym) {
			NameResolution::Found { def, .. } => def,
			other => panic!("expected Show, got {other:?}"),
		};
		let vec2_def = match db.resolve_in_scope(math_root, vec2_sym) {
			NameResolution::Found { def, .. } => def,
			other => panic!("expected Vec2, got {other:?}"),
		};
		let bucket = ImplBucketKey::Trait {
			trait_def: show_def,
			target: vec2_def,
		};

		assert_eq!(db.reachable_impl_bucket(app_pkg, bucket).len(), 1);
		assert_eq!(db.stats().reachable_impl_bucket_runs, 1);

		// Add unrelated impls in dependency package `math` (`impl Eq for Vec3`
		// and `impl Show for Vec3`):
		db.set_file_text(
			math_file,
			r#"
				pub trait Show { func show(self) -> i32; }
				pub trait Eq { func eq(self) -> i32; }
				pub struct Vec2(x: i32, y: i32);
				pub struct Vec3(x: i32, y: i32, z: i32);
				impl Show for Vec2 { func show(self) -> i32 { 2 } }
				impl Show for Vec3 { func show(self) -> i32 { 3 } }
				impl Eq for Vec3 { func eq(self) -> i32 { 1 } }
			"#
			.into(),
		);

		// `package_impl_bucket(math, (Show, Vec2))` hits early cutoff, so
		// `reachable_impl_bucket(app, (Show, Vec2))` stays GREEN (still 1 run)!
		assert_eq!(db.reachable_impl_bucket(app_pkg, bucket).len(), 1);
		assert_eq!(db.stats().reachable_impl_bucket_runs, 1);

		// Now add an impl for `(Show, Vec2)` in `app`:
		db.set_file_text(
			app_file,
			r#"
				package "math" as math;
				use math::Show;
				use math::Vec2;
				impl Show for Vec2 { func show(self) -> i32 { 20 } }
			"#
			.into(),
		);
		assert_eq!(db.reachable_impl_bucket(app_pkg, bucket).len(), 2);
		assert_eq!(db.stats().reachable_impl_bucket_runs, 2);
	}

	#[test]
	fn type_alias_early_cutoff_shields_downstream_function_signatures() {
		let mut db = Database::new();
		crate::incremental::load_core(&mut db);

		let pkg = db
			.intern_package(PackageKey::Local(AbsolutePath::new("/work/app")));
		let main = db.intern_file(AbsolutePath::new("/work/app/main.wx"));
		let root = db.intern_package_root(pkg);
		db.set_package_entry(pkg, main);
		db.set_file_text(
			main,
			r#"
				type Num = i32;
				pub func double(x: Num) -> Num { x + x }
			"#
			.into(),
		);

		let double_sym = db.intern_symbol("double");
		let double_def = match db.resolve_in_scope(root, double_sym) {
			NameResolution::Found { def, .. } => def,
			other => panic!("expected double, got {other:?}"),
		};

		let sig = db.signature(double_def).clone();
		assert!(sig.errors.is_empty());
		assert!(matches!(
			sig.signature,
			ItemSignature::Function {
				return_type: TypeId::I32,
				..
			}
		));
		let sig_runs_1 = db.stats().signature_runs;

		// 1. Edit `double`'s body -> `signature(double)` stays GREEN (0 runs)!
		db.set_file_text(
			main,
			r#"
				type Num = i32;
				pub func double(x: Num) -> Num { x * 2 }
			"#
			.into(),
		);
		let _ = db.signature(double_def);
		assert_eq!(db.stats().signature_runs, sig_runs_1);

		// 2. Refactor `type Num` to go through `type Inner = i32`:
		//    `signature(Num)` re-runs and still resolves to `TypeId::I32` ->
		//    early cutoff! `signature(double)` does NOT recompute!
		db.set_file_text(
			main,
			r#"
				type Inner = i32;
				type Num = Inner;
				pub func double(x: Num) -> Num { x * 2 }
			"#
			.into(),
		);
		let sig = db.signature(double_def).clone();
		assert!(sig.errors.is_empty());
		assert!(matches!(
			sig.signature,
			ItemSignature::Function {
				return_type: TypeId::I32,
				..
			}
		));
		// `Inner` (new) + `Num` (recomputed, early cutoff) = +2; `double` = +0!
		assert_eq!(db.stats().signature_runs, sig_runs_1 + 2);

		// 3. Now change `type Inner = i64`: `Num` changes -> `double` updates!
		db.set_file_text(
			main,
			r#"
				type Inner = i64;
				type Num = Inner;
				pub func double(x: Num) -> Num { x * 2 }
			"#
			.into(),
		);
		let sig = db.signature(double_def).clone();
		assert!(sig.errors.is_empty());
		assert!(matches!(
			sig.signature,
			ItemSignature::Function {
				return_type: TypeId::I64,
				..
			}
		));
	}

	#[test]
	fn cyclic_type_alias_reports_error_without_panicking() {
		let mut db = Database::new();
		let pkg = db
			.intern_package(PackageKey::Local(AbsolutePath::new("/work/app")));
		let main = db.intern_file(AbsolutePath::new("/work/app/main.wx"));
		let root = db.intern_package_root(pkg);
		db.set_package_entry(pkg, main);
		db.set_file_text(main, "type A = B;\ntype B = A;".into());

		let a_sym = db.intern_symbol("A");
		let b_sym = db.intern_symbol("B");
		let a_def = match db.resolve_in_scope(root, a_sym) {
			NameResolution::Found { def, .. } => def,
			other => panic!("expected A, got {other:?}"),
		};
		let b_def = match db.resolve_in_scope(root, b_sym) {
			NameResolution::Found { def, .. } => def,
			other => panic!("expected B, got {other:?}"),
		};

		// Cycle is caught cleanly on the back-edge (`B -> A`): `A` recovers
		// with `TypeId::ERROR` and `B` records `CyclicTypeAlias(a_def)`.
		let sig_a = db.signature(a_def).clone();
		assert!(matches!(
			sig_a.signature,
			ItemSignature::TypeAlias {
				target: Some(TypeId::ERROR),
				..
			}
		));
		let sig_b = db.signature(b_def);
		assert!(
			sig_b
				.errors
				.iter()
				.any(|e| *e == SigError::CyclicTypeAlias(a_def))
		);
	}

	#[test]
	fn check_body_isolates_callee_body_edits_and_catches_signature_mismatch() {
		let mut db = Database::new();
		crate::incremental::load_core(&mut db);

		let pkg = db
			.intern_package(PackageKey::Local(AbsolutePath::new("/work/app")));
		let main = db.intern_file(AbsolutePath::new("/work/app/main.wx"));
		let root = db.intern_package_root(pkg);
		db.set_package_entry(pkg, main);
		db.set_file_text(
			main,
			r#"
				func callee(x: i32) -> i32 {
					x + 1
				}
				pub func caller(a: i32) -> i32 {
					local tmp: i32 = callee(a);
					tmp + 2
				}
				pub func sibling() -> i32 {
					42
				}
			"#
			.into(),
		);

		let callee_sym = db.intern_symbol("callee");
		let caller_sym = db.intern_symbol("caller");
		let sibling_sym = db.intern_symbol("sibling");
		let callee_def = match db.resolve_in_scope(root, callee_sym) {
			NameResolution::Found { def, .. } => def,
			other => panic!("expected callee, got {other:?}"),
		};
		let caller_def = match db.resolve_in_scope(root, caller_sym) {
			NameResolution::Found { def, .. } => def,
			other => panic!("expected caller, got {other:?}"),
		};
		let sibling_def = match db.resolve_in_scope(root, sibling_sym) {
			NameResolution::Found { def, .. } => def,
			other => panic!("expected sibling, got {other:?}"),
		};

		let caller_checked = db.check_body(caller_def).clone();
		assert!(caller_checked.diagnostics.is_empty());
		assert_eq!(caller_checked.result_type, TypeId::I32);
		assert_eq!(caller_checked.callees.as_ref(), &[callee_def]);

		let sibling_checked = db.check_body(sibling_def).clone();
		assert!(sibling_checked.diagnostics.is_empty());
		assert_eq!(db.stats().check_body_runs, 2);

		// 1. Edit ONLY `callee`'s body (and add comments):
		//    Neither `caller` nor `sibling` re-checks!
		db.set_file_text(
			main,
			r#"
				// Edited callee body:
				func callee(x: i32) -> i32 {
					x * 100 + 7
				}
				pub func caller(a: i32) -> i32 {
					local tmp: i32 = callee(a);
					tmp + 2
				}
				pub func sibling() -> i32 {
					42
				}
			"#
			.into(),
		);
		assert!(db.check_body(caller_def).diagnostics.is_empty());
		assert!(db.check_body(sibling_def).diagnostics.is_empty());
		assert_eq!(db.stats().check_body_runs, 2);

		// 2. Now change `callee`'s return type from `i32` -> `i64`:
		//    `caller` re-checks and catches the TypeMismatch (with ExprId),
		//    while `sibling` STILL does not re-check!
		db.set_file_text(
			main,
			r#"
				func callee(x: i32) -> i64 {
					1
				}
				pub func caller(a: i32) -> i32 {
					local tmp: i32 = callee(a);
					tmp + 2
				}
				pub func sibling() -> i32 {
					42
				}
			"#
			.into(),
		);
		let caller_checked = db.check_body(caller_def).clone();
		assert_eq!(caller_checked.diagnostics.len(), 1);
		assert_eq!(
			caller_checked.diagnostics[0].kind,
			BodyErrorKind::TypeMismatch {
				expected: TypeId::I32,
				found: TypeId::I64,
			}
		);
		// Recover exact span from `parse(main)` using the diagnostic's ExprId:
		let diag_expr = caller_checked.diagnostics[0].expr;
		let span = db.parse(main).ast.expr_span(diag_expr);
		assert_eq!(span.extract_str(db.file_text(main)), "callee(a)");

		// `sibling` stays completely untouched!
		assert!(db.check_body(sibling_def).diagnostics.is_empty());
		assert_eq!(db.stats().check_body_runs, 3);
	}

	#[test]
	fn generic_type_alias_struct_and_function_substitution() {
		let mut db = Database::new();
		crate::incremental::load_core(&mut db);
		let pkg = db
			.intern_package(PackageKey::Local(AbsolutePath::new("/work/app")));
		let main = db.intern_file(AbsolutePath::new("/work/app/main.wx"));
		let root = db.intern_package_root(pkg);
		db.set_package_entry(pkg, main);
		db.set_file_text(
			main,
			r#"
				type Pair<T> = (T, T);
				struct Wrap<T>(pub value: T);
				func id<T>(x: T) -> T { x }

				pub func good() -> i32 {
					local p: Pair<i32> = (1, 2);
					local w: Wrap<i32> = Wrap::<i32>(id::<i32>(42));
					w.value
				}

				pub func bad() -> i32 {
					local w: Wrap<i32> = Wrap::<i32>(id::<i64>(42));
					w.value
				}
			"#
			.into(),
		);

		let good_sym = db.intern_symbol("good");
		let bad_sym = db.intern_symbol("bad");
		let id_sym = db.intern_symbol("id");
		let good_def = match db.resolve_in_scope(root, good_sym) {
			NameResolution::Found { def, .. } => def,
			other => panic!("expected good, got {other:?}"),
		};
		let bad_def = match db.resolve_in_scope(root, bad_sym) {
			NameResolution::Found { def, .. } => def,
			other => panic!("expected bad, got {other:?}"),
		};
		let id_def = match db.resolve_in_scope(root, id_sym) {
			NameResolution::Found { def, .. } => def,
			other => panic!("expected id, got {other:?}"),
		};

		let good_checked = db.check_body(good_def).clone();
		assert!(
			good_checked.diagnostics.is_empty(),
			"unexpected diagnostics: {:?}",
			good_checked.diagnostics
		);
		assert_eq!(good_checked.result_type, TypeId::I32);
		assert_eq!(good_checked.callees.as_ref(), &[id_def]);

		let bad_checked = db.check_body(bad_def).clone();
		assert_eq!(bad_checked.diagnostics.len(), 1);
		assert_eq!(
			bad_checked.diagnostics[0].kind,
			BodyErrorKind::TypeMismatch {
				expected: TypeId::I32,
				found: TypeId::I64,
			}
		);
	}

	#[test]
	fn method_calls_and_associated_calls_use_per_bucket_impl_isolation() {
		let mut db = Database::new();
		crate::incremental::load_core(&mut db);

		let dep_pkg = db
			.intern_package(PackageKey::Local(AbsolutePath::new("/work/dep")));
		let dep_main = db.intern_file(AbsolutePath::new("/work/dep/main.wx"));
		let dep_root = db.intern_package_root(dep_pkg);
		db.set_package_entry(dep_pkg, dep_main);
		db.set_file_text(
			dep_main,
			r#"
				pub struct Foo(pub x: i32);
				pub struct Bar(pub y: i64);

				impl Foo {
					pub func new(x: i32) -> Self {
						Foo(x)
					}
					pub func get(self: Self) -> i32 {
						self.x
					}
				}
			"#
			.into(),
		);

		let app_pkg = db
			.intern_package(PackageKey::Local(AbsolutePath::new("/work/app")));
		let app_main = db.intern_file(AbsolutePath::new("/work/app/main.wx"));
		let app_root = db.intern_package_root(app_pkg);
		db.set_package_entry(app_pkg, app_main);
		let dep_key = db.intern_symbol("dep");
		db.set_package_deps(app_pkg, vec![(dep_key, dep_pkg)]);
		db.set_file_text(
			app_main,
			r#"
				package "dep" as dep;

				pub func run() -> i32 {
					local f = dep::Foo::new(10);
					f.get()
				}
			"#
			.into(),
		);

		let run_sym = db.intern_symbol("run");
		let run_def = match db.resolve_in_scope(app_root, run_sym) {
			NameResolution::Found { def, .. } => def,
			other => panic!("expected run, got {other:?}"),
		};

		let checked = db.check_body(run_def).clone();
		assert!(
			checked.diagnostics.is_empty(),
			"unexpected diagnostics: {:?}",
			checked.diagnostics
		);
		assert_eq!(checked.result_type, TypeId::I32);
		assert_eq!(checked.callees.len(), 2);
		assert_eq!(db.stats().check_body_runs, 1);

		// 1. Add an impl for unrelated `Bar` in `dep`:
		//    `package_impl_bucket(dep, Inherent(Foo))` hits early cutoff,
		//    so `app::run` DOES NOT re-check!
		db.set_file_text(
			dep_main,
			r#"
				pub struct Foo(pub x: i32);
				pub struct Bar(pub y: i64);

				impl Foo {
					pub func new(x: i32) -> Self {
						Foo(x)
					}
					pub func get(self: Self) -> i32 {
						self.x
					}
				}

				impl Bar {
					pub func extra(self: Self) -> i64 {
						self.y
					}
				}
			"#
			.into(),
		);
		assert!(db.check_body(run_def).diagnostics.is_empty());
		assert_eq!(db.stats().check_body_runs, 1);

		// 2. Add an unrelated sibling method to `impl Foo` in `dep`:
		//    `resolve_in_scope(impl_foo, "new")` and `resolve_in_scope(impl_foo, "get")`
		//    hit early cutoff, so `app::run` STILL DOES NOT re-check!
		db.set_file_text(
			dep_main,
			r#"
				pub struct Foo(pub x: i32);
				pub struct Bar(pub y: i64);

				impl Foo {
					pub func new(x: i32) -> Self {
						Foo(x)
					}
					pub func get(self: Self) -> i32 {
						self.x
					}
					pub func unused(self: Self) -> i32 {
						0
					}
				}

				impl Bar {
					pub func extra(self: Self) -> i64 {
						self.y
					}
				}
			"#
			.into(),
		);
		assert!(db.check_body(run_def).diagnostics.is_empty());
		assert_eq!(db.stats().check_body_runs, 1);

		// 3. Edit ONLY the body of `Foo::get` in `dep`:
		//    `app::run` STILL DOES NOT re-check!
		db.set_file_text(
			dep_main,
			r#"
				pub struct Foo(pub x: i32);
				pub struct Bar(pub y: i64);

				impl Foo {
					pub func new(x: i32) -> Self {
						Foo(x)
					}
					pub func get(self: Self) -> i32 {
						self.x + 99
					}
					pub func unused(self: Self) -> i32 {
						0
					}
				}
			"#
			.into(),
		);
		assert!(db.check_body(run_def).diagnostics.is_empty());
		assert_eq!(db.stats().check_body_runs, 1);

		// 4. Change `Foo::get`'s return type from `i32` to `i64`:
		//    `app::run` DOES re-check and catches the TypeMismatch!
		db.set_file_text(
			dep_main,
			r#"
				pub struct Foo(pub x: i32);
				pub struct Bar(pub y: i64);

				impl Foo {
					pub func new(x: i32) -> Self {
						Foo(x)
					}
					pub func get(self: Self) -> i64 {
						1
					}
				}
			"#
			.into(),
		);
		let _ = dep_root;
		let checked = db.check_body(run_def).clone();
		assert_eq!(db.stats().check_body_runs, 2);
		assert_eq!(checked.diagnostics.len(), 1);
		assert_eq!(
			checked.diagnostics[0].kind,
			BodyErrorKind::TypeMismatch {
				expected: TypeId::I32,
				found: TypeId::I64,
			}
		);
	}

	#[test]
	fn trait_and_impl_signatures_resolve_self_and_generic_params() {
		let mut db = Database::new();
		crate::incremental::load_core(&mut db);
		let pkg = db
			.intern_package(PackageKey::Local(AbsolutePath::new("/work/app")));
		let main = db.intern_file(AbsolutePath::new("/work/app/main.wx"));
		let root = db.intern_package_root(pkg);
		db.set_package_entry(pkg, main);
		db.set_file_text(
			main,
			r#"
				pub trait Show {
					func show(self: Self) -> i32;
				}
				pub struct Boxed<T>(pub inner: T);
				impl<T> Show for Boxed<T> {
					func show(self: Self) -> i32 {
						1
					}
				}
			"#
			.into(),
		);

		let show_trait_sym = db.intern_symbol("Show");
		let boxed_sym = db.intern_symbol("Boxed");
		let show_fn_sym = db.intern_symbol("show");

		let trait_def = match db.resolve_in_scope(root, show_trait_sym) {
			NameResolution::Found { def, .. } => def,
			other => panic!("expected Show, got {other:?}"),
		};
		let boxed_def = match db.resolve_in_scope(root, boxed_sym) {
			NameResolution::Found { def, .. } => def,
			other => panic!("expected Boxed, got {other:?}"),
		};
		assert_eq!(db.signature(trait_def).signature, ItemSignature::Trait);

		// Trait method's `self: Self` resolves to `Param { owner: trait_def, index: 0 }`:
		let trait_method_def = match db.resolve_in_scope(trait_def, show_fn_sym)
		{
			NameResolution::Found { def, .. } => def,
			other => panic!("expected Show::show, got {other:?}"),
		};
		let expected_trait_self = db.intern_type(TypeData::Param {
			owner: trait_def,
			index: 0,
		});
		match &db.signature(trait_method_def).signature {
			ItemSignature::Function {
				params,
				return_type,
				..
			} => {
				assert_eq!(params.len(), 1);
				assert_eq!(params[0].ty, expected_trait_self);
				assert_eq!(*return_type, TypeId::I32);
			}
			other => panic!("expected Function sig, got {other:?}"),
		}

		// Trait impl bucket finds `impl<T> Show for Boxed<T>`:
		let bucket = ImplBucketKey::Trait {
			trait_def,
			target: boxed_def,
		};
		let impls = db.reachable_impl_bucket(pkg, bucket).to_vec();
		assert_eq!(impls.len(), 1);
		let impl_def = impls[0];
		let impl_t = db.intern_type(TypeData::Param {
			owner: impl_def,
			index: 0,
		});
		let expected_target = db.intern_type(TypeData::Nominal {
			def: boxed_def,
			args: Box::new([impl_t]),
		});
		match &db.signature(impl_def).signature {
			ItemSignature::Impl {
				generic_params,
				trait_def: td,
				target,
			} => {
				assert_eq!(generic_params.len(), 1);
				assert_eq!(*td, Some(trait_def));
				assert_eq!(*target, expected_target);
			}
			other => panic!("expected Impl sig, got {other:?}"),
		}

		// Impl method's `self: Self` resolves to `Boxed<Param(impl_def, 0)>`:
		let impl_method_def = match db.resolve_in_scope(impl_def, show_fn_sym) {
			NameResolution::Found { def, .. } => def,
			other => panic!("expected impl::show, got {other:?}"),
		};
		match &db.signature(impl_method_def).signature {
			ItemSignature::Function {
				params,
				return_type,
				..
			} => {
				assert_eq!(params.len(), 1);
				assert_eq!(params[0].ty, expected_target);
				assert_eq!(*return_type, TypeId::I32);
			}
			other => panic!("expected Function sig, got {other:?}"),
		}
	}
}
