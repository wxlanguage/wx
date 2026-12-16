//! Dispatch candidates collected from declaration identities before any
//! signature is resolved. This deliberately does not inspect type parameter
//! bounds or expand user-written type aliases.

use rustc_hash::FxHashMap;

use codespan_reporting::diagnostic::Diagnostic;
use string_interner::symbol::SymbolU32;

use crate::{
	ast::{self, Spanned, StringInterner},
	diagnostics::{DiagnosticCode, SourceSpan, TextOffset, TextSpan},
	tir::decls::{EnumIdx, FunctionIdx, GlobalIdx, MemoryIdx, StructIdx},
	vfs::FileId,
};

use super::{
	clauses::report_not_a_trait_bound,
	decls::{
		AliasIdx, AstEntry, AstNodeRef, Attributes, DeclKind, Declarations,
		DuplicateDefinitionDiagnostic, InherentImplIdx, IntrinsicDefs, ItemLoc,
		Scope, TraitIdx, TraitImplIdx,
	},
	imports::{report_cannot_use_as_namespace, report_private_identifier},
	paths::{PathResolver, PathTarget},
	resolutions::NameResolutions,
	signatures::Semantics,
	types::{Primitive, Type, TypeIndex},
};

/// The outer, injective part of a resolved type. Type arguments and array
/// elements are intentionally absent: a bucket identifies candidates, not
/// whether a candidate's complete target matches.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(super) enum ImplTarget {
	U8,
	I8,
	U16,
	I16,
	U32,
	I32,
	U64,
	I64,
	F32,
	F64,
	Funcref,
	TypedFuncref,
	V128,
	Vector(Primitive),
	Array,
	Slice,
	Struct(StructIdx),
	Enum(EnumIdx),
	Memory(MemoryIdx),
	Global(GlobalIdx),
	Function(FunctionIdx),
}

impl ImplTarget {
	/// The bucket of the impls written for `target`, or generated for it: a
	/// struct, an enum, one of core's primitive aliases, a memory, a global
	/// or a function. `None` for any other declaration.
	pub(super) fn of_declaration(
		decls: &Declarations,
		target: ItemLoc,
	) -> Option<Self> {
		Some(match target.symbol_kind(decls) {
			DeclKind::Struct(index) => Self::Struct(index),
			DeclKind::Enum(index) => Self::Enum(index),
			DeclKind::Memory(index) => Self::Memory(index),
			DeclKind::Global(index) => Self::Global(index),
			DeclKind::Function(index) => Self::Function(index),
			// A user-written alias (`type Foo = Bar;`) has no identity of its
			// own to dispatch on, only the closed set of core's own bodiless
			// `#[intrinsic]` aliases (`u8`, `funcref`, ...) does.
			DeclKind::TypeAlias(index) => {
				Self::primitive(&decls.intrinsics, index)?
			}
			_ => return None,
		})
	}

	/// The bucket of `alias`, if it's one of core's own `#[intrinsic]`
	/// primitive aliases. The literal kinds have no bucket: nothing can be
	/// implemented on them.
	fn primitive(intrinsics: &IntrinsicDefs, alias: AliasIdx) -> Option<Self> {
		[
			(intrinsics.u8, Self::U8),
			(intrinsics.i8, Self::I8),
			(intrinsics.u16, Self::U16),
			(intrinsics.i16, Self::I16),
			(intrinsics.u32, Self::U32),
			(intrinsics.i32, Self::I32),
			(intrinsics.u64, Self::U64),
			(intrinsics.i64, Self::I64),
			(intrinsics.f32, Self::F32),
			(intrinsics.f64, Self::F64),
			(intrinsics.funcref, Self::Funcref),
			(intrinsics.v128, Self::V128),
		]
		.into_iter()
		.chain(Primitive::ALL.into_iter().map(|lane| {
			(intrinsics.vectors[lane as usize], Self::Vector(lane))
		}))
		.find_map(|(slot, target)| (slot == Some(alias)).then_some(target))
	}

	pub(super) fn from_type(ty: &Type) -> Option<Self> {
		Some(match ty {
			Type::U8 => Self::U8,
			Type::I8 => Self::I8,
			Type::U16 => Self::U16,
			Type::I16 => Self::I16,
			Type::U32 => Self::U32,
			Type::I32 => Self::I32,
			Type::U64 => Self::U64,
			Type::I64 => Self::I64,
			Type::F32 => Self::F32,
			Type::F64 => Self::F64,
			Type::Funcref => Self::Funcref,
			Type::TypedFuncref { .. } => Self::TypedFuncref,
			Type::V128 => Self::V128,
			Type::Vector { lane } => Self::Vector(*lane),
			Type::Array { .. } => Self::Array,
			Type::Slice { .. } => Self::Slice,
			Type::Struct { struct_index, .. } => Self::Struct(*struct_index),
			Type::Enum { enum_index, .. } => Self::Enum(*enum_index),
			Type::Memory { memory_index, .. } => Self::Memory(*memory_index),
			Type::Global { global_index, .. } => Self::Global(*global_index),
			Type::Function { func_index, .. } => Self::Function(*func_index),
			Type::Error
			| Type::InferVar(_)
			| Type::Never
			| Type::ConstInt
			| Type::ConstFloat
			| Type::ConstChar
			| Type::Tuple { .. }
			| Type::Pointer { .. }
			| Type::GenericParam { .. }
			| Type::Alias { .. }
			| Type::IntValue { .. }
			| Type::CharValue(_)
			| Type::ConstRef { .. }
			| Type::Singleton { .. } => return None,
		})
	}
}

#[derive(Clone, Copy)]
pub(super) struct TraitImplHead {
	pub(super) trait_decl: Option<Spanned<TraitIdx>>,
	/// The declaration the impl is for, when its written target resolved.
	pub(super) target: Option<Spanned<ItemLoc>>,
}

pub(super) struct ImplDispatch {
	inherent: FxHashMap<ImplTarget, Vec<InherentImplIdx>>,
	traits: FxHashMap<ImplTarget, Vec<(TraitIdx, TraitImplIdx)>>,
	inherent_targets: Vec<Option<Spanned<ItemLoc>>>,
	trait_headers: Vec<TraitImplHead>,
}

struct ImplDispatchBuilder<'a, 'ast> {
	diagnostics: &'a mut Vec<Diagnostic<FileId>>,
	resolutions: &'a mut NameResolutions,
	strings: &'a StringInterner,
	decls: &'a Declarations,
	ast_nodes: &'a [AstEntry],
	asts: &'ast [ast::AST],
	inherent: FxHashMap<ImplTarget, Vec<InherentImplIdx>>,
	traits: FxHashMap<ImplTarget, Vec<(TraitIdx, TraitImplIdx)>>,
	inherent_targets: Vec<Option<Spanned<ItemLoc>>>,
	trait_headers: Vec<TraitImplHead>,
}

impl IntrinsicDefs {
	/// Whether `ty` has `trait_index` by the compiler's rule: a typed
	/// function reference is a `Call`; every pointer is a `Pointer`; every
	/// vector type is a `Vector`, and every primitive its `Lane`; every
	/// slice and array (`[T]`, `[T; N]`) is a `Slice`, and an array an
	/// `Array`. `None` when the rule says nothing about the pair. `Eq` and
	/// `PartialEq` are the solver's (`structural_equality`), since a tuple's
	/// answer depends on its elements'.
	pub(super) fn implements_structurally(
		&self,
		ty: &Type,
		trait_index: TraitIdx,
	) -> Option<bool> {
		let this = Some(trait_index);
		if this == self.copy {
			return match *ty {
				Type::U8
				| Type::I8
				| Type::U16
				| Type::I16
				| Type::U32
				| Type::I32
				| Type::U64
				| Type::I64
				| Type::F32
				| Type::F64
				| Type::V128
				| Type::Vector { .. }
				| Type::Funcref
				| Type::TypedFuncref { .. }
				| Type::Function { .. }
				| Type::Memory { .. }
				| Type::Global { .. }
				| Type::Enum { .. }
				| Type::Never
				| Type::Singleton { .. } => Some(true),
				Type::Pointer { .. }
				| Type::Slice { .. }
				| Type::Array { .. } => Some(false),
				_ => None,
			};
		}
		let is_array = match *ty {
			Type::TypedFuncref { .. } => {
				return (this == self.call).then_some(true);
			}
			Type::Pointer { .. } => {
				return (this == self.pointer).then_some(true);
			}
			Type::Vector { .. } => {
				return (this == self.vector).then_some(true);
			}
			Type::U8
			| Type::I8
			| Type::U16
			| Type::I16
			| Type::U32
			| Type::I32
			| Type::U64
			| Type::I64
			| Type::F32
			| Type::F64 => return (this == self.lane).then_some(true),
			Type::Slice { .. } => false,
			Type::Array { .. } => true,
			_ => return None,
		};
		if this == self.slice {
			Some(true)
		} else if this == self.array {
			Some(is_array)
		} else {
			None
		}
	}
}

impl ImplDispatch {
	pub(super) fn build(
		diagnostics: &mut Vec<Diagnostic<FileId>>,
		resolutions: &mut NameResolutions,
		strings: &StringInterner,
		decls: &Declarations,
		ast_nodes: &[AstEntry],
		asts: &[ast::AST],
	) -> Self {
		ImplDispatchBuilder::new(
			diagnostics,
			resolutions,
			strings,
			decls,
			ast_nodes,
			asts,
		)
		.build()
	}

	pub(super) fn inherent_target(
		&self,
		index: InherentImplIdx,
	) -> Option<Spanned<ItemLoc>> {
		self.inherent_targets[usize::from(index)]
	}

	pub(super) fn trait_header(&self, index: TraitImplIdx) -> TraitImplHead {
		self.trait_headers[usize::from(index)]
	}

	pub(super) fn inherent_candidates(
		&self,
		target: ImplTarget,
	) -> &[InherentImplIdx] {
		self.inherent.get(&target).map(Vec::as_slice).unwrap_or(&[])
	}

	pub(super) fn trait_candidates(
		&self,
		target: ImplTarget,
	) -> &[(TraitIdx, TraitImplIdx)] {
		self.traits.get(&target).map(Vec::as_slice).unwrap_or(&[])
	}

	#[cfg(test)]
	pub(super) fn is_empty(&self) -> bool {
		self.inherent.is_empty() && self.traits.is_empty()
	}
}

impl<'a, 'ast> ImplDispatchBuilder<'a, 'ast> {
	fn new(
		diagnostics: &'a mut Vec<Diagnostic<FileId>>,
		resolutions: &'a mut NameResolutions,
		strings: &'a StringInterner,
		decls: &'a Declarations,
		ast_nodes: &'a [AstEntry],
		asts: &'ast [ast::AST],
	) -> Self {
		Self {
			diagnostics,
			resolutions,
			strings,
			decls,
			ast_nodes,
			asts,
			inherent: FxHashMap::default(),
			traits: FxHashMap::default(),
			inherent_targets: vec![None; decls.inherent_impls.len()],
			trait_headers: vec![
				TraitImplHead {
					trait_decl: None,
					target: None,
				};
				decls.trait_impls.len()
			],
		}
	}

	fn build(mut self) -> ImplDispatch {
		let ast_nodes = self.ast_nodes;
		let decls = self.decls;
		let asts = self.asts;
		for entry in ast_nodes {
			let ast = &asts[entry.file_id.as_usize()];
			match &entry.node {
				AstNodeRef::InherentImplBlock { item, block_index } => {
					let ast::Item::InherentImpl {
						target: target_path,
						..
					} = &ast.item(*item)
					else {
						unreachable!()
					};
					let Ok((target, bucket)) = self.resolve_target(
						entry.file_id,
						entry.namespace,
						target_path,
						ast.generic_params(*item),
					) else {
						continue;
					};
					let target = Spanned {
						inner: target,
						span: target_path.span(ast),
					};
					self.inherent_targets[usize::from(*block_index)] =
						Some(target);
					self.check_inherent_impl_locality(
						entry.file_id,
						entry.namespace,
						target,
					);
					self.register_inherent(bucket, *block_index, entry.file_id);
				}
				AstNodeRef::TraitImplBlock { item, block_index } => {
					let ast::Item::TraitImpl {
						trait_name,
						target: target_path,
						..
					} = &ast.item(*item)
					else {
						unreachable!()
					};
					let target = self
						.resolve_target(
							entry.file_id,
							entry.namespace,
							target_path,
							ast.generic_params(*item),
						)
						.ok()
						.map(|(inner, bucket)| {
							let span = target_path.span(ast);
							(Spanned { inner, span }, bucket)
						});
					// An impl of a trait only the compiler implements is
					// reported and implements nothing, as one of an
					// unresolved trait.
					let trait_idx = match self.resolve_trait(
						entry.file_id,
						entry.namespace,
						trait_name,
					) {
						Some(trait_idx)
							if decls.traits[usize::from(trait_idx)]
								.attributes
								.contains(Attributes::INTRINSIC) =>
						{
							self.report_compiler_implemented_trait(
								entry.file_id,
								Spanned {
									inner: trait_idx,
									span: trait_name.span(ast),
								},
							);
							None
						}
						resolved => resolved,
					};
					self.trait_headers[usize::from(*block_index)] =
						TraitImplHead {
							trait_decl: trait_idx.map(|idx| Spanned {
								inner: idx,
								span: trait_name.span(ast),
							}),
							target: target.map(|(target, _)| target),
						};
					if let (Some(trait_idx), Some((target, bucket))) =
						(trait_idx, target)
					{
						self.check_trait_impl_locality(
							entry.file_id,
							entry.namespace,
							Spanned {
								inner: trait_idx,
								span: trait_name.span(ast),
							},
							target,
						);
						self.register_trait(
							target,
							bucket,
							trait_idx,
							ast.list(trait_name.segments)
								.last()
								.unwrap()
								.ident
								.inner,
							*block_index,
							entry.file_id,
						);
					}
				}
				AstNodeRef::TypeSet {
					typeset_index,
					item,
				} => {
					let ast::Item::TypeSet { name, members, .. } =
						&ast.item(*item)
					else {
						unreachable!()
					};
					let decl = &decls.typesets[usize::from(*typeset_index)];
					let members = ast.list(*members);
					for (member, &impl_index) in
						members.iter().zip(decl.member_impls.iter())
					{
						let target = self
							.resolve_target(
								entry.file_id,
								entry.namespace,
								member,
								ast::List::EMPTY,
							)
							.ok()
							.map(|(inner, bucket)| {
								let span = member.span(ast);
								(Spanned { inner, span }, bucket)
							});
						self.trait_headers[usize::from(impl_index)] =
							TraitImplHead {
								trait_decl: Some(Spanned {
									inner: decl.trait_index,
									span: member.span(ast),
								}),
								target: target.map(|(target, _)| target),
							};
						if let Some((target, bucket)) = target {
							self.register_trait(
								target,
								bucket,
								decl.trait_index,
								name.inner,
								impl_index,
								entry.file_id,
							);
						}
					}
				}
				AstNodeRef::Memory { memory_index, item } => {
					let ast::Item::Memory { name, .. } = &ast.item(*item)
					else {
						unreachable!()
					};
					self.register_memory_impl(
						*memory_index,
						name.span,
						entry.file_id,
					);
				}
				AstNodeRef::ImportedMemory {
					memory_index,
					import_entry,
					..
				} => {
					let ast::ImportEntry::Declaration {
						declaration: ast::ImportDeclaration::Memory { name, .. },
						..
					} = &ast.import_entry(*import_entry)
					else {
						unreachable!()
					};
					self.register_memory_impl(
						*memory_index,
						name.span,
						entry.file_id,
					);
				}
				AstNodeRef::Global { global_index, item } => {
					let ast::Item::Global { name, mut_at, .. } =
						&ast.item(*item)
					else {
						unreachable!()
					};
					self.register_global_impl(
						*global_index,
						name.span,
						*mut_at,
						entry.file_id,
					);
				}
				AstNodeRef::ImportedGlobal {
					global_index,
					import_entry,
					..
				} => {
					let ast::ImportEntry::Declaration {
						declaration:
							ast::ImportDeclaration::Global { name, mut_at, .. },
						..
					} = &ast.import_entry(*import_entry)
					else {
						unreachable!()
					};
					self.register_global_impl(
						*global_index,
						name.span,
						*mut_at,
						entry.file_id,
					);
				}
				AstNodeRef::Function { func_index, .. } => {
					self.register_function_impls(*func_index, entry.file_id);
				}
				AstNodeRef::ImportedFunction { function_index, .. }
				| AstNodeRef::TraitFunction { function_index, .. }
				| AstNodeRef::InherentImplFunction { function_index, .. }
				| AstNodeRef::TraitImplFunction { function_index, .. } => {
					self.register_function_impls(
						*function_index,
						entry.file_id,
					);
				}
				_ => {}
			}
		}
		ImplDispatch {
			inherent: self.inherent,
			traits: self.traits,
			inherent_targets: self.inherent_targets,
			trait_headers: self.trait_headers,
		}
	}

	fn register_trait(
		&mut self,
		target: Spanned<ItemLoc>,
		bucket: ImplTarget,
		trait_idx: TraitIdx,
		trait_name: SymbolU32,
		trait_impl_idx: TraitImplIdx,
		file_id: FileId,
	) {
		let bucket = self.traits.entry(bucket).or_default();
		if let Some(&(_, earlier)) =
			bucket.iter().find(|(idx, _)| *idx == trait_idx)
		{
			let name = self.strings.resolve(trait_name).unwrap();
			let earlier_target =
				self.trait_headers[usize::from(earlier)].target.unwrap();
			self.diagnostics.push(
				Diagnostic::error()
					.with_code(DiagnosticCode::DuplicateTraitImpl.code())
					.with_message(format!(
						"`{name}` is already implemented for this type constructor"
					))
					.with_label(
						SourceSpan::new(file_id, target.span).primary_label(),
					)
					.with_label(
						SourceSpan::new(
							self.decls.trait_impls[usize::from(earlier)]
								.file_id,
							earlier_target.span,
						)
						.secondary_label()
						.with_message("first implementation here"),
					),
			);
			return;
		}
		bucket.push((trait_idx, trait_impl_idx));
	}

	/// Registers a `memory` declaration's synthetic `Memory` impl under its
	/// own `ImplTarget::Memory` bucket. Shared by `AstNodeRef::Memory` and
	/// `AstNodeRef::ImportedMemory` — a memory's target is its own identity
	/// either way, so a locally declared memory and an imported one register
	/// exactly the same way.
	fn register_memory_impl(
		&mut self,
		memory_index: MemoryIdx,
		name_span: TextSpan,
		file_id: FileId,
	) {
		let decls = self.decls;
		let memory_decl = &decls.memories[usize::from(memory_index)];
		let trait_idx = decls.intrinsics.memory.unwrap_or_else(|| {
			panic!(
				"the core package must declare a `Memory` trait — every `memory` declaration needs one to synthesize its impl against"
			)
		});
		self.trait_headers[usize::from(memory_decl.trait_impl_index)] =
			TraitImplHead {
				trait_decl: Some(Spanned {
					inner: trait_idx,
					span: name_span,
				}),
				target: Some(Spanned {
					inner: memory_decl.loc,
					span: name_span,
				}),
			};
		self.register_trait(
			Spanned {
				inner: memory_decl.loc,
				span: name_span,
			},
			ImplTarget::Memory(memory_index),
			trait_idx,
			decls.name(trait_idx).inner,
			memory_decl.trait_impl_index,
			file_id,
		);
	}

	/// Registers a `global` declaration's synthetic `Global` impl (and, for
	/// `global mut`, its `GlobalMut` impl too) under its own
	/// `ImplTarget::Global` bucket. Shared by `AstNodeRef::Global` and
	/// `AstNodeRef::ImportedGlobal`, same reasoning as `register_memory_impl`.
	fn register_global_impl(
		&mut self,
		global_index: GlobalIdx,
		name_span: TextSpan,
		mut_at: Option<TextOffset>,
		file_id: FileId,
	) {
		let decls = self.decls;
		let global_decl = &decls.globals[usize::from(global_index)];
		let global_trait_idx = decls.intrinsics.global.unwrap_or_else(|| {
			panic!(
				"the core package must declare a `Global` trait — every `global` declaration needs one to synthesize its impl against"
			)
		});
		self.trait_headers[usize::from(global_decl.trait_impl_index)] =
			TraitImplHead {
				trait_decl: Some(Spanned {
					inner: global_trait_idx,
					span: name_span,
				}),
				target: Some(Spanned {
					inner: global_decl.loc,
					span: name_span,
				}),
			};
		self.register_trait(
			Spanned {
				inner: global_decl.loc,
				span: name_span,
			},
			ImplTarget::Global(global_index),
			global_trait_idx,
			decls.name(global_trait_idx).inner,
			global_decl.trait_impl_index,
			file_id,
		);
		if let Some(mut_trait_impl_index) = global_decl.mut_trait_impl_index {
			debug_assert!(mut_at.is_some());
			let global_mut_trait_idx =
				decls.intrinsics.global_mut.unwrap_or_else(|| {
					panic!(
						"the core package must declare a `GlobalMut` trait — every `global mut` declaration needs one to synthesize its impl against"
					)
				});
			self.trait_headers[usize::from(mut_trait_impl_index)] =
				TraitImplHead {
					trait_decl: Some(Spanned {
						inner: global_mut_trait_idx,
						span: name_span,
					}),
					target: Some(Spanned {
						inner: global_decl.loc,
						span: name_span,
					}),
				};
			self.register_trait(
				Spanned {
					inner: global_decl.loc,
					span: name_span,
				},
				ImplTarget::Global(global_index),
				global_mut_trait_idx,
				decls.name(global_mut_trait_idx).inner,
				mut_trait_impl_index,
				file_id,
			);
		}
	}

	/// Registers a function's synthetic `Call` and
	/// `Function` impls under its own `ImplTarget::Function` bucket, same
	/// reasoning as `register_global_impl`.
	fn register_function_impls(
		&mut self,
		func_index: FunctionIdx,
		file_id: FileId,
	) {
		let decls = self.decls;
		let function_decl = &decls.functions[usize::from(func_index)];
		let function_impls = function_decl.function_impls;
		let name_span = decls.item(function_decl.loc).name.span;
		let call_trait_idx = decls.intrinsics.call.unwrap_or_else(|| {
			panic!(
				"the core package must declare a `Call` trait — every function needs one to synthesize its impl against"
			)
		});
		let function_trait_idx = decls.intrinsics.function.unwrap_or_else(|| {
			panic!(
				"the core package must declare a `Function` trait — every function needs one to synthesize its impl against"
			)
		});
		for (trait_idx, trait_impl_index) in [
			(call_trait_idx, function_impls.call_impl_index),
			(function_trait_idx, function_impls.function_impl_index),
		] {
			self.trait_headers[usize::from(trait_impl_index)] = TraitImplHead {
				trait_decl: Some(Spanned {
					inner: trait_idx,
					span: name_span,
				}),
				target: Some(Spanned {
					inner: function_decl.loc,
					span: name_span,
				}),
			};
			self.register_trait(
				Spanned {
					inner: function_decl.loc,
					span: name_span,
				},
				ImplTarget::Function(func_index),
				trait_idx,
				decls.name(trait_idx).inner,
				trait_impl_index,
				file_id,
			);
		}
	}

	/// Buckets one inherent impl under `target`, reporting
	/// `DuplicateDefinition` for any member name it shares with an impl
	/// already in the same bucket — the inherent-impl twin of
	/// `register_trait`'s "one trait impl per bucket" rule, except here
	/// it's per member name rather than per whole impl, since ordinary
	/// `impl Foo { }` blocks are just separate sources of members for one
	/// bucket, not competing candidates. Reuses each impl's own
	/// `bindings`/`members` (already built by `decls.rs`) rather than
	/// keeping a second copy of this data just for the check.
	fn register_inherent(
		&mut self,
		bucket: ImplTarget,
		index: InherentImplIdx,
		file_id: FileId,
	) {
		let decls = self.decls;
		let new_impl = &decls.inherent_impls[usize::from(index)];
		let earlier_in_bucket =
			self.inherent.get(&bucket).map(Vec::as_slice).unwrap_or(&[]);

		// Sorted by source position so a diagnostic here can't depend on
		// `HashMap` iteration order.
		let mut new_members: Vec<(SymbolU32, TextSpan)> = new_impl
			.bindings
			.iter()
			.map(|(&name, &member)| {
				(name, new_impl.members[usize::from(member)].span)
			})
			.collect();
		new_members.sort_by_key(|&(_, span)| span.start);

		let enum_variants = match bucket {
			ImplTarget::Enum(enum_index) => Some(
				&decls
					.namespaces
					.symbols(decls.enums[usize::from(enum_index)].namespace)
					.bindings,
			),
			_ => None,
		};

		for (name, span) in new_members {
			let collision = enum_variants
				.and_then(|variants| variants.get(&name))
				.and_then(|binding| binding.target.loc())
				.map(|loc| loc.source_span(&decls.namespaces))
				.or_else(|| {
					earlier_in_bucket.iter().find_map(|&earlier| {
						let earlier_impl =
							&decls.inherent_impls[usize::from(earlier)];
						earlier_impl.bindings.get(&name).map(|&member| {
							SourceSpan::new(
								earlier_impl.file_id,
								earlier_impl.members[usize::from(member)].span,
							)
						})
					})
				});
			if let Some(earlier_span) = collision {
				self.diagnostics.push(
					DuplicateDefinitionDiagnostic {
						strings: self.strings,
						name,
						definitions: (
							earlier_span,
							SourceSpan::new(file_id, span),
						),
					}
					.report(),
				);
			}
		}
		self.inherent.entry(bucket).or_default().push(index);
	}

	/// Inherent members belong to the package defining their target. Builtin
	/// constructors belong to core; named targets keep their declaration's
	/// owner even when reached through an import or a package instance.
	/// Trait impls instead require either their trait or target to be local.
	fn check_inherent_impl_locality(
		&mut self,
		file_id: FileId,
		namespace: Scope,
		target: Spanned<ItemLoc>,
	) {
		let decls = self.decls;
		let target_scope = decls.scope(target.inner);
		if decls.namespaces.scope(target_scope).package_id
			== decls.namespaces.scope(namespace).package_id
		{
			return;
		}
		self.diagnostics.push(
			Diagnostic::error()
				.with_code(DiagnosticCode::ForeignImplTarget.code())
				.with_message(
					"cannot define inherent `impl` for a type outside of the \
					 package where the type is defined",
				)
				.with_label(
					SourceSpan::new(file_id, target.span)
						.primary_label()
						.with_message(
							"impl for type defined outside of package",
						),
				)
				.with_note(
					"consider defining a trait and implementing it for the \
					 type, or wrapping it in a struct of your own and \
					 implementing that instead",
				),
		);
	}

	/// A written impl of a trait only the compiler implements.
	fn report_compiler_implemented_trait(
		&mut self,
		file_id: FileId,
		trait_decl: Spanned<TraitIdx>,
	) {
		let decls = self.decls;
		let name = self
			.strings
			.resolve(decls.name(trait_decl.inner).inner)
			.unwrap();
		self.diagnostics.push(
			Diagnostic::error()
				.with_code(DiagnosticCode::CompilerImplementedTrait.code())
				.with_message(format!(
					"`{name}` is implemented by the compiler"
				))
				.with_label(
					SourceSpan::new(file_id, trait_decl.span)
						.primary_label()
						.with_message("cannot be implemented"),
				)
				.with_label(
					decls
						.declaration_span(
							decls.traits[usize::from(trait_decl.inner)].loc,
						)
						.secondary_label()
						.with_message("declared `#[intrinsic]` here"),
				),
		);
	}

	/// A written trait impl must be anchored in its package by its trait or
	/// its target's outer constructor. Imports and re-exports preserve the
	/// declaration's owner; arguments beneath a foreign head do not make it
	/// local. Generated impls have a local trait (typesets) or target (items).
	fn check_trait_impl_locality(
		&mut self,
		file_id: FileId,
		namespace: Scope,
		trait_decl: Spanned<TraitIdx>,
		target: Spanned<ItemLoc>,
	) {
		let decls = self.decls;
		// The compiler compares every field of an `Eq` type, private ones
		// included, so only the module that declares the type may ask for
		// it.
		if Some(trait_decl.inner) == decls.intrinsics.eq
			&& decls.scope(target.inner) != namespace
		{
			self.diagnostics.push(
				Diagnostic::error()
					.with_code(DiagnosticCode::ForeignTraitImpl.code())
					.with_message(
						"`Eq` must be implemented in the module that declares the type",
					)
					.with_label(
						SourceSpan::new(file_id, target.span)
							.primary_label()
							.with_message("type declared in another module"),
					)
					.with_note(
						"the compiler compares every field, private ones \
						 included; move the impl next to the type",
					),
			);
			return;
		}
		let package = decls.namespaces.scope(namespace).package_id;
		let trait_loc = decls.traits[usize::from(trait_decl.inner)].loc;
		if decls.package_id(trait_loc) == package
			|| decls.package_id(target.inner) == package
		{
			return;
		}
		// As for inherent locality errors, keep the resolved header and
		// candidate for subsequent checking and editor queries.
		self.diagnostics.push(
			Diagnostic::error()
				.with_code(DiagnosticCode::ForeignTraitImpl.code())
				.with_message("cannot implement a foreign trait for a foreign type")
				.with_label(
					SourceSpan::new(file_id, target.span)
						.primary_label()
						.with_message("type constructor defined outside this package"),
				)
				.with_label(
					SourceSpan::new(file_id, trait_decl.span)
						.secondary_label()
						.with_message("trait defined outside this package"),
				)
				.with_note(
					"define the trait or the type constructor in this package, or wrap the type in a local struct",
				),
		);
	}

	fn resolve_target(
		&mut self,
		file_id: FileId,
		namespace: Scope,
		path: &ast::Path,
		params: ast::List<ast::GenericParam>,
	) -> Result<(ItemLoc, ImplTarget), ()> {
		let ast = &self.asts[file_id.as_usize()];
		let segments = ast.list(path.segments);
		if ast
			.list(params)
			.iter()
			.any(|param| param.name().inner == segments[0].ident.inner)
		{
			self.diagnostics.push(
				Diagnostic::error()
					.with_code(DiagnosticCode::InvalidImplTarget.code())
					.with_message(
						"cannot use a type parameter as an impl target",
					)
					.with_label(
						SourceSpan::new(file_id, path.span(ast))
							.primary_label(),
					),
			);
			return Err(());
		}
		let walk = PathResolver::new(
			self.diagnostics,
			self.resolutions,
			self.strings,
			self.decls,
			self.asts,
		)
		.walk_path(file_id, namespace, segments);
		if !walk.is_complete(segments) {
			if let Some(loc) = walk.target.loc() {
				if matches!(
					loc.symbol_kind(self.decls),
					DeclKind::Struct(_)
						| DeclKind::Enum(_)
						| DeclKind::TypeAlias(_)
				) {
					self.diagnostics.push(
						Diagnostic::error()
							.with_code(DiagnosticCode::InvalidImplTarget.code())
							.with_message(
								"cannot use an associated type as an impl target",
							)
							.with_label(
								SourceSpan::new(file_id, path.span(ast))
									.primary_label(),
							)
							.with_note("write the underlying type directly"),
					);
				} else {
					let stopped = &segments[walk.stopped_at as usize];
					self.diagnostics.push(report_cannot_use_as_namespace(
						&self.decls.namespaces,
						self.strings,
						stopped.ident.inner,
						SourceSpan::new(file_id, stopped.ident.span),
						loc,
					));
				}
			}
			return Err(());
		}
		if let PathTarget::Inaccessible(loc) = walk.target {
			let segment = segments.last().unwrap();
			self.diagnostics.push(report_private_identifier(
				&self.decls.namespaces,
				self.strings,
				segment.ident.inner,
				SourceSpan::new(file_id, segment.ident.span),
				Some(loc),
			));
		}
		let definition = walk.target.loc().ok_or(())?;
		let kind = definition.symbol_kind(self.decls);
		// Only a type is written as an impl target; a memory, a global or a
		// function has its impls generated with it.
		let bucket = match kind {
			DeclKind::Struct(_)
			| DeclKind::Enum(_)
			| DeclKind::TypeAlias(_) => {
				ImplTarget::of_declaration(self.decls, definition)
			}
			_ => None,
		};
		let bucket = bucket.ok_or_else(|| {
			self.diagnostics.push(
				Diagnostic::error()
					.with_code(DiagnosticCode::InvalidImplTarget.code())
					.with_message(format!(
						"cannot use {} as an impl target",
						kind.noun()
					))
					.with_label(
						SourceSpan::new(file_id, path.span(ast))
							.primary_label(),
					),
			);
		})?;
		Ok((definition, bucket))
	}

	fn resolve_trait(
		&mut self,
		file_id: FileId,
		namespace: Scope,
		path: &ast::Path,
	) -> Option<TraitIdx> {
		let segments = self.asts[file_id.as_usize()].list(path.segments);
		let definition = PathResolver::new(
			self.diagnostics,
			self.resolutions,
			self.strings,
			self.decls,
			self.asts,
		)
		.resolve_definition(file_id, namespace, segments);
		let loc = definition.ok()?;
		match loc.symbol_kind(self.decls) {
			DeclKind::Trait(idx) => Some(idx),
			other => {
				self.diagnostics.push(report_not_a_trait_bound(
					&self.decls.namespaces,
					file_id,
					self.strings,
					segments.last().unwrap().ident,
					loc,
					other,
				));
				None
			}
		}
	}
}

impl Semantics {
	pub(super) fn impl_target_type(&mut self, target: ImplTarget) -> TypeIndex {
		match target {
			ImplTarget::U8 => TypeIndex::U8,
			ImplTarget::I8 => TypeIndex::I8,
			ImplTarget::U16 => TypeIndex::U16,
			ImplTarget::I16 => TypeIndex::I16,
			ImplTarget::U32 => TypeIndex::U32,
			ImplTarget::I32 => TypeIndex::I32,
			ImplTarget::U64 => TypeIndex::U64,
			ImplTarget::I64 => TypeIndex::I64,
			ImplTarget::F32 => TypeIndex::F32,
			ImplTarget::F64 => TypeIndex::F64,
			ImplTarget::Funcref => TypeIndex::FUNCREF,
			ImplTarget::V128 => TypeIndex::V128,
			ImplTarget::Vector(lane) => TypeIndex::vector(lane),
			ImplTarget::Struct(struct_index) => {
				let pkg_frame = self.package_frame(self.decls.package_id(
					self.decls.structs[usize::from(struct_index)].loc,
				));
				let pkg_args =
					self.generic_frames.identity_args(pkg_frame).to_vec();
				self.types.intern_struct(struct_index, &pkg_args)
			}
			ImplTarget::Enum(enum_index) => {
				let pkg_frame =
					self.package_frame(self.decls.package_id(
						self.decls.enums[usize::from(enum_index)].loc,
					));
				let pkg_args =
					self.generic_frames.identity_args(pkg_frame).to_vec();
				self.types.intern_enum(enum_index, &pkg_args)
			}
			ImplTarget::TypedFuncref
			| ImplTarget::Array
			| ImplTarget::Slice => {
				unreachable!(
					"function reference, array and slice types cannot be path-only impl targets"
				)
			}
			ImplTarget::Memory(_)
			| ImplTarget::Global(_)
			| ImplTarget::Function(_) => unreachable!(
				"memory/global/function impls are never resolved through a written path — see ImplTarget's own doc comment"
			),
		}
	}
}

#[cfg(test)]
mod tests {
	use std::collections::HashMap;

	use indoc::indoc;

	use super::*;
	use crate::ast::Keyword;
	use crate::testing::DiagnosticView;
	use crate::vfs::{self, Files};

	struct TestCase {
		files: Files,
		diagnostics: Vec<Diagnostic<FileId>>,
	}

	impl TestCase {
		fn new(source: &str) -> Self {
			let mut strings = Keyword::create_interner();
			let mut builder = vfs::CompilationUnitBuilder::new(&mut strings);
			builder.load_core();
			let root = builder
				.load_package(
					vfs::AbsolutePath::new("/main.wx"),
					&vfs::VirtualFileSource::from_relative(HashMap::from([(
						"main.wx".to_string(),
						source.to_string(),
					)])),
				)
				.unwrap();
			Self::from_graph(builder.build(root), strings)
		}

		/// Collect declarations and dispatch candidates only: signature and
		/// body checking are not needed to establish an impl's ownership.
		fn from_graph(
			graph: vfs::CompilationUnit,
			mut strings: StringInterner,
		) -> Self {
			DiagnosticView::new(
				"parse/link",
				&graph.collect_diagnostics(),
				&graph.files,
			)
			.assert_no_errors();
			let mut diagnostics = Vec::new();
			let mut resolutions = NameResolutions::default();
			let (decls, ast_nodes) = Declarations::build(
				&graph.packages,
				&graph.asts,
				&graph.files,
				&mut strings,
				&mut diagnostics,
				&mut resolutions,
				graph.core_package,
				graph.root_package,
			);
			DiagnosticView::new("declarations", &diagnostics, &graph.files)
				.assert_none();
			ImplDispatch::build(
				&mut diagnostics,
				&mut resolutions,
				&strings,
				&decls,
				&ast_nodes,
				&graph.asts,
			);
			Self {
				files: graph.files,
				diagnostics,
			}
		}

		fn diagnostics(&self) -> DiagnosticView<'_> {
			DiagnosticView::new("impl dispatch", &self.diagnostics, &self.files)
		}

		fn with_dependency(source: &str, dependency: &str) -> Self {
			let mut strings = Keyword::create_interner();
			let name = strings.get_or_intern("dep");
			let mut builder = vfs::CompilationUnitBuilder::new(&mut strings);
			builder.load_core();
			let workspace =
				vfs::VirtualFileSource::from_relative(HashMap::from([
					("main.wx".to_string(), source.to_string()),
					("dep.wx".to_string(), dependency.to_string()),
				]));
			let dep = builder
				.load_package(vfs::AbsolutePath::new("/dep.wx"), &workspace)
				.unwrap();
			let root = builder
				.load_package(vfs::AbsolutePath::new("/main.wx"), &workspace)
				.unwrap();
			builder.add_dependency(root, name, dep);
			Self::from_graph(builder.build(root), strings)
		}
	}

	/// The compiler compares every field of an `Eq` type, so only the
	/// module declaring the type implements it, private fields or not.
	#[test]
	fn an_eq_impl_is_written_in_the_types_module() {
		let source = indoc! {"
			mod inner {
				pub struct Token(pub id: u32);
				pub struct Local(pub id: u32);
				impl Local: Eq {}
			}
			impl inner::Token: Eq {}
		"};
		let case = TestCase::new(source);
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::ForeignTraitImpl]);
		case.diagnostics().assert_error_saying(
			"`Eq` must be implemented in the module that declares the type",
		);
	}

	#[test]
	fn trait_impl_locality_requires_a_local_trait_or_outer_constructor() {
		const DEPENDENCY: &str = indoc! {"
			pub trait Foreign {}
			pub struct Wrap<T>(value: T);
			pub enum Kind(value: u8) { A = 0 }
		"};
		for implementation in [
			"impl i32: dep::Foreign {}",
			"impl dep::Kind: dep::Foreign {}",
			"impl dep::Wrap<Local>: dep::Foreign {}",
			"use dep::Foreign as ImportedTrait; use dep::Kind as ImportedType;
			 impl ImportedType: ImportedTrait {}",
			"pub use dep::Foreign as ReexportedTrait;
			 pub use dep::Kind as ReexportedType;
			 impl ReexportedType: ReexportedTrait {}",
			"mod nested { impl super::dep::Kind: super::dep::Foreign {} }",
		] {
			let source = format!(
				"use package(\"dep\") as dep; struct Local(); {implementation}"
			);
			let case = TestCase::with_dependency(&source, DEPENDENCY);
			case.diagnostics()
				.assert_codes(&[DiagnosticCode::ForeignTraitImpl]);
		}
	}

	#[test]
	fn trait_impl_locality_allows_either_local_declaration() {
		const DEPENDENCY: &str = indoc! {"
			pub trait Foreign {}
			pub struct Wrap<T>(value: T);
			pub enum Kind(value: u8) { A = 0 }
		"};
		for implementation in [
			"impl i32: Ours {}",
			"impl dep::Kind: Ours {}",
			"impl dep::Wrap<Local<()>>: Ours {}",
			"impl Local<dep::Kind>: dep::Foreign {}",
			"impl Kind: dep::Foreign {}",
			"impl<T> Local<T>: dep::Foreign {}",
			"impl<T> Local<T>: Ours {}",
			"mod nested {
				use super::Ours as ImportedTrait;
				impl i32: ImportedTrait {}
			}",
			"mod nested { impl super::Kind: super::dep::Foreign {} }",
		] {
			let source = format!(
				"use package(\"dep\") as dep;
				 trait Ours {{}} struct Local<T>(value: T);
				 enum Kind(value: u8) {{ A = 0 }}
				 {implementation}"
			);
			let case = TestCase::with_dependency(&source, DEPENDENCY);
			case.diagnostics().assert_none();
		}
	}

	#[test]
	fn trait_impl_locality_diagnostic_labels_both_foreign_declarations() {
		let source = r#"use package("dep") as dep; impl i32: dep::Foreign {}"#;
		let case = TestCase::with_dependency(source, "pub trait Foreign {}");
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::ForeignTraitImpl]);
		let diagnostic = &case.diagnostics[0];
		assert_eq!(
			diagnostic.message,
			"cannot implement a foreign trait for a foreign type"
		);
		assert_eq!(diagnostic.labels.len(), 2);
		for (label, text, message) in [
			(
				&diagnostic.labels[0],
				"i32",
				"type constructor defined outside this package",
			),
			(
				&diagnostic.labels[1],
				"dep::Foreign",
				"trait defined outside this package",
			),
		] {
			let file = case.files.get(label.file_id).unwrap();
			assert_eq!(&file.source[label.range.clone()], text);
			assert_eq!(label.message, message);
		}
	}

	#[test]
	fn trait_impl_locality_preserves_shallow_duplicate_checking() {
		let case = TestCase::new(
			"trait Ours {} struct Wrap<T>(value: T);
			 impl Wrap<u8>: Ours {}
			 impl Wrap<u16>: Ours {}",
		);
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::DuplicateTraitImpl]);
	}

	#[test]
	fn trait_impl_locality_treats_primitives_and_core_types_as_foreign() {
		for target in [
			"u8", "i8", "u16", "i16", "u32", "i32", "u64", "i64", "f32", "f64",
			"funcref", "Bool", "Char",
		] {
			let source = format!(
				"use package(\"dep\") as dep;
				 use core::{target} as Imported;
				 impl Imported: dep::Foreign {{}}"
			);
			let case =
				TestCase::with_dependency(&source, "pub trait Foreign {}");
			case.diagnostics()
				.assert_codes(&[DiagnosticCode::ForeignTraitImpl]);
		}
	}

	#[test]
	fn trait_impl_locality_is_package_wide_not_file_local() {
		let mut strings = Keyword::create_interner();
		let mut builder = vfs::CompilationUnitBuilder::new(&mut strings);
		builder.load_core();
		let workspace = vfs::VirtualFileSource::from_relative(HashMap::from([
			(
				"main.wx".to_string(),
				"mod definitions;
					 use definitions::LocalTrait as Imported;
					 impl i32: Imported {}
					 impl definitions::LocalType: core::PartialEq {
						 func eq(self: Self, other: Self) -> Bool { Bool::True }
					 }"
				.to_string(),
			),
			(
				"definitions.wx".to_string(),
				"pub trait LocalTrait {} pub struct LocalType();".to_string(),
			),
		]));
		let root = builder
			.load_package(vfs::AbsolutePath::new("/main.wx"), &workspace)
			.unwrap();
		let case = TestCase::from_graph(builder.build(root), strings);
		case.diagnostics().assert_none();
	}

	#[test]
	fn trait_impl_locality_does_not_add_errors_for_invalid_targets() {
		for implementation in [
			"impl<T> T: dep::Foreign {}",
			"type Alias = i32; impl Alias: dep::Foreign {}",
		] {
			let source =
				format!("use package(\"dep\") as dep; {implementation}");
			let case =
				TestCase::with_dependency(&source, "pub trait Foreign {}");
			case.diagnostics()
				.assert_codes(&[DiagnosticCode::InvalidImplTarget]);
		}
	}

	#[test]
	fn inherent_impl_locality_rejects_foreign_targets_through_imports() {
		const SOURCE: &str = indoc! {r#"
			use package("dep") as dep;
			use dep::Point as Imported;
			impl Imported {}
			mod nested {
				impl super::dep::Kind {}
			}
			trait Extension {}
			impl Imported: Extension {}
			impl dep::Kind: Extension {}
		"#};
		let mut strings = Keyword::create_interner();
		let name = strings.get_or_intern("dep");
		let mut builder = vfs::CompilationUnitBuilder::new(&mut strings);
		builder.load_core();
		let workspace = vfs::VirtualFileSource::from_relative(HashMap::from([
			("main.wx".to_string(), SOURCE.to_string()),
			(
				"dep.wx".to_string(),
				indoc! {"
				pub struct Point();
				pub enum Kind(value: u8) { A = 0 }
				impl Point {}
				mod nested { impl super::Kind {} }
			"}
				.to_string(),
			),
		]));
		let dep = builder
			.load_package(vfs::AbsolutePath::new("/dep.wx"), &workspace)
			.unwrap();
		let root = builder
			.load_package(vfs::AbsolutePath::new("/main.wx"), &workspace)
			.unwrap();
		builder.add_dependency(root, name, dep);
		let graph = builder.build(root);
		let case = TestCase::from_graph(graph, strings);
		case.diagnostics().assert_codes(&[
			DiagnosticCode::ForeignImplTarget,
			DiagnosticCode::ForeignImplTarget,
		]);
		for (diagnostic, target) in case
			.diagnostics
			.iter()
			.zip(["Imported", "super::dep::Kind"])
		{
			assert_eq!(
				diagnostic.severity,
				codespan_reporting::diagnostic::Severity::Error
			);
			assert_eq!(
				diagnostic.message,
				"cannot define inherent `impl` for a type outside of the package where the type is defined"
			);
			assert_eq!(diagnostic.labels.len(), 1);
			let label = &diagnostic.labels[0];
			assert_eq!(
				label.style,
				codespan_reporting::diagnostic::LabelStyle::Primary
			);
			let file = case.files.get(label.file_id).unwrap();
			assert_eq!(file.source, SOURCE);
			assert_eq!(&file.source[label.range.clone()], target);
			assert_eq!(
				label.message,
				"impl for type defined outside of package"
			);
			assert_eq!(
				diagnostic.notes,
				[
					"consider defining a trait and implementing it for the type, or wrapping it in a struct of your own and implementing that instead"
				]
			);
		}
	}

	#[test]
	fn inherent_impl_locality_allows_other_files_of_the_defining_package() {
		let mut strings = Keyword::create_interner();
		let mut builder = vfs::CompilationUnitBuilder::new(&mut strings);
		builder.load_core();
		let workspace = vfs::VirtualFileSource::from_relative(HashMap::from([
			(
				"main.wx".to_string(),
				indoc! {"
				mod geom;
				use geom::Point;
				impl<T: StackValue> Point<T> {}
				mod nested { impl super::geom::Kind {} }
			"}
				.to_string(),
			),
			(
				"geom.wx".to_string(),
				"pub struct Point<T>(a: T); pub enum Kind(value: u8) { A = 0 }"
					.to_string(),
			),
		]));
		let root = builder
			.load_package(vfs::AbsolutePath::new("/main.wx"), &workspace)
			.unwrap();
		let graph = builder.build(root);
		let case = TestCase::from_graph(graph, strings);
		case.diagnostics().assert_none();
	}

	#[test]
	fn inherent_impl_locality_reserves_primitives_and_core_types_for_core() {
		for target in [
			"u8", "i8", "u16", "i16", "u32", "i32", "u64", "i64", "f32", "f64",
			"funcref", "Bool", "Char",
		] {
			let case = TestCase::new(&format!(
				"use core::{target} as Imported; impl Imported {{}} \
				 trait Extension {{}} impl Imported: Extension {{}}"
			));
			case.diagnostics()
				.assert_codes(&[DiagnosticCode::ForeignImplTarget]);
		}
	}

	#[test]
	fn inherent_impl_locality_allows_core_to_implement_its_builtins() {
		let source = indoc! {"
			type u8; type u32; type funcref;
			enum Bool(value: u8) { False = 0, True = 1 }
			struct Char(value: u32);
			mod nested {
				impl u8 {} impl u32 {} impl funcref {}
				impl Bool {} impl Char {}
			}
		"};
		let mut strings = Keyword::create_interner();
		let mut builder = vfs::CompilationUnitBuilder::new(&mut strings);
		let root = builder
			.load_package(
				vfs::AbsolutePath::new("/main.wx"),
				&vfs::VirtualFileSource::from_relative(HashMap::from([(
					"main.wx".to_string(),
					source.to_string(),
				)])),
			)
			.unwrap();
		builder.set_core(root);
		let case = TestCase::from_graph(builder.build(root), strings);
		case.diagnostics().assert_none();
	}

	#[test]
	fn inherent_member_clashing_with_enum_variant_is_duplicate() {
		for member in
			["const A: u8 = 7;", "func A() -> u8 { 7 }", "type A = u8;"]
		{
			let source =
				format!("enum E(u8) {{ A = 1 }} impl E {{ {member} }}");
			TestCase::new(&source)
				.diagnostics()
				.assert_codes(&[DiagnosticCode::DuplicateDefinition]);
		}
	}
}
