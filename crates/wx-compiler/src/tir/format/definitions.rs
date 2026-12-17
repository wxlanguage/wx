//! Renders definitions, and the control-flow constructs that have
//! signatures of their own, as `wx` source: what a declaration reads as
//! where it is written, or the compact form a list of them shows.
//!
//! Built on [`TypeFormatter`] and [`BoundFormatter`]; a definition's owner
//! (its trait or impl) is rendered separately, so a caller decides whether
//! to show it.

use std::fmt::Write as _;

use string_interner::symbol::SymbolU32;

use crate::ast::{Keyword, Spanned, StringInterner};
use crate::tir::ItemLoc;
use crate::tir::clauses::AssumptionEnvIdx;
use crate::tir::decls::PackageInstanceIdx;
use crate::tir::format::TypeFormatter;
use crate::tir::signatures::ResultOrigin;
use crate::tir::typecheck::InferenceTable;
use crate::tir::{
	AliasIdx, Body, BodyOwner, ConstIdx, ConstScalar, DeclKind, Definition,
	EnumIdx, FieldIdx, FieldOwner, FunctionIdx, GenericFrameIdx,
	GenericFrameOwner, ItemPath, MemberKind, MemberOwner, ParamKind, Reference,
	ScopeIdx, Semantics, StructIdx, TargetIdx, Type, TypeIndex, TypeList,
	TypesetIdx, Val, Visibility,
};

/// Each definition is written as read in its own scope: a type of its
/// signature or body names a trait member the way that scope resolves it.
#[derive(Clone, Copy)]
pub struct DefinitionFormatter<'a> {
	sema: &'a Semantics,
	strings: &'a StringInterner,
	/// The assumptions of the scope being written (`TypeFormatter::env`).
	env: AssumptionEnvIdx,
	/// The inference table of the body being written, whose types may hold
	/// its variables (`TypeFormatter::with_infer`).
	infer: Option<&'a InferenceTable>,
}

impl Semantics {
	pub fn definition_formatter<'a>(
		&'a self,
		strings: &'a StringInterner,
	) -> DefinitionFormatter<'a> {
		DefinitionFormatter {
			sema: self,
			strings,
			env: AssumptionEnvIdx::ROOT,
			infer: None,
		}
	}
}

impl<'a> DefinitionFormatter<'a> {
	/// A definition's signature as `wx` source; its owner is separate context.
	pub fn signature(&self, definition: Definition) -> Option<String> {
		let mut f = String::new();
		self.read_definition(definition)
			.write_signature(&mut f, definition)?;
		Some(f)
	}

	/// `ty`, a type of `definition`'s, as read where it is declared.
	pub fn declared_type(
		&self,
		definition: Definition,
		ty: TypeIndex,
	) -> String {
		self.read_definition(definition).types().display_type(ty)
	}

	/// The signature of the `break`, `continue` or `return` `reference` is:
	/// the values it takes, which its target gives, and `!`, since it never
	/// falls through. `None` for any other reference.
	pub fn jump(&self, reference: Reference) -> Option<String> {
		let sema = self.sema;
		let owner = match reference {
			Reference::Break { owner, .. }
			| Reference::Continue { owner, .. } => owner,
			Reference::Return { function } => BodyOwner::Function(function),
			_ => return None,
		};
		let this = self.read_in_body(owner);
		let mut f = String::new();
		match reference {
			Reference::Break { owner, target } => {
				let body = sema.owner_body(owner)?;
				this.write_labelled(&mut f, Keyword::Break, body, target);
				f.push('(');
				this.write_values(&mut f, body.target_type(target));
			}
			Reference::Continue { owner, target } => {
				let body = sema.owner_body(owner)?;
				this.write_labelled(&mut f, Keyword::Continue, body, target);
				f.push('(');
				this.write_loop_params(&mut f, body, body.target_scope(target));
			}
			Reference::Return { function } => {
				f.push_str(Keyword::Return.as_str());
				f.push('(');
				let result = sema.functions[usize::from(function)]
					.return_type()
					.as_written();
				this.write_values(&mut f, result);
			}
			_ => return None,
		}
		this.write_result(&mut f, TypeIndex::NEVER);
		Some(f)
	}

	/// The signature of an `if` or a `match` in `owner`'s body: the value it
	/// branches on and the value its branches give.
	pub fn branch(
		&self,
		owner: BodyOwner,
		keyword: Keyword,
		on: TypeIndex,
		result: TypeIndex,
	) -> String {
		let this = self.read_in_body(owner);
		let mut f = String::from(keyword.as_str());
		f.push('(');
		this.write_values(&mut f, on);
		this.write_result(&mut f, result);
		f
	}

	/// A declaration's compact form, for a list of declarations: what the
	/// name declares, never a type, since a function's, a constructor's or a
	/// global's type is its own. Parameters are listed by type, and only
	/// `self` keeps its name; type parameters by name. `None` for a name that
	/// is a value (a local, a constant), which its type describes.
	pub fn summary(&self, definition: Definition) -> Option<String> {
		let mut f = String::new();
		self.read_definition(definition)
			.write_summary(&mut f, definition)?;
		Some(f)
	}

	/// The names of `path`'s steps, joined by `::`: `shapes::Point::origin`.
	/// Its package is not named; a caller writes the prefix its view of the
	/// package gives it.
	pub fn path(&self, path: &ItemPath) -> String {
		self.sema.decls.path_text(path, self.strings)
	}

	/// The trait or impl enclosing a member (a function, a constant or an
	/// associated type), as its header reads; `None` for anything free.
	pub fn owner(&self, definition: Definition) -> Option<String> {
		let decls = &self.sema.decls;
		let owner = match definition {
			Definition::Item(loc) => self.sema.member_owner(loc),
			Definition::Member(
				MemberKind::Function(index) | MemberKind::Method(index),
			) => decls.functions[usize::from(index)].owner,
			Definition::Member(MemberKind::Constant(index)) => {
				decls.constants[usize::from(index)].owner
			}
			Definition::Member(MemberKind::AssociatedType(index)) => {
				decls.aliases[usize::from(index)].owner
			}
			_ => return None,
		};
		let mut f = String::new();
		self.write_member_owner(&mut f, owner)?;
		Some(f)
	}

	fn write_signature(
		&self,
		f: &mut String,
		definition: Definition,
	) -> Option<()> {
		let sema = self.sema;
		match definition {
			Definition::Item(key) => match sema.declaration_kind(key) {
				DeclKind::Function(function) => {
					self.write_function(f, function)
				}
				DeclKind::Struct(index) => self.write_structure(f, index),
				DeclKind::Enum(index) => self.write_enumeration(f, index),
				DeclKind::Const(index) => self.write_constant(f, index),
				DeclKind::PackageConst(index) => {
					let param = &sema.decls.package_params[usize::from(index)];
					let frame = sema.package_frame(param.package);
					let ty = sema
						.generic_frames
						.const_param_type_at(frame, param.index)?;
					f.push_str("package ");
					self.write_const_param(
						f,
						sema.decls.item(param.loc).name,
						ty,
					);
					if let Some(default) =
						sema.package_param_defaults[usize::from(index)]
					{
						f.push_str(" = ");
						self.write_type(f, default);
					}
				}
				DeclKind::PackageType(index) => {
					let param = &sema.decls.package_params[usize::from(index)];
					f.push_str("package type ");
					f.push_str(self.name(sema.decls.item(param.loc).name));
					self.write_bounds_of(
						f,
						Definition::GenericParam {
							frame: sema.package_frame(param.package),
							index: param.index,
						},
					);
					if let Some(default) =
						sema.package_param_defaults[usize::from(index)]
					{
						f.push_str(" = ");
						self.write_type(f, default);
					}
				}
				DeclKind::TypeAlias(index) => {
					let alias = &sema.decls.aliases[usize::from(index)];
					let signature = sema.alias(index)?;
					let value = signature.value?;
					let name = self.name(sema.decls.item(alias.loc).name);
					f.push_str("type ");
					f.push_str(name);
					let head_end = f.len();
					let own = sema.generic_frames.own_frame(
						signature.generic_params,
						GenericFrameOwner::TypeAlias(index),
					);
					self.write_generic_params(f, own);
					self.write_bounds_of(f, Definition::Item(alias.loc));
					f.push_str(" = ");
					let target = f.len();
					self.write_type(f, value);
					// A primitive is declared without a body and names
					// itself, which `type i32 = i32` would read as a loop.
					if f[target..] == *name {
						f.truncate(head_end);
					}
				}
				DeclKind::EnumVariant(index) => self.write_variant(f, index)?,
				DeclKind::Trait(index) => {
					let decl = &sema.decls.traits[usize::from(index)];
					f.push_str("trait ");
					f.push_str(self.name(sema.decls.item(decl.loc).name));
					self.write_bounds_of(f, definition);
				}
				DeclKind::TypeSet(index) => {
					self.write_typeset(f, index, definition)
				}
				DeclKind::Memory(index) => {
					let decl = &sema.decls.memories[usize::from(index)];
					let size = sema.alias(decl.size_assoc_type_index)?.value?;
					f.push_str("memory ");
					f.push_str(self.name(sema.decls.item(decl.loc).name));
					f.push_str(": ");
					self.write_type(f, size);
				}
				DeclKind::Global(index) => {
					let decl = &sema.decls.globals[usize::from(index)];
					let value =
						sema.alias(decl.value_assoc_type_index)?.value?;
					f.push_str("global ");
					if decl.mut_trait_impl_index.is_some() {
						f.push_str("mut ");
					}
					f.push_str(self.name(sema.decls.item(decl.loc).name));
					f.push_str(": ");
					self.write_type(f, value);
				}
				DeclKind::AssocType(index) => {
					self.write_associated_type(f, index)
				}
				DeclKind::Import(index) => {
					let decl = &sema.decls.imports[usize::from(index)];
					f.push_str("import \"");
					f.push_str(self.name(decl.external_name));
					f.push_str("\" as ");
					f.push_str(self.name(sema.decls.item(decl.loc).name));
				}
				DeclKind::Module(index) => {
					let decl = &sema.decls.modules[usize::from(index)];
					f.push_str("mod ");
					f.push_str(self.name(sema.decls.item(decl.loc).name));
				}
				DeclKind::PackageInstance(index) => {
					self.write_package_instance(f, key, index)
				}
			},
			Definition::GenericParam { frame, index } => {
				let param =
					sema.generic_frames.params(frame).get(index as usize)?;
				match param.kind {
					ParamKind::Type => {
						f.push_str("type ");
						f.push_str(self.name(param.name));
						self.write_bounds_of(f, definition);
					}
					ParamKind::Const { ty } => {
						self.write_const_param(f, param.name, ty)
					}
				}
			}
			Definition::Member(
				MemberKind::Function(function) | MemberKind::Method(function),
			) => self.write_function(f, function),
			Definition::Member(MemberKind::AssociatedType(index)) => {
				self.write_associated_type(f, index)
			}
			Definition::Member(MemberKind::Constant(index)) => {
				self.write_constant(f, index)
			}
			Definition::InherentImplTarget(index) => {
				let header =
					sema.inherent_impls[usize::from(index)].as_ref()?;
				f.push_str("type Self = ");
				self.write_type(f, header.target().as_written());
			}
			Definition::TraitImplTarget(index) => {
				let header = sema.trait_impls[usize::from(index)].as_ref()?;
				f.push_str("type Self = ");
				self.write_type(f, header.target().as_written());
			}
			Definition::Label { .. } => return None,
			Definition::JumpTarget { owner, target } => {
				let body = sema.owner_body(owner)?;
				let keyword = body.target_kind(target).keyword();
				self.write_labelled(f, keyword, body, target);
				f.push('(');
				self.write_loop_params(f, body, body.target_scope(target));
				self.write_result(f, body.target_type(target));
			}
			Definition::FunctionBody(function) => {
				self.write_function(f, function)
			}
			Definition::Local { owner, local } => {
				let body = sema.owner_body(owner)?;
				let local_data = body.local(local);
				if !body.params().contains(&Some(local)) {
					f.push_str("local ");
				}
				match local_data.mode {
					super::super::ownership::BindingMode::Owned => {
						if local_data.mut_span.is_some() {
							f.push_str("mut ");
						}
					}
					mode => f.push_str(mode.prefix()),
				}
				f.push_str(self.name(local_data.name));
				f.push_str(": ");
				self.write_type(f, local_data.ty);
			}
			Definition::Field { owner, field } => {
				let ty = *sema
					.types
					.list(self.field_types(owner))
					.get(usize::from(field))?;
				sema.decls.fields.name(owner.fields(&sema.decls), field)?;
				self.write_field_declaration(f, owner, field, ty);
			}
			Definition::Parameter {
				function,
				parameter,
			} => {
				let decl = &sema.decls.functions[usize::from(function)];
				let signature = &sema.functions[usize::from(function)];
				let parameter = usize::from(parameter);
				let &ty = sema
					.types
					.list(signature.param_types().as_written())
					.get(parameter)?;
				let name = sema
					.decls
					.params
					.names(decl.params)
					.get(parameter)
					.copied()??;
				f.push_str(
					sema.decls.params.mode(decl.params, parameter).prefix(),
				);
				f.push_str(self.symbol(name));
				f.push_str(": ");
				self.write_type(f, ty);
			}
		}
		Some(())
	}

	fn write_summary(
		&self,
		f: &mut String,
		definition: Definition,
	) -> Option<()> {
		let sema = self.sema;
		let function = match definition {
			Definition::Member(
				MemberKind::Function(function) | MemberKind::Method(function),
			) => function,
			Definition::Item(loc) => match sema.declaration_kind(loc) {
				DeclKind::Function(function) => function,
				DeclKind::Struct(index) => {
					let decl = &sema.decls.structs[usize::from(index)];
					let signature = &sema.structs[usize::from(index)];
					f.push_str("struct ");
					f.push_str(self.name(sema.decls.item(decl.loc).name));
					self.write_generic_param_names(f, signature.generic_params);
					f.push('(');
					write_separated(
						f,
						sema.types.list(signature.field_types().as_written()),
						|f, &ty| self.write_type(f, ty),
					);
					f.push(')');
					return Some(());
				}
				DeclKind::Global(_) | DeclKind::Memory(_) => {
					return self.write_signature(f, definition);
				}
				_ => return None,
			},
			_ => return None,
		};
		let decl = &sema.decls.functions[usize::from(function)];
		let signature = &sema.functions[usize::from(function)];
		f.push_str("func ");
		f.push_str(self.name(sema.decls.item(decl.loc).name));
		self.write_generic_param_names(f, self.own_generic_params(function));
		f.push('(');
		let params = sema
			.types
			.list(signature.param_types().as_written())
			.iter()
			.zip(sema.decls.params.names(decl.params))
			.enumerate();
		write_separated(f, params, |f, (index, (&ty, &name))| {
			f.push_str(sema.decls.params.mode(decl.params, index).prefix());
			if name == Some(Keyword::SelfLower.symbol()) {
				f.push_str("self: ");
			}
			self.write_type(f, ty);
		});
		self.write_function_result(f, function);
		Some(())
	}

	fn name(&self, name: Spanned<SymbolU32>) -> &'a str {
		self.symbol(name.inner)
	}

	fn symbol(&self, symbol: SymbolU32) -> &'a str {
		self.types().symbol(symbol)
	}

	/// Types as this formatter's scope reads them.
	fn types(&self) -> TypeFormatter<'a> {
		self.sema
			.type_formatter_in(self.strings, self.env)
			.with_infer(self.infer)
	}

	fn write_type(&self, f: &mut String, ty: TypeIndex) {
		self.types().write_type(f, ty);
	}

	/// This formatter, writing what is read in `frame`'s scope.
	fn read_in(&self, frame: GenericFrameIdx) -> Self {
		Self {
			env: self.sema.assumption_envs.written(frame),
			infer: None,
			..*self
		}
	}

	/// This formatter, writing what is read in `owner`'s body, with its
	/// inference variables as they were settled.
	fn read_in_body(&self, owner: BodyOwner) -> Self {
		Self {
			env: self
				.sema
				.assumption_envs
				.written(self.sema.owner_scope(owner).generic_frame),
			infer: self.sema.owner_body(owner).map(Body::infer),
			..*self
		}
	}

	/// This formatter, writing what is read where `definition` is declared.
	fn read_definition(&self, definition: Definition) -> Self {
		match definition {
			Definition::Local { owner, .. }
			| Definition::Label { owner, .. }
			| Definition::JumpTarget { owner, .. } => self.read_in_body(owner),
			_ => self.read_in(self.definition_frame(definition)),
		}
	}

	/// The scope `definition` is declared in: its own parameters' frame, or
	/// its package's for a declaration that takes none.
	fn definition_frame(&self, definition: Definition) -> GenericFrameIdx {
		let sema = self.sema;
		let package_of = |loc| sema.package_frame(sema.decls.package_id(loc));
		match definition {
			Definition::Item(loc) => match sema.declaration_kind(loc) {
				DeclKind::Function(function) => {
					sema.functions[usize::from(function)].generic_params
				}
				DeclKind::Struct(index) => {
					sema.structs[usize::from(index)].generic_params
				}
				DeclKind::Const(index) | DeclKind::EnumVariant(index) => {
					sema.constants[usize::from(index)].generic_params
				}
				DeclKind::AssocType(index) | DeclKind::TypeAlias(index) => {
					sema.alias(index).map_or_else(
						|| package_of(loc),
						|alias| alias.generic_params,
					)
				}
				DeclKind::Trait(index) => {
					sema.traits[usize::from(index)].generic_params
				}
				DeclKind::TypeSet(index) => {
					let trait_index =
						sema.decls.typesets[usize::from(index)].trait_index;
					sema.traits[usize::from(trait_index)].generic_params
				}
				DeclKind::Module(_)
				| DeclKind::Import(_)
				| DeclKind::PackageInstance(_)
				| DeclKind::Enum(_)
				| DeclKind::Memory(_)
				| DeclKind::Global(_)
				| DeclKind::PackageType(_)
				| DeclKind::PackageConst(_) => package_of(loc),
			},
			Definition::Member(
				MemberKind::Function(function) | MemberKind::Method(function),
			) => sema.functions[usize::from(function)].generic_params,
			Definition::Member(MemberKind::Constant(index)) => {
				sema.constants[usize::from(index)].generic_params
			}
			Definition::Member(MemberKind::AssociatedType(index)) => self
				.definition_frame(Definition::Item(
					sema.decls.aliases[usize::from(index)].loc,
				)),
			Definition::GenericParam { frame, .. } => frame,
			Definition::Local { owner, .. }
			| Definition::Label { owner, .. }
			| Definition::JumpTarget { owner, .. } => {
				sema.owner_scope(owner).generic_frame
			}
			Definition::FunctionBody(function)
			| Definition::Parameter { function, .. } => {
				sema.functions[usize::from(function)].generic_params
			}
			Definition::Field {
				owner: FieldOwner::Struct(index),
				..
			} => sema.structs[usize::from(index)].generic_params,
			Definition::Field {
				owner: FieldOwner::Enum(index),
				..
			} => package_of(sema.decls.enums[usize::from(index)].loc),
			Definition::InherentImplTarget(index) => sema.inherent_impls
				[usize::from(index)]
			.as_ref()
			.map_or(GenericFrameIdx::ROOT, |header| header.generic_params),
			Definition::TraitImplTarget(index) => sema.trait_impls
				[usize::from(index)]
			.as_ref()
			.map_or(GenericFrameIdx::ROOT, |header| header.generic_params),
		}
	}

	/// The values a value of `ty` is on the stack, as a list: a tuple's
	/// elements, none for `()`, else the value itself.
	fn write_values(&self, f: &mut String, ty: TypeIndex) {
		match *self.sema.types.resolve(ty) {
			Type::Tuple { elements } => write_separated(
				f,
				self.sema.types.list(elements),
				|f, &element| self.write_type(f, element),
			),
			_ => self.write_type(f, ty),
		}
	}

	/// `) -> output`, closing the inputs of a construct's signature.
	fn write_result(&self, f: &mut String, output: TypeIndex) {
		f.push_str(") -> ");
		self.write_type(f, output);
	}

	/// A function's result after its parameters, with the origin it
	/// borrows, if any: `) -> &{self} M::*T`.
	fn write_function_result(&self, f: &mut String, function: FunctionIdx) {
		let sema = self.sema;
		let signature = &sema.functions[usize::from(function)];
		f.push_str(") -> ");
		if let Some(borrow) = signature.result_borrow() {
			let params = sema.decls.functions[usize::from(function)].params;
			f.push_str(borrow.mode.as_str());
			f.push('{');
			match borrow.origin {
				ResultOrigin::Parameter(at) => {
					if let Some(name) =
						sema.decls.params.names(params)[usize::from(at)]
					{
						f.push_str(self.symbol(name));
					}
				}
				ResultOrigin::Static => f.push_str("static"),
			}
			f.push_str("} ");
		}
		self.write_type(f, signature.return_type().as_written());
	}

	/// `keyword :label`, with the label of `target`, if it has one.
	fn write_labelled(
		&self,
		f: &mut String,
		keyword: Keyword,
		body: &Body,
		target: TargetIdx,
	) {
		f.push_str(keyword.as_str());
		if let Some(label) = body.target(target).label {
			f.push_str(" :");
			f.push_str(self.name(label));
		}
	}

	/// A loop's parameters, the locals `scope` declares, as a parameter
	/// list.
	fn write_loop_params(&self, f: &mut String, body: &Body, scope: ScopeIdx) {
		write_separated(f, body.scope_locals(scope), |f, param| {
			let local = body.local(param);
			if local.mut_span.is_some() {
				f.push_str("mut ");
			}
			f.push_str(self.name(local.name));
			f.push_str(": ");
			self.write_type(f, local.ty);
		});
	}

	/// `<T, U>`: the type parameters of `frame` by name, without their
	/// bounds; nothing when it has none.
	fn write_generic_param_names(
		&self,
		f: &mut String,
		frame: GenericFrameIdx,
	) {
		let params = self.sema.generic_frames.params(frame);
		if params.is_empty() {
			return;
		}
		f.push('<');
		write_separated(f, params, |f, param| {
			f.push_str(self.name(param.name))
		});
		f.push('>');
	}

	/// `<T: Bound, const N: u32>`: the parameters of `frame` with their
	/// bounds; nothing when it has none.
	fn write_generic_params(&self, f: &mut String, frame: GenericFrameIdx) {
		let params = self.sema.generic_frames.params(frame);
		if params.is_empty() {
			return;
		}
		f.push('<');
		write_separated(f, params.iter().enumerate(), |f, (index, param)| {
			match param.kind {
				ParamKind::Type => {
					f.push_str(self.name(param.name));
					let index = index as u32;
					self.write_bounds_of(
						f,
						Definition::GenericParam { frame, index },
					);
				}
				ParamKind::Const { ty } => {
					self.write_const_param(f, param.name, ty)
				}
			}
		});
		f.push('>');
	}

	/// `const N: u32`.
	fn write_const_param(
		&self,
		f: &mut String,
		name: Spanned<SymbolU32>,
		ty: TypeIndex,
	) {
		f.push_str("const ");
		f.push_str(self.name(name));
		f.push_str(": ");
		self.write_type(f, ty);
	}

	/// `: Bounds`, the bounds written on `definition`; nothing when it has
	/// none. A trait's own `Self` is bounded by the trait itself.
	fn write_bounds_of(&self, f: &mut String, definition: Definition) {
		let start = f.len();
		f.push_str(": ");
		if let Definition::GenericParam { frame, index: 0 } = definition
			&& let GenericFrameOwner::Trait(trait_index) =
				self.sema.generic_frames.owner(frame)
		{
			f.push_str(self.name(self.sema.decls.name(trait_index)));
			return;
		}
		let bounds = self.sema.written_bounds(definition);
		self.types().bounds().write_bounds(f, &bounds);
		if f.len() == start + 2 {
			f.truncate(start);
		}
	}

	/// `typeset Name: Bounds { A, B }`: its bounds and its members.
	fn write_typeset(
		&self,
		f: &mut String,
		index: TypesetIdx,
		definition: Definition,
	) {
		let decl = &self.sema.decls.typesets[usize::from(index)];
		f.push_str("typeset ");
		f.push_str(self.name(self.sema.decls.item(decl.loc).name));
		self.write_bounds_of(f, definition);
		f.push_str(" { ");
		let members = (decl.member_impls.iter()).filter_map(|&member| {
			let header = self.sema.trait_impls[usize::from(member)].as_ref()?;
			Some(header.target().as_written())
		});
		write_separated(f, members, |f, ty| self.write_type(f, ty));
		f.push_str(" }");
	}

	/// The function's own parameter frame, or the empty root frame when its
	/// signature uses an enclosing impl's or trait's frame instead.
	fn own_generic_params(&self, function: FunctionIdx) -> GenericFrameIdx {
		let frame = self.sema.functions[usize::from(function)].generic_params;
		if frame != GenericFrameIdx::ROOT
			&& self.sema.generic_frames.owner(frame)
				== GenericFrameOwner::Function(function)
		{
			frame
		} else {
			GenericFrameIdx::ROOT
		}
	}

	fn write_function(&self, f: &mut String, function: FunctionIdx) {
		let decl = &self.sema.decls.functions[usize::from(function)];
		let signature = &self.sema.functions[usize::from(function)];
		f.push_str("func ");
		f.push_str(self.name(self.sema.decls.item(decl.loc).name));
		self.write_generic_params(f, self.own_generic_params(function));
		f.push('(');
		let params = (self
			.sema
			.types
			.list(signature.param_types().as_written())
			.iter())
		.zip(self.sema.decls.params.names(decl.params))
		.enumerate();
		write_separated(f, params, |f, (index, (&ty, name))| {
			f.push_str(
				self.sema.decls.params.mode(decl.params, index).prefix(),
			);
			if let Some(name) = name {
				f.push_str(self.symbol(*name));
				f.push_str(": ");
			}
			self.write_type(f, ty);
		});
		self.write_function_result(f, function);
	}

	/// A trait's or an impl's header, an impl's read in its own scope.
	fn write_member_owner(
		&self,
		f: &mut String,
		owner: MemberOwner,
	) -> Option<()> {
		let sema = self.sema;
		match owner {
			MemberOwner::Free => return None,
			MemberOwner::Trait(index) => {
				let decl = &sema.decls.traits[usize::from(index)];
				f.push_str("trait ");
				f.push_str(self.name(sema.decls.item(decl.loc).name));
			}
			MemberOwner::InherentImpl(index) => {
				let header =
					sema.inherent_impls[usize::from(index)].as_ref()?;
				let this = self.read_in(header.generic_params);
				f.push_str("impl");
				this.write_generic_params(
					f,
					sema.generic_frames.own_frame(
						header.generic_params,
						GenericFrameOwner::InherentImpl(index),
					),
				);
				f.push(' ');
				this.write_type(f, header.target().as_written());
			}
			MemberOwner::TraitImpl(index) => {
				let header = sema.trait_impls[usize::from(index)].as_ref()?;
				let trait_index = sema.trait_impl_trait(index)?;
				let decl = &sema.decls.traits[usize::from(trait_index)];
				let this = self.read_in(header.generic_params);
				f.push_str("impl");
				this.write_generic_params(
					f,
					sema.generic_frames.own_frame(
						header.generic_params,
						GenericFrameOwner::TraitImpl(index),
					),
				);
				f.push(' ');
				this.write_type(f, header.target().as_written());
				f.push_str(": ");
				f.push_str(self.name(sema.decls.item(decl.loc).name));
			}
		}
		Some(())
	}

	fn write_structure(&self, f: &mut String, index: StructIdx) {
		let decl = &self.sema.decls.structs[usize::from(index)];
		let signature = &self.sema.structs[usize::from(index)];
		f.push_str("struct ");
		f.push_str(self.name(self.sema.decls.item(decl.loc).name));
		self.write_generic_params(
			f,
			self.sema.generic_frames.own_frame(
				signature.generic_params,
				GenericFrameOwner::Struct(index),
			),
		);
		f.push('(');
		let fields = self.sema.types.list(signature.field_types().as_written());
		write_separated(f, fields.iter().enumerate(), |f, (at, &ty)| {
			let field = FieldIdx::new(at as u32);
			self.write_field_declaration(
				f,
				FieldOwner::Struct(index),
				field,
				ty,
			);
		});
		f.push(')');
	}

	fn write_enumeration(&self, f: &mut String, index: EnumIdx) {
		let decl = &self.sema.decls.enums[usize::from(index)];
		let signature = &self.sema.enums[usize::from(index)];
		f.push_str("enum ");
		f.push_str(self.name(self.sema.decls.item(decl.loc).name));
		f.push('(');
		// The repr as its field is written, `value: u8`; a wider repr is not
		// supported, so its first field is all there is.
		match decl.fields.is_empty() {
			true => self.write_type(f, signature.repr),
			false => self.write_field_declaration(
				f,
				FieldOwner::Enum(index),
				FieldIdx::new(0),
				signature.repr,
			),
		}
		f.push_str(") { .. }");
	}

	/// `const NAME: Type`.
	fn write_constant(&self, f: &mut String, index: ConstIdx) {
		let constant = &self.sema.decls.constants[usize::from(index)];
		let signature = &self.sema.constants[usize::from(index)];
		f.push_str("const ");
		f.push_str(self.name(self.sema.decls.item(constant.loc).name));
		f.push_str(": ");
		self.write_type(f, signature.ty().as_written());
	}

	/// `type Name: Bounds = Value`: a declaration's bounds and default, or
	/// an impl's value.
	fn write_associated_type(&self, f: &mut String, index: AliasIdx) {
		let decl = &self.sema.decls.aliases[usize::from(index)];
		f.push_str("type ");
		f.push_str(self.name(self.sema.decls.item(decl.loc).name));
		self.write_bounds_of(
			f,
			Definition::Member(MemberKind::AssociatedType(index)),
		);
		if let Some(value) = self.sema.aliases[usize::from(index)]
			.as_ref()
			.and_then(|alias| alias.value)
		{
			f.push_str(" = ");
			self.write_type(f, value);
		}
	}

	/// `Enum::Variant = value`, the value the variant has in the enum's repr.
	fn write_variant(&self, f: &mut String, index: ConstIdx) -> Option<()> {
		let variant = &self.sema.decls.constants[usize::from(index)];
		let &Type::Enum { enum_index, .. } = self
			.sema
			.types
			.resolve(self.sema.constants[usize::from(index)].ty().as_written())
		else {
			return None;
		};
		let enum_decl = &self.sema.decls.enums[usize::from(enum_index)];
		let value = integer(self.sema.constant_value(index)?)?;
		f.push_str(self.name(self.sema.decls.item(enum_decl.loc).name));
		f.push_str("::");
		f.push_str(self.name(self.sema.decls.item(variant.loc).name));
		write!(f, " = {value}").expect("writing to a String cannot fail");
		Some(())
	}

	/// The types of `owner`'s fields, in declaration order.
	fn field_types(&self, owner: FieldOwner) -> TypeList {
		match owner {
			FieldOwner::Struct(index) => self.sema.structs[usize::from(index)]
				.field_types()
				.as_written(),
			FieldOwner::Enum(index) => {
				self.sema.enums[usize::from(index)].field_types
			}
		}
	}

	/// A field as it is declared, `pub mut name: Type`; its type alone when
	/// it has no name.
	fn write_field_declaration(
		&self,
		f: &mut String,
		owner: FieldOwner,
		field: FieldIdx,
		ty: TypeIndex,
	) {
		let fields = owner.fields(&self.sema.decls);
		let arena = &self.sema.decls.fields;
		if let Some(name) = arena.name(fields, field) {
			if arena.visibility(fields)[usize::from(field)]
				== Visibility::Public
			{
				f.push_str("pub ");
			}
			if arena.mut_span(fields, field).is_some() {
				f.push_str("mut ");
			}
			f.push_str(self.symbol(name));
			f.push_str(": ");
		}
		self.write_type(f, ty);
	}

	/// `use package("key")::<N = 4, T = u8> as alias`: a package instance
	/// with the arguments it is given. A self-package instance (`package::`)
	/// is named by no name of its own, only by the key each dependent
	/// declares it under; `documentation` says where its source is.
	fn write_package_instance(
		&self,
		f: &mut String,
		loc: ItemLoc,
		index: PackageInstanceIdx,
	) {
		let sema = self.sema;
		let decl =
			&sema.decls.namespaces.package_instances()[usize::from(index)];
		let (key, target) = match decl.kind {
			crate::tir::decls::PackageInstanceKind::SelfPackage(_) => {
				f.push_str("package");
				return;
			}
			crate::tir::decls::PackageInstanceKind::Dependency {
				key,
				package,
			} => (key, Some(package)),
			crate::tir::decls::PackageInstanceKind::Unknown { key } => {
				(key, None)
			}
		};
		f.push_str("use package(\"");
		f.push_str(self.name(key));
		f.push_str("\")");
		if let Some(target) = target {
			let args = sema
				.types
				.list(sema.package_instance_args[usize::from(index)]);
			let params = &sema.decls.package_param_lists[target.as_usize()];
			if !params.is_empty() && params.len() == args.len() {
				f.push_str("::<");
				write_separated(
					f,
					params.iter().zip(args),
					|f, (&param, &arg)| {
						let param =
							&sema.decls.package_params[usize::from(param)];
						f.push_str(self.name(sema.decls.item(param.loc).name));
						f.push_str(" = ");
						self.write_type(f, arg);
					},
				);
				f.push('>');
			}
		}
		f.push_str(" as ");
		f.push_str(self.name(sema.decls.item(loc).name));
	}
}

/// `items`, each written by `write`, separated by `, `.
fn write_separated<T>(
	f: &mut String,
	items: impl IntoIterator<Item = T>,
	mut write: impl FnMut(&mut String, T),
) {
	for (i, item) in items.into_iter().enumerate() {
		if i > 0 {
			f.push_str(", ");
		}
		write(f, item);
	}
}

/// The one integer a constant's value holds, signed as its type reads it.
/// A narrow signed integer is held sign-extended.
fn integer(value: &[ConstScalar]) -> Option<i128> {
	let &[ConstScalar { val, scalar }] = value else {
		return None;
	};
	match (val, scalar.is_signed()) {
		(Val::I32(bits), true) => Some(i128::from(bits as i32)),
		(Val::I32(bits), false) => Some(i128::from(bits)),
		(Val::I64(bits), true) => Some(i128::from(bits as i64)),
		(Val::I64(bits), false) => Some(i128::from(bits)),
		_ => None,
	}
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::testing::DiagnosticView;
	use crate::tir::signatures::tests::source_graph;

	/// A checked single-file package over the embedded core, and its
	/// interner.
	struct Checked {
		strings: StringInterner,
		sema: Semantics,
	}

	impl Checked {
		fn new(source: &str) -> Self {
			let mut strings = Keyword::create_interner();
			let graph = source_graph(source, &mut strings);
			let sema = crate::tir::check(&graph, &mut strings);
			DiagnosticView::new("check", sema.diagnostics(), &graph.files)
				.assert_no_errors();
			Self { strings, sema }
		}

		fn formatter(&self) -> DefinitionFormatter<'_> {
			self.sema.definition_formatter(&self.strings)
		}

		/// The one declaration named `name`, a namespace's or an impl's.
		fn item(&self, name: &str) -> Definition {
			let symbol = self.strings.get(name).expect("a fixture name");
			let decls = &self.sema.decls;
			let functions = decls.functions.iter().map(|decl| decl.loc);
			// A free function is both a namespace's and the function table's.
			let mut found = Vec::new();
			for loc in decls.namespaces.keys().chain(functions) {
				if decls.item(loc).name.inner == symbol && !found.contains(&loc)
				{
					found.push(loc);
				}
			}
			let [loc] = found[..] else {
				panic!("expected one declaration named `{name}`");
			};
			Definition::Item(loc)
		}
	}

	#[test]
	fn a_function_reads_as_declared_and_summarizes_by_parameter_type() {
		let case = Checked::new(
			"func pick<T: Eq>(first: T, second: T) -> T { first }",
		);
		let pick = case.item("pick");
		assert_eq!(
			case.formatter().signature(pick).as_deref(),
			Some("func pick<T: Eq>(first: T, second: T) -> T")
		);
		assert_eq!(
			case.formatter().summary(pick).as_deref(),
			Some("func pick<T>(T, T) -> T")
		);
		assert_eq!(case.formatter().owner(pick), None);
	}

	#[test]
	fn a_signature_names_a_member_as_its_own_scope_resolves_it() {
		let case = Checked::new(
			"trait Memory { type Size: StackValue; }\n\
			 trait Table { type Size: StackValue; }\n\
			 func measure_size<M: Memory>(value: M::Size) -> M::Size { value }\n\
			 func measure_both<M: Memory + Table>(value: <M as Memory>::Size) {}",
		);
		assert_eq!(
			case.formatter()
				.signature(case.item("measure_size"))
				.as_deref(),
			Some("func measure_size<M: Memory>(value: M::Size) -> M::Size")
		);
		assert_eq!(
			case.formatter()
				.signature(case.item("measure_both"))
				.as_deref(),
			Some(
				"func measure_both<M: Memory + Table>(value: <M as Memory>::Size) -> ()"
			)
		);
	}

	#[test]
	fn an_impl_header_is_read_in_the_impls_scope() {
		let case = Checked::new(
			"trait Memory { type Size: StackValue; }\n\
			 struct Wrap<T: StackValue>(value: T);\n\
			 impl<M: Memory> Wrap<M::Size> {\n\
			     func wrapped_size(self: Self) -> M::Size { local Wrap(v) = self; v }\n\
			 }",
		);
		let wrapped = case.item("wrapped_size");
		assert_eq!(
			case.formatter().signature(wrapped).as_deref(),
			Some("func wrapped_size(self: Wrap<M::Size>) -> M::Size")
		);
		assert_eq!(
			case.formatter().owner(wrapped).as_deref(),
			Some("impl<M: Memory> Wrap<M::Size>")
		);
	}

	#[test]
	fn a_struct_keeps_its_fields_visibility_and_mutability() {
		let case = Checked::new("struct Point(x: i32, pub mut y: i32);");
		let point = case.item("Point");
		assert_eq!(
			case.formatter().signature(point).as_deref(),
			Some("struct Point(x: i32, pub mut y: i32)")
		);
		assert_eq!(
			case.formatter().summary(point).as_deref(),
			Some("struct Point(i32, i32)")
		);
	}

	#[test]
	fn a_method_is_rendered_apart_from_its_impl() {
		let case = Checked::new(
			"struct Point(x: i32);\n\
			 impl Point {\n\
			     func horizontal(self: Self) -> i32 { self.x }\n\
			 }",
		);
		let horizontal = case.item("horizontal");
		assert_eq!(
			case.formatter().signature(horizontal).as_deref(),
			Some("func horizontal(self: Point) -> i32")
		);
		assert_eq!(
			case.formatter().owner(horizontal).as_deref(),
			Some("impl Point")
		);
	}

	#[test]
	fn an_associated_type_and_a_constant_name_their_trait_or_impl() {
		let case = Checked::new(
			"trait Sized2 {\n\
			     type Unit;\n\
			     const WIDTH: u32;\n\
			 }\n\
			 struct Meter(value: u32);\n\
			 impl Meter: Sized2 {\n\
			     type Unit = u32;\n\
			     const WIDTH: u32 = 4;\n\
			 }",
		);
		let decls = &case.sema.decls;
		let owners = |name: &str| {
			let symbol = case.strings.get(name).unwrap();
			let mut owners: Vec<_> = (decls.namespaces.keys())
				.filter(|&loc| decls.item(loc).name.inner == symbol)
				.filter_map(|loc| case.formatter().owner(Definition::Item(loc)))
				.collect();
			owners.sort();
			owners
		};
		assert_eq!(owners("Unit"), ["impl Meter: Sized2", "trait Sized2"]);
		assert_eq!(owners("WIDTH"), ["impl Meter: Sized2", "trait Sized2"]);
	}

	#[test]
	fn an_enum_variant_shows_its_value_in_the_repr() {
		let case = Checked::new("enum Kind(value: u8) { A = 0, B }");
		assert_eq!(
			case.formatter().signature(case.item("Kind")).as_deref(),
			Some("enum Kind(value: u8) { .. }")
		);
		assert_eq!(
			case.formatter().signature(case.item("B")).as_deref(),
			Some("Kind::B = 1")
		);
	}

	#[test]
	fn borrowed_parameters_show_their_binding_modes() {
		let case = Checked::new(
			"struct Counter(mut value: u32);\n\
			 impl Counter {\n\
			     func bump_by(&mut self: Self, &amount: u32, extra: u32) {}\n\
			 }",
		);
		let bump_by = case.item("bump_by");
		assert_eq!(
			case.formatter().signature(bump_by).as_deref(),
			Some(
				"func bump_by(&mut self: Counter, &amount: u32, extra: u32) -> ()"
			)
		);
		assert_eq!(
			case.formatter().summary(bump_by).as_deref(),
			Some("func bump_by(&mut self: Counter, &u32, u32) -> ()")
		);
		let Definition::Item(loc) = bump_by else {
			unreachable!()
		};
		let DeclKind::Function(function) = case.sema.declaration_kind(loc)
		else {
			unreachable!()
		};
		assert_eq!(
			case.formatter()
				.signature(Definition::Parameter {
					function,
					parameter: crate::tir::ParamIdx::new(0),
				})
				.as_deref(),
			Some("&mut self: Counter")
		);
		assert_eq!(
			case.formatter()
				.signature(Definition::Parameter {
					function,
					parameter: crate::tir::ParamIdx::new(1),
				})
				.as_deref(),
			Some("&amount: u32")
		);
		assert_eq!(
			case.formatter()
				.signature(Definition::Parameter {
					function,
					parameter: crate::tir::ParamIdx::new(2),
				})
				.as_deref(),
			Some("extra: u32")
		);
	}
}
