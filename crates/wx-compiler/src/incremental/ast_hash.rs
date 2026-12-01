//! Span-free per-item AST fingerprinting (`hash_item_signature` and
//! `hash_item_body`).
//!
//! These functions provide the **intra-file** early-cutoff firewall:
//! - Editing `func foo`'s body changes `item_body_fp(foo)`, while
//!   `item_signature_fp(foo)`, `item_signature_fp(bar)`, and
//!   `item_body_fp(bar)` in the same file all keep identical fingerprints.
//! - Editing comments, blank lines, or moving items around in the file
//!   leaves both signature and body fingerprints unchanged.
//! - Span-only literal nodes (`Float`, `String`, `Char`) hash their literal
//!   source text (never their byte offsets), so changing `"a"` to `"b"` or
//!   `1.5` to `2.5` is always detected.

use string_interner::symbol::SymbolU32;

use crate::ast::{
	AST, Attribute, AttributeValue, BinaryOp, Binding, BlockId,
	BoundExpression, BoundId, Branch, ConstArgument, ConstId, Destructure,
	ExprId, Expression, FunctionParam, FunctionSignature, FunctionTypeParam,
	GenericArgument, GenericBinding, GenericBindingKind, GenericParam,
	ImplItem, ImportDeclaration, ImportEntry, Item, List, Literal, LoopHeader,
	MatchArm, NamedArgument, Ownership, PatId, Path, PathSegment, Pattern,
	PatternElement, PatternField, PatternFieldItem, QualifiedRootId, SegmentId,
	Statement, StmtId, StructField, TraitItem, TypeExpression, TypeId, UnaryOp,
};
use crate::diagnostics::TextSpan;
use crate::symbols::StringInterner;

use super::file_decls::AstDefLoc;
use super::fingerprint::{Fingerprint, StableHasher};

/// Computes a span-free fingerprint of the signature/header of the AST item
/// at `loc`, intentionally excluding any function/const/global/variant body.
pub fn hash_item_signature(
	loc: AstDefLoc,
	ast: &AST,
	source: &str,
	strings: &StringInterner,
) -> Fingerprint {
	let mut h = AstHasher {
		ast,
		source,
		strings,
		hasher: StableHasher::new(),
	};
	h.hash_def_signature(loc);
	h.hasher.finish()
}

/// Computes a span-free fingerprint of the body expression/block of the AST
/// item at `loc`, or `None` if this item has no body.
pub fn hash_item_body(
	loc: AstDefLoc,
	ast: &AST,
	source: &str,
	strings: &StringInterner,
) -> Option<Fingerprint> {
	let mut h = AstHasher {
		ast,
		source,
		strings,
		hasher: StableHasher::new(),
	};
	if h.hash_def_body(loc) {
		Some(h.hasher.finish())
	} else {
		None
	}
}

struct AstHasher<'a> {
	ast: &'a AST,
	source: &'a str,
	strings: &'a StringInterner,
	hasher: StableHasher,
}

impl<'a> AstHasher<'a> {
	#[inline]
	fn sym(&mut self, sym: SymbolU32) {
		let text = self
			.strings
			.resolve(sym)
			.expect("SymbolU32 must belong to the active StringInterner");
		self.hasher.write_str(text);
	}

	#[inline]
	fn opt_sym(&mut self, sym: Option<SymbolU32>) {
		match sym {
			None => self.hasher.write_discriminant(0),
			Some(s) => {
				self.hasher.write_discriminant(1);
				self.sym(s);
			}
		}
	}

	#[inline]
	fn span_text(&mut self, span: TextSpan) {
		self.hasher.write_str(span.extract_str(self.source));
	}

	fn hash_def_signature(&mut self, loc: AstDefLoc) {
		match loc {
			AstDefLoc::Item(item_id) => {
				self.hasher.write_discriminant(0);
				match self.ast.item(item_id) {
					Item::Function {
						pub_at,
						attributes,
						signature,
						..
					} => {
						self.hasher.write_discriminant(0);
						self.hasher.write_bool(pub_at.is_some());
						self.hash_attributes(attributes);
						self.hash_signature(*self.ast.signature(signature));
					}
					Item::FunctionDeclaration {
						pub_at,
						attributes,
						signature,
					} => {
						self.hasher.write_discriminant(1);
						self.hasher.write_bool(pub_at.is_some());
						self.hash_attributes(attributes);
						self.hash_signature(*self.ast.signature(signature));
					}
					Item::PackageConst {
						pub_at,
						attributes,
						name,
						ty,
						..
					} => {
						self.hasher.write_discriminant(2);
						self.hasher.write_bool(pub_at.is_some());
						self.hash_attributes(attributes);
						self.sym(name.inner);
						self.hash_type(ty);
					}
					Item::PackageType {
						pub_at,
						attributes,
						name,
						generic_params,
						bounds,
						..
					} => {
						self.hasher.write_discriminant(3);
						self.hasher.write_bool(pub_at.is_some());
						self.hash_attributes(attributes);
						self.sym(name.inner);
						self.hash_generic_params(generic_params);
						self.hash_opt_bound(bounds);
					}
					Item::Global {
						pub_at,
						mut_at,
						name,
						ty,
						attributes,
						..
					} => {
						self.hasher.write_discriminant(4);
						self.hasher.write_bool(pub_at.is_some());
						self.hasher.write_bool(mut_at.is_some());
						self.hash_attributes(attributes);
						self.sym(name.inner);
						self.hash_opt_type(ty);
					}
					Item::Const {
						pub_at,
						name,
						ty,
						attributes,
						..
					} => {
						self.hasher.write_discriminant(5);
						self.hasher.write_bool(pub_at.is_some());
						self.hash_attributes(attributes);
						self.sym(name.inner);
						self.hash_opt_type(ty);
					}
					Item::Memory {
						pub_at,
						attributes,
						name,
						size,
					} => {
						self.hasher.write_discriminant(6);
						self.hasher.write_bool(pub_at.is_some());
						self.hash_attributes(attributes);
						self.sym(name.inner);
						self.hash_type(size);
					}
					Item::Struct {
						pub_at,
						attributes,
						name,
						generic_params,
						fields,
						..
					} => {
						self.hasher.write_discriminant(7);
						self.hasher.write_bool(pub_at.is_some());
						self.hash_attributes(attributes);
						self.sym(name.inner);
						self.hash_generic_params(generic_params);
						self.hash_struct_fields(fields);
					}
					Item::Enum {
						pub_at,
						repr,
						name,
						attributes,
						..
					} => {
						self.hasher.write_discriminant(8);
						self.hasher.write_bool(pub_at.is_some());
						self.hash_attributes(attributes);
						self.sym(name.inner);
						self.hash_struct_fields(repr);
					}
					Item::Trait {
						pub_at,
						attributes,
						name,
						supertraits,
						..
					} => {
						self.hasher.write_discriminant(9);
						self.hasher.write_bool(pub_at.is_some());
						self.hash_attributes(attributes);
						self.sym(name.inner);
						self.hash_opt_bound(supertraits);
					}
					Item::TypeSet {
						pub_at,
						attributes,
						name,
						bounds,
						members,
					} => {
						self.hasher.write_discriminant(10);
						self.hasher.write_bool(pub_at.is_some());
						self.hash_attributes(attributes);
						self.sym(name.inner);
						self.hash_opt_bound(bounds);
						let paths = self.ast.list(members);
						self.hasher.write_len(paths.len());
						for &path in paths {
							self.hash_path(path);
						}
					}
					Item::TypeAlias {
						pub_at,
						name,
						generic_params,
						bounds,
						body,
						attributes,
						..
					} => {
						self.hasher.write_discriminant(11);
						self.hasher.write_bool(pub_at.is_some());
						self.hash_attributes(attributes);
						self.sym(name.inner);
						self.hash_generic_params(generic_params);
						self.hash_opt_bound(bounds);
						self.hash_opt_type(body);
					}
					Item::InherentImpl {
						generic_params,
						target,
						..
					} => {
						self.hasher.write_discriminant(12);
						self.hash_generic_params(generic_params);
						self.hash_path(target);
					}
					Item::TraitImpl {
						generic_params,
						trait_name,
						target,
						..
					} => {
						self.hasher.write_discriminant(13);
						self.hash_generic_params(generic_params);
						self.hash_path(trait_name);
						self.hash_path(target);
					}
					Item::PackageInstance {
						pub_at,
						package,
						alias,
						arguments,
						..
					} => {
						self.hasher.write_discriminant(14);
						self.hasher.write_bool(pub_at.is_some());
						self.span_text(package);
						self.sym(alias.inner);
						self.hash_generic_bindings(arguments);
					}
					Item::Import {
						external_name,
						internal_name,
						..
					} => {
						self.hasher.write_discriminant(15);
						self.span_text(external_name);
						self.sym(internal_name.inner);
					}
					Item::Module { pub_at, name, .. }
					| Item::ModuleDeclaration { pub_at, name } => {
						self.hasher.write_discriminant(16);
						self.hasher.write_bool(pub_at.is_some());
						self.sym(name.inner);
					}
					Item::Export { .. }
					| Item::ExportBlock { .. }
					| Item::Use { .. } => {
						self.hasher.write_discriminant(17);
					}
				}
			}
			AstDefLoc::ImplItem(id) => {
				self.hasher.write_discriminant(1);
				match self.ast.impl_item(id) {
					ImplItem::Function {
						pub_at,
						attributes,
						signature,
						..
					} => {
						self.hasher.write_discriminant(0);
						self.hasher.write_bool(pub_at.is_some());
						self.hash_attributes(attributes);
						self.hash_signature(*self.ast.signature(signature));
					}
					ImplItem::Constant {
						pub_at,
						name,
						ty,
						attributes,
						..
					} => {
						self.hasher.write_discriminant(1);
						self.hasher.write_bool(pub_at.is_some());
						self.hash_attributes(attributes);
						self.sym(name.inner);
						self.hash_opt_type(ty);
					}
					ImplItem::AssocType {
						pub_at,
						name,
						bounds,
						ty,
						attributes,
					} => {
						self.hasher.write_discriminant(2);
						self.hasher.write_bool(pub_at.is_some());
						self.hash_attributes(attributes);
						self.sym(name.inner);
						self.hash_opt_bound(bounds);
						self.hash_type(ty);
					}
				}
			}
			AstDefLoc::TraitItem(id) => {
				self.hasher.write_discriminant(2);
				match self.ast.trait_item(id) {
					TraitItem::Function {
						attributes,
						signature,
						body,
					} => {
						self.hasher.write_discriminant(0);
						self.hash_attributes(attributes);
						self.hash_signature(*self.ast.signature(signature));
						self.hasher.write_bool(body.is_some());
					}
					TraitItem::Const {
						name,
						attributes,
						ty,
						value,
					} => {
						self.hasher.write_discriminant(1);
						self.hash_attributes(attributes);
						self.sym(name.inner);
						self.hash_type(ty);
						self.hasher.write_bool(value.is_some());
					}
					TraitItem::AssociatedType {
						name,
						attributes,
						bounds,
						value,
					} => {
						self.hasher.write_discriminant(2);
						self.hash_attributes(attributes);
						self.sym(name.inner);
						self.hash_opt_bound(bounds);
						self.hash_opt_type(value);
					}
				}
			}
			AstDefLoc::StructField { owner, index } => {
				self.hasher.write_discriminant(3);
				if let Item::Struct { fields, .. } = self.ast.item(owner) {
					let field = self.ast.list(fields)[index as usize];
					self.hash_struct_field(field);
				}
			}
			AstDefLoc::EnumVariant(id) => {
				self.hasher.write_discriminant(4);
				let variant = self.ast.enum_variant(id);
				self.sym(variant.name.inner);
				self.hasher.write_bool(variant.value.is_some());
			}
			AstDefLoc::ImportEntry(id) => {
				self.hasher.write_discriminant(5);
				if let ImportEntry::Declaration {
					external_name,
					declaration,
				} = self.ast.import_entry(id)
				{
					match external_name {
						None => self.hasher.write_discriminant(0),
						Some(span) => {
							self.hasher.write_discriminant(1);
							self.span_text(span);
						}
					}
					match declaration {
						ImportDeclaration::Function { signature } => {
							self.hasher.write_discriminant(0);
							self.hash_signature(*self.ast.signature(signature));
						}
						ImportDeclaration::Global { mut_at, name, ty } => {
							self.hasher.write_discriminant(1);
							self.hasher.write_bool(mut_at.is_some());
							self.sym(name.inner);
							self.hash_type(ty);
						}
						ImportDeclaration::Memory { name, size } => {
							self.hasher.write_discriminant(2);
							self.sym(name.inner);
							self.hash_type(size);
						}
					}
				}
			}
		}
	}

	fn hash_def_body(&mut self, loc: AstDefLoc) -> bool {
		match loc {
			AstDefLoc::Item(item_id) => match self.ast.item(item_id) {
				Item::Function { block, .. } => {
					self.hash_block(block);
					true
				}
				Item::Global { value, .. } | Item::Const { value, .. } => {
					self.hash_expr(value);
					true
				}
				_ => false,
			},
			AstDefLoc::ImplItem(id) => match self.ast.impl_item(id) {
				ImplItem::Function { block, .. } => {
					self.hash_block(block);
					true
				}
				ImplItem::Constant { value, .. } => {
					self.hash_expr(value);
					true
				}
				ImplItem::AssocType { .. } => false,
			},
			AstDefLoc::TraitItem(id) => match self.ast.trait_item(id) {
				TraitItem::Function {
					body: Some(block), ..
				} => {
					self.hash_block(block);
					true
				}
				TraitItem::Const {
					value: Some(expr), ..
				} => {
					self.hash_expr(expr);
					true
				}
				_ => false,
			},
			AstDefLoc::EnumVariant(id) => {
				if let Some(expr) = self.ast.enum_variant(id).value {
					self.hash_expr(expr);
					true
				} else {
					false
				}
			}
			AstDefLoc::StructField { .. } | AstDefLoc::ImportEntry(_) => false,
		}
	}

	// --- Signature & type syntax ---

	fn hash_attributes(&mut self, list: List<Attribute>) {
		let attrs = self.ast.list(list);
		self.hasher.write_len(attrs.len());
		for &attr in attrs {
			self.sym(attr.name.inner);
			match attr.value {
				AttributeValue::Word => self.hasher.write_discriminant(0),
				AttributeValue::Named(args) => {
					self.hasher.write_discriminant(1);
					self.hash_named_arguments(args);
				}
			}
		}
	}

	fn hash_signature(&mut self, sig: FunctionSignature) {
		self.sym(sig.name.inner);
		self.hash_generic_params(sig.generic_params);
		let params = self.ast.list(sig.params);
		self.hasher.write_len(params.len());
		for &param in params {
			self.hash_function_param(param);
		}
		self.hash_opt_type(sig.result);
	}

	fn hash_binding(&mut self, binding: Binding) {
		self.hasher.write_bool(binding.mut_at.is_some());
		self.sym(binding.name.inner);
	}

	fn hash_function_param(&mut self, param: FunctionParam) {
		self.hash_binding(param.binding);
		self.hash_opt_type(param.ty);
	}

	fn hash_struct_fields(&mut self, list: List<StructField>) {
		let fields = self.ast.list(list);
		self.hasher.write_len(fields.len());
		for &field in fields {
			self.hash_struct_field(field);
		}
	}

	fn hash_struct_field(&mut self, field: StructField) {
		self.hasher.write_bool(field.pub_at.is_some());
		self.hash_binding(field.binding);
		self.hash_opt_type(field.ty);
	}

	fn hash_generic_params(&mut self, list: List<GenericParam>) {
		let params = self.ast.list(list);
		self.hasher.write_len(params.len());
		for &param in params {
			match param {
				GenericParam::Type { name, bounds } => {
					self.hasher.write_discriminant(0);
					self.sym(name.inner);
					self.hash_opt_bound(bounds);
				}
				GenericParam::Const { name, ty, .. } => {
					self.hasher.write_discriminant(1);
					self.sym(name.inner);
					self.hash_type(ty);
				}
			}
		}
	}

	fn hash_generic_bindings(&mut self, list: List<GenericBinding>) {
		let bindings = self.ast.list(list);
		self.hasher.write_len(bindings.len());
		for &binding in bindings {
			self.sym(binding.name.inner);
			match binding.kind {
				GenericBindingKind::TypeBound(b) => {
					self.hasher.write_discriminant(0);
					self.hash_bound(b);
				}
				GenericBindingKind::TypeEquals(t) => {
					self.hasher.write_discriminant(1);
					self.hash_type(t);
				}
				GenericBindingKind::TypeBoundEquals(b, t) => {
					self.hasher.write_discriminant(2);
					self.hash_bound(b);
					self.hash_type(t);
				}
				GenericBindingKind::ConstType(t) => {
					self.hasher.write_discriminant(3);
					self.hash_type(t);
				}
				GenericBindingKind::ConstEquals(c) => {
					self.hasher.write_discriminant(4);
					self.hash_const_arg(c);
				}
				GenericBindingKind::ConstTypeEquals(t, c) => {
					self.hasher.write_discriminant(5);
					self.hash_type(t);
					self.hash_const_arg(c);
				}
			}
		}
	}

	fn hash_path(&mut self, path: Path) {
		self.hash_path_segments(path.segments);
	}

	fn hash_path_segments(&mut self, list: List<PathSegment>) {
		let segs = self.ast.list(list);
		self.hasher.write_len(segs.len());
		for &seg in segs {
			self.hash_path_segment(seg);
		}
	}

	fn hash_path_segment(&mut self, seg: PathSegment) {
		self.sym(seg.ident.inner);
		let args = self.ast.list(seg.type_args);
		self.hasher.write_len(args.len());
		for &arg in args {
			match arg {
				GenericArgument::Type(t) => {
					self.hasher.write_discriminant(0);
					self.hash_type(t);
				}
				GenericArgument::Const(c) => {
					self.hasher.write_discriminant(1);
					self.hash_const_arg(c);
				}
			}
		}
	}

	fn hash_segment_id(&mut self, id: SegmentId) {
		self.hash_path_segment(self.ast.segment(id));
	}

	fn hash_qualified_root(&mut self, id: QualifiedRootId) {
		let root = self.ast.qualified_root(id);
		self.hash_type(root.self_type);
		self.hash_path_segments(root.trait_path);
	}

	fn hash_opt_bound(&mut self, id: Option<BoundId>) {
		match id {
			None => self.hasher.write_discriminant(0),
			Some(b) => {
				self.hasher.write_discriminant(1);
				self.hash_bound(b);
			}
		}
	}

	fn hash_bound(&mut self, id: BoundId) {
		match self.ast.bound(id) {
			BoundExpression::Error => self.hasher.write_discriminant(0),
			BoundExpression::Path(segs) => {
				self.hasher.write_discriminant(1);
				self.hash_path_segments(segs);
			}
			BoundExpression::WithBindings { path, bindings, .. } => {
				self.hasher.write_discriminant(2);
				self.hash_path_segments(path);
				self.hash_generic_bindings(bindings);
			}
			BoundExpression::BoundList(list) => {
				self.hasher.write_discriminant(3);
				let items = self.ast.list(list);
				self.hasher.write_len(items.len());
				for &b in items {
					self.hash_bound(b);
				}
			}
		}
	}

	fn hash_opt_type(&mut self, id: Option<TypeId>) {
		match id {
			None => self.hasher.write_discriminant(0),
			Some(t) => {
				self.hasher.write_discriminant(1);
				self.hash_type(t);
			}
		}
	}

	fn hash_type(&mut self, id: TypeId) {
		match self.ast.ty(id) {
			TypeExpression::Error => self.hasher.write_discriminant(0),
			TypeExpression::Infer => self.hasher.write_discriminant(1),
			TypeExpression::Never => self.hasher.write_discriminant(2),
			TypeExpression::Path(segs) => {
				self.hasher.write_discriminant(3);
				self.hash_path_segments(segs);
			}
			TypeExpression::Tuple { elements } => {
				self.hasher.write_discriminant(4);
				let elems = self.ast.list(elements);
				self.hasher.write_len(elems.len());
				for &t in elems {
					self.hash_type(t);
				}
			}
			TypeExpression::Function { params, result, .. } => {
				self.hasher.write_discriminant(5);
				let params = self.ast.list(params);
				self.hasher.write_len(params.len());
				for &FunctionTypeParam { name, ty, .. } in params {
					self.opt_sym(name.map(|n| n.inner));
					self.hash_type(ty);
				}
				self.hash_opt_type(result);
			}
			TypeExpression::Pointer {
				ownership,
				memory,
				inner,
			} => {
				self.hasher.write_discriminant(6);
				self.hasher.write_discriminant(match ownership {
					Ownership::Exclusive => 0,
					Ownership::Shared => 1,
				});
				match memory {
					None => self.hasher.write_discriminant(0),
					Some(segs) => {
						self.hasher.write_discriminant(1);
						self.hash_path_segments(segs);
					}
				}
				self.hash_type(inner);
			}
			TypeExpression::Slice { inner } => {
				self.hasher.write_discriminant(7);
				self.hash_type(inner);
			}
			TypeExpression::Array { inner, length } => {
				self.hasher.write_discriminant(8);
				self.hash_type(inner);
				self.hash_const_arg(length);
			}
			TypeExpression::QualifiedPath { root, segments } => {
				self.hasher.write_discriminant(9);
				self.hash_qualified_root(root);
				self.hash_path_segments(segments);
			}
			TypeExpression::Grouped { inner, segments } => {
				self.hasher.write_discriminant(10);
				self.hash_type(inner);
				self.hash_path_segments(segments);
			}
		}
	}

	fn hash_const_arg(&mut self, id: ConstId) {
		match self.ast.constant(id) {
			ConstArgument::Literal(lit) => {
				self.hasher.write_discriminant(0);
				self.hash_literal(lit, self.ast.const_span(id));
			}
			ConstArgument::Path(segs) => {
				self.hasher.write_discriminant(1);
				self.hash_path_segments(segs);
			}
			ConstArgument::QualifiedPath { root, segments } => {
				self.hasher.write_discriminant(2);
				self.hash_qualified_root(root);
				self.hash_path_segments(segments);
			}
			ConstArgument::Grouped { inner, segments } => {
				self.hasher.write_discriminant(3);
				self.hash_type(inner);
				self.hash_path_segments(segments);
			}
			ConstArgument::Infer => self.hasher.write_discriminant(4),
			ConstArgument::Error => self.hasher.write_discriminant(5),
		}
	}

	fn hash_literal(&mut self, lit: Literal, span: TextSpan) {
		match lit {
			Literal::Int(v) => {
				self.hasher.write_discriminant(0);
				self.hasher.write_u64(v);
			}
			Literal::NegInt(v) => {
				self.hasher.write_discriminant(1);
				self.hasher.write_u64(v);
			}
			Literal::Char => {
				self.hasher.write_discriminant(2);
				self.span_text(span);
			}
			Literal::Float => {
				self.hasher.write_discriminant(3);
				self.span_text(span);
			}
			Literal::String => {
				self.hasher.write_discriminant(4);
				self.span_text(span);
			}
		}
	}

	// --- Body syntax (blocks, statements, expressions, patterns) ---

	fn hash_block(&mut self, id: BlockId) {
		let block = self.ast.block(id);
		let stmts = self.ast.list(block.statements);
		self.hasher.write_len(stmts.len());
		for &stmt in stmts {
			self.hash_stmt(stmt);
		}
		self.hash_opt_expr(block.tail);
	}

	fn hash_stmt(&mut self, id: StmtId) {
		match self.ast.statement(id) {
			Statement::Expression(expr) => {
				self.hasher.write_discriminant(0);
				self.hash_expr(expr);
			}
			Statement::LocalDefinition { pattern, ty, value } => {
				self.hasher.write_discriminant(1);
				self.hash_pattern(pattern);
				self.hash_opt_type(ty);
				self.hash_expr(value);
			}
		}
	}

	fn hash_branch(&mut self, branch: Branch) {
		match branch {
			Branch::Block(b) => {
				self.hasher.write_discriminant(0);
				self.hash_block(b);
			}
			Branch::Expression(e) => {
				self.hasher.write_discriminant(1);
				self.hash_expr(e);
			}
		}
	}

	fn hash_named_arguments(&mut self, list: List<NamedArgument>) {
		let args = self.ast.list(list);
		self.hasher.write_len(args.len());
		for &arg in args {
			self.sym(arg.name.inner);
			self.hash_opt_expr(arg.value);
		}
	}

	fn hash_opt_expr(&mut self, id: Option<ExprId>) {
		match id {
			None => self.hasher.write_discriminant(0),
			Some(e) => {
				self.hasher.write_discriminant(1);
				self.hash_expr(e);
			}
		}
	}

	fn hash_expr(&mut self, id: ExprId) {
		match self.ast.expr(id) {
			Expression::Error => self.hasher.write_discriminant(0),
			Expression::Int { value } => {
				self.hasher.write_discriminant(1);
				self.hasher.write_u64(value);
			}
			Expression::Float => {
				self.hasher.write_discriminant(2);
				self.span_text(self.ast.expr_span(id));
			}
			Expression::Unary { operator, operand } => {
				self.hasher.write_discriminant(3);
				self.hash_unary_op(operator);
				self.hash_expr(operand);
			}
			Expression::Binary {
				operator,
				left,
				right,
				..
			} => {
				self.hasher.write_discriminant(4);
				self.hash_binary_op(operator);
				self.hash_expr(left);
				self.hash_expr(right);
			}
			Expression::Call { callee, arguments } => {
				self.hasher.write_discriminant(5);
				self.hash_expr(callee);
				self.hash_expr(arguments);
			}
			Expression::NamedList { arguments } => {
				self.hasher.write_discriminant(6);
				self.hash_named_arguments(arguments);
			}
			Expression::ObjectAccess { object, member } => {
				self.hasher.write_discriminant(7);
				self.hash_expr(object);
				self.hash_segment_id(member);
			}
			Expression::Deref { pointer } => {
				self.hasher.write_discriminant(8);
				self.hash_expr(pointer);
			}
			Expression::AddressOf { value } => {
				self.hasher.write_discriminant(9);
				self.hash_expr(value);
			}
			Expression::Return { value } => {
				self.hasher.write_discriminant(10);
				self.hash_opt_expr(value);
			}
			Expression::Block { label, block } => {
				self.hasher.write_discriminant(11);
				self.opt_sym(label.map(|l| l.inner));
				self.hash_block(block);
			}
			Expression::Break { label, value } => {
				self.hasher.write_discriminant(12);
				self.opt_sym(label.map(|l| l.inner));
				self.hash_opt_expr(value);
			}
			Expression::IfElse {
				condition,
				then_block,
				else_block,
			} => {
				self.hasher.write_discriminant(13);
				self.hash_expr(condition);
				self.hash_block(then_block);
				match else_block {
					None => self.hasher.write_discriminant(0),
					Some(branch) => {
						self.hasher.write_discriminant(1);
						self.hash_branch(branch);
					}
				}
			}
			Expression::Match {
				scrutinee, arms, ..
			} => {
				self.hasher.write_discriminant(14);
				self.hash_expr(scrutinee);
				let arms = self.ast.list(arms);
				self.hasher.write_len(arms.len());
				for &MatchArm { pattern, body } in arms {
					self.hash_pattern(pattern);
					self.hash_branch(body);
				}
			}
			Expression::Continue { label, value } => {
				self.hasher.write_discriminant(15);
				self.opt_sym(label.map(|l| l.inner));
				self.hash_opt_expr(value);
			}
			Expression::Loop {
				label,
				header,
				block,
			} => {
				self.hasher.write_discriminant(16);
				self.opt_sym(label.map(|l| l.inner));
				match header {
					None => self.hasher.write_discriminant(0),
					Some(hdr_id) => {
						self.hasher.write_discriminant(1);
						let LoopHeader {
							params, initials, ..
						} = self.ast.loop_header(hdr_id);
						let params = self.ast.list(params);
						self.hasher.write_len(params.len());
						for &p in params {
							self.hash_function_param(p);
						}
						let initials = self.ast.list(initials);
						self.hasher.write_len(initials.len());
						for &e in initials {
							self.hash_expr(e);
						}
					}
				}
				self.hash_block(block);
			}
			Expression::Placeholder => self.hasher.write_discriminant(17),
			Expression::String => {
				self.hasher.write_discriminant(18);
				self.span_text(self.ast.expr_span(id));
			}
			Expression::Char => {
				self.hasher.write_discriminant(19);
				self.span_text(self.ast.expr_span(id));
			}
			Expression::Path(segs) => {
				self.hasher.write_discriminant(20);
				self.hash_path_segments(segs);
			}
			Expression::QualifiedPath { root, segments } => {
				self.hasher.write_discriminant(21);
				self.hash_qualified_root(root);
				self.hash_path_segments(segments);
			}
			Expression::Grouped { inner, segments } => {
				self.hasher.write_discriminant(22);
				self.hash_type(inner);
				self.hash_path_segments(segments);
			}
			Expression::Tuple { elements } => {
				self.hasher.write_discriminant(23);
				let elems = self.ast.list(elements);
				self.hasher.write_len(elems.len());
				for &e in elems {
					self.hash_expr(e);
				}
			}
			Expression::Ascription { value, ty } => {
				self.hasher.write_discriminant(24);
				self.hash_expr(value);
				self.hash_type(ty);
			}
			Expression::ArrayList { elements } => {
				self.hasher.write_discriminant(25);
				let elems = self.ast.list(elements);
				self.hasher.write_len(elems.len());
				for &e in elems {
					self.hash_expr(e);
				}
			}
			Expression::ArrayRepeat { value, count } => {
				self.hasher.write_discriminant(26);
				self.hash_expr(value);
				self.hash_const_arg(count);
			}
			Expression::Index { object, index } => {
				self.hasher.write_discriminant(27);
				self.hash_expr(object);
				self.hash_expr(index);
			}
		}
	}

	fn hash_pattern(&mut self, id: PatId) {
		match self.ast.pattern(id) {
			Pattern::Wildcard => self.hasher.write_discriminant(0),
			Pattern::Binding { mutable, name } => {
				self.hasher.write_discriminant(1);
				self.hasher.write_bool(mutable);
				self.sym(name.inner);
			}
			Pattern::Constant { path } => {
				self.hasher.write_discriminant(2);
				self.hash_path_segments(path);
			}
			Pattern::Literal(lit) => {
				self.hasher.write_discriminant(3);
				self.hash_literal(lit, self.ast.pattern_span(id));
			}
			Pattern::Or(pats) => {
				self.hasher.write_discriminant(4);
				let pats = self.ast.list(pats);
				self.hasher.write_len(pats.len());
				for &p in pats {
					self.hash_pattern(p);
				}
			}
			Pattern::Destructure(dest) => {
				self.hasher.write_discriminant(5);
				match dest {
					Destructure::Tuple { elements } => {
						self.hasher.write_discriminant(0);
						self.hash_pattern_elements(elements);
					}
					Destructure::Struct { path, elements } => {
						self.hasher.write_discriminant(1);
						self.hash_path_segments(path);
						self.hash_pattern_elements(elements);
					}
					Destructure::NamedStruct { path, fields, .. } => {
						self.hasher.write_discriminant(2);
						self.hash_path_segments(path);
						let fields = self.ast.list(fields);
						self.hasher.write_len(fields.len());
						for &item in fields {
							match item {
								PatternFieldItem::Field(PatternField {
									name,
									pattern,
								}) => {
									self.hasher.write_discriminant(0);
									self.sym(name.inner);
									match pattern {
										None => {
											self.hasher.write_discriminant(0)
										}
										Some(p) => {
											self.hasher.write_discriminant(1);
											self.hash_pattern(p);
										}
									}
								}
								PatternFieldItem::Rest(_) => {
									self.hasher.write_discriminant(1);
								}
							}
						}
					}
				}
			}
			Pattern::Error => self.hasher.write_discriminant(6),
		}
	}

	fn hash_pattern_elements(&mut self, list: List<PatternElement>) {
		let elems = self.ast.list(list);
		self.hasher.write_len(elems.len());
		for &elem in elems {
			match elem {
				PatternElement::Pattern(p) => {
					self.hasher.write_discriminant(0);
					self.hash_pattern(p);
				}
				PatternElement::Rest(_) => self.hasher.write_discriminant(1),
			}
		}
	}

	fn hash_unary_op(&mut self, op: UnaryOp) {
		self.hasher.write_discriminant(match op {
			UnaryOp::InvertSign => 0,
			UnaryOp::Not => 1,
			UnaryOp::BitNot => 2,
		});
	}

	fn hash_binary_op(&mut self, op: BinaryOp) {
		self.hasher.write_discriminant(match op {
			BinaryOp::Add => 0,
			BinaryOp::Sub => 1,
			BinaryOp::Mul => 2,
			BinaryOp::Div => 3,
			BinaryOp::Rem => 4,
			BinaryOp::Eq => 5,
			BinaryOp::NotEq => 6,
			BinaryOp::Less => 7,
			BinaryOp::LessEq => 8,
			BinaryOp::Greater => 9,
			BinaryOp::GreaterEq => 10,
			BinaryOp::And => 11,
			BinaryOp::Or => 12,
			BinaryOp::Assign => 13,
			BinaryOp::AddAssign => 14,
			BinaryOp::SubAssign => 15,
			BinaryOp::MulAssign => 16,
			BinaryOp::DivAssign => 17,
			BinaryOp::RemAssign => 18,
			BinaryOp::BitAndAssign => 19,
			BinaryOp::BitOrAssign => 20,
			BinaryOp::BitXorAssign => 21,
			BinaryOp::LeftShiftAssign => 22,
			BinaryOp::RightShiftAssign => 23,
			BinaryOp::BitAnd => 24,
			BinaryOp::BitOr => 25,
			BinaryOp::BitXor => 26,
			BinaryOp::LeftShift => 27,
			BinaryOp::RightShift => 28,
		});
	}
}
