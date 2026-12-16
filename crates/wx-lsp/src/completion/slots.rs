//! Names a declaration lists, to be filled in: the arguments of a call or a
//! loop's next state by name, a struct pattern's fields, and the entries of
//! a bound's `::{ .. }` block. Each is offered in the order its
//! declaration lists it, and is never a call. A name written already is
//! not offered again: written twice, it is reported.

use string_interner::symbol::SymbolU32;
use tower_lsp_server::ls_types::{CompletionItem, CompletionItemLabelDetails};
use wx_compiler::symbols::Keyword;
use wx_compiler::tir::{
	BindingMode, BodyOwner, DeclKind, Definition, MemberKind, TypeFormatter,
};

use super::{
	ArgumentTarget, Entry, Order, Request, SlotSite, as_trait, candidate,
	with_type,
};
use crate::call;
use crate::query;
use crate::snapshot::Snapshot;

/// The names `site` can still take at the cursor.
pub(super) fn complete(
	request: &mut Request,
	site: SlotSite,
) -> Option<Vec<CompletionItem>> {
	let (file, declaration) = (request.file, request.declaration);
	let label_details = request.options.label_details;
	let snapshot = &mut *request.snapshot;
	let references = &snapshot.references;
	match site {
		// Each field's type on the type the pattern was checked against.
		SlotSite::PatternField {
			pattern,
			owner,
			written,
		} => {
			let (_, reference) =
				query::symbol_at(references, file, owner.start)?;
			let sema = &mut snapshot.sema;
			let fields = sema.pattern_field_names(reference.definition());
			let ast = snapshot.compilation.ast(file);
			let checked = declaration
				.and_then(|declaration| query::body_of(sema, declaration))
				.and_then(|body_owner| {
					let body = sema.owner_body(body_owner)?;
					Some((body_owner, body.pattern_type_of(ast, pattern)?))
				});
			let mut types = Vec::new();
			if let Some((body_owner, ty)) = checked {
				for &(name, definition) in &fields {
					if let Definition::Field { field, .. } = definition
						&& let Some(field_ty) = sema.field_type(ty, field)
						&& let Some(field_ty) = sema.normalize_in_body(
							&snapshot.strings,
							body_owner,
							field_ty,
						) {
						types.push(call::CallParameter {
							name: Some(name),
							mode: BindingMode::Owned,
							ty: field_ty,
						});
					}
				}
			}
			let types = checked
				.map(|(owner, _)| SlotTypes::new(snapshot, owner, &types));
			Some(slot_items(snapshot, fields, &written, types, label_details))
		}
		SlotSite::TypeArgument { target, written } => {
			let (_, reference) =
				query::symbol_at(references, file, target.start)?;
			let names =
				snapshot.sema.type_argument_names(reference.definition());
			Some(slot_items(snapshot, names, &written, None, label_details))
		}
		SlotSite::Argument {
			target: ArgumentTarget::Loop { jump },
			written,
		} => {
			let ast = snapshot.compilation.ast(file);
			let sema = &snapshot.sema;
			let owner = query::body_of(sema, declaration?)?;
			let body = sema.owner_body(owner)?;
			let target = body.continue_target(ast, jump)?;
			let mut names = Vec::new();
			let mut types = Vec::new();
			for local in body.scope_locals(body.target_scope(target)) {
				let local_data = body.local(local);
				let name = local_data.name.inner;
				types.push(call::CallParameter {
					name: Some(name),
					mode: local_data.mode,
					ty: local_data.ty,
				});
				// A name the parser reported missing is no name to give.
				if name != Keyword::Error.symbol() {
					names.push((name, Definition::Local { owner, local }));
				}
			}
			let types = SlotTypes::new(snapshot, owner, &types);
			Some(slot_items(
				snapshot,
				names,
				&written,
				Some(types),
				label_details,
			))
		}
		SlotSite::Argument {
			target: ArgumentTarget::Call {
				call,
				callee,
				given,
			},
			written,
		} => {
			let ast = snapshot.compilation.ast(file);
			let sema = &mut snapshot.sema;
			let (_, reference) =
				query::symbol_at(references, file, callee.start)?;
			let names = sema.argument_names(reference.definition(), given);
			// Names and visibility still come from the checker's contract.
			// Only their displayed types use this call's inferred arguments.
			let signature =
				query::body_of(sema, declaration?).and_then(|owner| {
					let signature = call::signature(
						sema,
						&snapshot.strings,
						owner,
						ast,
						call,
					)?;
					Some((owner, signature.parameters))
				});
			let types = signature.as_ref().map(|(owner, parameters)| {
				SlotTypes::new(snapshot, *owner, parameters)
			});
			Some(slot_items(snapshot, names, &written, types, label_details))
		}
		// An inherited member names its trait, as a method does; a constant
		// in an entry not marked yet inserts its `const`.
		SlotSite::Binding {
			bound,
			entry,
			written,
		} => {
			let (_, reference) =
				query::symbol_at(references, file, bound.start)?;
			let Definition::Item(bound) = reference.definition() else {
				return None;
			};
			let bindings = snapshot.sema.binding_names(bound);
			let items = (bindings.into_iter())
				.filter(|binding| {
					let allowed = match entry {
						Entry::Unmarked => true,
						Entry::Type => matches!(
							binding.member,
							MemberKind::AssociatedType(_)
						),
						Entry::Constant => {
							matches!(binding.member, MemberKind::Constant(_))
						}
					};
					allowed && !written.contains(&binding.name)
				})
				.enumerate()
				.map(|(at, binding)| {
					let definition = Definition::Member(binding.member);
					let mut item = slot_item(
						snapshot,
						binding.name,
						definition,
						at,
						None,
						label_details,
					);
					if let (Entry::Unmarked, MemberKind::Constant(_)) =
						(entry, binding.member)
					{
						item.insert_text =
							Some(format!("const {}", item.label));
						item.filter_text = Some(item.label.clone());
					}
					if label_details && let Some(from) = binding.inherited_from
					{
						item.label_details = Some(CompletionItemLabelDetails {
							detail: as_trait(snapshot, from),
							description: None,
						});
					}
					item
				})
				.collect();
			Some(items)
		}
		SlotSite::PackageParam {
			key,
			entry,
			written,
		} => {
			let (_, reference) =
				query::symbol_at(&snapshot.references, file, key.start)?;
			let Definition::Item(loc) = reference.definition() else {
				return None;
			};
			let DeclKind::PackageInstance(instance) =
				snapshot.sema.declaration_kind(loc)
			else {
				return None;
			};
			let target = snapshot.sema.decls.namespaces.package_instances()
				[usize::from(instance)]
			.package()?;
			let params =
				&snapshot.sema.decls.package_param_lists[target.as_usize()];
			let items = params
				.iter()
				.filter_map(|&param_idx| {
					let param = &snapshot.sema.decls.package_params
						[usize::from(param_idx)];
					let is_const = matches!(
						snapshot.sema.declaration_kind(param.loc),
						DeclKind::PackageConst(_)
					);
					let allowed = match entry {
						Entry::Unmarked => true,
						Entry::Type => !is_const,
						Entry::Constant => is_const,
					};
					let name = snapshot.sema.decls.item(param.loc).name.inner;
					(allowed && !written.contains(&name))
						.then_some((name, param.loc, is_const))
				})
				.enumerate()
				.map(|(at, (name, loc, _is_const))| {
					slot_item(
						snapshot,
						name,
						Definition::Item(loc),
						at,
						None,
						label_details,
					)
				})
				.collect();
			Some(items)
		}
	}
}

/// The types a slot's names take in the body at the cursor, written as that
/// body reads them.
struct SlotTypes<'a> {
	formatter: TypeFormatter<'a>,
	listed: &'a [call::CallParameter],
}

impl<'a> SlotTypes<'a> {
	fn new(
		snapshot: &'a Snapshot,
		owner: BodyOwner,
		listed: &'a [call::CallParameter],
	) -> Self {
		let formatter = snapshot
			.sema
			.type_formatter_in_body(&snapshot.strings, owner);
		Self { formatter, listed }
	}

	/// The type listed for `name`, written.
	fn shown(&self, name: SymbolU32) -> Option<String> {
		let param =
			self.listed.iter().find(|param| param.name == Some(name))?;
		Some(format!(
			"{}{}",
			param.mode.prefix(),
			self.formatter.display_type(param.ty)
		))
	}
}

/// The items of `names` not `written` yet, in order, each with its type
/// from `types` when it lists one.
fn slot_items(
	snapshot: &Snapshot,
	names: Vec<(SymbolU32, Definition)>,
	written: &[SymbolU32],
	types: Option<SlotTypes<'_>>,
	label_details: bool,
) -> Vec<CompletionItem> {
	(names.into_iter())
		.filter(|(name, _)| !written.contains(name))
		.enumerate()
		.map(|(at, (name, definition))| {
			let shown = types.as_ref().and_then(|types| types.shown(name));
			slot_item(snapshot, name, definition, at, shown, label_details)
		})
		.collect()
}

/// A name `definition` is listed as, at `at` in its declaration's order;
/// `ty` is its type here, shown as `name: Type` and, with `label_details`,
/// beside the name.
fn slot_item(
	snapshot: &Snapshot,
	name: SymbolU32,
	definition: Definition,
	at: usize,
	shown: Option<String>,
	label_details: bool,
) -> CompletionItem {
	let mut item = candidate(snapshot, name, definition, Order::Listed(at));
	if let Some(shown) = shown {
		with_type(&mut item, shown, label_details);
	}
	item
}
