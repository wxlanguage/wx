//! Namespace name enumeration, shared by checking and tooling. The walk only
//! discovers candidate names; ordinary lookup selects their actual bindings.

use smallvec::SmallVec;

use super::decls::{
	BindingLookup, DeclKind, Declarations, Namespace, Scope, Visibility,
};
use string_interner::symbol::SymbolU32;

/// Caller-owned scratch, reusable across scopes. No namespace closures or
/// lookup results are cached.
#[derive(Default)]
pub(super) struct NameExplorer {
	pending: SmallVec<[Namespace; 4]>,
	visited: SmallVec<[Namespace; 4]>,
	names: Vec<SymbolU32>,
}

impl NameExplorer {
	/// Unqualified names, including core-prelude fallback.
	pub(super) fn in_scope<'a>(
		&'a mut self,
		decls: &'a Declarations,
		scope: Scope,
		candidate: impl Fn(SymbolU32, Option<DeclKind>) -> bool,
	) -> impl Iterator<Item = (SymbolU32, BindingLookup)> + 'a {
		self.collect(
			decls,
			scope,
			&[
				scope.into(),
				decls
					.namespaces
					.package_scope(decls.namespaces.core_package())
					.into(),
			],
			candidate,
		);
		self.names.iter().copied().map(move |name| {
			(
				name,
				decls.namespaces.lookup_unqualified(
					&decls.use_items,
					scope,
					name,
				),
			)
		})
	}

	/// Qualified names exposed by `namespace` to a fixed `accessor`.
	pub(super) fn in_namespace<'a>(
		&'a mut self,
		decls: &'a Declarations,
		accessor: Scope,
		namespace: Namespace,
		candidate: impl Fn(SymbolU32, Option<DeclKind>) -> bool,
	) -> impl Iterator<Item = (SymbolU32, BindingLookup)> + 'a {
		self.collect(decls, accessor, &[namespace], candidate);
		self.names.iter().copied().map(move |name| {
			(
				name,
				decls.namespaces.lookup(
					&decls.use_items,
					accessor,
					namespace,
					name,
				),
			)
		})
	}

	/// Filtering selects names to investigate, never the bindings allowed to
	/// compete in lookup. A rejected direct binding can still shadow an
	/// accepted glob/prelude binding, or make its name ambiguous.
	fn collect(
		&mut self,
		decls: &Declarations,
		accessor: Scope,
		roots: &[Namespace],
		candidate: impl Fn(SymbolU32, Option<DeclKind>) -> bool,
	) {
		self.pending.clear();
		self.visited.clear();
		self.names.clear();
		self.pending.extend_from_slice(roots);
		let namespaces = &decls.namespaces;
		while let Some(namespace) = self.pending.pop() {
			if self.visited.contains(&namespace) {
				continue;
			}
			self.visited.push(namespace);
			for (&name, binding) in &namespaces.symbols(namespace).bindings {
				let kind = binding.target.loc().map(|loc| namespaces.kind(loc));
				if candidate(name, kind) {
					self.names.push(name);
				}
			}
			if let Some(scope) = namespaces.as_scope(namespace) {
				self.pending.extend(
					namespaces.scope(scope).glob_imports.iter().filter_map(
						|glob| {
							let item =
								&decls.use_items[usize::from(glob.use_item)];
							namespaces
								.is_accessible_from(
									accessor,
									namespace,
									Visibility::from(item.pub_at),
								)
								.then_some(glob.namespace)
						},
					),
				);
			}
		}
		self.names.sort_unstable();
		self.names.dedup();
	}
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::ast::{Keyword, StringInterner};
	use crate::testing::DiagnosticView;
	use crate::tir::decls::BindingTarget;
	use crate::tir::resolutions::NameResolutions;

	fn declarations(source: &str) -> (Declarations, StringInterner) {
		let mut strings = Keyword::create_interner();
		let graph =
			crate::tir::signatures::tests::source_graph(source, &mut strings);
		let mut diagnostics = Vec::new();
		let (decls, _) = Declarations::build(
			&graph.packages,
			&graph.asts,
			&graph.files,
			&mut strings,
			&mut diagnostics,
			&mut NameResolutions::default(),
			graph.core_package,
			graph.root_package,
		);
		DiagnosticView::new("declarations", &diagnostics, &graph.files)
			.assert_none();
		(decls, strings)
	}

	fn module(
		decls: &Declarations,
		strings: &StringInterner,
		name: &str,
	) -> Scope {
		let index = decls
			.modules
			.iter()
			.position(|module| {
				strings.resolve(decls.item(module.loc).name.inner) == Some(name)
			})
			.unwrap();
		decls.modules[index].scope
	}

	#[test]
	fn candidate_filters_do_not_remove_shadowing_or_ambiguity() {
		let (decls, strings) = declarations(
			"mod traits { pub trait Extra {} }
			 mod types { pub struct Extra(); }
			 mod shadow { use super::traits::*; struct Extra(); }
			 mod ambiguous { use super::traits::*; use super::types::*; }
			 mod alias {
			     use super::traits::{Extra, Extra as Renamed};
			     use super::traits::*;
			 }
			 mod prelude_shadow { struct Add(); }",
		);
		let mut explorer = NameExplorer::default();
		let trait_candidate =
			|_, kind| matches!(kind, Some(DeclKind::Trait(_)));
		let extra = strings.get("Extra").unwrap();
		let lookup = explorer
			.in_scope(
				&decls,
				module(&decls, &strings, "shadow"),
				trait_candidate,
			)
			.find(|(key, _)| *key == extra)
			.unwrap()
			.1;
		assert!(matches!(
			lookup,
			BindingLookup::Found { target: BindingTarget::Accessible(loc), .. }
				if matches!(decls.item(loc).kind, DeclKind::Struct(_))
		));
		let lookup = explorer
			.in_scope(
				&decls,
				module(&decls, &strings, "ambiguous"),
				trait_candidate,
			)
			.find(|(key, _)| *key == extra)
			.unwrap()
			.1;
		assert!(matches!(lookup, BindingLookup::Ambiguous(_)));
		let aliases: Vec<_> = explorer
			.in_scope(
				&decls,
				module(&decls, &strings, "alias"),
				trait_candidate,
			)
			.filter(|(key, _)| {
				["Extra", "Renamed"].contains(&strings.resolve(*key).unwrap())
			})
			.collect();
		assert_eq!(aliases.len(), 2);
		let targets: Vec<_> = aliases
			.into_iter()
			.map(|(_, lookup)| {
				let BindingLookup::Found {
					target: BindingTarget::Accessible(loc),
					reachable: true,
					..
				} = lookup
				else {
					panic!("alias should resolve to a reachable trait")
				};
				loc
			})
			.collect();
		assert_eq!(targets[0], targets[1]);
		let add = strings.get("Add").unwrap();
		let lookup = explorer
			.in_scope(
				&decls,
				module(&decls, &strings, "prelude_shadow"),
				trait_candidate,
			)
			.find(|(key, _)| *key == add)
			.unwrap()
			.1;
		assert!(matches!(
			lookup,
			BindingLookup::Found { target: BindingTarget::Accessible(loc), .. }
				if matches!(decls.item(loc).kind, DeclKind::Struct(_))
		));
	}

	#[test]
	fn a_struct_is_one_candidate_where_it_is_declared_and_imported() {
		let (decls, strings) = declarations(
			"mod items { pub struct Token(); }
			 use items::Token;",
		);
		let root = decls.namespaces.package_scope(decls.root_package);
		let token = strings.get("Token").unwrap();
		let mut explorer = NameExplorer::default();
		let unqualified: Vec<_> = explorer
			.in_scope(&decls, root, |name, _| name == token)
			.collect();
		let qualified: Vec<_> = explorer
			.in_namespace(
				&decls,
				root,
				module(&decls, &strings, "items").into(),
				|name, _| name == token,
			)
			.collect();
		let targets: Vec<_> = [unqualified, qualified]
			.into_iter()
			.map(|names| {
				let [(_, ref lookup)] = names[..] else {
					panic!("the name should be one candidate")
				};
				let BindingLookup::Found {
					target: BindingTarget::Accessible(loc),
					reachable: true,
					..
				} = *lookup
				else {
					panic!("the name should resolve to the struct")
				};
				loc
			})
			.collect();
		assert_eq!(targets[0], targets[1]);
	}

	#[test]
	fn diamonds_are_scanned_once_private_edges_are_skipped_and_scratch_resets()
	{
		let (decls, strings) = declarations(
			"mod common { pub trait Extra {} }
			 mod left { pub use super::common::*; }
			 mod right { pub use super::common::*; }
			 mod hidden { pub trait Secret {} }
			 mod facade {
			     pub use super::left::*;
			     pub use super::right::*;
			     use super::hidden::*;
			 }",
		);
		let root = decls.namespaces.package_scope(decls.root_package);
		let mut explorer = NameExplorer::default();
		let names: Vec<_> = explorer
			.in_namespace(
				&decls,
				root,
				module(&decls, &strings, "facade").into(),
				|_, kind| matches!(kind, Some(DeclKind::Trait(_))),
			)
			.map(|(key, lookup)| {
				assert!(matches!(
					lookup,
					BindingLookup::Found {
						reachable: true,
						..
					}
				));
				strings.resolve(key).unwrap()
			})
			.collect();
		assert_eq!(names, ["Extra"]);
		assert_eq!(explorer.visited.len(), 4);
		assert!(
			!explorer
				.visited
				.contains(&module(&decls, &strings, "hidden").into())
		);
		let names: Vec<_> = explorer
			.in_namespace(
				&decls,
				root,
				module(&decls, &strings, "hidden").into(),
				|_, kind| matches!(kind, Some(DeclKind::Trait(_))),
			)
			.map(|(key, _)| strings.resolve(key).unwrap())
			.collect();
		assert_eq!(names, ["Secret"]);
		assert_eq!(explorer.visited.len(), 1);
	}
}
