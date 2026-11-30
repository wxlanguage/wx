//! Immutable lexical trait vocabularies, built independently of namespaces.

use super::decls::{
	BindingLookup, BindingTarget, DeclKind, Declarations, NamespaceIdx, Scope,
	Tier, TraitIdx,
};
use super::names::NameExplorer;

struct TraitRange {
	start: u32,
	len: u32,
}

/// One sorted, unique run per namespace; enum namespaces have empty runs.
/// Only member discovery reads this table; trait proofs do not.
pub(super) struct TraitScopes {
	ranges: Vec<TraitRange>,
	traits: Vec<TraitIdx>,
}

impl TraitScopes {
	pub(super) fn new(decls: &Declarations) -> Self {
		let mut result = Self {
			ranges: Vec::new(),
			traits: Vec::new(),
		};
		let mut explorer = NameExplorer::default();
		let mut traits = Vec::new();
		for namespace in decls.namespaces.indices() {
			traits.clear();
			if let Some(scope) = decls.namespaces.as_scope(namespace) {
				for (_, lookup) in
					explorer.in_scope(decls, scope, |key, kind| {
						key.tier == Tier::Type
							&& matches!(kind, Some(DeclKind::Trait(_)))
					}) {
					if let BindingLookup::Found {
						target: BindingTarget::Accessible(loc),
						reachable: true,
						..
					} = lookup
						&& let DeclKind::Trait(id) = decls.item(loc).kind
					{
						traits.push(id);
					}
				}
			}
			traits.sort_unstable_by_key(|&id| u32::from(id));
			traits.dedup();
			let range = TraitRange {
				start: u32::try_from(result.traits.len()).unwrap(),
				len: u32::try_from(traits.len()).unwrap(),
			};
			result.traits.extend_from_slice(&traits);
			result.ranges.push(range);
		}
		result
	}

	pub(super) fn get(&self, scope: Scope) -> &[TraitIdx] {
		let range = &self.ranges[usize::from(NamespaceIdx::from(scope))];
		&self.traits[range.start as usize..][..range.len as usize]
	}
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::ast::{Keyword, StringInterner};
	use crate::testing::DiagnosticView;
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
	fn trait_runs_cover_each_scope_and_deduplicate_aliases() {
		let (decls, strings) = declarations(
			"mod extensions { pub trait Extra {} }
			 enum Marker(value: u32) { Zero = 0 }
			 use extensions::{Extra as First, Extra as Second};
			 mod a { use super::extensions::Extra as Renamed; }
			 mod b { use super::extensions::*; }
			 mod shadow { struct Add(); }
			 import \"env\" as host { func external(); }",
		);
		let scopes = TraitScopes::new(&decls);
		let root = decls.namespaces.package_scope(decls.root_package);
		let extra = scopes.get(root);
		for name in ["extensions", "a", "b"] {
			assert_eq!(
				scopes.get(module(&decls, &strings, name)),
				extra,
				"{name}",
			);
		}
		let prelude = scopes.get(
			decls
				.namespaces
				.package_scope(decls.namespaces.core_package()),
		);
		assert_eq!(extra.len(), prelude.len() + 1);
		assert_eq!(scopes.get(decls.imports[0].scope), prelude);
		let shadow = module(&decls, &strings, "shadow");
		assert!(!scopes.get(shadow).contains(&decls.intrinsics.add.unwrap()));
		for scope in decls.namespaces.scopes() {
			let strictly_sorted = scopes
				.get(scope)
				.windows(2)
				.all(|pair| u32::from(pair[0]) < u32::from(pair[1]));
			assert!(strictly_sorted);
		}
		for enumeration in &decls.enums {
			let range = &scopes.ranges[usize::from(enumeration.namespace)];
			assert_eq!(
				range.len, 0,
				"enum tables are not lexical trait scopes"
			);
		}
	}

	#[test]
	fn glob_names_are_resolved_before_trait_identities_are_merged() {
		let (decls, strings) = declarations(
			"mod first { pub trait Extension {} }
			 mod second { pub trait Extension {} }
			 mod ambiguous { use super::first::*; use super::second::*; }
			 mod aliased {
				use super::first::*;
				use super::second::*;
				use super::first::Extension as Selected;
			 }
			 mod hidden { use super::first::*; struct Extension(); }",
		);
		let scopes = TraitScopes::new(&decls);
		let prelude =
			scopes.get(decls.namespaces.package_scope(decls.root_package));
		for name in ["ambiguous", "hidden"] {
			assert_eq!(scopes.get(module(&decls, &strings, name)), prelude);
		}
		assert_eq!(
			scopes.get(module(&decls, &strings, "aliased")),
			scopes.get(module(&decls, &strings, "first")),
		);
	}

	#[test]
	fn candidate_walk_terminates_on_accessor_safe_glob_cycles() {
		let (decls, strings) = declarations(
			"mod a { use super::b::*; pub trait A {} }
			 mod b { use super::a::*; pub trait B {} }",
		);
		let scopes = TraitScopes::new(&decls);
		assert_eq!(
			scopes.get(module(&decls, &strings, "a")),
			scopes.get(module(&decls, &strings, "b")),
		);
	}
}
