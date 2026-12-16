//! A file's tree as nested text, for the parser's tests: ids, lists and
//! names resolved, so a test states the tree it expects (`a + b * c` is
//! `(+ a (* b c))`) and a snapshot reads as the syntax it parsed, whatever
//! the columns hold.
//!
//! Items, statements, expressions and patterns print as S-expressions. What
//! is written at the type level (types, bounds, constant arguments and
//! paths) prints as canonical source text, `heap::*[u8]` or `Memory where
//! { Size = u32 }`, an atom of the S-expression around it. Literals print
//! as written. Spans are left out: the suite asserts them where they matter.

use super::*;

/// One node of the printed tree: an atom, or a parenthesized list.
pub(super) enum Sexp {
	Atom(String),
	List(Vec<Sexp>),
}

impl Sexp {
	fn atom(text: impl Into<String>) -> Self {
		Sexp::Atom(text.into())
	}

	/// A list whose head is `head`.
	fn head(head: &str, children: impl IntoIterator<Item = Sexp>) -> Self {
		let mut items = vec![Sexp::atom(head)];
		items.extend(children);
		Sexp::List(items)
	}

	/// On one line.
	pub(super) fn flat(&self) -> String {
		let mut out = String::new();
		self.write_flat(&mut out);
		out
	}

	fn write_flat(&self, out: &mut String) {
		match self {
			Sexp::Atom(text) => out.push_str(text),
			Sexp::List(items) => {
				out.push('(');
				for (index, item) in items.iter().enumerate() {
					if index > 0 {
						out.push(' ');
					}
					item.write_flat(out);
				}
				out.push(')');
			}
		}
	}

	/// Within `width` columns where it can be: a list that does not fit
	/// keeps its leading atoms on its first line and puts every other child
	/// on a line of its own, two spaces further in.
	pub(super) fn pretty(&self, width: usize) -> String {
		let mut out = String::new();
		self.write_pretty(&mut out, 0, width);
		out
	}

	fn write_pretty(&self, out: &mut String, indent: usize, width: usize) {
		let flat = self.flat();
		let Sexp::List(items) = self else {
			out.push_str(&flat);
			return;
		};
		if indent + flat.len() <= width {
			out.push_str(&flat);
			return;
		}
		out.push('(');
		let leading = items
			.iter()
			.take_while(|item| matches!(item, Sexp::Atom(_)))
			.count();
		for (index, item) in items[..leading].iter().enumerate() {
			if index > 0 {
				out.push(' ');
			}
			item.write_flat(out);
		}
		for item in &items[leading..] {
			out.push('\n');
			out.extend(std::iter::repeat_n(' ', indent + 2));
			item.write_pretty(out, indent + 2, width);
		}
		out.push(')');
	}
}

/// Prints the nodes of one file's tree.
pub(super) struct Printer<'a> {
	ast: &'a AST,
	strings: &'a StringInterner,
	/// The file's text, where a literal's spelling is read.
	source: &'a str,
}

impl<'a> Printer<'a> {
	pub(super) fn new(
		ast: &'a AST,
		strings: &'a StringInterner,
		source: &'a str,
	) -> Self {
		Self {
			ast,
			strings,
			source,
		}
	}

	/// The file's items, in written order.
	pub(super) fn file(&self) -> Vec<Sexp> {
		self.ast
			.ids(self.ast.root)
			.map(|item| self.item(item))
			.collect()
	}

	fn name(&self, symbol: SymbolU32) -> &'a str {
		self.strings
			.resolve(symbol)
			.expect("symbol was interned by this parse")
	}

	fn text(&self, span: TextSpan) -> &'a str {
		&self.source[usize::from(span.start)..usize::from(span.end)]
	}

	fn label(&self, label: Option<Spanned<SymbolU32>>) -> Option<Sexp> {
		label.map(|label| Sexp::atom(format!(":{}", self.name(label.inner))))
	}

	fn visibility(&self, pub_at: Option<TextOffset>) -> Option<Sexp> {
		pub_at.map(|_| Sexp::atom("pub"))
	}

	// ── Items ───────────────────────────────────────────────────────────────

	fn item(&self, id: ItemId) -> Sexp {
		let mut item = self.item_without_where(id);
		if let (Sexp::List(items), Some(clause)) =
			(&mut item, self.where_clause(self.ast.item_scope(id)))
		{
			items.push(clause);
		}
		item
	}

	/// `(where (T Bound) ...)`, when a `where (...)` is written.
	fn where_clause(&self, scope: Option<ItemScope>) -> Option<Sexp> {
		let predicates = scope?.predicates?;
		Some(Sexp::head(
			"where",
			self.ast.list(predicates.list).iter().map(|predicate| {
				match *predicate {
					WherePredicate::Bound { subject, bound } => {
						Sexp::List(vec![
							Sexp::atom(self.ty(subject)),
							Sexp::atom(self.bound(bound)),
						])
					}
					WherePredicate::Representable { constant, ty } => {
						Sexp::head(
							"const",
							[
								Sexp::atom(self.constant(constant)),
								Sexp::atom(self.ty(ty)),
							],
						)
					}
					WherePredicate::Compare { lhs, op, rhs } => Sexp::head(
						"const",
						[
							Sexp::atom(self.constant(lhs)),
							Sexp::atom(op.as_str()),
							Sexp::atom(self.constant(rhs)),
						],
					),
				}
			}),
		))
	}

	fn item_without_where(&self, id: ItemId) -> Sexp {
		let ItemPrefix {
			attributes, pub_at, ..
		} = self.ast.item_prefix(id);
		let generic_params = self.ast.generic_params(id);
		match self.ast.item(id) {
			Item::Function { header, body } => self.function(
				"func",
				pub_at,
				attributes,
				generic_params,
				&header,
				body,
			),
			Item::PackageConst {
				name, ty, default, ..
			} => Sexp::head(
				"package-const",
				self.visibility(pub_at)
					.into_iter()
					.chain([Sexp::atom(self.name(name.inner))])
					.chain(self.attributes(attributes))
					.chain([Sexp::head("type", [Sexp::atom(self.ty(ty))])])
					.chain(default.map(|default| {
						Sexp::head(
							"default",
							[Sexp::atom(self.constant(default))],
						)
					})),
			),
			Item::PackageType {
				name,
				bounds,
				default,
				..
			} => Sexp::head(
				"package-type",
				self.visibility(pub_at)
					.into_iter()
					.chain([Sexp::atom(self.name(name.inner))])
					.chain(self.attributes(attributes))
					.chain(self.generic_params(generic_params))
					.chain(self.declared_bounds(bounds))
					.chain(default.map(|default| {
						Sexp::head("default", [Sexp::atom(self.ty(default))])
					})),
			),
			Item::Global {
				mut_at,
				name,
				ty,
				value,
			} => Sexp::head(
				"global",
				self.visibility(pub_at)
					.into_iter()
					.chain(mut_at.map(|_| Sexp::atom("mut")))
					.chain([Sexp::atom(self.name(name.inner))])
					.chain(self.attributes(attributes))
					.chain(self.annotation(ty))
					.chain(value.map(|value| self.expr(value))),
			),
			Item::Export { entry, .. } => {
				Sexp::head("export", [self.export_entry(&entry)])
			}
			Item::ExportBlock { entries, .. } => Sexp::head(
				"export-block",
				self.ast
					.list(entries)
					.iter()
					.map(|entry| self.export_entry(entry)),
			),
			Item::Import {
				external_name,
				internal_name,
				entries,
				..
			} => Sexp::head(
				"import",
				self.visibility(pub_at)
					.into_iter()
					.chain([
						Sexp::atom(self.text(external_name)),
						Sexp::atom(self.name(internal_name.inner)),
					])
					.chain(
						self.ast
							.list(entries)
							.iter()
							.map(|entry| self.import_entry(entry)),
					),
			),
			Item::Enum {
				repr,
				name,
				variants,
			} => Sexp::head(
				"enum",
				self.visibility(pub_at)
					.into_iter()
					.chain([Sexp::atom(self.name(name.inner))])
					.chain(self.attributes(attributes))
					.chain(self.ast.list(repr).iter().map(|field| {
						Sexp::head(
							"repr",
							self.visibility(field.pub_at)
								.into_iter()
								.chain(self.bound_to(field.binding, field.ty)),
						)
					}))
					.chain(self.ast.list(variants).iter().map(|variant| {
						match *variant {
							EnumVariant { name, value: None } => {
								Sexp::atom(self.name(name.inner))
							}
							EnumVariant {
								name,
								value: Some(value),
							} => Sexp::head(
								"=",
								[
									Sexp::atom(self.name(name.inner)),
									self.expr(value),
								],
							),
						}
					})),
			),
			Item::InherentImpl { target, items, .. } => Sexp::head(
				"impl",
				[Sexp::atom(self.type_path(target.segments))]
					.into_iter()
					.chain(self.generic_params(generic_params))
					.chain(self.ast.ids(items).map(|item| self.item(item))),
			),
			Item::TraitImpl {
				trait_name,
				target,
				items,
				..
			} => Sexp::head(
				"impl",
				[
					Sexp::atom(self.type_path(target.segments)),
					Sexp::atom(":"),
					Sexp::atom(self.type_path(trait_name.segments)),
				]
				.into_iter()
				.chain(self.generic_params(generic_params))
				.chain(self.ast.ids(items).map(|item| self.item(item))),
			),
			Item::Struct { name, fields, .. } => Sexp::head(
				"struct",
				self.visibility(pub_at)
					.into_iter()
					.chain([Sexp::atom(self.name(name.inner))])
					.chain(self.attributes(attributes))
					.chain(self.generic_params(generic_params))
					.chain(self.ast.list(fields).iter().map(|field| {
						Sexp::head(
							"field",
							self.visibility(field.pub_at)
								.into_iter()
								.chain(self.bound_to(field.binding, field.ty)),
						)
					})),
			),
			Item::Memory { name, size } => Sexp::head(
				"memory",
				self.visibility(pub_at)
					.into_iter()
					.chain([Sexp::atom(self.name(name.inner))])
					.chain(self.attributes(attributes))
					.chain([Sexp::atom(self.ty(size))]),
			),
			Item::Const { name, ty, value } => Sexp::head(
				"const",
				self.visibility(pub_at)
					.into_iter()
					.chain([Sexp::atom(self.name(name.inner))])
					.chain(self.attributes(attributes))
					.chain(self.annotation(ty))
					.chain(value.map(|value| self.expr(value))),
			),
			Item::Module { name, items, .. } => Sexp::head(
				"mod",
				self.visibility(pub_at)
					.into_iter()
					.chain([Sexp::atom(self.name(name.inner))])
					.chain(self.ast.ids(items).map(|item| self.item(item))),
			),
			Item::ModuleDeclaration { name } => Sexp::head(
				"mod-decl",
				self.visibility(pub_at)
					.into_iter()
					.chain([Sexp::atom(self.name(name.inner))]),
			),
			Item::Trait {
				name,
				supertraits,
				items,
			} => Sexp::head(
				"trait",
				self.visibility(pub_at)
					.into_iter()
					.chain([Sexp::atom(self.name(name.inner))])
					.chain(self.attributes(attributes))
					.chain(supertraits.map(|bound| {
						Sexp::head(
							"supertraits",
							[Sexp::atom(self.bound(bound))],
						)
					}))
					.chain(self.ast.ids(items).map(|item| self.item(item))),
			),
			Item::TypeSet {
				name,
				bounds,
				members,
			} => Sexp::head(
				"typeset",
				self.visibility(pub_at)
					.into_iter()
					.chain([Sexp::atom(self.name(name.inner))])
					.chain(self.attributes(attributes))
					.chain(bounds.map(|bound| {
						Sexp::head("bounds", [Sexp::atom(self.bound(bound))])
					}))
					.chain(self.ast.list(members).iter().map(|member| {
						Sexp::atom(self.type_path(member.segments))
					})),
			),
			Item::Use { tree } => Sexp::head(
				"use",
				self.visibility(pub_at)
					.into_iter()
					.chain([self.use_tree(String::new(), tree)]),
			),
			Item::TypeAlias {
				name, bounds, body, ..
			} => Sexp::head(
				"type",
				self.visibility(pub_at)
					.into_iter()
					.chain([Sexp::atom(self.name(name.inner))])
					.chain(self.attributes(attributes))
					.chain(self.generic_params(generic_params))
					.chain(self.declared_bounds(bounds))
					.chain(body.map(|body| Sexp::atom(self.ty(body)))),
			),
		}
	}

	/// `(bounds ..)` for what a declared type satisfies, when written.
	fn declared_bounds(&self, bounds: Option<BoundId>) -> Option<Sexp> {
		bounds
			.map(|bound| Sexp::head("bounds", [Sexp::atom(self.bound(bound))]))
	}

	/// `(head pub name (attr ..) (type-params ..) (params ..) (result ..)
	/// (block ..))`, each part only where it is written.
	fn function(
		&self,
		head: &str,
		pub_at: Option<TextOffset>,
		attributes: List<Attribute>,
		generic_params: List<GenericParam>,
		header: &FunctionHeader,
		block: Option<BlockId>,
	) -> Sexp {
		Sexp::head(
			head,
			self.visibility(pub_at)
				.into_iter()
				.chain(self.header(header, attributes, generic_params))
				.chain(block.map(|block| self.block("block", None, block))),
		)
	}

	/// A header's name and parts, with the attributes after the name.
	fn header(
		&self,
		header: &FunctionHeader,
		attributes: List<Attribute>,
		generic_params: List<GenericParam>,
	) -> impl Iterator<Item = Sexp> + use<'_, 'a> {
		let params =
			self.ast.list(header.params).iter().map(|param| {
				Sexp::List(self.bound_to(param.binding, param.ty))
			});
		[Sexp::atom(self.name(header.name.inner))]
			.into_iter()
			.chain(self.attributes(attributes))
			.chain(self.generic_params(generic_params))
			.chain([Sexp::head("params", params)])
			.chain(header.result.map(|result| {
				Sexp::head("result", [Sexp::atom(self.ty(result))])
			}))
	}

	/// What a parameter or a field is bound to, then its type: `x T`,
	/// `mut x T`, `& x T`, or `&mut x T`.
	fn bound_to(&self, binding: Binding, ty: Option<TypeId>) -> Vec<Sexp> {
		let modifier = match binding.modifier {
			BindingModifier::None => None,
			BindingModifier::Mut(_) => Some(Sexp::atom("mut")),
			BindingModifier::Shared(_) => Some(Sexp::atom("&")),
			BindingModifier::Exclusive(_) => Some(Sexp::atom("&mut")),
		};
		modifier
			.into_iter()
			.chain([Sexp::atom(self.name(binding.name.inner))])
			.chain(ty.map(|ty| Sexp::atom(self.ty(ty))))
			.collect()
	}

	/// `(type T)`, when a type is written.
	fn annotation(&self, ty: Option<TypeId>) -> Option<Sexp> {
		ty.map(|ty| Sexp::head("type", [Sexp::atom(self.ty(ty))]))
	}

	fn attributes(
		&self,
		attributes: List<Attribute>,
	) -> impl Iterator<Item = Sexp> + use<'_, 'a> {
		self.ast.list(attributes).iter().map(|attribute| {
			let name = Sexp::atom(self.name(attribute.name.inner));
			match attribute.value {
				AttributeValue::Word => Sexp::head("attr", [name]),
				AttributeValue::Named(arguments) => Sexp::head(
					"attr",
					[name].into_iter().chain(self.named(arguments)),
				),
			}
		})
	}

	/// `(type-params T (U Bound) (const N u32))`, when any is written.
	fn generic_params(&self, params: List<GenericParam>) -> Option<Sexp> {
		let params = self.ast.list(params);
		(!params.is_empty()).then(|| {
			Sexp::head(
				"generic-params",
				params.iter().map(|param| match *param {
					GenericParam::Type { name, bounds: None } => {
						Sexp::atom(self.name(name.inner))
					}
					GenericParam::Type {
						name,
						bounds: Some(bounds),
					} => Sexp::List(vec![
						Sexp::atom(self.name(name.inner)),
						Sexp::atom(self.bound(bounds)),
					]),
					GenericParam::Const { name, ty, .. } => Sexp::head(
						"const",
						[
							Sexp::atom(self.name(name.inner)),
							Sexp::atom(self.ty(ty)),
						],
					),
				}),
			)
		})
	}

	fn export_entry(&self, entry: &ExportEntry) -> Sexp {
		let name = Sexp::atom(self.name(entry.name.inner));
		match entry.alias {
			None => name,
			Some(alias) => Sexp::List(vec![name, Sexp::atom(self.text(alias))]),
		}
	}

	fn import_entry(&self, entry: &ImportEntry) -> Sexp {
		match *entry {
			ImportEntry::Declaration {
				external_name,
				declaration,
				..
			} => {
				let external =
					external_name.map(|name| Sexp::atom(self.text(name)));
				match declaration {
					ImportDeclaration::Function { header, scope, .. } => {
						let scope = scope.map(|scope| self.ast.scope(scope));
						Sexp::head(
							"func",
							external
								.into_iter()
								.chain(
									self.header(
										&header,
										List::EMPTY,
										scope
											.and_then(|scope| scope.params)
											.map_or(List::EMPTY, |params| {
												params.list
											}),
									),
								)
								.chain(self.where_clause(scope)),
						)
					}
					ImportDeclaration::Global { mut_at, name, ty } => {
						Sexp::head(
							"global",
							external
								.into_iter()
								.chain(mut_at.map(|_| Sexp::atom("mut")))
								.chain([
									Sexp::atom(self.name(name.inner)),
									Sexp::head(
										"type",
										[Sexp::atom(self.ty(ty))],
									),
								]),
						)
					}
					ImportDeclaration::Memory { name, size } => Sexp::head(
						"memory",
						external.into_iter().chain([
							Sexp::atom(self.name(name.inner)),
							Sexp::atom(self.ty(size)),
						]),
					),
				}
			}
			ImportEntry::Use { pub_at, tree } => Sexp::head(
				"use",
				self.visibility(pub_at)
					.into_iter()
					.chain([self.use_tree(String::new(), tree)]),
			),
		}
	}

	/// A `use` tree, the path walked to so far in `prefix`: a straight path
	/// is one atom (`math::add`, `math::*`), a rename is `(as math::add
	/// plus)`, and a group is `(group math::geom ..)` of its branches.
	fn use_tree(&self, mut prefix: String, tree: UseTreeId) -> Sexp {
		match self.ast.use_tree(tree) {
			UseTree::Glob { segment } => {
				prefix.push_str(self.name(segment.inner));
				prefix.push_str("::*");
				Sexp::Atom(prefix)
			}
			UseTree::Name {
				segment,
				alias: None,
			} => {
				prefix.push_str(self.name(segment.inner));
				Sexp::Atom(prefix)
			}
			UseTree::Name {
				segment,
				alias: Some(alias),
			} => {
				prefix.push_str(self.name(segment.inner));
				Sexp::head(
					"as",
					[Sexp::Atom(prefix), Sexp::atom(self.name(alias.inner))],
				)
			}
			UseTree::Path { segment, rest } => {
				prefix.push_str(self.name(segment.inner));
				prefix.push_str("::");
				self.use_tree(prefix, rest)
			}
			UseTree::Group {
				segment, branches, ..
			} => {
				prefix.push_str(self.name(segment.inner));
				Sexp::head(
					"group",
					[Sexp::Atom(prefix)].into_iter().chain(
						self.ast
							.ids(branches)
							.map(|branch| self.use_tree(String::new(), branch)),
					),
				)
			}
			UseTree::Package {
				package,
				type_args,
				rest,
			} => {
				prefix.push_str("package(");
				prefix.push_str(self.text(package));
				prefix.push(')');
				if let Some(args) = type_args {
					let args = self.ast.type_args(args);
					prefix.push_str("::<");
					if let Some(labels) = args.labels {
						let values = self.ast.list(args.values);
						let entries: Vec<String> = self
							.ast
							.list(labels)
							.iter()
							.zip(values)
							.enumerate()
							.map(|(at, (label, &argument))| {
								let label = self.name(label.inner);
								if self.ast.is_shorthand(args, at) {
									label.to_string()
								} else {
									format!(
										"{label} = {}",
										self.type_argument(argument)
									)
								}
							})
							.collect();
						prefix.push_str(&entries.join(", "));
					}
					prefix.push('>');
				}
				match rest {
					UsePackageRest::Alias(alias) => Sexp::head(
						"as",
						[
							Sexp::Atom(prefix),
							Sexp::atom(self.name(alias.inner)),
						],
					),
					UsePackageRest::Path(rest) => {
						prefix.push_str("::");
						self.use_tree(prefix, rest)
					}
					UsePackageRest::Group { branches, .. } => Sexp::head(
						"group",
						[Sexp::Atom(prefix)].into_iter().chain(
							self.ast.ids(branches).map(|branch| {
								self.use_tree(String::new(), branch)
							}),
						),
					),
					UsePackageRest::Glob => {
						prefix.push_str("::*");
						Sexp::Atom(prefix)
					}
				}
			}
		}
	}

	// ── Blocks and statements ───────────────────────────────────────────────

	/// `(head :label (; statement) .. tail)`: each statement as written,
	/// then the tail, the block's value, bare.
	fn block(
		&self,
		head: &str,
		label: Option<Spanned<SymbolU32>>,
		block: BlockId,
	) -> Sexp {
		self.headed_block(head, label, None, block)
	}

	/// A block after its label and, for a loop, its parameters.
	fn headed_block(
		&self,
		head: &str,
		label: Option<Spanned<SymbolU32>>,
		header: Option<LoopHeaderId>,
		block: BlockId,
	) -> Sexp {
		let Block { statements, tail } = self.ast.block(block);
		let header = header.map(|header| {
			let LoopHeader {
				params, initials, ..
			} = self.ast.loop_header(header);
			let params = (self.ast.list(params).iter())
				.zip(self.ast.list(initials))
				.map(|(param, &initial)| {
					Sexp::head(
						"=",
						[
							Sexp::List(self.bound_to(param.binding, param.ty)),
							self.expr(initial),
						],
					)
				});
			Sexp::head("params", params)
		});
		Sexp::head(
			head,
			self.label(label)
				.into_iter()
				.chain(header)
				.chain(
					self.ast
						.list(statements)
						.iter()
						.map(|&statement| self.statement(statement)),
				)
				.chain(tail.map(|tail| self.expr(tail))),
		)
	}

	fn statement(&self, statement: StmtId) -> Sexp {
		match self.ast.statement(statement) {
			Statement::Expression(expr) => Sexp::head(";", [self.expr(expr)]),
			Statement::LocalDefinition { pattern, ty, value } => Sexp::head(
				"local",
				[self.pattern(pattern)]
					.into_iter()
					.chain(self.annotation(ty))
					.chain([self.expr(value)]),
			),
		}
	}

	// ── Expressions ─────────────────────────────────────────────────────────

	/// A construct's own block prints as an `if`'s does.
	fn branch(&self, branch: Branch) -> Sexp {
		match branch {
			Branch::Block(block) => self.block("block", None, block),
			Branch::Expression(expr) => self.expr(expr),
		}
	}

	pub(super) fn expr(&self, expr: ExprId) -> Sexp {
		match self.ast.expr(expr) {
			Expression::Error => Sexp::atom("<error>"),
			Expression::Int { value } => Sexp::atom(value.to_string()),
			Expression::Float | Expression::String | Expression::Char => {
				Sexp::atom(self.text(self.ast.expr_span(expr)))
			}
			Expression::Placeholder => Sexp::atom("_"),
			// `u` keeps a unary `-` apart from a binary one.
			Expression::Unary { operator, operand } => {
				Sexp::head(&format!("u{operator}"), [self.expr(operand)])
			}
			Expression::Binary {
				operator,
				left,
				right,
				..
			} => Sexp::head(
				operator.as_str(),
				[self.expr(left), self.expr(right)],
			),
			Expression::Call { callee, arguments } => Sexp::head(
				"call",
				[self.expr(callee)]
					.into_iter()
					.chain(self.arguments(arguments)),
			),
			Expression::NamedList { arguments, .. } => {
				Sexp::head("named", self.named(arguments))
			}
			Expression::ObjectAccess { object, member } => Sexp::head(
				".",
				[
					self.expr(object),
					Sexp::Atom(self.segment(&self.ast.segment(member), "::")),
				],
			),
			Expression::Deref { pointer } => {
				Sexp::head(".*", [self.expr(pointer)])
			}
			Expression::AddressOf { value, mode } => {
				let head = match mode {
					BorrowMode::Shared => ".&",
					BorrowMode::Exclusive => ".&mut",
				};
				Sexp::head(head, [self.expr(value)])
			}
			Expression::Borrow { mode, operand } => {
				let head = match mode {
					BorrowMode::Shared => "&",
					BorrowMode::Exclusive => "&mut",
				};
				Sexp::head(head, [self.expr(operand)])
			}
			Expression::Return { value } => {
				Sexp::head("return", value.map(|value| self.expr(value)))
			}
			Expression::Block { label, block } => {
				self.block("block", label, block)
			}
			Expression::Break { label, value } => Sexp::head(
				"break",
				self.label(label)
					.into_iter()
					.chain(value.map(|value| self.expr(value))),
			),
			Expression::Continue { label, value } => Sexp::head(
				"continue",
				self.label(label)
					.into_iter()
					.chain(value.map(|value| self.expr(value))),
			),
			Expression::IfElse {
				condition,
				then_block,
				else_block,
			} => Sexp::head(
				"if",
				[self.expr(condition), self.block("block", None, then_block)]
					.into_iter()
					.chain(else_block.map(|branch| self.branch(branch))),
			),
			Expression::Match {
				scrutinee, arms, ..
			} => Sexp::head(
				"match",
				[self.expr(scrutinee)].into_iter().chain(
					self.ast.list(arms).iter().map(|arm| {
						Sexp::head(
							"=>",
							[self.pattern(arm.pattern), self.branch(arm.body)],
						)
					}),
				),
			),
			Expression::Loop {
				label,
				header,
				block,
			} => self.headed_block("loop", label, header, block),
			Expression::Ident(name) => Sexp::atom(self.name(name)),
			Expression::Path(segments) => {
				Sexp::Atom(self.path(self.ast.list(segments), "::"))
			}
			Expression::QualifiedPath { root, segments } => Sexp::Atom(
				self.rooted(&self.qualified_root(root), segments, "::"),
			),
			Expression::Grouped { inner, segments } => Sexp::Atom(self.rooted(
				&format!("<{}>", self.ty(inner)),
				segments,
				"::",
			)),
			Expression::Tuple { elements } => Sexp::head(
				"tuple",
				self.ast
					.list(elements)
					.iter()
					.map(|&element| self.expr(element)),
			),
			Expression::Ascription { value, ty } => {
				Sexp::head(":", [self.expr(value), Sexp::atom(self.ty(ty))])
			}
			Expression::ArrayList { elements } => Sexp::head(
				"array",
				self.ast
					.list(elements)
					.iter()
					.map(|&element| self.expr(element)),
			),
			Expression::ArrayRepeat { value, count } => Sexp::head(
				"repeat",
				[self.expr(value), Sexp::atom(self.constant(count))],
			),
			Expression::Index { object, index } => {
				Sexp::head("index", [self.expr(object), self.expr(index)])
			}
			Expression::Static { container, value } => Sexp::head(
				"static",
				[Sexp::atom(self.ty(container)), self.expr(value)],
			),
		}
	}

	/// A named list's entries: `(x value)`, or `x` for the shorthand.
	/// A call's argument list: each positional argument,
	/// or the named list as one.
	fn arguments(&self, arguments: ExprId) -> Vec<Sexp> {
		match self.ast.expr(arguments) {
			Expression::Tuple { elements } => self
				.ast
				.list(elements)
				.iter()
				.map(|&element| self.expr(element))
				.collect(),
			Expression::NamedList { arguments, .. } => {
				vec![Sexp::head("named", self.named(arguments))]
			}
			_ => unreachable!("an argument list is a tuple or a named list"),
		}
	}

	fn named(
		&self,
		arguments: NamedList,
	) -> impl Iterator<Item = Sexp> + use<'_, 'a> {
		self.ast
			.list(arguments.labels)
			.iter()
			.zip(self.ast.list(arguments.values))
			.enumerate()
			.map(move |(at, (label, &value))| {
				let name = Sexp::atom(self.name(label.inner));
				if self.ast.is_shorthand(arguments, at) {
					name
				} else {
					Sexp::List(vec![name, self.expr(value)])
				}
			})
	}

	// ── Patterns ────────────────────────────────────────────────────────────

	/// A binding is `x` or `(mut x)`, a constant `(const MAX)`, a
	/// destructure `(tuple ..)`, `(Point a ..)` or `(Point (named x (y b)
	/// ..))`.
	pub(super) fn pattern(&self, pattern: PatId) -> Sexp {
		match self.ast.pattern(pattern) {
			Pattern::Wildcard => Sexp::atom("_"),
			Pattern::Binding { modifier, name } => {
				let name = Sexp::atom(self.name(name.inner));
				match modifier {
					ModifierKind::None => name,
					ModifierKind::Mut => Sexp::head("mut", [name]),
					ModifierKind::Shared => Sexp::head("&", [name]),
					ModifierKind::Exclusive => Sexp::head("&mut", [name]),
				}
			}
			Pattern::Constant { path } => Sexp::head(
				"const",
				[Sexp::Atom(self.path(self.ast.list(path), "::"))],
			),
			Pattern::Literal(literal) => Sexp::Atom(
				self.literal(literal, self.ast.pattern_span(pattern)),
			),
			Pattern::Or(alternatives) => Sexp::head(
				"|",
				self.ast
					.list(alternatives)
					.iter()
					.map(|&alternative| self.pattern(alternative)),
			),
			Pattern::Destructure(Destructure::Tuple { elements }) => {
				Sexp::head("tuple", self.pattern_elements(elements))
			}
			Pattern::Destructure(Destructure::Struct { path, elements }) => {
				Sexp::head(
					&self.path(self.ast.list(path), "::"),
					self.pattern_elements(elements),
				)
			}
			Pattern::Destructure(Destructure::NamedStruct {
				path,
				fields,
				..
			}) => {
				let fields =
					self.ast.list(fields).iter().map(|field| match *field {
						PatternFieldItem::Field(PatternField {
							name,
							kind:
								PatternFieldKind::Binding {
									mut_at: None,
									alias: None,
								},
						}) => Sexp::atom(self.name(name.inner)),
						PatternFieldItem::Field(PatternField {
							name,
							kind:
								PatternFieldKind::Binding {
									mut_at: Some(_),
									alias: None,
								},
						}) => Sexp::head(
							"mut",
							[Sexp::atom(self.name(name.inner))],
						),
						PatternFieldItem::Field(PatternField {
							name,
							kind:
								PatternFieldKind::Binding {
									mut_at,
									alias: Some(alias),
								},
						}) => {
							let target = if mut_at.is_some() {
								Sexp::head(
									"mut",
									[Sexp::atom(self.name(alias.inner))],
								)
							} else {
								Sexp::atom(self.name(alias.inner))
							};
							Sexp::List(vec![
								Sexp::atom(self.name(name.inner)),
								target,
							])
						}
						PatternFieldItem::Field(PatternField {
							name,
							kind: PatternFieldKind::Pattern(pattern),
						}) => Sexp::List(vec![
							Sexp::atom(self.name(name.inner)),
							self.pattern(pattern),
						]),
						PatternFieldItem::Rest(_) => Sexp::atom(".."),
					});
				Sexp::head(
					&self.path(self.ast.list(path), "::"),
					[Sexp::head("named", fields)],
				)
			}
			Pattern::Error => Sexp::atom("<error>"),
		}
	}

	fn pattern_elements(
		&self,
		elements: List<PatternElement>,
	) -> impl Iterator<Item = Sexp> + use<'_, 'a> {
		self.ast
			.list(elements)
			.iter()
			.map(|element| match *element {
				PatternElement::Pattern(pattern) => self.pattern(pattern),
				PatternElement::Rest(_) => Sexp::atom(".."),
			})
	}

	/// A literal as written; a number by its value.
	fn literal(&self, literal: Literal, span: TextSpan) -> String {
		match literal {
			Literal::Int(value) => value.to_string(),
			Literal::NegInt(value) => format!("-{value}"),
			Literal::Char | Literal::Float | Literal::String => {
				self.text(span).to_string()
			}
		}
	}

	// ── The type level, as source text ──────────────────────────────────────

	pub(super) fn ty(&self, ty: TypeId) -> String {
		match self.ast.ty(ty) {
			TypeExpression::Error => "<error>".to_string(),
			TypeExpression::Infer => "_".to_string(),
			TypeExpression::Never => "!".to_string(),
			TypeExpression::Const(value) => {
				format!("const {}", self.constant(value))
			}
			TypeExpression::Ident(name) => self.name(name).to_string(),
			TypeExpression::Path(segments) => self.type_path(segments),
			TypeExpression::Tuple { elements } => {
				match self.ast.list(elements) {
					// The comma keeps a tuple of one apart from its element.
					[element] => format!("({},)", self.ty(*element)),
					elements => format!("({})", self.types(elements)),
				}
			}
			TypeExpression::Function { params, result, .. } => {
				let params = self
					.ast
					.list(params)
					.iter()
					.map(|param| match param.name {
						Some(name) => {
							format!(
								"{}: {}",
								self.name(name.inner),
								self.ty(param.ty)
							)
						}
						None => self.ty(param.ty),
					})
					.collect::<Vec<_>>()
					.join(", ");
				match result {
					Some(result) => {
						format!("func({params}) -> {}", self.ty(result))
					}
					None => format!("func({params})"),
				}
			}
			TypeExpression::Pointer { memory, inner } => {
				let memory = memory.map_or(String::new(), |memory| {
					format!("{}::", self.type_path(memory))
				});
				format!("{memory}*{}", self.ty(inner))
			}
			TypeExpression::Slice { inner } => format!("[{}]", self.ty(inner)),
			TypeExpression::Borrow {
				mode,
				origin,
				content,
			} => {
				let mode = match mode {
					BorrowMode::Shared => "&",
					BorrowMode::Exclusive => "&mut",
				};
				let origin = self
					.ast
					.list(origin)
					.iter()
					.map(|name| self.name(name.inner).to_string())
					.collect::<Vec<_>>()
					.join(".");
				match content {
					Some(content) => {
						format!("{mode}{{{origin}}} {}", self.ty(content))
					}
					None => format!("{mode}{{{origin}}}"),
				}
			}
			TypeExpression::Array { inner, length } => {
				format!("[{}; {}]", self.ty(inner), self.constant(length))
			}
			TypeExpression::QualifiedPath { root, segments } => {
				self.rooted(&self.qualified_root(root), segments, "")
			}
			TypeExpression::Grouped { inner, segments } => {
				self.rooted(&format!("<{}>", self.ty(inner)), segments, "")
			}
		}
	}

	fn types(&self, types: &[TypeId]) -> String {
		types
			.iter()
			.map(|&ty| self.ty(ty))
			.collect::<Vec<_>>()
			.join(", ")
	}

	fn bound(&self, bound: BoundId) -> String {
		match self.ast.bound(bound) {
			BoundExpression::Error => "<error>".to_string(),
			BoundExpression::Path(segments) => self.type_path(segments),
			BoundExpression::WithBindings { path, bindings, .. } => {
				let bindings = self
					.ast
					.list(bindings)
					.iter()
					.map(|&binding| self.generic_binding(binding))
					.collect::<Vec<_>>()
					.join(", ");
				format!("{}::{{ {bindings} }}", self.type_path(path))
			}
			BoundExpression::BoundList(bounds) => self
				.ast
				.list(bounds)
				.iter()
				.map(|&bound| self.bound(bound))
				.collect::<Vec<_>>()
				.join(" + "),
		}
	}

	/// A constant argument as written where only a constant can be (an
	/// array's length): a path without its `const`.
	fn constant(&self, constant: ConstId) -> String {
		match self.ast.constant(constant) {
			ConstArgument::Literal(literal) => {
				self.literal(literal, self.ast.const_span(constant))
			}
			ConstArgument::Named(path) => self.const_path(path),
			ConstArgument::Infer => "_".to_string(),
			ConstArgument::Error => "<error>".to_string(),
		}
	}

	fn const_path(&self, path: ConstPath) -> String {
		match path {
			ConstPath::Ident(name) => self.name(name).to_string(),
			ConstPath::Path(segments) => self.type_path(segments),
			ConstPath::QualifiedPath { root, segments } => {
				self.rooted(&self.qualified_root(root), segments, "")
			}
			ConstPath::Grouped { inner, segments } => {
				self.rooted(&format!("<{}>", self.ty(inner)), segments, "")
			}
		}
	}

	/// A generic argument.
	fn type_argument(&self, argument: GenericArgument) -> String {
		match argument {
			GenericArgument::Type(ty) => self.ty(ty),
			GenericArgument::Const(constant) => self.constant(constant),
		}
	}

	/// One entry of a type-level `{ .. }` binding block.
	fn generic_binding(&self, binding: GenericBinding) -> String {
		let name = self.name(binding.name.inner);
		match binding.kind {
			GenericBindingKind::TypeBound(bound) => {
				format!("{name}: {}", self.bound(bound))
			}
			GenericBindingKind::TypeEquals(ty) => {
				format!("{name} == {}", self.ty(ty))
			}
			GenericBindingKind::TypeBoundEquals(bound, ty) => {
				format!("{name}: {} == {}", self.bound(bound), self.ty(ty))
			}
			GenericBindingKind::ConstType(ty) => {
				format!("const {name}: {}", self.ty(ty))
			}
			GenericBindingKind::ConstCompare(op, value) => {
				format!("const {name} {op} {}", self.constant(value))
			}
			GenericBindingKind::ConstTypeCompare(ty, op, value) => {
				format!(
					"const {name}: {} {op} {}",
					self.ty(ty),
					self.constant(value)
				)
			}
		}
	}

	/// `<Type as Trait>`.
	fn qualified_root(&self, root: QualifiedRootId) -> String {
		let root = self.ast.qualified_root(root);
		format!(
			"<{} as {}>",
			self.ty(root.self_type),
			self.type_path(root.trait_path)
		)
	}

	/// A bracketed root and the segments after it.
	fn rooted(
		&self,
		root: &str,
		segments: List<PathSegment>,
		turbofish: &str,
	) -> String {
		let mut path = root.to_string();
		for segment in self.ast.list(segments) {
			path.push_str("::");
			path.push_str(&self.segment(segment, turbofish));
		}
		path
	}

	/// A path in a type, its arguments in bare `<..>`.
	fn type_path(&self, segments: List<PathSegment>) -> String {
		self.path(self.ast.list(segments), "")
	}

	/// The segments joined by `::`, each with its arguments after
	/// `turbofish` (`::` in a value, nothing in a type).
	fn path(&self, segments: &[PathSegment], turbofish: &str) -> String {
		segments
			.iter()
			.map(|segment| self.segment(segment, turbofish))
			.collect::<Vec<_>>()
			.join("::")
	}

	/// A segment and its arguments: positional ones after `turbofish`,
	/// named ones always after `::`.
	fn segment(&self, segment: &PathSegment, turbofish: &str) -> String {
		let name = self.name(segment.ident.inner);
		let Some(args) = self.ast.segment_type_args(segment) else {
			return name.to_string();
		};
		let values = self.ast.list(args.values);
		let (open, arguments): (_, Vec<String>) = match args.labels {
			None => (
				turbofish,
				values
					.iter()
					.map(|&argument| self.type_argument(argument))
					.collect(),
			),
			Some(labels) => (
				"::",
				self.ast
					.list(labels)
					.iter()
					.zip(values)
					.enumerate()
					.map(|(at, (label, &argument))| {
						let label = self.name(label.inner);
						if self.ast.is_shorthand(args, at) {
							label.to_string()
						} else {
							format!(
								"{label} = {}",
								self.type_argument(argument)
							)
						}
					})
					.collect(),
			),
		};
		format!("{name}{open}<{}>", arguments.join(", "))
	}
}
