//! Difference-constraint solver for integer constant clauses (`notes/constant-clauses.md`).
//!
//! Each node represents an integer value, with node `0` anchored at `0`.
//! A directed edge `(from -> to, weight)` encodes the inequality
//! `value(to) - value(from) <= weight`.
//!
//! - `x <= c` is `(ZERO -> x, c)`
//! - `x >= c` is `(x -> ZERO, -c)`
//! - `a <= b` is `(b -> a, 0)`
//! - `a < b`  is `(b -> a, -1)`
//!
//! A required bound `to - from <= k` follows from the assumptions whenever the
//! shortest path from `from` to `to` has total weight `<= k` (Bellman–Ford
//! over the small graph of constants in one item's assumption env).

use crate::ast::ConstCompareOp;
use crate::tir::types::TypeIndex;

#[derive(Clone, Copy, PartialEq, Eq)]
struct NodeId(u32);

impl NodeId {
	const ZERO: Self = Self(0);

	fn index(self) -> usize {
		self.0 as usize
	}
}

#[derive(Clone, Copy)]
struct Edge {
	from: NodeId,
	to: NodeId,
	weight: i128,
}

impl Edge {
	const fn new(from: NodeId, to: NodeId, weight: i128) -> Self {
		Self { from, to, weight }
	}
}

/// Difference-constraint graph over the integer constants in scope.
pub(in crate::tir) struct ConstGraph {
	/// Node `0` is `NodeId::ZERO`; nodes `1..` are interned `TypeIndex`
	/// constant terms (`GenericParam` or `ConstRef`).
	terms: Vec<TypeIndex>,
	edges: Vec<Edge>,
}

impl ConstGraph {
	pub(in crate::tir) fn new() -> Self {
		Self {
			terms: Vec::new(),
			edges: Vec::new(),
		}
	}

	/// Ensures `term` has a node in the graph.
	pub(in crate::tir) fn ensure_term(&mut self, term: TypeIndex) {
		self.node(term);
	}

	/// Number of non-zero constant terms registered in the graph.
	pub(in crate::tir) fn term_count(&self) -> usize {
		self.terms.len()
	}

	/// The `index`-th registered constant term.
	pub(in crate::tir) fn term(&self, index: usize) -> TypeIndex {
		self.terms[index]
	}

	fn node(&mut self, term: TypeIndex) -> NodeId {
		if let Some(pos) = self.terms.iter().position(|&t| t == term) {
			return NodeId((pos + 1) as u32);
		}
		self.terms.push(term);
		NodeId(self.terms.len() as u32)
	}

	fn find(&self, term: TypeIndex) -> Option<NodeId> {
		self.terms
			.iter()
			.position(|&t| t == term)
			.map(|pos| NodeId((pos + 1) as u32))
	}

	fn node_count(&self) -> usize {
		self.terms.len() + 1
	}

	fn add_edge(&mut self, edge: Edge) {
		self.edges.push(edge);
	}

	fn add_edges(&mut self, (first, second): (Edge, Option<Edge>)) {
		self.add_edge(first);
		if let Some(second) = second {
			self.add_edge(second);
		}
	}

	/// Assumes `min <= term <= max`.
	pub(in crate::tir) fn assume_range(
		&mut self,
		term: TypeIndex,
		min: i128,
		max: i128,
	) {
		let u = self.node(term);
		self.add_edge(Edge::new(u, NodeId::ZERO, -min));
		self.add_edge(Edge::new(NodeId::ZERO, u, max));
	}

	/// Assumes `term >= min`.
	pub(in crate::tir) fn assume_lower(&mut self, term: TypeIndex, min: i128) {
		let u = self.node(term);
		self.add_edge(Edge::new(u, NodeId::ZERO, -min));
	}

	/// Assumes `term == value`.
	pub(in crate::tir) fn assume_exact(
		&mut self,
		term: TypeIndex,
		value: i128,
	) {
		self.assume_range(term, value, value);
	}

	/// Assumes `lhs op rhs` where `rhs` is a literal integer.
	pub(in crate::tir) fn assume_cmp_literal(
		&mut self,
		lhs: TypeIndex,
		op: ConstCompareOp,
		rhs: i128,
	) {
		let a = self.node(lhs);
		self.add_edges(literal_edges(a, op, rhs));
	}

	/// Assumes `lhs op rhs` between two constant terms.
	pub(in crate::tir) fn assume_cmp_terms(
		&mut self,
		lhs: TypeIndex,
		op: ConstCompareOp,
		rhs: TypeIndex,
	) {
		let a = self.node(lhs);
		let b = self.node(rhs);
		self.add_edges(term_edges(a, op, b));
	}

	/// Whether the graph proves `lhs op rhs` for a literal `rhs`.
	pub(in crate::tir) fn proves_cmp_literal(
		&self,
		lhs: TypeIndex,
		op: ConstCompareOp,
		rhs: i128,
	) -> bool {
		let Some(a) = self.find(lhs) else {
			return false;
		};
		self.proves_edges(literal_edges(a, op, rhs))
	}

	/// Whether the graph proves `lhs op rhs` between two constant terms.
	pub(in crate::tir) fn proves_cmp_terms(
		&self,
		lhs: TypeIndex,
		op: ConstCompareOp,
		rhs: TypeIndex,
	) -> bool {
		if lhs == rhs {
			return matches!(
				op,
				ConstCompareOp::Eq | ConstCompareOp::Le | ConstCompareOp::Ge
			);
		}
		let (Some(a), Some(b)) = (self.find(lhs), self.find(rhs)) else {
			return false;
		};
		self.proves_edges(term_edges(a, op, b))
	}

	/// Whether the graph proves `min <= term <= max`.
	pub(in crate::tir) fn proves_range(
		&self,
		term: TypeIndex,
		min: i128,
		max: i128,
	) -> bool {
		let Some(a) = self.find(term) else {
			return false;
		};
		let mut dist = Vec::new();
		self.proves_diff(Edge::new(a, NodeId::ZERO, -min), &mut dist)
			&& self.proves_diff(Edge::new(NodeId::ZERO, a, max), &mut dist)
	}

	fn proves_edges(&self, (first, second): (Edge, Option<Edge>)) -> bool {
		let mut dist = Vec::new();
		self.proves_diff(first, &mut dist)
			&& second.is_none_or(|e| self.proves_diff(e, &mut dist))
	}

	/// Whether `value(to) - value(from) <= weight` follows from the edges.
	fn proves_diff(&self, query: Edge, dist: &mut Vec<i128>) -> bool {
		if query.from == query.to {
			return 0 <= query.weight;
		}
		const UNREACHABLE: i128 = i128::MAX;
		let n = self.node_count();
		dist.clear();
		dist.resize(n, UNREACHABLE);
		dist[query.from.index()] = 0;
		for _ in 0..n.saturating_sub(1) {
			let mut changed = false;
			for &edge in &self.edges {
				let d = dist[edge.from.index()];
				if d == UNREACHABLE {
					continue;
				}
				let cand = d.saturating_add(edge.weight);
				let slot = &mut dist[edge.to.index()];
				if cand < *slot {
					*slot = cand;
					changed = true;
				}
			}
			if !changed {
				break;
			}
		}
		let d = dist[query.to.index()];
		d != UNREACHABLE && d <= query.weight
	}
}

fn literal_edges(
	a: NodeId,
	op: ConstCompareOp,
	rhs: i128,
) -> (Edge, Option<Edge>) {
	match op {
		ConstCompareOp::Eq => (
			Edge::new(NodeId::ZERO, a, rhs),
			Some(Edge::new(a, NodeId::ZERO, -rhs)),
		),
		ConstCompareOp::Le => (Edge::new(NodeId::ZERO, a, rhs), None),
		ConstCompareOp::Lt => {
			(Edge::new(NodeId::ZERO, a, rhs.saturating_sub(1)), None)
		}
		ConstCompareOp::Ge => (Edge::new(a, NodeId::ZERO, -rhs), None),
		ConstCompareOp::Gt => {
			(Edge::new(a, NodeId::ZERO, -(rhs.saturating_add(1))), None)
		}
	}
}

fn term_edges(
	a: NodeId,
	op: ConstCompareOp,
	b: NodeId,
) -> (Edge, Option<Edge>) {
	match op {
		ConstCompareOp::Eq => (Edge::new(b, a, 0), Some(Edge::new(a, b, 0))),
		ConstCompareOp::Le => (Edge::new(b, a, 0), None),
		ConstCompareOp::Lt => (Edge::new(b, a, -1), None),
		ConstCompareOp::Ge => (Edge::new(a, b, 0), None),
		ConstCompareOp::Gt => (Edge::new(a, b, -1), None),
	}
}
