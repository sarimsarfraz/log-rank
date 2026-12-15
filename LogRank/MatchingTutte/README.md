# Positive support of a fractional perfect matching

Import `LogRank.MatchingTutte.Main` for `LogRank.Matching.supported`. Its hypotheses are the explicit nonnegativity, vertex degree and odd-cut constraints in [the network specification](../Matching/Spec.lean).

[Graph](Graph.lean) forms the simple graph in which two vertices are adjacent if they are joined by any strictly positive edge. Delete any vertex set \(U\). If a positive edge crosses an odd component of the remaining graph, its other endpoint belongs to \(U\). Thus a positive edge can cross at most one of those components.

[Charge](Charge.lean) sums the original odd-cut constraints. Each component requires at least one unit of outgoing weight and each deleted vertex receives at most one unit, so the number of odd components is at most \(|U|\). Mathlib's `SimpleGraph.tutte` yields a perfect matching of the positive support.

[Main](Main.lean) chooses a positive edge for each matched unordered pair. Choosing by pair ensures that both endpoints of a matched pair use the same edge, even in the presence of parallel edges.
