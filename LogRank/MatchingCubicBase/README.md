# Cubic graphs without nontrivial tight odd cuts

The entry point is `LogRank.Matching.cubic_base` in `LogRank.MatchingCubicBase`.
Its inputs are a finite loopless multigraph, the exact matching polytope
description, a cubic covering by three perfect matchings, at least four
vertices, and a perfect matching crossing each nontrivial odd cut more
than once. The matching may depend on the cut.

Write $n$ and $m$ for the vertex and edge counts, and $r$ for the real
linear dimension of the span of the perfect matching vectors. The set
`bad G` consists of the vertices $v$ for which no edge set has degree
three at $v$ and degree one at every other vertex. The conclusion is

$$ n + 2|\mathrm{bad}(G)| + 42 \le 14r + 4. $$

* [Spec.lean](Spec.lean) defines the exceptional vertices.
* [Interior.lean](Interior.lean) uses successive midpoints to find a
  feasible point whose active inequalities are tight on every perfect
  matching. Every edge occurs in a matching, and the only remaining
  active odd cuts are vertex stars. Thus any direction in the kernel of
  the degree map is tangent. The perturbation theorem and the polytope
  identity put that kernel inside the matching span. The inclusion is
  strict because a matching has nonzero degree. Rank-nullity gives
  $r \ge m+1-\mathrm{rank}(\mathrm{degrees})$, hence $r\ge n/2+1$.
* [Four.lean](Four.lean) handles the only delicate size. If $n=4$ and
  $v$ is exceptional, the three edges through $v$ fail to have degree one
  at each of the other three vertices. Their degrees there sum to three.
  Some $w$ has degree zero among these edges, so the stars of $v$ and $w$
  partition all six edges. Consequently the sum of all four coordinates
  of every degree vector is twice its sum at $v,w$. The degree map has
  rank at most three, giving $r\ge4$. This also covers parallel edges.
* [MatchingCubicBase.lean](../MatchingCubicBase.lean) combines these
  inequalities. For $n\ge6$ the estimate $|\mathrm{bad}(G)|\le n$ suffices.
  For four vertices with no exceptions the general bound $r\ge3$ suffices.
