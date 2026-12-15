# Perfect matching protocols and the matching polytope

Import `LogRank.Matching.Main` for all the unconditional results.
[Spec](Spec.lean) uses a finite set of edge labels and two distinct
endpoints per label. Parallel edges, disconnected graphs and empty
vertex sets are permitted. The score takes integer values in 0 through b
at **every** perfect matching. Its coefficients may be arbitrary reals.

| Theorem in `LogRank.Matching` | Conclusion |
| --- | --- |
| [polytope](Polytope.lean) | Nonnegativity, degree one and odd-cut lower bounds characterize the convex hull of the matching vectors. |
| [vertices](Cubic.lean) | A cubic graph covered by three perfect matchings has at most 14r vertices, where r is the linear span dimension of all perfect matching vectors. |
| [representatives](Main.lean) | At most 40r⁵ + 2r + 1 edge tests represent every usable edge predicate exactly. |
| [certificates](Main.lean) | At most 3b edges of a matching force its exact score. |
| [evaluation and affine_evaluation](Main.lean) | The common output costs at most 2904b²⌈log₂(2+d)⌉² bits, with d the affine dimension. |
| [boolean_rows and sign_rows](Main.lean) | For a row hull affinely isomorphic to this polytope, a Boolean protocol costs at most 2904⌈log₂(2+R)⌉² bits, with R the real rank of the sign matrix. |

## The polytope proof

[Basic](Basic.lean) counts incidences. The number of selected edges
across an odd cut is odd for every perfect matching. Convexity then
gives one direction. For the other, start with a feasible vector x.

1. A good matching respects every zero of x and crosses every tight odd
   cut once. [Move](Move.lean) and [Descent](Descent.lean) show that
   existence of such a matching at every x gives the convex hull
   statement. Move away from its vector until one more inequality
   becomes tight. The number of strict inequalities decreases. The same
   induction gives a good matching using any specified positive edge.
2. [Tutte](../MatchingTutte/README.md) gives a perfect matching on the
   positive support. If there is no nontrivial tight odd cut, this
   suffices. Otherwise [contract](Contract.lean) the complement of
   each side to one vertex. [Transport](Transport.lean) checks the
   odd-cut inequalities by pulling cuts back to the original graph.
3. Apply induction on the number of vertices. The two smaller graphs
   supply good matchings using the same positive crossing edge.
   [Parts](Parts.lean) and [Glue](Glue.lean) verify the union is
   perfect and respects the zeros and all tight cuts inside one side.
4. For each remaining tight odd set T, use T or its complement to make
   S ∩ T odd, where S is the original tight side. Both S ∩ T and S ∪ T
   are tight by cut submodularity. The nonnegative difference vanishes
   at every positive edge of x, so equality holds on the glued matching.
   This [uncrossing step](Uncross.lean) forces T to be tight.


## Counting vertices by dimension

A vertex is exceptional if no edge set has degree three there and one
elsewhere. For n ≥ 4 vertices and z exceptions, [Cubic](Cubic.lean)
proves n + 2z + 42 ≤ 14r + 4. The
[base case](../MatchingCubicBase/README.md) uses the polytope theorem.
In the other case a nontrivial odd cut crossed once by every matching
has [three edges](Colors.lean), one per color. Contract on both sides.

* [CutRank](CutRank.lean) gives r₁ + r₂ ≤ r + 3. Every matching of the
  first graph glues to one of three color classes on the other side.
  Subtracting those three vectors permits arbitrary independent
  matching vectors in the two factors.
* [Defect](Defect.lean) gives z₁ + z₂ ≥ z + 1. A witness at a retained
  vertex extends across the cut. Witnesses at both new vertices would
  glue to a perfect matching crossing all three edges.
* Since n₁ + n₂ = n + 2, the two induction inequalities give the claim.

[Suppressing shared edges](../MatchingTriple/README.md) reduces an
arbitrary triple of matchings to this cubic case. The separate
[score argument](../MatchingScore/README.md) charges three edges per
unit increase of a lower bound, applied to the score and its complement.
The [communication proof](../MatchingCover/README.md) combines these two
estimates. The formal argument needs no external matching count,
matching lattice theorem or integral dual solution.
