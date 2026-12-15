# Communication from the span of the increments

For a finite input product X × Y, consider any path of functions s₀,…,sₘ
to a real vector space with s₀ = 0. Suppose that Bob can evaluate each
increment in c bits and each input pair visits at most k distinct
heights, including time zero. Take the span of the increments in the
space of functions on X × Y and let q be its real dimension.

Put K = max(2,k) and d = max(K, ⌈log₂(2+q)⌉ + c). The theorem
[dimension_sums](Main.lean) gives a deterministic protocol for Bob costing

    2^40 K^6 d^3 (1024 K d)^(K−2) bits.

This has degree k+1 in ⌈log₂(2+q)⌉ + c at fixed k ≥ 2.
[Cost](Cost.lean) gives the explicit polynomial comparison and also
the corollary with q replaced by m. The length can be arbitrarily large.

The stronger [projected_sums](Main.lean) only requires that for each
real linear functional L the scalar increments obtained by applying L
span a space of dimension at most q. Different functionals can use
different spaces. See the [definitions](../SpanWalkSpec.lean).

## Proof

**Selecting the first witness.** A successful tuple at a pair (x,y)
consists of k times with distinct heights. Order the possible tuples by
the greatest distance of a time from a prescribed anchor a. Break ties
by any enumeration common to all inputs. For k ≥ 3 there are two estimates
on the same real-valued test.

* As a matrix with tuples as rows and pairs as columns it has rank at
  most 2^(3k²d). [Sparse](Sparse.lean) proves that the rows occurring
  first among the nonzero rows of some column are independent. Evaluate
  a putative dependence at a column first using the last row in its
  support. Thus one can discard all but 2^(3k²d) candidate tuples.
* For a fixed tuple the matrix indexed by X and Y also has rank at most
  2^(3k²d). Summing squares over any sublist of the retained tests gives
  an exact detector for the union with rank at most 2^(9k²d).

Both estimates use [a basis of actual projected increments](Basis.lean)
and the same [determinant expansion](Determinant.lean).
The [search](Search.lean) bisects the reduced list. When the first
half is sufficiently dense, it suffices to search it. Otherwise
[Retain](Retain.lean) removes that half, keeping a rectangle with
quantitative lower bounds on both its area and the success probability
in the remaining half. After the last split all earlier tuples fail
throughout the rectangle. The selected tuple succeeds on a controlled
fraction of it.

**Anchoring the tuple.** To read a relative position at time i, the
interval from a toward i stopping one step short has no successful
tuple on the retained rectangle. Such a tuple would have strictly
smaller radius. Thus Bob can use the lower-order protocol for that
interval and pay c bits for the last increment. After reading all k
relative positions, selecting a successful leaf produces a
[marker at a itself](Anchor.lean). The case a = i is immediate.
For two heights it suffices to find the nearest nonzero step with
[the faster search](Fast.lean).

**Finishing.** Make the two choices successively with a equal to each
endpoint, restricting the second search to the rectangle obtained from
the first. When both markers occur they recover the same set of k
heights up to translation on each input, so the difference of the
anchors is constant within each column. If no marker occurs, the
lower-order protocol is enough on that rectangle. The
[rank conversion](Convert.lean) and [arithmetic](Scale.lean) give
a cubic cost at k = 2 and at most one more power of d for each
subsequent level.

## Extensions

[Geometry](Geometry.lean) proves the same bounds with the affine
dimension parameter for cospherical paths and the lifted dimension
parameter for paths on line-free algebraic sets. [Chords](Chords.lean)
proves the cubic bound for translates of column-wise graphs of strictly
convex or concave functions. [Separated](Separated.lean) allows the
product of the two separate span dimensions of rank-one increments as q,
when the row factors are public Boolean predicates.

[WalkSpec](WalkSpec.lean) and [Walk](Walk.lean) give two equivalent
forms of the unrestricted log-rank conjecture. One permits signed
rectangle moves, insists on Boolean intermediate matrices and bounds
the dimension of the moves. The other permits general cheap steps and
a fixed number of heights. Neither requires a bound on the length.
The converse construction from a protocol uses disjoint one-leaf
rectangles. No construction at quasipolynomial width for arbitrary
matrices is assumed.
