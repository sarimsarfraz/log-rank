# From one constant affine copy to a parity tree

Import `LogRank.DyadicTree.Main`.
The hypothesis `DyadicTree.Constant r B` asks that every binary-group
sign of Fourier sparsity at most $r$ be constant on some affine copy
of codimension at most $B$. The group may vary across restrictions.

- [Coset](Coset.lean) constructs a set of character queries whose
  common kernel is exactly the required subgroup. An additional query
  separates a point from the subgroup by passing to the quotient. Each
  step at least halves the size of the current kernel, so the total
  number of queries is at most the codimension.
- [Recursion](Recursion.lean) uses [Branch](../Branch.lean) to bound the
  number of distinct restricted frequencies by $(s+1)/2$ when the
  original sparsity is $s$. A frequency appearing alone would stay
  nonzero on every coset, including the constant one. Only the trivial
  frequency can do so. All character queries on a child subgroup lift
  to permitted parent queries. The [rounds](../Rounds.lean) argument
  therefore gives depth at most $8(1+B)\log(2s)$. The theorem
  `rank_one` gives depth at most one directly for $s\le1$.
- [Main](Main.lean) proves the numerical estimate for any fixed
  exponent. The theorem `reduction` assumes
  `Constant r ((Dyadic.threshold r)^100139)` for every $r\ge2$ and
  obtains a single $C>0$ bounding the minimum parity depth on every
  cube by $\exp(C\sqrt{\log(2s)})$.

The reduction is conditional on the constant-affine-copy statement.
The parity depth is [the minimum actual query cost](../QueryAudit/Minimum.lean).
