# Subnormal refinement

Import `LogRank.Interaction.Refine`. For a finite solvable group G and
any subgroup J, `LogRank.Interaction.subnormal_refinement J` constructs
a subgroup K ≤ J that is subnormal in G and has natural log index at most
2u(1 + u), where u is the natural log index of J. The underlying result
`Refine.small_refinement` gives the sharper u + 2u². The upper-bound
version `subnormal_refinement_le` accepts any larger value for u.

The proof uses only the derived series and finite subgroup calculus.
For a maximal M choose the last derived term A outside M. Then MA = G
and [A,A] ≤ M. Conjugation by MA shows M ∩ A lies in the normal core
of M. Choose at most 2 log [G:M] generators for A relative to M ∩ A
by index doubling. If x lies in M and each conjugate by a chosen
generator lies in M, the corresponding commutators lie in M ∩ A. Thus
x centralizes A modulo the core, so x lies in the core. Intersecting
these few conjugates bounds the index of the core. Descend into it and
iterate with the remaining subgroup. The remaining log index drops by
at least log [G:M], so the quadratic estimate adds along the chain.

`Subgroup.IsSubnormal` is Mathlib's predicate. `subnormal_first` gives
a first proper normal step when J is proper, with a strictly decreasing
index for the remaining problem. `subnormal_rec` supports induction
whose motive varies with the ambient group.

The optional module `LogRank.Interaction.Refine.General` isolates the
general finite-group reduction. Its `Refine.CoreBound G F` hypothesis
bounds the log order of the faithful primitive quotient associated to
each maximal subgroup of each subnormal subgroup. For a nonnegative
superadditive profile F, `Refine.refine_of_core` transfers this estimate
to the subnormal refinement. `Refine.quadratic_refinement` specializes
to F(u) = u(c + du) with c,d ≥ 0. The primitive estimate is proved for
solvable groups by `Refine.solvable_core_bound`. The general reduction
remains conditional on that explicit primitive estimate.
