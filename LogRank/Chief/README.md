# Normal series and lifts of quotient representatives

[Series](Series.lean) indexes quotients from zero. The map p i goes
from N(i+1) onto Q i, and its kernel is N i. The group K i permits
adjustment of a representative by right multiplication by an element
of N(i+1). It contains N i. On large layers, the intersection of
K i with N(i+1) is exactly N i.

The input to [Plan](Plan.lean) is a normal chain with concrete
quotient models and a classification of the levels. Two bounds are
kept distinct.

* Every level outside the selected large set satisfies the upper
  bound B on the log orders of nonabelian simple sections.
* At the second threshold b, a layer must either be unselected and
  small at b or admit an automorphism complement satisfying the
  quotient condition in [Complement](Complement.lean).

[Factor](Factor.lean) descends conjugation from the ambient group
through the specified quotient. The inverse image of the chosen
automorphism complement is K i. The theorem `Plan.protect` controls
the action through every lower level, even at unselected layers that
are too large for the second threshold.

## Choosing lifts

The common complement C is the intersection of K i over selected
levels only. [Small](Small.lean) proves the section bound on C by
intersecting C with each term of the chain. A selected level has no
effect on this intersection, while an unselected level uses extension
closure.

The lift T i satisfies every earlier K j constraint. The descending
adjustment lemma proves that imposing those constraints still permits
surjectivity. [Minimal](Minimal.lean) chooses a minimal subgroup that
surjects. Its kernel lies in the Frattini subgroup, hence is nilpotent.
[Residual](Residual.lean) defines the largest perfect subgroup of a
group by a supremum and proves its preservation under every
homomorphism with finite domain.

## The covering identity

In [Cover](Cover.lean), `word d i` is d(i−1) ... d(0). The lemmas
`word_succ`, `word_add`, `word_split` and `Series.word_mem` expose
prefixes and their containing subgroup. Given an arbitrary processed
prefix z and x in N i, `Series.cover_prefix` produces c in C and
admissible representatives with z x = c z word(d,i). On an unselected
level the adjustment is performed on z x z⁻¹, so the new contribution
to C can be placed on the left of z. `Series.chart_cover` takes z = 1,
and `Series.evaluation_surjective` proves the version with independently
chosen finite-indexed layer parameters.

The aggregate target is `lake build LogRank.Chief`. The nineteen
declarations checked by `#print axioms` use only standard Lean axioms.
These results alone do not classify finite simple groups or estimate
the dimension of the span of matrix entries.

## Constructing the chain

[Construction](Construction.lean) now proves existence of the series
from a profile of the group. A [profile](Profile.lean) requires each
nonabelian simple quotient of a subnormal subgroup to be small at b or
isomorphic to an alternating group of degree at least seven. It is
preserved by extensions, quotients, subnormal subgroups and finite
subdirect products.

1. [Interval](Interval.lean) chooses adjacent ambient normal subgroups
   M and N. A maximal proper normal subgroup of N above M has simple
   quotient. The intersection of its ambient conjugates is exactly M.
2. [Subdirect](Subdirect.lean) proves that finitely many surjections
   onto the same nonabelian simple group with distinct kernels have
   jointly surjective product. Intersecting kernels preserves
   surjectivity on another coordinate by perfectness.
3. [Decompose](Decompose.lean) applies this to the conjugate kernels.
   The result is an abelian layer or a full direct power of one
   nonabelian simple group.
4. [Classify](Classify.lean) applies the profile to those simple
   projections. For alternating powers, [the automorphism
   complement](../AltAut/Split.lean) provides both splitting and
   compatibility with every normal quotient.
5. `series_exists` selects the levels that fail the section bound B.
   If b ≤ B and q² ≤ B, each selected level is an alternating power
   of degree greater than q. Every lower prefix is protected at b.
   No series, complements or representative choices are inputs to
   this theorem.

The additional target is `lake build LogRank.Chief.Construction`.
Fifteen further axiom checks, including [Projection](Projection.lean),
use only the standard Lean axioms. The profile is a hypothesis. In the
permutation setting the [normalizer result](../PermNormalizer.lean)
derives it from a stated simple-group size dichotomy.
