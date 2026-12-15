# Uncertainty of an irreducible factor

The public entry point is `LogRank.GroupEntropy`. In namespace
`LogRank.GroupEntropy.Table`, `character_entropy` proves the finite form
of the uncertainty lemma in `paper/groups.tex`. All entropies are in nats.

For a complete finite unitary character table, let `S` contain the support of
the reference weight μ. Suppose the sum of the degrees on `S` is at most
K^d for a positive integer d. Every label in `S` has image order at most
2^B. For every subgroup of index at most 2^(KB), one can retain labels
of full image with pairwise inequivalent restrictions and discard μ-weight
at most 1/K. This is `Table.NoFold`. Choosing one heaviest label from
each good class gives precisely the draft's discarded weight b(H)+m(H).

Take n positive and an arbitrary probability law p dominated by Cμ. Put
q = 8d. As soon as K ≥ (3 + 16q + 8C + qC)^8, the conditional entropy of
one input label given the **unnormalized product character** of the n
independent labels is at most 400 d² log(2n). The threshold is independent
of n. The observable is the function g ↦ ∏ᵢ χᵢ(g), including its value at
the identity.

* `Table.short_lists` gives lists of size at most (2n)^(6400d²) with
  failure at most 1/16 for any chosen coordinate of any finite index type.
* `Table.lists` allows any positive integer exponent e with
  e ε ≥ 400d². `Table.broad_lists` chooses e before the table and arity.
* `Table.key` is the ordinary character in the additive notation of
  `LogRank.KeyLists`. Its addition is pointwise complex multiplication.

## Where the representation data enter

`Unitary.lean` defines a unitary matrix representation and a table with
positive dimensions, orthonormal characters and the full degree count
∑ dₐ² = |G|. These are the only representation data assumed. The
existence proof for a table on an arbitrary finite group is separate
in `LogRank.UnitaryBasis`.

`Averager.lean` computes the trace of the projection onto intertwiners.
`Decomposition.lean` derives character inversion and natural tensor
multiplicities. `TableFusion.lean` assigns each irreducible constituent
probability proportional to multiplicity times dimension. The normalized
characters identify this convolution with pointwise multiplication.
A product of labels is observed as its entire probability law. Knowing
the exact character determines that law by normalization at the identity.

`Images.lean` and `Independent.lean` prove the restriction identities by
averaging characters on cosets. Full image lets each coset sample the same
character law and lets one cancel a common tensor factor at a nonzero
character value within the coset. `Equivalent.lean` relates equality of
restricted characters to invertible matrix intertwiners. In
`TableRestrictions.lean`, a set of killed labels specifies the intersection
of their kernels. Its log index is at most the sum of their log image
orders.

## Abstract convolution argument

The class `Fusion` in `Products.lean` uses only an associative,
commutative probability kernel with a unit. It gives a commutative
monoid on laws. `Degrees` controls the support of a convolution power
and `Restrictions` states the two rules for retaining and recovering
factors after restriction. The abstract results are `factor_entropy`
and `key_lists`. A `Decodes` proof permits any total key that determines
the product law.

The distinguishability proof charges each noisy source the change in
log fiber mass and a possible failure bit. On a collision the two costs
sum to at least one. The resulting overlap bound in `Penalty.lean` gives
the δ²/8 entropy drop in `Separate.lean`. The denoising code uses powers
of Hellinger affinities. A log-sum forecast for two noisy factors and a
relative-entropy telescope finish the proof. Neither the key monoid nor
the probability convolution requires cancellation.

## Consequences for the closure proof

`Table.independent_images` bounds failure of a joint lift in H by Cn/K
when log₂[G:H] + nB ≤ KB. `Table.pair_fail` uses log₂[G:H] + B ≤ KB
and gives 2/K under the reference law. `Table.atom_bound` bounds each
nontrivial atom by 1/K. `Table.pair_decoder` recovers the first factor
from the second and the product, except on a set of reference weight
at most 1/K for each fixed supported second label.
