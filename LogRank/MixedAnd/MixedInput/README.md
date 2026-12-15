# Mixed group inputs and private coordinate queries

Import `LogRank.MixedAnd.MixedInput`. The declarations are in
`LogRank.MixedInput`. The [protocols](../MixedInput.lean) address the
communication results in sections 2 and 3 of `lower/mixed-input.md`.
They combine the [private-degree theorem](../PrivateDegree/README.md)
and the [two-thirds bound](../../TwoThirds/README.md) for every fixed
slice. Their proofs are independent of the affine packing argument.

Write B(r) = exp(10¹⁷ log(2r)^(2/3)), with natural log, and write L for
the ceiling of the base-two logarithm. Use b = d² and C = floor(2B(r))
in the private-degree cost

    (2b+1) · (C + 2b³c + 6b²(u + 2C + 2)²).

At fixed group argument g the signed function of the coordinates has
product degree at most d. Each actual coordinate costs c bits to
compute with a public output. Private group inputs can depend on the
same information as the coordinate protocols.

* `mixed_addition` allows every finite abelian group, including the
  binary cube. Each fixed slice has Fourier sparsity at most r and the
  supports may differ. Here u = b(L(1 + card I) + c).
* `mixed_common` uses a common set of at most r frequencies. Then
  u = L(1+r) + b L(1+2b³), independent of the number of coordinates.
  [joint_le_support](Rank.lean) uses Fourier inversion and a row basis
  to bound the real dimension of the family of signed slices.
* `direct_product` uses the same dimension bound with r equal to the
  rank of the actual signed matrix. It requires full independent group
  inputs (g,x) and (h,y), with t = a(x,y) surjective onto the product
  of coordinate alphabets. [support_le_rank](Rank.lean) projects rows
  and columns onto the active frequencies. Choosing a possibly different
  private pair for each frequency produces a diagonal matrix with
  nonzero diagonal, and this projection cannot raise rank.
* `varying_solvable` allows even the solvable group and both private
  maps to vary with the fixed slice. Use C = floor(B(r)) and the
  coordinate-count parameter of `mixed_addition`. The rank bound r
  concerns each full group product matrix.

No claim about the rank of an arbitrary submatrix is used. In
particular the independence and surjectivity assumptions for
`direct_product` are explicit in the matrix and theorem.

## Independent affine packing lemma

Import `LogRank.MixedAnd.MixedInput.Packing` for section 1. The theorem
[Affine.Family.packing](Packing.lean) applies to finite abelian groups
and lists of additive maps to ZMod 2. Each affine set is specified by a
list of these maps with the values attained at a basepoint. Its density
is at least 2⁻ᵏ, equivalent to codimension at most k in a binary space.
If every label set has size at most d and matching number at each point
is at most ℓ, the theorem fixes at most ℓk² original equations around
any requested point. At most ℓd(k+1) labels hit every surviving set.

The proof chooses a largest matching jointly satisfied at one point.
It fixes a shortest defining list for each selected set.
[Essential.realize](Affine.lean) realizes any parity pattern on an
irredundant list while preserving the already fixed equations. If a
surviving unhit set retained its entire list, this would produce a
larger matching. Every such set therefore loses at least one equation.
