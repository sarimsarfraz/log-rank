# Full products in finite inverse semigroups

Import `LogRank.InverseProduct.Main`. The statements live in `Spec`, `UniqueSpec` and `FamiliesSpec`. The first two depend only on the general problem definitions and the elementary construction of the maximal group.

## Statements

Let S be a finite semigroup and f a Boolean function on S. The input pair ranges over the full square of S. All ranks are ordinary real ranks. In the sign convention the entries are −1 and 1. The encoded version also allows any fixed injective real encoding, in particular 0 and 1.

* `LogRank.inverse_bare` assumes only associativity and the existence of a unique y with xyx = x and yxy = y for each x. The maximal group at e consists exactly of the elements x with ex = xe = x and some y satisfying xy = yx = e. Its identity is e. `inverse_encoded` uses the equivalent involution formulation. The equivalence and the characterization of the maximal groups are proved in `Unique.lean`.
* For r the rank of the encoded table, suppose the full product table of every Boolean function on every direct square of a maximal group costs at most C bits whenever its rank in that encoding is at most r³. Then the original table costs at most
  `10^81 (C+1) ⌈log₂(5+r)⌉^25` bits.
  `inverse_reduction` gives the simpler sign version with cutoff (r+2)³ and 4+r in the logarithm. The sharper sign version follows from `InverseProduct.exact_cube MixedAnd.mixed`.
* `inverse_points` needs only protocols for (g,h) ↦ f(u g c h w), with g,h in a common maximal group, c idempotent, and u,w arbitrary. These are submatrices of the original table, as `point_necessary` verifies by precomposition.
* `inverse_orbits` uses only individual maximal groups at rank r, at an additive cost b inside C+1, provided each orbit of an idempotent under conjugation by a maximal group has at most 2ᵇ elements. Alice sends the conjugate g c g* and the remaining problem is a group product. For central idempotents b = 0, giving `inverse_central`.
* `inverse_aperiodic` and `inverse_bare_aperiodic` give an unconditional polylogarithmic estimate for trivial maximal groups. `inverse_bounded` gives factor 2b+1 in place of C+1 for maximal groups of size at most 2ᵇ.
* `inverse_polylog` and `inverse_bare_polylog` establish equivalence with the uniform polylogarithmic problem on finite groups. `inverse_two_thirds` and `inverse_bare_two_thirds` give the same equivalence at cost exp(O(log(2+r)^(2/3))).
* `inverse_solvable`, `inverse_structural` and `inverse_concrete` give the two-thirds bound when each maximal group satisfies the named group condition. The conditions can be checked separately, without a shared embedding. `inverse_of_classification` explicitly requires `ConcreteClassification` for the unrestricted conclusion.

## Proof outline

The proof follows the strategy of the inverse-semigroup note with elementary changes. We adjoin a unit for the polynomial expansion. The extra row and column cost at most two ranks. When a group input lies next to the new unit, replacing that unit by the group identity preserves the value. The only new maximal group is trivial. Thus the rank cutoff on the auxiliary group tables uses the original rank r.

`Blocks` solves a triangular linear system on the finite poset of idempotents. The coefficient matrices Bₐ satisfy

    sign(f(x d y)) = ∑_{a ≤ d} Bₐ(x,y).

`Rank` proves that their column spaces sum directly to the original column space in the monoid. Evaluation at x d recovers every cumulative sum. This proves equality of the rank sum with the full rank and bounds the number of nonzero labels. `Active` proves that conjugation along a valid source interval preserves activity.

`Apply` uses the proved mixed AND theorem twice. Both applications use the same set of idempotents as coordinates. The outer application selects the meet of the two private idempotents. The inner application evaluates at a public idempotent and locally replaces invalid inputs by a fixed valid one. For each required slice, `Anchor` sends the images of its covering labels. Their join determines both endpoints. `Endpoint` factors the private elements through fixed representatives and two private elements of a common maximal group.

For the function φ(g,h) = f(u g c h w) on the direct square of that group, its full product table has alternating ownership of four factors. `Interleave` expands a row of the semigroup table three times. The resulting sum has r³ separated summands, improving the fourth-power cutoff from the draft. This argument works directly for any real encoding of the two values.

The reduction needs extra evaluations at products with inserted idempotents. For arbitrary input restrictions, precomposing the protocol preserves the bound in terms of the rank of the full table. There is no claim here about the rank of an arbitrary restricted table or about semigroups with noncommuting idempotents.

## Two concrete families

Import `LogRank.InverseProduct.Examples`. The `Rook` model represents bijections between subsets by their graphs in both directions, with `none` denoting an undefined image. Composition applies the right input first. The graphs are inverse by definition and `Rook.ext` proves uniqueness from the forward map alone.

* `LogRank.rook_two_thirds` proves the two-thirds bound for the entire symmetric inverse monoid on every finite set. `Rook.symmetric` identifies each maximal group with the full permutation group on the corresponding subset. Only alternating groups can occur among its nonabelian simple composition factors.
* `LogRank.planar_rook_polylog` takes the rank on the order-preserving subsemigroup itself. Strictly increasing permutations of finite chains are identities, so its maximal groups are trivial.
