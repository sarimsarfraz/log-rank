# Small index in a product of alternating groups

[Marked](Marked.lean) proves a quantitative version of the marked-points
lemma for a subgroup H ≤ Aₘᴵ of arbitrary finite direct power. Put
e = [Aₘᴵ : H]. If m ≥ 10⁴ (1 + log e)², there are subsets Sᵢ such that

* H contains the product of the alternating groups supported on their
  complements, with each complement of size at least five,
* every element of H preserves each complement in its coordinate,
* (Σᵢ |Sᵢ|) log m ≤ 2 log e.

## Proof

[Pack](Packing.lean) chooses as many pairwise commuting five-point
alternating groups absent from H as possible, first in a single
coordinate. They are perfect, so the two-packing argument gives at
most 4 log e of them. Outside their supports, every five-point
alternating group lies in H. These generate the full alternating
group on the remaining points.

[Union](Union.lean) proves that two supported alternating groups
with at least three common points generate the alternating group
on the union. Move the support of a three-cycle into one of the
sets by an even permutation in the other. [Large](Large.lean)
maximizes the remaining set. Its complement has size at most
20 log e, and the remaining set is preserved by every normalizing
permutation in Aₘ.

Return to the product. Each coordinate projection of H normalizes
the subgroup supported entirely in that coordinate. Its large set
is therefore preserved by H. [Orbit](Orbit.lean) embeds all tuples
of subsets of the respective sizes in the coset space, by choosing
even permutations sending the large sets to those subsets.
[Binomial](Binomial.lean) gives mᵏ ≤ binom(m,k)² when 4k² ≤ m.
Taking logs of the product bound finishes the argument.

This proof uses neither a theorem on the orders of primitive
permutation groups nor the classification of finite simple groups.
