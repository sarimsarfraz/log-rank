# A fixed vector from a small number of marked points

[Tuple](Tuple.lean) proves `LogRank.AltTuple.tuple`. Let
$G=\prod_i \operatorname{Alt}(X_i)$, where the index set and all
$X_i$ are finite. For an ordinary unitary representation of positive
degree $d$, suppose $|X_i|\ge m/2$ and
$m\ge 10^4(1+\log d)^2$. Then there are subsets $S_i\subseteq X_i$
and a nonzero vector fixed by every element of $G$ fixing these subsets
pointwise. The sets satisfy

$$ \left(\sum_i |S_i|\right) \log m \le 40\log d. $$

The representation can be reducible.
[Expand](Expand.lean) proves `LogRank.AltTuple.expand` for every degree,
including zero. Its matrix-valued function is a sum of at most $d^2$
matrix-valued functions, each determined by the images of a fixed set
of marked points satisfying the same bound.

## Proof of the fixed-vector statement

[Moving](Moving.lean) calls a vector moving for a subgroup if every
invariant linear functional vanishes on it. Given a nonzero vector
moving for each of several commuting perfect subgroups, restrict the
representation to their join. An isotypic projection is nonzero on the
vector. If a chosen subgroup acted trivially in its type, all rows of
the projection would be invariant functionals for that subgroup. This
contradicts the choice of projection. The
[commutant bound](../Sections/Support.lean) therefore bounds the number
of distinct subgroups by $4\log d$.

[Pieces](Pieces.lean) places a copy of $A_5$ on any five points of one
factor. [Family](Family.lean) maximizes the number $s$ of disjoint such
blocks with a common nonzero moving vector $v$. Their union gives the
marks. If a disjoint new block has an element $g$ moving $v$, the vector
$U(g)v-v$ is nonzero and moving for the new block. It remains moving
for all the old blocks by commutation. This contradicts maximality, so
each new block fixes $v$. The
[generation lemma](../AltProjective/Basic.lean) extends this to the
entire alternating group on the complement of the marks in each factor.

[Bounds](Bounds.lean) uses $s\le4\log d$ to ensure at least five points
remain in every complement. It also ensures room for
$r=\lceil\sqrt m\rceil$ pairwise disjoint possible locations for
each of the $s$ selected blocks, all locations disjoint across blocks
in the same factor. [Blocks](Blocks.lean) extends a family of bijections
to a permutation and corrects an odd sign by swapping two points in
one block. [Pool](Pool.lean) then realizes all $r^s$ choices as
translates.

[Orbit](Orbit.lean) shows these translates of $v$ are pairwise
orthogonal. Choose a block where two assignments differ. The vector for
one assignment is moving on that block, and the other vector is fixed
there. Unitarity makes their inner product zero. Hence $r^s\le d$,
yielding $5s\log m\le10\log d$. The stated constant allows slack.

## Matrix expansion

[Transfer](Transfer.lean) gives a linear map from the matrices of an
irreducible type $V$ to those of $U$,

$$ \Phi(M)=\sum_{g\in G}\operatorname{tr}(V(g)M)\,U(g^{-1}). $$

It intertwines left multiplication by $V(h)$ and $U(h)$. A scalar
multiple of $\Phi(I)$ is the isotypic projector for this type.
Take a nonzero tuple-fixed vector $v$ for $V$. Schur averaging writes
the identity, up to a nonzero factor, as the average of conjugates of
$vv^\ast$. After applying $\Phi$, each summand is fixed on the left by
a pointwise stabilizer of the translated marks. [Entry](Entry.lean)
sums the isotypic projectors, proving that $I_d$ lies in the span of
such matrices. Selecting a basis yields at most $d^2$ matrices.
Multiplying the resulting identity by $U(g)$ gives the claimed
expansion, with all matrix entries using the same sets of marks.

## Verification

Run `lake build LogRank.AltTuple.Expand`. After
`import LogRank.AltTuple.Expand`, both
`#print axioms LogRank.AltTuple.tuple` and
`#print axioms LogRank.AltTuple.expand` report only
`propext`, `Classical.choice` and `Quot.sound`.
