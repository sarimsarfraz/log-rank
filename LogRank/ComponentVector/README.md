# Small vector orbits with bounded simple sections

The main result is [small_unit_vector](Vector.lean). Let a finite group G
act unitarily in positive dimension d. Assume that every eigenvalue of
every group element has order at most R. Let B ≥ 1 bound the natural
logarithm of the order of every nonabelian simple section of G.

There exists a unit vector whose orbit has log size at most

    log d + T + 2 T²,
    T = log R (1 + 4 log d) + 4 log d (log R + B).

The proof works for reducible actions. It chooses a minimal nonzero
subspace whose translates are either equal or orthogonal. Its stabilizer
has index at most d and acts primitively on that subspace.

[Primitive](Primitive.lean) converts the isotypic projections for any
normal subgroup into a system of blocks for this primitive action.
Only one projection can be nonzero. [Image](Image.lean) passes to the
faithful image and applies [single_support](../Sections/Single.lean)
to bound the number of commuting components by 4 log d. Abelian
normal subgroups are scalar and their orders are at most R. The
[core order estimate](../Sections/Estimate.lean) bounds the log size
of the faithful image by T + 2 T². The index of the stabilizer gives
the additional log d in the orbit bound.
