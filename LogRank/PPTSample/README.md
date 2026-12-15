# Sampling several groups of doubled sites

Import `LogRank.PPTSample.Chains` for all results. The namespace is
`LogRank.PPT.Sample`. All types are finite. Each group j has an
ordered set of retained positions Rⱼ and a set of sites Sⱼ.

## Sampling and permutations

`Picks R S` is the type of injections Rⱼ ↪ Sⱼ, one per group. The law
`draws e` is uniform, with e witnessing nonemptiness. The lemmas
`permutation` and `permutation_symm` allow sampling such injections by
composing the fixed injections with independent uniform permutations
or their inverses. With a bit per retained position, `tag` selects the
site from the first copy for false and the second copy for true.

`compare` bounds the change of the expected score, when |score| ≤ 1,
by ∑ⱼ |Rⱼ|² / |Sⱼ|. The proof counts the image of `tag`. If a group
has s sites and r retained positions, then each further position i
retains the fraction 1 − i/(2s−i) of collision-free choices. Taking
the product of these ratios gives the exact fraction across groups.
The expected score changes by at most twice the omitted fraction.

## Averaging lengths

`Length k` is the closed integer interval from ⌈3k/4⌉ through k.
`window` telescopes a difference of two entries separated by q
positions. This estimate uses only the bound |F| ≤ D. The successive
increments may have either sign. `coordinate` resamples one coordinate
of a product of uniform laws. Applying `window` to each coordinate
in turn gives `chains`, with upper bound 8D ∑ⱼ mⱼ/kⱼ on the mean
difference. Finally `select` gives one tuple of lengths with expected
square-root cost at most 4√(D Z) over all bit patterns, assuming
nonnegative cost of mean at most 8D Z for each pattern.
