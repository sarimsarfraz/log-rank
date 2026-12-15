# Flags for partial transpose

The finite complex spaces and tests come from [PPTSpec](../PPTSpec.lean).
The [single-register result](Main.lean) uses the namespace
`LogRank.PPT.Flags`. The [grouped result](Multi.lean) uses
`LogRank.PPT.Sites` and the [grouped coordinates](../PPTSites/README.md).

## One extended register

[Basic](Basic.lean) attaches a single bit to B. The lifted test is block
diagonal with blocks T and its partial transpose on B. Both blocks are
Hermitian contractions, and transposing the enlarged B simply exchanges
the blocks. `flip_score` moves that exchange to the state in the trace.

Removing the flag on B takes β to β₀₀ + β₁₁ᵀ. This map preserves states.
A simultaneous transpose and bit flip has no effect after removal.
On a joint matrix the [real-linear operation](Joint.lean) uses partial
transpose on its second diagonal block. It preserves the A marginal and
applies the local removal map to the B marginal. It also preserves the
score against every lifted test. Those identities hold for all matrices.
Positivity of the resulting joint matrix is established for separable
inputs by mapping each product to another product of states.

[Initial](Initial.lean) places the state in the zero block.
[Initialize](Initialize.lean) does this simultaneously at all sites and
proves that permutation symmetry and restrictions are preserved. Thus
`attainable` gives equality of the sets of attainable scores even with
the original one-site marginals fixed.

## Several groups

[Mask](Mask.lean) uses a separate Boolean choice at every retained site.
`FullTest` requires a Hermitian matrix and a contraction after every mask,
including the empty mask. [Operations](Operations.lean) also covers
masks that include A by complementing all other choices and transposing
the whole matrix. `Matches` identifies the second part of a tensor
decomposition with a mask, so `FullTest.test` supplies the two-part test.

[Lift](Lift.lean) places one partial transpose of the test in each block.
`cut_score` equates the score after partial transpose across a specified
cut with the score after flipping precisely those bits in the state.
[Remove](Remove.lean) sums the corresponding partial transposes of all
diagonal blocks. [Other](Other.lean) proves on arbitrary matrices that
keeping A and one site commutes with removal of the remaining flags.

[Power](Power.lean) factors the sum over masks site by site. Every copy
within a group receives the same local replacement, preserving the
product hull with repeated factors. [Extend](Extend.lean) commutes
initialization with every restriction to a subfamily. Together these
give `scores` for the unrestricted product hull and `attainable` for
prescribed marginals at A and each individual site.
