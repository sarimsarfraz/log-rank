# Several independently exchangeable groups

Import `LogRank.PPTLayers.Main` and open `LogRank.PPT`. The main theorem `Sites.limit` accepts a closed constraint on the retained marginal. Assume every group can have arbitrarily many copies at the same time, with separate permutation symmetry and the constraint satisfied. The result is an element of `convexHull ℝ (Sites.powers A B R)` satisfying the same constraint. In every product term, all copies within a given group have the same state. `Sites.limit_any` allows arbitrary finite index types for the extensions.

## Reduction to one exchangeable group

A layer contains one site from every group. Its coordinate type is `∀ j, B j`. For a fixed number n of additional layers, retain exactly `card (Σ j, R j) + n` sites in each group. Separate exchangeability includes simultaneous permutations of the layers.

Assign every selected position `(j,r)` its own layer and retain just coordinate j from that layer. All sampled positions in any one group are distinct. The resulting marginal agrees exactly with the original retained marginal by separate exchangeability. This identity is proved in `Bundle` and assembled in `Main`.

Apply [the one-group theorem](../PPTInfinite/README.md) with the closed condition pulled back along that linear operation. A product of identical layer states may have correlations among coordinates in each layer. Choosing just one coordinate from each layer leaves a product of the corresponding single-site marginals. `Extract` proves this by factoring a finite sum and then uses linearity on convex combinations.

All dimensions and retained sizes are fixed during this argument. Quantitative estimates enter separately in the construction of longer extensions.
