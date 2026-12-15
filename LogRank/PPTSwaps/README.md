# Uniform scores after doubling and symmetrization

Import `LogRank.PPTSwaps.Main` and open `LogRank.PPT`. For a symmetric input G and a reflection P, the new state is `Sites.symmetrize (Twin.double P)`.

* `Swaps.left`, `Swaps.right` and `Swaps.right_state` identify the spectator and every physical one-site marginal exactly.
* `Swaps.score_draw` expresses the score of a retained marginal of a symmetrized state as a uniform average over ordered injections.
* `Swaps.score` compares the original and symmetrized scores for a fully PPT test. For each bit pattern, a matching cut supplies a uniform conditional mutual information bound on all original injections. The theorem averages the corresponding square-root bounds. It adds the collision correction from [PPTSample](../PPTSample/README.md) exactly once.

The crossed-state identity used for each individual choice of copies is described in [PPTTwins](../PPTTwins/README.md).
