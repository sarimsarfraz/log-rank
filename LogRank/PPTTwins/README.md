# Two copies of an exchangeable family

Import `LogRank.PPTTwins.Main` and open `LogRank.PPT`. These identities work before averaging over permutations. They require no symmetry of either input state.

* `Twin.double P` keeps the first spectator A and both copies of every group. It flips the classical bit on every site in the second copy.
* `Twin.left`, `Twin.right` and `Twin.right_state` prove exact preservation of the spectator marginal and of each physical one-site marginal after removing the flag. The latter identities use the transpose in the second reflected marginal.
* `Twin.swap` identifies the state selected by `Sample.tag e b` with the crossed state for any cut matching the mask b. Unselected coordinates consist of the spare spectator, all unused sites in both copies, and the opposite choice at each chosen position.
* `Twin.score` applies the reflection inequality to the lifted test. The bit flips convert the transpose across the cut to the ordinary lifted score on the selected state. The resulting error is at most the square root of twice the conditional mutual information.

The site operations used here are documented in [PPTSites](../PPTSites/README.md).
