# Operations on finite quantum registers

Import `LogRank.PPTSites.Main`. The definitions in `LogRank.PPT` use the finite complex density matrices of `PPTSpec`.

## General operations

- `State.pull G e` reindexes a state by an equivalence from the new coordinate type to the old one. `State.leftMarg G` and `State.rightMarg G` take the two partial traces.
- `State.retain G e` uses a tensor decomposition `e : B × C ≃ A` and keeps B. The underlying real-linear operation on matrices is `reduce e`. `continuous_reduce`, `reduce_add` and `reduce_smul` expose its basic properties.
- `State.retain_retain` composes restrictions. `State.retain_congr` lets two decompositions use different forgotten coordinates. Their kept coordinates must agree, and the two forgotten-coordinate functions must define the same equality relation.
- `densities_compact` proves compactness by exhibiting density matrices as Gram matrices of factors on the unit sphere. `compact_convexHull` applies Carathéodory’s theorem and compactness of finite products. `extreme_subset_hull` combines this with Krein–Milman in finite dimensions.

## Interchangeable sites

`Site` is the namespace for one distinguished register A and copies of B indexed by S. The coordinate type is `A × (S → B)`. The names for multiple groups belong to `Sites`. For group labels X, site spaces `B : X → Type` and positions `S : X → Type`, the coordinate type `Sites.System A B S` is `A × (∀ j, S j → B j)`.

In both namespaces, `marginal` retains positions specified by embeddings, and `one` retains A and a single position. `Symmetric` requires invariance under permutations within the groups. `Symmetric.eq` and `Symmetric.one` prove independence of the selected positions. `marginal_comp` and `one_marginal` compose the operations. `symmetrize` averages over the finite permutation group. `sum_one` and `one_symmetrize` identify the resulting marginals exactly.

`Sites.power S α β` is the matrix with factor α on A and identical copies of `β j` in every position of group j. `Sites.powers A B S` is their set. `Sites.separable_compact` and `Sites.separable_density` establish compactness and the density-matrix property of its convex hull. The one-group and many-group limit arguments appear in [PPTInfinite](../PPTInfinite/README.md) and [PPTLayers](../PPTLayers/README.md).
