# Qualitative finite-dimensional de Finetti for one group

Import `LogRank.PPTInfinite.Main` and open `LogRank.PPT`. The proof uses the site restrictions of `PPTSites` and works for arbitrary finite complex state spaces.

- `Site.deFinetti` says that any retained state with symmetric extensions to every finite length belongs to the finite convex hull of products `α ⊗ β^⊗R` with the same state β at each retained site.
- `Site.limit_many` includes a closed constraint on the retained marginal. Each length may use a different extension.
- `Site.limit` specializes to a bipartite marginal on `A × B`. If arbitrarily long extensions have a one-site marginal in the closed set F, some separable state lies in F. Constraints such as prescribed marginals or lower bounds on test scores are allowed.
- `Site.separable_compact` gives compactness of the set of separable matrices.

## Proof

`Finite` and `Tower` define the nested compact convex sets of retained marginals with n extra symmetric sites. Their intersection is the set of infinitely extendible marginals. Applying compactness once more with one extra site retained gives a compatible larger state that is itself infinitely extendible.

`Cone` and `Ray` allow positive matrices of arbitrary trace. If two such matrices admit extensions of every length and sum to a multiple of an extreme state, each must be proportional to that state. Adding the extreme state before normalizing gives positive trace even for a zero summand.

`Extra` and `Probe` show that conditioning the extra register on an arbitrary vector and discarding it leaves a matrix in this cone. For coordinate vectors, these matrices sum to the original state, so `Factor` makes each diagonal block proportional. The parallelogram identity extends this property to sums of vectors. Complex polarization, established in `Quadratic`, recovers the off-diagonal blocks. Taking their traces identifies the proportionality factors exactly as entries of the extra site's marginal.

`Swap` exchanges this independent extra site with each retained site and sums over a full basis. This factors all retained sites without dividing by any matrix entry. `Products` applies Krein–Milman to the compact convex intersection. The product family is compact, and the finite-dimensional Carathéodory argument in `PPTSites.Hull` proves its convex hull compact. Thus a finite mixture suffices.

The proof is qualitative. It does not use tomography, a sampling approximation, or a quantitative estimate on the length of the extensions.
