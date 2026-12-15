# One coefficient array for both moment tests

The [inner product](Spec.lean) of real polynomials weights each
monomial by the product of its exponent factorials. It is a finite
sum. Multiplication by a linear form is adjoint to the corresponding
[directional derivative](Adjoint.lean).

[Word tensors](Atoms.lean) represent monomials. The
[representation relation](Representation.lean) extends to sums,
and [products](Products.lean) become symmetric tensor products.
[Main](Main.lean) embeds a family of polynomials of degree at most n
into a single symmetric matrix of coefficients. Its Gram equals the
polynomial pairings. Its [graded square](../ScaleAlgebra/Graded.lean)
has Gram equal to the pairings of the pairwise polynomial products.
Both conclusions use the same embedding. The degree hypothesis is
important because the definition of the embedding truncates at n.

