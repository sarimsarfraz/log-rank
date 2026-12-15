# Symplectic groups over arbitrary finite fields

[Spec](Spec.lean) gives the statement. [Protocol](Protocol.lean) proves
`symplectic_two_thirds`, `product_two_thirds` and `series_two_thirds`.
For a Boolean function on the group, the protocol for f(xy) uses at most
exp(10²³ log(2r)^(2/3)) bits, where r is the real rank of its sign matrix.
The field size and the dimension do not appear in this estimate.

The single-group statement covers Sp, its central quotient PSp, each
subgroup between Sp and the group GSp of symplectic similitudes, and the
quotients of these intermediate groups by their centers. The products
and series may mix arbitrary quotients of these groups with the
[linear families and solvable groups](../ActualLinear/README.md).
Each layer of a series may be a quotient of a finite subdirect product.
The group in each step is normal in the next one. Theorems
`factors_sp`, `factors_psp` and `factors_gsp` supply the corresponding
structural factor criterion directly.

## Simplicity and the small cases

Write n for the half-dimension and q for the field order.
[Simple](Simple.lean) proves simplicity of PSp for n positive except
(n,q) = (1,2), (1,3), (2,2). The communication result covers those
three cases and n = 0 as well. [Factors](Factors.lean) bounds these
small groups by counting all matrices of the indicated size. The
factor test accepts each of their simple quotients by the small-order
clause. No classification theorem is assumed.

1. [Generate](Generate.lean) uses at most two transvections to increase
   the set of fixed vectors of each nonidentity element. Maximality in
   a coset gives generation.
2. [Kernel](Kernel.lean) shows that a noncentral kernel contains g with
   B(gx,x) nonzero for some x. Otherwise, comparing a transvection with
   its conjugate forces B(gx,z)² = B(x,z)² for every z. Thus g commutes
   with all transvections, including in characteristic two.
3. [Images](Images.lean) shears gx along x into a chosen perpendicular
   space. Hence the image of a transvection along x commutes with all
   generators. Transitivity gives the same image in every nonzero
   direction for each coefficient. If q ≥ 4, rescaling kills that image.
4. [Relations](Relations.lean) handles small fields using identities
   on two or three mutually orthogonal directions. In particular the
   three-direction identity compares four transvections with three
   having the same image, so it works in characteristic two.

[Similitudes](Similitudes.lean) works with the subgroup of pairs
(matrix, multiplier). Its projection to the scalar group has kernel
covered by Sp. Projection to the matrix group gives the desired
interval of subgroups without a uniqueness assumption on the
multiplier in dimension zero.
