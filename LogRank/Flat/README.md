# Translation signs on integer boxes

Import `LogRank.Flat`. The statement module is `LogRank.Flat.Spec`. For
an integer-valued coordinate tuple, `point` embeds finite indices with
origin zero. The entries are real signs and all ranks are Mathlib matrix
ranks. The values of the Boolean function off the sumset can be assigned
arbitrarily.

* `interior_extension` constructs a finite abelian group of order at
  most 2^r, a homomorphism from the integer lattice and a sign function
  whose full addition matrix has rank at most r. The lifted sign agrees
  on the specified interior. The stronger `extension_sharp` only removes
  2r+1 positions at each endpoint. Its quadratic width requirement
  concerns the sum of the two lengths in each dimension.
* `box_stretched` proves the bound for rectangular boxes with the
  long-or-short condition coordinatewise. The positive integer exponent
  can be replaced by any larger natural number, and zero is allowed.
  `square_box_stretched` needs no size assumptions. `hankel_stretched`
  and `toeplitz_stretched` use the standard zero-based conventions on
  square matrices. All four include the empty case.

## Proof outline

Two successive trim steps of constant rank suffice. The rows span their
actual row space and a full-rank submatrix separates its vectors by column
evaluations. Repeated rows or columns are harmless. Each positive unit
step has a linear representative. The twice-trimmed rows are contained
in the shifted row family, proving invertibility, and show that these
shifts commute. Their integer powers act on the row space. Induction
from the lower corners proves agreement of a coefficient with the
interior sumset.

The function F²−1 has translation rank at most r²+1 by spanning its
translates with products of basis elements and one constant. Vanishing
on a cube of this radius forces vanishing everywhere by stabilization
of the translate spans. A basis of translates of F itself supplies at
most r evaluation points that distinguish any two translates. This gives
the finite period quotient and preserves rank.

Both parties exchange endpoint messages. Coordinates determined by
both messages are replaced by dummy variables, giving a padded long
matrix which is a submatrix with repetitions. The other coordinates
admit opposite shifts into the interior, determined by the messages.
The theorem for finite abelian addition then applies on each branch.
