# Finite linear groups over arbitrary finite fields

[Spec](Spec.lean) states the bounds and [Protocol](Protocol.lean) proves
them. For every sign function f on GL, SL, PGL or PSL, the deterministic
protocol for f(xy) costs at most

    exp(10^23 log(2r)^(2/3))

bits, where r is the real rank of the full sign multiplication matrix.
There are no simplicity, characteristic or dimension assumptions. The
field is any finite field and the coordinates can use any finite index
type, including an empty one. The same statement holds for every finite
product of such groups.

## The simplicity argument

[Generation](Generation.lean) uses Mathlib's elimination theorem together
with an explicit six-transvection expression for a diagonal change of
two coordinates. With at least three coordinates, a transvection in
position (i,j) is the commutator of two transvections through a third
coordinate. Thus SL is perfect. [Field](Field.lean) gives another proof
when the field has at least four elements and there are at least two
coordinates. A diagonal torus element with square different from one
provides the commutator. Both proofs work in characteristic two.

[Simple](Simple.lean) extends Mathlib's projective-line argument to all
dimensions at least three. The abelian unipotent radicals attached to
projective points contain the elementary transvections, so they generate
the group. Mathlib's primitive projective action and Iwasawa criterion
give simplicity of PSL. The center is removed before applying the
faithfulness hypothesis in that criterion.

[Factors](Factors.lean) handles the two remaining dimension-two fields
by bounding the order of SL by 81. In dimensions zero and one it
checks commutativity directly. In all other cases, the center of SL
and the determinant image of GL are abelian, leaving only the verified
projective family as possible nonabelian factors. The argument also
covers subgroups lying between SL and GL.

## Products and extensions

A piece may be a solvable group or any homomorphic image of a subgroup
between SL and GL. [Series](Series.lean) permits a series of arbitrary
length in which each successive quotient is a homomorphic image of
a finite subdirect product of pieces. The specified maps to the pieces
must each be onto and have trivial joint kernel. The proof uses
[closure of the factor test](../Alphabet/Closure.lean) and the
[listed-family protocol](../Degree/Listed.lean). The communication
bound has no dependence on the number of factors or series length.
