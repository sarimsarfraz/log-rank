# Finite outputs with one test per bit

For b possible outputs and full rank r set

    R = choose(r + b − 1, b − 1),    t = ⌈log₂ b⌉.

The [statements](../AlphabetSpec.lean) use truncated natural subtraction
for b − 1. The rank before any recoding may be zero. A constant output
needs zero tests. For fixed b ≥ 2 the bound R ≤ (r+1)^(b−1) implies
log(2R) = O_b(log(2+r)).

## Rank

For any field, let a matrix have rank r and at most b values **in each
row**. The chosen recoding to the same field can depend on the row.
Take a basis of its row space and adjoin the all-ones row. All affine
shifts of a row lie in this enlarged space. The entrywise products
of b−1 of these generators are indexed by multisets of that size on
r+1 symbols. [Monomial](Monomial.lean) proves that their span has
dimension at most R. In [Recode](Recode.lean) interpolation on the
alphabet of a single row places its recoding in exactly this span.
It also proves preservation of rank upon complexification of
rectangular real matrices. For complex data recoded to real signs
we can therefore work over the complex numbers.

## Cost

[Bits](Bits.lean) encodes b symbols by t bits. Each bit is a fixed
recoding of the original output. The communication and tree applications
use the same recoding across **all** rows. Composing the t protocol
trees recovers a common output, including on constant alphabets.

* [Parity](Parity.lean) and [Xor](Xor.lean) prove the parity bound
  t exp(10¹⁷ log(2R)^(2/3)). Given a common-output protocol of cost D,
  the lifted tree also has the bound t C (D+1) log⁴(2R) for the
  absolute constant in the binary lifting theorem.
* [Abelian](Abelian.lean) uses the same exponent for a character tree
  and at most twice its bit charge for communication.
* [Group](Group.lean) transfers a uniform binary protocol to real or
  complex alphabets. The [corollaries](../Alphabet.lean) apply both to
  solvable groups and to groups passing the structural factor test.
  The all-group statements retain their simple-group hypotheses.
* [Closure](Closure.lean) proves that a test on the nonabelian simple
  composition factors persists under quotients, subnormal subgroups,
  extensions and subdirect products.
* For two [private covers](CoverSpec.lean), the [branch proof](Cover.lean)
  sends the two indices only once and uses the same public branch for
  every bit. For at most l and m ordered factors in the two covers the
  resulting rank bound is R^(2(l+m)). This uses the original full rank
  before either private input map.
