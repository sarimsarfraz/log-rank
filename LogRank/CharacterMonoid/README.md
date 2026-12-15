# Tensor products as a finite probability space

[Basic](Basic.lean) uses one label per irreducible and one absorbing
element for every reducible product. The identity is the trivial
representation. [Simple](Simple.lean) proves that a reducible product
can never become irreducible after adding another factor. This proves
associativity of the finite operation, including failure outcomes.

[Eigen](Eigen.lean) reads off the two eigenvalues in a product by
taking a simultaneous eigenvector and slicing it. [Scale](Scale.lean)
gives the exact hypotheses. [Tests](Tests.lean) chooses one fixed
subgroup after each prefix of a draw. [Walk](Walk.lean) bounds the
failure probability by n/K⁵⁰⁰ for ordinary and lazy walks of length
n ≤ K³, including after any restriction of log index at most K³⁰⁰.

[Tags](Tags.lean) minimizes the entropy of the restricted noise
character plus the natural log index divided by K²⁰⁰. This selects one
subgroup before the two translated laws are chosen. [Conflict](Conflict.lean)
uses the fixed-factor theorem twice. After a further restriction,
every collision of distinct inputs either involves an exceptional
product or merges two previously distinct characters. [Pay](Pay.lean)
charges this merger to their gains in log fiber mass. The expected cost
bounds both the squared affinity of distinct shifts and decoding error
for one shift. [Decode](Decode.lean) gives the two conclusions.

The fixed-factor argument uses the [section test](../Sections/Fixed.lean)
with t = K⁷. The only group condition here is a bound of K⁷ on the log
orders of nonabelian simple sections. Solvable groups meet it at every
scale. The tag selection argument holds independently of this condition.
