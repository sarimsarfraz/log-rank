# One common event for the tangent trial

[Main](Main.lean) proves `pointwise : Pointwise` as defined in
[Spec](Spec.lean). A field y, a pairing Z and a reusable trial are
fixed. The caller supplies a family of at most 4(n+1) bounded fields,
a full bounded field g and a scalar pairing z that may depend on the
tangent matrix W. The trial names g together with the family. The
caller proves a mean lower bound 3w and a second moment upper bound
(3G₀)² for z whenever the regularized law and W meet the trial estimates.
These include relative growth for every contraction of y on its
coordinate space. This follows from the same named-field estimate by
composing its decoding map with the contraction.

## Pointwise conclusions

Each field receives an isometric compression before the final law
restriction. The dimension estimate for a field in V bounds the rank
times the total number of trials by K to the power −rate/2 times
the dimension of V. On the final support every compressed field has
action norm at most G and projection error at most Gε. The same event
bounds the action on y by G/2, the product defect on g by
G times m to the power −0.225, and keeps z at least w.

## Probability cost

[Markov](../TangentBudget/Markov.lean) proves `Checks.keep`. It
normalizes z by w, writes S = (3G₀/w)² and lets F be the sum of the
squares of the tests normalized by their target bounds. If P is the
desired event and f = z/w, then

    2 S f ≤ 2 S + f² + S² (1_P + F).

For f above one either P holds or F is at least one. The inequality
then follows by squaring f − S. Averaging and using S E[F] ≤ 1 gives
probability at least 1/S. The proof allows signed z and empty input
families. Conditioning costs at most 2 log(10⁴ G/w), which together
with the trial regularization gives exactly the budget `p.toll K`.
