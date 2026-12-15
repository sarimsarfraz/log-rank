# Hiding a label with one fresh draw

The main declarations are in [Hidden.lean](../Hidden.lean) in
`LogRank.Interaction`. All laws are on finite types. The group is finite
abelian, logarithms are natural, and TV is half the sum of absolute
differences.

## Applying the result

Suppose a transition has endpoints X, Y, labels a, b and Y − X = b − a
almost surely. Given X, the marginal laws of a, b are fixed laws P, Q.
The two labels may be dependent. Assume m ≥ 1 and every positive atom
of either law has negative log at most m.

* `bipartite_coupled` assumes these same marginal laws given Y.
  It gives a noise law ν of entropy at most 10⁸m²(1 + H(Y)).
  For **every** coupling with (T,U) distributed as (X,Y) and (T,V)
  distributed as (X,Y), the probability that translating ν by V − U
  has TV distance greater than 1/2 from ν is at most 1/8. The coupling
  may live on a different sample space.
* `bipartite_shift` takes the two next states on the original sample
  space with the same conditional law given the starting state.
* `stationary_coupled` takes P = Q with X,Y identically distributed.
  Only the conditional label laws given X are needed.
  `stationary_shift` directly bounds the displacement Y − X.
  These versions have entropy cost at most 10⁸m²(1 + H(X)).
* [Cardinal.lean](Cardinal.lean) supplies `hidden_list` and
  `stationary_hidden_list` with positive atoms bounded below by
  2⁻ᵐ and at most d possible target states. The cost then becomes
  10⁸m²(1 + log d).

## Argument

### Contraction by hiding the order

Write D for KL divergence, ∗ for convolution and
h(p,q) = ∑ₓ(√p(x) − √q(x))². For p ≪ q with the above bound on
positive atoms of q, [Hellinger.lean](Hellinger.lean) proves
h(p,q) ≤ D(p‖q) ≤ 9m h(p,q). The upper estimate splits at p(x) = 4q(x).

Mix p ⊗ q and q ⊗ p equally, then project to the sum. The mixture has
the same sum law as either order. Relative to q ⊗ q, the decrease in KL
from mixing equals the average of the two divergences to the mixture.
Projecting those divergences onto the first coordinate gives a lower
bound of h(p,q)/4 by the squared triangle inequality.
[Contraction.lean](Contraction.lean) proves

    36m D(p∗q ‖ q∗q) + D(p‖q) ≤ 36m D(p‖q).

This strict contraction needs only one extra sample and has no additive
error.

### Replacing the transition

Let N, B′ have laws ν, Q independently of each other and of the
transition. Conditional on X = x, first observe Z = Y + N and then
b + B′. Compare their joint law to the product of the unconditional
law of Z and Q ∗ Q. Given the first observation, the second has law
p ∗ Q where p is the posterior law of b. Contraction bounds its
expected contribution to KL by (1 − 1/(36m)) I(Y;Z | X) after
averaging over x. [Reverse.lean](Reverse.lean) and
[Observe.lean](Observe.lean) implement this argument with explicit
finite conditional laws.

Project to the difference. The result is Z − (b + B′) = x + N − a − B′,
a translate by x of a common law ν′ of N − A′ − B′ with a fresh
A′ of law P. Write Φ(ρ,ν) = H(ρ ∗ ν) − H(ν). Averaging KL to any fixed
reference bounds mutual information from above.
[Noise.lean](Noise.lean) and [Transition.lean](Transition.lean)
therefore give

    36m Φ(law(X),ν′) + I(Y;Y+N | X) ≤ 36m Φ(law(Y),ν).

### Choosing one law for all couplings

For equal endpoint laws a step already returns to the same potential
function. Otherwise apply the reverse transition as well, dropping
its nonnegative conditional information. A round adds at most 4m to
the noise entropy. The potential is nonnegative and at most the target
state entropy. Starting at a point mass, [Iteration.lean](Iteration.lean)
finds a round with conditional information at most 1/128 within the
stated entropy budget.

[Risk.lean](Risk.lean) and [Coupling.lean](Coupling.lean) compare
each translated law to the conditional prediction of the noisy next
state. The triangle inequality and TV² ≤ D bound the expected squared
TV between the translates by four times the conditional information.
Only the two joint marginals enter this bound. Markov's inequality
gives the claimed tail. [Lazy.lean](Lazy.lean) handles the actual
stationary displacement by mixing the move with a hold step with
equal probability.
