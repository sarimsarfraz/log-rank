# Short observations in finite commutative monoids

Import `LogRank.MonoidHeat.Short` and open `LogRank.MonoidHeat`.
The main theorems are `short_bound` and `weak_bound`. All probability
laws are finite and logarithms are natural.

## Exact assumptions

[Spec.lean](Spec.lean) defines the coupling and separation conditions.
The monoid M is written additively and can have absorbing elements.
The two tuples X and Y have the same product law ηⁿ, and their totals
agree almost surely. There is no independence assumption between X
and Y. The target A is a specified coordinate of Y.

Use K ≥ 1, log K ≥ 1000, d ≥ 1 and 10000 n²d ≤ K^(1/20). Write pₜ for
the sum of t independent draws from the half mixture of the point mass
at zero and η. For each integer t between K and K³, discard a set of
letters of η-mass at most K⁻⁵. The shifts of pₜ by any two distinct
remaining letters must have Hellinger affinity at most K^(−1/10).
The retained set can depend on t.

An event E must have probability at least K^(−1/100). On it every
realized letter of either tuple has η-mass at least K^(−2d). Fix a set
J of visible positions. For each i outside J, the conditional probability
of the realized A given all coordinates of X except i must be at least
K^(−1/50) on E. These probabilities are evaluated before conditioning.

Under the conditional law on E, observe either the subtuple X restricted
to J or just its sum U. If F is the observation, the conclusion bounds

    E min(−log Pr(A | F), log K / 10) ≤ 1000 d log(2j),
    j = max(1, |J|).

In fact `short_estimate` allows any observation determining U on E.
The weaker `weak_bound` replaces j on the right by n.

## Proof

### Separation and insertion

[Recovery.lean](Recovery.lean) applies the affinity estimate to an
arbitrary finite observation channel. For any forecast, the retained
laws whose squared affinity with the forecast is at least twice the
separation threshold have total squared affinity at most two. The
remaining laws pay for the truncation directly by KL divergence.
For Z distributed as pₜ shifted by A this bounds the left side by
I(A;Z | F) + 4, including the loss on discarded letters.

[Moments.lean](Moments.lean) proves the insertion estimate by orthogonal
projection. For s+1 independent lazy steps with sum S, let g(x) be the
conditional mean of a test f(S) given that the first step equals x.
Assume |f| ≤ B. The s+1 centered single-coordinate projections are
pairwise orthogonal in the product law. Consequently

    (s+1) Var(g) ≤ B².

Since half the step law is a hold, the expectation over a fresh η-draw
of |g(x) − g(0)| is at most twice the expected absolute deviation of g
under the step law. This gives 2B/√K when s ≥ K.

[Insertion.lean](Insertion.lean) uses the list of possible target values
given all but one position. There are at most K^(1/50) candidates.
The list and the partially inserted sum do not depend on the missing
coordinate. Pay for every candidate before conditioning, then divide
by Pr(E). Insert all omitted X-letters to reach the common total and
remove all Y-letters except A. The latter steps have A among the
observed coordinates. With B = 4nd log K, the total cost for a bounded
test of (A, noisy sum) is at most one.

### Comparison of divergences

Write pₜᵃ for the shift of pₜ by a. Fix the reference ν to be the equal
mixture of η and the sum law of |J| independent η-draws. Write Ωₜ for
ν convolved with pₜ and Dₐ(t) for KL(pₜᵃ ‖ Ωₜ). Data processing makes
Dₐ nonincreasing. Regularity gives Dₐ(t) ≤ 3d log K for the target and
Dᵤ(t) ≤ 3jd log K for the visible sum. The likelihood ratios are
bounded by exp(B−1). These facts are in [Baseline.lean](Baseline.lean)
and [Reference.lean](Reference.lean).

Fix s = jt and supported values a,u. Define

    φₐ(q) = pₛᵃ(q)/Ωₛ(q) + exp(−B)
    Lᵤ(y) = 1 + pₛ₊ₜᵘ(y)/Ωₛ₊ₜ(y)
    Mᵤ(z) = E_{b drawn from pₛ} Lᵤ(z+b).

At zero reference mass the ratio is set to zero. All uses of the
density identity carry an absolute-continuity proof.
[Test.lean](Test.lean) bounds the mean of the joint test

    φₐ(q) Lᵤ(q+w)/Mᵤ(a+w)

by two for independent q,w of laws Ωₛ,pₜ. For fixed w, replacing Ωₛ
by pₛᵃ makes the quotient involving L and M average to one. The added
floor in φ contributes at most one. [Likelihood.lean](Likelihood.lean)
bounds the expected log of such a test by KL plus one.

[Bridge.lean](Bridge.lean) evaluates this inequality under pₛᵘ times
pₜ. On averaging over the retained event, inserting letters compares
the bounded score log φₐ at the two different shifts. The term from
log L pays Dᵤ(s+t). For log M, the forecast is shared throughout a
fiber of F, and its Ωₜ-mean is two. The KL chain rule bounds this
term by E Dₐ(t) − I(A;Z | F) + 1. Altogether,

    I(A;Z | F) ≤ E[Dₐ(t) − Dₐ(jt) + Dᵤ(jt) − Dᵤ((j+1)t)] + 3.

### Time selection

[Scales.lean](Scales.lean) multiplies each integer time in the existing
finite dyadic grid by the ceiling of K, so every sampled time lies in
the required window. The first drop telescopes over at most the ceiling
of log₂ j levels. The fine-grid estimate for the second drop saves an
additional factor of j, paying for the larger initial divergence of
the visible sum. [Short.lean](Short.lean) assembles the estimates with
the stated constants.
