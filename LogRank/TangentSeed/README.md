# A bounded metric and a reusable test

Let Θ be a positive semidefinite matrix of trace at most four. For a
matrix X write L = ‖X√Θ‖_* and assume L ≥ 1/2. The columns are the
physical coordinates. X may be the vertical stack of real matrices
scaled by square roots of probabilities.

## Moving the covariance

[Metric](Metric.lean) constructs a number p ∈ [L,2L], a matrix A of
operator norm at most eight and a state Ω such that

    (XA)ᵀ(XA) ≤ Ω,       p² AΩAᵀ = Θ.

The construction works for singular Θ. [Ridge](Ridge.lean) adds
Θ/256 and I/(256(d+1)) to XᵀX in physical dimension d, giving D.
Solve CDC = Θ with C positive and C ≤ 16I. Take p = tr(CD),
A = √C/√p and Ω = AᵀDA. [Fidelity](Fidelity.lean) compares p to
L using the square root perturbation inequality. Only D needs to
be positive definite.

[Transport](Transport.lean) proves ‖Y√Θ‖_* = p ‖YA√Ω‖_* for every
other Y with the same physical columns. In [Prepare](Prepare.lean),
the [relative square argument](../TangentAlgebra/README.md) then
gives a lower bound for the variance after the right multiplication
by A. The uncentered second moment is at most one.

## A gain that survives changing the law

* [Physical](Physical.lean) reduces covariance control to squared
  Frobenius norms after contractions. [Coords](Coords.lean) gets
  stability for these tests from scalar concentration on a field
  of which the array is a fixed linear image.
* [Clip](Clip.lean) constructs one positive contraction C for the test Z
  under its preparation law. The physical covariance of ZC is bounded
  above by R²Ω, and tr((I−C)Ω) ≤ 2/R². Under another law, stability
  allows a positive covariance error of trace at most ε².
* [Gain](Gain.lean) uses a pointwise pairing at least w with ZC,
  a norm bound G on the tested field and an approximation error e.
  If εG ≤ w/2 and 16Re ≤ w, the new weighted nuclear norm is at
  least Lw/(4R).
* [Join](Join.lean) proves that the squared nuclear norm of a
  vertical stack dominates the sum of the squared nuclear norms.
  [Main](Main.lean) accumulates these gains on one common terminal
  law through inequalities between Gram matrices. For T positive
  steps of squared size h/T this gives doubling when w√h ≥ 8R.

The hypotheses in the last two steps include the pointwise estimates
and covariance stability. They must be proved for the law and the
coefficient update of each application.
