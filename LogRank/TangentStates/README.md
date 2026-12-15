# Comparing a shared label with independent labels

Fix real unit vectors a(x) and b(x) under a finite law. Let R be
the mean projector of a(x) ⊗ b(x), and Z the corresponding state
using independent labels. The first space has dimension at most
k^D and the second at most k^(Dm), with D ≥ 1 and m a positive
integer. Write A = (10⁶(D+1))⁶. Assume k ≥ 2 and log k ≥ A.

The only concentration hypothesis is on the **first** signal.
For every real effect F, meaning 0 ≤ F ≤ I in positive order, the
probability of aᵀFa exceeding its mean by more than t > 0 is at most
2 exp(−k t²). See [Input](Upper.lean) and
[the change of base](Scalar.lean). A scalar rate e at base K
gives k = K^e and dimension exponent D/e if the original dimensions
are bounded by K^D and K^(Dm). All logs are natural.

## Conclusions

* [Input.rare](Scalar.lean) applies to **every** 0 < δ ≤ 1 and
  effect J. If tr(JZ) ≤ (2m/δ)^(−4A), then tr(JR) ≤ δ.
  The threshold on k is independent of δ and m.
* For positive spectral weight λᵢ|⟨uᵢ,vⱼ⟩|², set Y = log λᵢ − log μⱼ
  in eigenbases of R and Z. [Absolute continuity](Ratio.lean)
  licenses these logarithms. The negative tail below −t is at most
  exp(−t). The [positive tail](Upper.lean) above t is at most
  4 exp(−50t/A) for t ≥ 2A log(2m).
* [Input.trace_bound](Fractional.lean) gives
  tr(R^(1+1/A) Z^(−1/A)) ≤ 2(2m)². The inverse power vanishes on
  the kernel. The proof uses the overlaps of two different eigenbases.
* [Input.logarithmic](Second.lean) gives
  0 ≤ D(R‖Z) ≤ √E Y² = ‖(log R − log Z)√R‖_F ≤ 10 A log(2m).
  [Log](Log.lean) proves the norm identity without simultaneous
  diagonalization.

## Proof outline

1. [Comparison](Comparison.lean) first treats thresholds
   (2m)^A ≤ M ≤ k^(4(D+1)). Shared success is at most M^(−100/A)
   when independent success is at most 1/M. [Run](Run.lean) selects
   labels with large success and small reference expectation for the
   corresponding fixed program. The normalized direction is the
   response of the compressed test applied to the first vector.
2. [Clip](Clip.lean) uses the positive solution of C D C = Ω for
   a positive definite D obtained by adding a scaled second covariance
   and a small scalar matrix to Ω. Even if Ω is singular, C lies
   between zero and the identity. This permits control of both the
   reference and the loss. [Response](Response.lean) bounds the error
   of using many copies of the same program.
3. [Obstruction](Obstruction.lean) combines a posterior estimate and
   the [grouped information inequality](Groups.lean). The latter uses
   the logarithmic dimension bounds directly. [Parameters](Parameters.lean)
   tracks the full dependence on D.
4. [Approximate](Approximate.lean) turns the effect estimate into
   an approximation to √R. [Tail](Tail.lean) uses its squared error
   in mixed coordinates to bound the intermediate spectral tail.
   [Main](Main.lean) proves E exp(Y/2) ≤ √dim(a) by Cauchy–Schwarz
   and the order R ≤ I ⊗ E P_b. This handles arbitrarily large t.
5. [Dyadic](Dyadic.lean) sums the tail by bounding finite truncations
   at successive powers of two. The underlying law has finite support.
   No limiting argument or positive lower bound on eigenvalues is needed.
6. A reverse comparison removes the upper restriction on M in the
   first step, with changed constants. [Effect](Effect.lean) proves
   tr(JR) ≤ Pr(λᵢ > L μⱼ) + ε + (L/ε) tr(JZ)
   for L ≥ 0 and ε > 0. The two regions in the overlap sum use separate
   quadratic inequalities. [Uniform](Uniform.lean) takes L = u^(2A)
   and ε = 1/u for u ≥ 2m.

These results concern unit signals over the reals. They verify a component
of the [entropy inverse theorem](../TangentArity/README.md) used in
the [unrestricted bound](../TangentRun/Complete.lean).
