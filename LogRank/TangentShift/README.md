# Changes of probability law

[Spec](Spec.lean) records three statements for finite real vectors
and states. The cost c of passing from μ to ν means ν(x) ≤ exp(c) μ(x)
pointwise. All concentration hypotheses are on the original law.

* [Nuclear](Nuclear.lean) controls the uncentered second moment of
  a field bounded in norm by one. If scalar tests concentrate at
  rate a, the trace norm change at cost K^(a−σ) is at most
  2 K^(−σ/3), assuming K ≥ 2, 0 < σ ≤ a ≤ 1 and log K ≥ 10⁶/σ.
* [Cross](Cross.lean) replaces each eigenvalue λ in the logarithm
  by max(λ,1/d) in dimension d. The resulting positive matrix
  before taking logs has trace at most two. The scalar inequality
  for the logarithm bounds the resulting cross term by one.
  [Log](Log.lean) obtains |H(ρ)−H(η)| ≤ 1+t log d whenever
  ‖ρ−η‖_* ≤ t. This includes states with kernels.
* [Mean](Mean.lean) and [Recenter](Recenter.lean) control the
  displacement of the mean under a change of cost one. A function
  whose pairwise differences are bounded by L times the sum of
  two scalar differences retains the tail bound at any rate r
  satisfying 10⁴ L² K^r ≤ K^a.
* [Normalize](Normalize.lean) applies this to the normalized image
  of a bounded field under a contraction. On the new support the
  image must have norm at least K^(−σ/20). At cost one, scalar
  concentration then holds at rate a−σ with the same numerical
  assumptions on K,a,σ as in the first statement.
