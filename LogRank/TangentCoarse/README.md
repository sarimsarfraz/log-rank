# A fixed test for repeated tangent choices

[Spec](Spec.lean) states `Search`, `Test` and `Trial`.
[Conditional](Conditional.lean) proves `search_from` given the arity
theorem with small-factor selection and the optimizer with simultaneous
test preparation. The regularization and tangent theorems are applied
inside this proof. [Main](Main.lean) proves `search` by supplying both
inputs from the [arity theorem](../TangentArity/Main.lean) and
[optimization](../TangentOptimize/Main.lean).

For each input and initial degree the search first chooses a law, mark
space, degree and field Z. On **each** later trial the caller may change
the law within the prescribed budget, specify additional fields and
choose a precision. The trial returns a further law, a unit mark and
program, and a tangent W. The lower bound pairs the earlier Z with Wy
for this particular W. All these fields live on the original finite
label set, with bounds on the support of the relevant law.

## One level

* [Spectrum](Spectrum.lean) bounds the contribution to variance of the
  largest eigenvalues using linear concentration. A harmonic sum on
  the remaining eigenvalues gives a subspace with rank times minimum
  eigenvalue bounded below. [Input](Input.lean) whitens that subspace
  and normalizes its image. The resulting unit field u has dimension
  at least K^0.01 and remains close to a fixed linear image of y.
* [Mark](Mark.lean) repeats the flattening on a residual close to u.
  [Trim](Trim.lean) obtains an isotropic mark and simultaneous scalar
  concentration of its powers, including the power at
  n = ⌈m^1.02⌉. The low entropy gap at n ends the search.
* Otherwise [Witness](Witness.lean) uses the small-factor inverse
  theorem. [External](External.lean) bounds its first marginal for
  every later law on which u remains nearly flat.
  [History](History.lean) charges the pointwise decrease in squared
  residual norm both to the current arity and to the total trial count.
  [Residual](Residual.lean) proves termination by exhausting this count.
* When the accumulated fit has squared norm at least 8s, halving it
  gives score at least s. [Group](Group.lean) uses this one condition
  for the optimizer branch. If M is the reciprocal step for an arity,
  at most M² summands occur there. Dividing both input fields by M²
  gives unit bounds and coefficient norm at most M⁶.
  [Optimize](Optimize.lean) supplies the new target and the maps used
  to pull a test back.

## From the terminal mark to Z

[Dimension](Dimension.lean) controls the dimension exponent by D/k+0.001,
where k is the product of the selected arities. The input lower bound
forces k ≤ 2+D/e at every realized level. Each step at least doubles k.
[Path](Path.lean) uses this to end the recursion, with a rate loss of
12σ per step and degree bounded by a fixed power of the initial degree
whose exponent is polynomial in 2+D/e.

[Entropy](Entropy.lean) controls the terminal mark on future laws.
[Chain](Chain.lean) starts with the normalized identity test. Its
pairing is at least 0.06 before the relative and fixed-map errors.
[Pull](Pull.lean) pulls it back once per level and records the auxiliary
tests and fields. The pairing bound at the start is at least 0.03 before
the final normalization.

[Assembly](Assembly.lean) prepares the auxiliary tests simultaneously,
normalizes the exact test and imposes scalar concentration on it.
[Batch](Batch.lean), [Program](Program.lean) and [Choice](Choice.lean)
add the caller's fields and regularize the joint program on each trial.
[Trial](Trial.lean) applies the chain to that single tangent.

## Uniform thresholds

[Threshold](Threshold.lean) interprets eventual estimates as existence
of one natural exponent for both initial size conditions.
[Factor](Factor.lean) bounds factors by their logarithms.
[Penalty](Penalty.lean) keeps the leading transport coefficients small
even at the largest degree. [Loop](Loop.lean) covers every residual
trial, [TransportError](TransportError.lean) covers all levels, and
[FinalSize](FinalSize.lean) handles every later precision ε using the
returned precision βε. [Calibration](Calibration.lean) chooses the
common exponents B and H once for all inputs and future trials.
