# General matrices across dimension scales

The two public targets are [ScaleBound and GeneralSubpower](../../Challenge.lean).
The protocol model comes from [Challenge](../../Challenge.lean).
Every input is total. The rank uses the two distinct real numbers chosen to
encode the two Boolean answers. All logarithms below are natural.

## What is proved

[Complete](Complete.lean) proves `scale_bound` and `general_subpower`
without any hypothesis beyond the statements. The
[paper formulation](../PaperAudit/README.md) uses a zero–one matrix,
the minimum communication cost and arbitrary joint probability laws.
[Consequences](Consequences.lean) includes an unshifted rate at rank
at least four and comparison with every fixed power of log log rank.

The two inputs to [of_model](Main.lean) have separate proofs.

* [The joint model](../ScaleModel/Spec.lean) supplies a change of law and
  a single real coefficient array A. The Grams approximating the field
  and its tensor square come from A and the [fixed graded product](../ScaleAlgebra/Graded.lean)
  of A with itself. Choosing approximants independently would invalidate
  this argument. The [schedule](../ScalePass/README.md) and
  [dimension iteration](../ScaleModel/README.md) give `joint_model`
  for some absolute 0 < α ≤ 1 and C ≥ 1.
* [The symmetric square bound](../ScaleAlgebra/README.md) has coefficient
  2^(−165 n²). [Algebra](Algebra.lean) combines it with the model.

## Factorization and rectangle estimates

1. [Trace-norm duality](../ScaleNuclear/Dual.lean) uses a maximizing
   rectangular contraction. [The reduced SVD](../ScaleNuclear/Singular.lean)
   identifies its value with the sum of the singular values. The proof
   of [Powers–Størmer](../ScaleNuclear/Root.lean) tests A−B against the
   sign of √A−√B in a real orthonormal eigenbasis. The constant is one.
   [Procrustes](../ScaleNuclear/Procrustes.lean) uses both residuals
   U−TV and V−TᵀU. Their cross terms cancel in the Gram difference,
   including when the maximizing contraction has a kernel.
2. [The stable factorization](../ScaleBalance/Stable.lean) starts from any
   two laws on the row and column sets. It minimizes the sum of the
   two relative entropies and K times the log of the weighted nuclear
   norm on the [closed support faces](../ScaleBalance/Minimum.lean).
   The [first variation](../ScaleBalance/Variation.lean) follows by
   exponential tilting of the minimizing law. A global affine upper
   bound on the log fidelity is tight at the minimum.
3. [Trimming](../ScaleBalance/Trim.lean) costs at most one on each
   side by the second moment bound. For 1 ≤ b and b⁴ ≤ K, every
   further change of log likelihood ratio at most b leaves each
   second moment within 8/b in nuclear norm of the same trace-one
   matrix Θ. The reconstruction of the original entries holds on
   the positive supports. All subsequent restrictions preserve it.
4. The [dichotomy](../ScaleBalance/Rectangle.lean) uses a single
   reference column z. If 64L² ≤ b, the products M(x,z) M(x,y)
   for fixed y are determined up to error exp(−b) in probability.
   Indeed two opposite classes with at least that mass would force
   the same reference test within 1/2 of both signs. Simultaneous
   [prediction](../ScaleBalance/Prediction.lean) is needed only for
   a basis of the supported columns. If R exp(−b) ≤ 1/2, a majority
   choice at z and then on columns gives a monochromatic rectangle.
   The other alternative has b < 64L².
5. The [regularization theorem](../ScaleTransfer/Regularization.lean)
   gives a common law for all scalar and mixed tests. The [graded
   reduction](../ScaleAlgebra/Reduction.lean) reduces the coefficient
   estimate to a homogeneous one. [Wick matching](../ScaleAlgebra/Wick.lean)
   and a [compact convex fixed-point theorem](../Brouwer/Main.lean)
   are also available. The latter follows from a finite dominant-set
   [parity count](../Brouwer/Parity.lean), a [simplex approximation](../Brouwer/Simplex.lean)
   and continuous weights on finite nets.

## How the model and the square bound are used

In the large-scale alternative apply the model to half of each field
with b = K^(1/4), γ = 2^(−165 n²)/1024 and precision γ².
[The comparison inequalities](Pairing.lean) give a lower bound
1/4−6γ on the nuclear norm before squaring and an upper bound 7γ
afterwards. The exact [rank-one identity](Samples.lean) uses the
squares of the original signs on the supports. The [coefficient
inequality rules out this alternative](Conflict.lean).

For real rank r write t = log(2+r) and u = √log(2+t). With c = 1/(100 C)
take K = exp(t exp(−cu)) and [degree](Degree.lean)
n = 9 + ⌈exp(cu)/α⌉. [Parameter estimates](Parameters.lean) justify all
costs above an explicit threshold for u. The small ranks use a direct
protocol. [Strip removal](Peeling.lean) uses the rank of the given
encoding at every stage. It applies the rectangle estimate to signs
of rank at most r+2. The output bound is exp(C′ t exp(−cu)) with
C′ defined in [Main](Main.lean). Following a [heaviest child](Heavy.lean)
at each bit yields the stated mass bound for **any joint law** on the
input pairs. [The subpower implication](Subpower.lean) treats rank
zero separately with a zero-bit protocol.

