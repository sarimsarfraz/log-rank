# One-sided square and relative variation

[Main.lean](Main.lean) proves `one_sided : OneSided`. The precise hypotheses
are in [Spec.lean](Spec.lean). For a law μ of real vectors s put Θ = E ssᵀ
and give S the rows √μ(y) (s(y) ⊗ s(y))ᵀ. The comparison `Relative μ s M η`
means M ≥ 1, η ≥ 0 and SᵀS ≤ M (Θ ⊗ Θ) + Δ in positive order for a positive
semidefinite Δ of trace at most η². Neither invertibility nor normalization
of Θ is required.

For symmetric coefficient rows of degrees 0 through n, n ≥ 1, write
L = ‖X√Θ‖_* and b = `polynomialGain n M`. Then

    ‖square(X) Sᵀ‖_* ≥ b L²    whenever    ‖X‖_F² η ≤ b L².

Here the product is the [graded Gaussian coefficient product](../ScaleAlgebra/Graded.lean).
[Cost.lean](Cost.lean) bounds log(2/b¹⁰) by 50000 (n+1)³ log(2M(n+1)).
The constants are deliberately loose.

## How the proof works

* [Power](Power.lean), [Weights](Weights.lean) and [Select](Select.lean)
  give a single family of weights for all cuts by Brouwer. Each density
  is a marginal of the same trial density. For a positive matrix B on
  d coordinates the response uses B^(d+1), divided by a truncated
  Frobenius norm. A scalar moment inequality bounds the largest eigenvalue.
* [Certificate](Certificate.lean) writes X√Θ = z R G with tr(R G Gᵀ) = 1.
  The bounds hold on every subsystem of the tensor rows. [Cross](Cross.lean)
  through [Estimate](Estimate.lean) use them to bound all partitions with
  a crossing block. The first crossed pair is tested in positive order.
  The remaining pair sees two partial traces, which are exactly the
  sliced block weights.
* [Tensor](Tensor.lean) gives S₀ = Y (√Θ ⊗ √Θ) with ‖Y‖ ≤ √M and
  ‖S−S₀‖_F ≤ η. For each uncrossed weight H ≤ R,
  [Approximation](Approximation.lean) approximates √H G by T√Θ directly.
  Indeed Gᵀ R G = Gᵀ X√Θ / z. Completing a square bounds this Gram matrix
  by the sum of the Gram matrices of K√Θ / z and Xᵀ G / K. Contraction
  factorization controls the first part by K/z and the second part by
  ‖X‖_F ‖G‖ / K. This also treats singular Θ.
* [Sample](Sample.lean) proves that a sampled swap contributes a
  nonnegative trace of a square. The identity contributes a fourth moment.
  [Witness](Witness.lean) sums over permutations and [Homogeneous](Homogeneous.lean)
  removes S₀. [Main](Main.lean) transfers the result to graded arrays.

## Relative residual

[Stack](Stack.lean) provides weighted matrix stacks and means. For a
second law ν and fields Xₓ, the rows of V are the stacked blocks √ν(x) Xₓ.
Write E for the corresponding centered stack and L = ‖V√Θ‖_*.
[The residual theorems](../TangentResidual/Main.lean) prove that
‖E√Θ‖_* > b¹⁰ L whenever 0 < l ≤ L, ‖V‖_F ≤ H, H ≥ 1, H²η ≤ b¹⁰ l² and
‖(Eν square(Xₓ)) Sᵀ‖_* ≤ b¹⁰ l². The projected version checks one
self-adjoint test on each supported label instead. All exact quantifiers
are in [the specification](../TangentResidual/Spec.lean).

The [slice inequality](../TangentResidual/Energy.lean) bounds the mean
squared nuclear norm by the squared nuclear norm of the stack. It stacks
the polar test of each slice after scaling it by that slice's nuclear
norm. This yields the [centered upper bound](../TangentResidual/Upper.lean)
without any assumption on the number of labels.
