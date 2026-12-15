# First variations of the second encoder

Import `LogRank.PPTLinear.Main`. The theorem
`LogRank.PPT.linear_universal : LinearUniversal` chooses one symmetric
coupling before the second register is specified. Its information cost
is at most (m − 1) χ(ρ) / 2 nats. The table satisfies both the
prescribed-marginal estimate in `PPTWeighted` and the following bound.

Fix any positive definite reference state τ and trace-zero Hermitian
matrices Hₓ. Let Dₓ be Hₓ minus its μ-average. Assume B ≥ 0 and T
Hermitian. Test T² on the product of the mean first state and τ, and
test the square of the partial transpose on the product with τᵀ. Both
expectations must be at most B². The change under the coupling in the
mean of tr T(ρₓ ⊗ Hᵧ) has absolute value at most

    B √( Eₓ tr(τ⁻¹ Dₓ²) / m ).

This estimate allows Hₓ that do not commute with τ. In the commuting
case the quantity `variance` under the square root is twice the usual
second-order coefficient of the Holevo information. The proof here
only needs a one-sided entropy estimate.

## Entropy estimate

`Scalar`, `Relative` and `Bounds` sum scalar logarithm inequalities
against the squared overlaps of two orthonormal eigenbases. For
positive states A and B, write D for relative entropy and
Q(B,Y) = tr(B⁻¹ Y²). Then

    D(A∥B) ≤ Q(B,A−B),
    D(A∥B)+D(B∥A) ≤ (Q(A,A−B)+Q(B,A−B))/2.

`Midpoint` and `Dyadic` bisect the line between A and B. At the midpoint
M, D(A∥B) is D(A∥M) + D(M∥B) plus the symmetric divergence between M
and B. For states tending linearly to τ the resulting quadratic
coefficient satisfies c₀ = 1 and cₖ₊₁ = cₖ/2 + 1/4. Its limit is 1/2.
`Perturb` and `Holevo` apply this estimate to each state and the mean.

## Rotation and the common table

`Register` packs the Kraus matrices multiplied by √G into F.
The right Gram matrix FᴴF tends to τᵀ ⊗ G when the second messages
approach τ. This removes any need to choose their eigenvectors
continuously. `Rotated` moves the matrix powers through F.
`Spectral`, `Powers` and `Limits` handle convergence in a product
basis. `Front` and `Edges` reduce the first boundary to the independent
moment. On the reflected boundary, the row sums of the classical
weights already suffice. The quartic penalty from `PPTWeighted` keeps
any sequence violating either bound in a compact part of the strip.

`Variation` verifies these controls for all finitely many program
lengths. `Positive` divides by the perturbation scale and lets the
slack vanish. `Limit` and `Main` use the same subsequence of couplings
for both estimates and extend by zero outside the support of μ.
