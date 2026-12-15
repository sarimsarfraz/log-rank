module

public import LogRank.PowersEntropy.Spec

/-!
# Regularization for integer rows
-/

@[expose] public section
noncomputable section
namespace LogRank.PowersRegular
open Entropy Entropy.Law PowersEntropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {X ι : Type} [Fintype X] [Fintype ι] [DecidableEq ι]

/-- Every sufficiently heavy set contains more than half a basis. -/
def Spread (p₀ : Law X) (a : X → ι → ℝ) (K : ℝ) : Prop :=
  ∀ S : Finset X, exp (-100*K*log (Fintype.card ι:ℝ)) ≤ p₀.prob (· ∈ S) →
    ∃ T ⊆ S, Fintype.card ι < 2*T.card ∧ LinearIndependent ℝ (fun x : T => a x)

/-- A single linear transformation followed by row-wise scaling.
The conclusion concerns the distribution of all quadratic tests. -/
def Regularization : Prop :=
  ∀ {X ι : Type} [Fintype X] [Fintype ι] [DecidableEq ι]
    (p₀ : Law X) (a : X → ι → ℝ) {K : ℝ},
    16 ≤ Fintype.card ι → 10^12 ≤ K →
    (∀ x i, a x i = -1 ∨ a x i = 0 ∨ a x i = 1) →
    Spread p₀ a K →
    ∃ r : ℕ, Fintype.card ι ≤ 3*r ∧ r ≤ Fintype.card ι ∧
      ∃ e : Ensemble X (Fin r), e.Isotropic 4 ∧ e.Cap 100 (10^8)⁻¹ K ∧
      ∃ L : Matrix (Fin r) ι ℝ, ∀ x, ∃ b : ℝ, e.s x = b • (L *ᵥ a x)

end LogRank.PowersRegular
